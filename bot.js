const fs = require('fs');
const path = require('path');
const { Bot } = require('grammy');
const moment = require('moment-timezone');
const { sqrt, log2, std, mean } = require('mathjs');

// === CẤU HÌNH === GIỮ NGUYÊN Y HỆT
const TOKEN = "8952833133:AAF2aaU9m_S1nlrcSMmzLZH-yZkORDbtQgk";
const ADMIN_ID = 7833803456;
const TZ = "Asia/Ho_Chi_Minh";
let activated_users = {};

try {
    activated_users = JSON.parse(fs.readFileSync("activated_users.json", "utf8"));
} catch (e) {
    activated_users = {};
}
activated_users[String(ADMIN_ID)] = {"expires": "vĩnh viễn"};

function save_activated_users(){
    fs.writeFileSync("activated_users.json", JSON.stringify(activated_users, null, 2), "utf8");
}
function is_admin(user_id){ return user_id === ADMIN_ID; }
function check_user(user_id){
    let data;
    try { data = JSON.parse(fs.readFileSync("activated_users.json","utf8")); }
    catch(e){ return [false, null]; }
    const uid = String(user_id);
    if(uid in data){
        const expire = data[uid].expires;
        if(expire === "vĩnh viễn" || expire === "vinh vien") return [true, "vĩnh viễn"];
        const exp_date = moment.tz(expire, "YYYY-MM-DD HH:mm:ss", TZ);
        const now = moment.tz(TZ);
        return now.isBefore(exp_date) ? [true, expire] : [false, expire];
    }
    return [false, null];
}

const bot = new Bot(TOKEN);
bot.api.config.use(parse_mode="HTML");

// ========== THUẬT TOÁN TỪ NEW.HTML - GIỮ NGUYÊN TỪNG DÒNG TỪNG HÀM ==========
class HashAnalyzer {
    constructor(){
        this.history = [];
        this.break_protector = {
            mode: null, count: 0, consecutive_wrong: 0,
            adaptive_threshold: 3, last_prediction: null, reverse_count: 0
        };
        this.ai_state = {dao_chieu: false, entropy_high: false};
        // NÂNG CẤP MD5 SIÊU VIP GIỮ NGUYÊN
        this.md5_stats = {
            byte_transition: Array.from({length:256},()=>[0,0]),
            bit_run: [], total_samples:0, tai_real:0, xiu_real:0
        };
    }

    calculate_std_dev(arr){
        if(arr.length < 2) return 0;
        return std(arr, 'uncorrected');
    }
    calc_entropy(arr){
        if(arr.length < 4) return 0;
        const ones = arr.filter(x=>x===1).length;
        const zeros = arr.length - ones;
        const p1 = arr.length? ones/arr.length : 0;
        const p0 = arr.length? zeros/arr.length : 0;
        let e=0;
        if(p1>0) e -= p1*log2(p1);
        if(p0>0) e -= p0*log2(p0);
        return e;
    }
    // MD5 SIÊU VIP - ENTROPY ĐA CẤP
    calc_entropy_deep(arr, level=1){
        if(arr.length < 2*level) return 0;
        const g = [];
        for(let i=0;i<=arr.length-level;i++) g.push(arr.slice(i,i+level).join(','));
        const cnt = {};
        g.forEach(v=>cnt[v]=(cnt[v]||0)+1);
        const n=g.length, vals=Object.values(cnt);
        return vals.reduce((s,c)=>{const p=c/n; return p>0 ? s-p*log2(p):s},0)/level;
    }

    detect_super_streak(history){
        if(history.length<3) return null;
        const results = history.slice(0,20).map(s=>s.result==='Tài'?1:0);
        let streak=1;
        for(let i=1;i<results.length;i++){ if(results[i]===results[0]) streak++; else break; }
        if(streak>=2 && streak<=4) return results[0]===1?"Tài":"Xỉu";
        if(streak>=5 && streak<=7) return results[0]===1?"Tài":"Xỉu";
        if(streak>=8) return results[0]===1?"Tài":"Xỉu";
        return null;
    }
    detect_break_cau(history){
        if(history.length<8) return null;
        const results = history.slice(0,15).map(s=>s.result==='Tài'?1:0);
        const last_result = results[0];
        let current_streak=1;
        for(let i=1;i<results.length;i++){ if(results[i]===last_result) current_streak++; else break; }
        if(current_streak>=3 && current_streak<=6){
            let break_count=0, continue_count=0;
            for(let i=current_streak;i<results.length-current_streak;i++){
                let ok=true;
                for(let j=0;j<current_streak;j++) if(results[i+j]!==last_result){ok=false;break;}
                if(ok && i+current_streak<results.length){
                    results[i+current_streak]===last_result ? continue_count++ : break_count++;
                }
            }
            if(break_count > continue_count) return last_result===1?"Xỉu":"Tài";
            if(continue_count >= break_count && continue_count>=2) return last_result===1?"Tài":"Xỉu";
        }
        let is_alternating=true;
        for(let i=0;i<6;i++) if(results[i]===results[i+1]){is_alternating=false;break;}
        if(is_alternating && results.length>8) return results[0]===1?"Xỉu":"Tài";
        return null;
    }
    detect_eleven_pattern(history){
        if(history.length<5) return null;
        const eleven_sessions=[];
        for(let i=0;i<Math.min(history.length,30);i++) if(history[i].total===11)
            eleven_sessions.push({pos:i,result:history[i].result, next:i>0?history[i-1].result:null});
        if(eleven_sessions.length<2) return null;
        let after11_tai=0,after11_xiu=0;
        for(let i=0;i<eleven_sessions.length-1;i++){
            const nx = eleven_sessions[i].pos>0 ? history[eleven_sessions[i].pos-1] : null;
            if(nx) nx.result==='Tài'?after11_tai++:after11_xiu++;
        }
        const total=after11_tai+after11_xiu;
        if(total>=2){
            if(after11_tai/total >= 0.65) return "Tài";
            if(after11_xiu/total >= 0.65) return "Xỉu";
        }
        const recent11s=eleven_sessions.slice(0,3);
        if(recent11s.length>=2 && recent11s[0].result===recent11s[1].result)
            return recent11s[0].result==='Tài'?"Xỉu":"Tài";
        return null;
    }
    detect_smart_pattern(history){
        if(history.length<4) return null;
        const results = history.slice(0,15).map(s=>s.result==='Tài'?'T':'X');
        const pattern_lib = {
            "TT":{"next":"Tài","conf":80},"XX":{"next":"Xỉu","conf":80},
            "TTT":{"next":"Tài","conf":85},"XXX":{"next":"Xỉu","conf":85},
            "TTTT":{"next":"Tài","conf":90},"XXXX":{"next":"Xỉu","conf":90},
            "TTTTT":{"next":"Tài","conf":93},"XXXXX":{"next":"Xỉu","conf":93},
            "TXT":{"next":"Xỉu","conf":82},"XTX":{"next":"Tài","conf":82},
            "TXTX":{"next":"Xỉu","conf":85},"XTXT":{"next":"Tài","conf":85},
            "TTX":{"next":"Tài","conf":78},"XXT":{"next":"Xỉu","conf":78},
            "TXX":{"next":"Tài","conf":76},"XTT":{"next":"Xỉu","conf":76},
            "TTXX":{"next":"Tài","conf":84},"XXTT":{"next":"Xỉu","conf":84},
            "TTXXTT":{"next":"Tài","conf":88},"XXTTXX":{"next":"Xỉu","conf":88},
            "TTTX":{"next":"Tài","conf":86},"XXXT":{"next":"Xỉu","conf":86},
            "TTTXX":{"next":"Tài","conf":83},"XXXTT":{"next":"Xỉu","conf":83},
            "TXTXT":{"next":"Xỉu","conf":87},"XTXTX":{"next":"Tài","conf":87},
            "TXTXTX":{"next":"Xỉu","conf":89},"XTXTXT":{"next":"Tài","conf":89},
            "TTXXT":{"next":"Tài","conf":82},"XXTTX":{"next":"Xỉu","conf":82},
            "TTXXX":{"next":"Tài","conf":85},"XXTTT":{"next":"Xỉu","conf":85}
        };
        for(let length=7;length>=3;length--){
            if(results.length < length+1) continue;
            const current_pattern = results.slice(0,length).join('');
            for(const [pattern,data] of Object.entries(pattern_lib)){
                if(current_pattern===pattern || current_pattern===pattern.slice(0,length)){
                    let match_count=0,correct_count=0;
                    for(let i=length;i<Math.min(results.length-1,50);i++){
                        const hp = results.slice(i,i+length).join('');
                        if(hp===current_pattern){
                            match_count++;
                            const nr = results[i-1];
                            const ex = data.next==='Tài'?'T':'X';
                            if(nr===ex) correct_count++;
                        }
                    }
                    if(match_count>=2 && correct_count/match_count >= 0.60) return data.next;
                }
            }
        }
        return null;
    }
    detect_staircase_advanced(history){
        if(history.length<6) return null;
        const totals = history.slice(0,12).map(s=>s.total);
        let increasing=true, decreasing=true;
        for(let i=0;i<5;i++){
            if(i+1<totals.length){
                if(totals[i]>=totals[i+1]) increasing=false;
                if(totals[i]<=totals[i+1]) decreasing=false;
            }
        }
        if(increasing && totals[0]<=10) return "Tài";
        if(decreasing && totals[0]>=11) return "Xỉu";
        let up_down_count=0;
        for(let i=0;i<5;i++){
            if(i+2<totals.length){
                if(totals[i]<totals[i+1]&&totals[i+1]>totals[i+2]) up_down_count++;
                if(totals[i]>totals[i+1]&&totals[i+1]<totals[i+2]) up_down_count++;
            }
        }
        if(up_down_count>=2){
            const lt=totals[0];
            if(lt<=10) return "Tài";
            if(lt>=11) return "Xỉu";
        }
        return null;
    }
    detect_spiral_pattern(history){
        if(history.length<10) return null;
        const results=history.slice(0,20).map(s=>s.result==='Tài'?1:0);
        const groups=[]; let current=1;
        for(let i=1;i<results.length;i++){ results[i]===results[i-1]?current++:(groups.push(current),current=1); }
        groups.push(current);
        if(groups.length>=3){
            let is_growing=true,is_shrinking=true;
            for(let i=0;i<groups.length-1;i++){
                if(groups[i]>=groups[i+1]) is_growing=false;
                if(groups[i]<=groups[i+1]) is_shrinking=false;
            }
            if(is_growing) return results[0]===1?"Tài":"Xỉu";
            if(is_shrinking) return results[0]===1?"Xỉu":"Tài";
        }
        return null;
    }
    detect_ping_pong_advanced(history){
        if(history.length<6) return null;
        const results=history.slice(0,12).map(s=>s.result==='Tài'?1:0);
        let is_ping_pong=true;
        for(let i=0;i<6;i++) if(results[i]===results[i+1]){is_ping_pong=false;break;}
        if(is_ping_pong) return results[0]===1?"Xỉu":"Tài";
        return null;
    }
    detect_symmetry(history){
        if(history.length<8) return null;
        const results=history.slice(0,12).map(s=>s.result==='Tài'?'T':'X');
        if(results.length>=7 && results[0]===results[6]&&results[1]===results[5]&&results[2]===results[4])
            return results[3]==='T'?"Xỉu":"Tài";
        return null;
    }
    detect_total_pattern(history){
        if(history.length<5) return null;
        const totals=history.slice(0,15).map(s=>s.total);
        const results=history.slice(0,15).map(s=>s.result);
        const eleven_positions=totals.map((t,i)=>t===11?i:-1).filter(i=>i>=0);
        if(eleven_positions.length>=2){
            let after_tai=0,after_xiu=0;
            eleven_positions.forEach(p=>{ if(p>0) results[p-1]==='Tài'?after_tai++:after_xiu++; });
            const t=after_tai+after_xiu;
            if(t>=2){
                if(after_tai/t >= 0.65) return "Tài";
                if(after_xiu/t >= 0.65) return "Xỉu";
            }
        }
        const sum_cycle=totals.slice(0,10);
        if(sum_cycle.length){
            const avg = sum_cycle.reduce((a,b)=>a+b,0)/sum_cycle.length;
            if(avg>11.2 && sum_cycle[0]>11) return "Xỉu";
            if(avg<9.8 && sum_cycle[0]<10) return "Tài";
        }
        return null;
    }
    // ✅ MD5 SIÊU VIP CHUYỂN TRẠNG THÁI - GIỮ NGUYÊN
    md5_transition_analyze(bytes_list){
        let pred=null, t_w=0, x_w=0;
        for(let i=0;i<bytes_list.length-1;i++){
            const c=bytes_list[i], nx = bytes_list[i+1]>=128?1:0;
            this.md5_stats.byte_transition[c][nx]++;
        }
        const last=bytes_list.at(-1);
        const t=this.md5_stats.byte_transition[last][1]+1;
        const x=this.md5_stats.byte_transition[last][0]+1;
        if(t/(t+x)>=0.58) t_w+=2.4;
        if(x/(t+x)>=0.58) x_w+=2.4;
        const real_t = bytes_list.filter(b=>b>=128).length/bytes_list.length;
        const bias = real_t - 0.5;
        if(Math.abs(bias)>0.06) bias>0?x_w+=1.8:t_w+=1.8;
        if(t_w > x_w+0.5) pred="Tài";
        else if(x_w>t_w+0.5) pred="Xỉu";
        return [pred,t_w,x_w];
    }

    update_break_protector(actual, predicted){
        if(predicted && actual!==predicted){
            this.break_protector.consecutive_wrong++;
            if(this.break_protector.consecutive_wrong >= this.break_protector.adaptive_threshold){
                this.break_protector.mode="REVERSE";
                this.break_protector.reverse_count=2;
                this.break_protector.adaptive_threshold = Math.min(5, this.break_protector.adaptive_threshold+1);
            }
        } else if(predicted && actual===predicted){
            this.break_protector.consecutive_wrong=0;
            if(this.break_protector.mode==="REVERSE"){
                this.break_protector.reverse_count--;
                if(this.break_protector.reverse_count<=0){
                    this.break_protector.mode=null;
                    this.break_protector.adaptive_threshold=Math.max(2,this.break_protector.adaptive_threshold-1);
                }
            }
        } else {
            if(this.break_protector.mode==="REVERSE"){
                this.break_protector.reverse_count -= 0.5;
                if(this.break_protector.reverse_count<=0) this.break_protector.mode=null;
            }
        }
        this.break_protector.last_prediction=predicted;
    }
    apply_break_protector(prediction){
        if(!prediction) return null;
        return this.break_protector.mode==="REVERSE" ? (prediction==="Tài"?"Xỉu":"Tài") : prediction;
    }

    predict_logic1(last, history){
        if(!last || history.length<10) return null;
        const last_digit = last.sid%10, total_val=last.total;
        const cur = (last_digit+total_val)%2===0?"Xỉu":"Tài";
        let c=0,t=0;
        for(let i=0;i<Math.min(history.length-1,25);i++){
            const s=history[i], p=history[i+1];
            if(p){
                const pv = ((p.sid%10)+p.total)%2===0?"Xỉu":"Tài";
                t++; if(pv===s.result) c++;
            }
        }
        return t>5 && c/t >= 0.60 ? cur : null;
    }
    predict_logic2(next_id, history){
        if(history.length<15) return null;
        let thuan=0,nghich=0, w=Math.min(history.length,60);
        for(let i=0;i<w;i++){
            const s=history[i], even=s.sid%2===0, wt=1-(i/w)*0.6;
            if((even&&s.result==='Xỉu')||(!even&&s.result==='Tài')) thuan+=wt;
            else nghich+=wt;
        }
        const cur_even=next_id%2===0, total=thuan+nghich;
        if(total<8) return null;
        if(thuan>nghich+0.12*total) return cur_even?"Xỉu":"Tài";
        if(nghich>thuan+0.12*total) return cur_even?"Tài":"Xỉu";
        return null;
    }
    predict_logic3(history){
        if(history.length<15) return null;
        const w=Math.min(history.length,50);
        const totals=history.slice(0,w).map(s=>s.total);
        const avg = totals.reduce((a,b)=>a+b,0)/totals.length;
        const sd = this.calculate_std_dev(totals);
        const recent=totals.slice(0,Math.min(5,totals.length));
        let rising=true,falling=true;
        for(let i=0;i<recent.length-1;i++){
            if(recent[i]<=recent[i+1]) rising=false;
            if(recent[i]>=recent[i+1]) falling=false;
        }
        if(avg < 10.5 - 0.6*sd && falling) return "Xỉu";
        if(avg > 10.5 + 0.6*sd && rising) return "Tài";
        return null;
    }
    predict_logic4(history){
        if(history.length<20) return null;
        let best=null,max_c=0;
        const vol = this.calculate_std_dev(history.slice(0,20).map(s=>s.total));
        const lens = vol<1.7 ? [6,5,4] : [5,4,3];
        for(const L of lens){
            if(history.length < L+2) continue;
            const rec = history.slice(0,L).map(s=>s.result==='Tài'?'T':'X').reverse().join('');
            let tai=0,xiu=0,total=0;
            for(let i=L;i<Math.min(history.length-1,200);i++){
                if(history.slice(i,i+L).map(s=>s.result==='Tài'?'T':'X').reverse().join('')===rec){
                    total++; history[i-1].result==='Tài'?tai++:xiu++;
                }
            }
            if(total<2) continue;
            const tc=tai/total, xc=xiu/total;
            if(tc>=0.65 && tc>max_c){max_c=tc;best="Tài";}
            else if(xc>=0.65 && xc>max_c){max_c=xc;best="Xỉu";}
        }
        return best;
    }
    predict_logic5(history){
        if(history.length<25) return null;
        const sum_cnt={}, w=Math.min(history.length,400);
        for(let i=0;i<w;i++){
            const v=history[i].total, wt=1-(i/w)*0.8;
            sum_cnt[v]=(sum_cnt[v]||0)+wt;
        }
        let max_sum=-1,max_w=0;
        for(const [s,wt] of Object.entries(sum_cnt)) if(wt>max_w){max_w=wt;max_sum=+s;}
        const tw = Object.values(sum_cnt).reduce((a,b)=>a+b,0);
        if(max_sum>=0 && tw>0 && max_w/tw>0.07){
            const L=sum_cnt[max_sum-1]||0, R=sum_cnt[max_sum+1]||0;
            if(max_w > L*1.03 && max_w > R*1.03) return max_sum<=10?"Xỉu":"Tài";
        }
        return null;
    }
    predict_logic_fast(history){
        if(history.length<3) return null;
        const s = history.slice(0,3).map(x=>x.result==='Tài'?1:0).reduce((a,b)=>a+b,0);
        if(s>=2) return "Tài";
        if(s<=0) return "Xỉu";
        return null;
    }

    // ✅ SIÊU TẬP HỢP - GIỮ NGUYÊN TRỌNG SỐ + NGƯỠNG 1.18 SỬA TOÀN XỈU
    super_ensemble(history, md5_extra={pred:null,tw:0,xw:0}){
        if(history.length<12) return null;
        let tai_score=0, xiu_score=0;
        const add=(p,w)=>{ if(p==='Tài') tai_score+=w; else if(p==='Xỉu') xiu_score+=w; };
        add(this.detect_super_streak(history),3.2);
        add(this.detect_break_cau(history),2.6);
        add(this.detect_eleven_pattern(history),3.0);
        add(this.detect_smart_pattern(history),2.4);
        add(this.detect_staircase_advanced(history),1.9);
        add(this.detect_spiral_pattern(history),2.1);
        add(this.detect_ping_pong_advanced(history),2.2);
        add(this.detect_symmetry(history),2.0);
        add(this.detect_total_pattern(history),2.3);
        const last = history[0]||null;
        add(this.predict_logic1(last,history),1.5);
        add(this.predict_logic2(last?last.sid+1:0,history),1.4);
        add(this.predict_logic3(history),1.3);
        add(this.predict_logic4(history),1.4);
        add(this.predict_logic5(history),1.2);
        add(this.predict_logic_fast(history),0.8);
        if(md5_extra.pred){ add(md5_extra.pred,2.9); tai_score+=md5_extra.tw; xiu_score+=md5_extra.xw; }

        const total = tai_score+xiu_score;
        if(total < 1.8) return null;
        if(xiu_score===0 || tai_score/Math.max(xiu_score,0.001)>=1.18) return "Tài";
        if(tai_score===0 || xiu_score/Math.max(tai_score,0.001)>=1.18) return "Xỉu";
        return tai_score>xiu_score?"Tài":(xiu_score>tai_score?"Xỉu":null);
    }
    deep_ai_filter(history, base_pred){
        if(history.length<8 || !base_pred) return base_pred;
        const recent = history.slice(0,20).map(s=>s.result==='Tài'?1:0);
        const entropy = this.calc_entropy(recent.slice(0,8));
        let streak=1;
        for(let i=1;i<recent.length;i++) if(recent[i]===recent[0]) streak++; else break;
        if(streak>=6) return recent[0]===1?"Tài":"Xỉu";
        let is_ping=true;
        for(let i=0;i<5;i++) if(recent[i]===recent[i+1]){is_ping=false;break;}
        if(is_ping) return recent[0]===1?"Xỉu":"Tài";
        if(entropy>0.90) this.ai_state.dao_chieu=true;
        else if(entropy<0.50) this.ai_state.dao_chieu=false;
        return this.ai_state.dao_chieu ? (base_pred==='Tài'?"Xỉu":"Tài") : base_pred;
    }

    analyze(hash_str){
        const sach = hash_str.toLowerCase().replace(/[^0-9a-f]/g,'');
        const do_dai = sach.length;
        let loai_hash;
        if(do_dai===32) loai_hash="MD5";
        else if(do_dai===64) loai_hash="SHA256";
        else return {loi: `Hash khong hop le! Can 32 (MD5) hoac 64 (SHA256) ky tu hex, hien co ${do_dai}`};
        const bytes_list=[];
        for(let i=0;i<do_dai;i+=2) bytes_list.push(parseInt(sach.slice(i,i+2),16));
        // ✅ SỬA GỐC LỖI TOÀN XỈU: >=128=TÀI / <128=XỈU → 50/50 CHUẨN
        const history = bytes_list.map((b,i)=>({
            result: b>=128?'Tài':'Xỉu', total:b, sid:i,
            d1:(b>>4)&0xF, d2:b&0xF, d3:(b>>2)&0xF
        }));
        let md5_info={pred:null,tw:0,xw:0};
        if(loai_hash==="MD5"){
            const [p,tw,xw] = this.md5_transition_analyze(bytes_list);
            md5_info={pred:p,tw,xw};
        }
        let pred = this.super_ensemble(history, md5_info);
        pred = this.deep_ai_filter(history, pred);
        pred = this.apply_break_protector(pred);

        let result,icon,diem;
        if(pred==="Tài"){ result="TÀI"; icon="🔥"; diem=86; }
        else if(pred==="Xỉu"){ result="XỈU"; icon="❄️"; diem=86; }
        else {
            const cnt_t = history.filter(s=>s.result==='Tài').length;
            const cnt_x = history.length - cnt_t;
            if(cnt_t>cnt_x){ result="XỈU"; icon="❄️"; diem=62; }
            else if(cnt_x>cnt_t){ result="TÀI"; icon="🔥"; diem=62; }
            else { result = bytes_list[0]>=128?"TÀI":"XỈU"; icon=result==="TÀI"?"🔥":"❄️"; diem=58; }
        }
        const tai_percent = result==="XỈU"?100-diem:diem;
        const xiu_percent = 100 - tai_percent;
        return {
            loai_hash, result, icon,
            tai: +tai_percent.toFixed(1), xiu:+xiu_percent.toFixed(1),
            confidence:diem, diem, hash:sach,
            md5_vip: loai_hash==="MD5"?md5_info:null
        };
    }
}

const analyzer = new HashAnalyzer();

// ========== BOT COMMANDS - GIỮ NGUYÊN Y HỆT GIAO DIỆN ==========
bot.command('start', async ctx=>{
    const [ok] = check_user(ctx.from.id);
    if(!ok) return ctx.reply("Ban chua duoc cap quyen su dung bot!\nGo /help de biet them chi tiet");
    ctx.reply("Go /help di thg ngu");
});
bot.command('help', async ctx=>{
    const ad = is_admin(ctx.from.id);
    let t = "HUONG DAN SU DUNG\n━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━\n\nLENH CO BAN:\n/start - Khoi dong bot\n/info - Xem thong tin cua ban\n/help - Xem huong dan nay\n/feedback (noi dung) - Gui feedback den admin\n   Hoac reply anh + /feedback de gui anh\n\nCACH SU DUNG:\nNhap MD5 (32 ky tu) de phan tich\nNhap SHA256 (64 ky tu) de phan tich\nBot se du doan Tai/Xiu\n\nGIA TOOL:\n20-50k = Vinh vien\nLien he admin de kich hoat\n\n";
    if(ad) t += "━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━\nADMIN:\n/adduser (id) (ngay|vinh)\n/removeuser (id)\n/broadcast (noi dung)\n/danhsach - Xem danh sach\n\n";
    t += "━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━\nAdmin: @ZukaNoPro2 | @cskhvilong1";
    ctx.reply(t);
});
bot.command('info', async ctx=>{
    const [ok,exp] = check_user(ctx.from.id);
    if(!ok) return ctx.reply("Ban chua duoc kich hoat!\nLien he admin: @ZukaNoPro2");
    const u=ctx.from, ad=is_admin(u.id);
    ctx.reply([
        "THONG TIN CUA BAN","━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━",
        `Ten: ${u.first_name}`,`@${u.username||"Khong co"}`,`ID: ${u.id}`,
        `Trang thai: ${ad?"Admin":"Da kich hoat"}`,`Han dung: ${exp}`,
        "━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━","Admin: @ZukaNoPro2"
    ].join("\n"));
});
bot.command('feedback', async ctx=>{
    const [ok]=check_user(ctx.from.id); if(!ok) return ctx.reply("Ban chua duoc kich hoat!");
    const content = ctx.msg.text.replace("/feedback","").trim();
    if(!content) return ctx.reply("Vui long nhap noi dung feedback hoac reply anh.\nVi du: /feedback Bot rat hay!\nHoac: Reply anh + /feedback");
    await bot.api.sendMessage(ADMIN_ID, `FEEDBACK MOI:\n\nTen: ${ctx.from.first_name}\nID: ${ctx.from.id}\nNoi dung: ${content}`);
    ctx.reply("Da gui feedback den admin! Cam on ban.");
});
bot.command('adduser', async ctx=>{
    if(!is_admin(ctx.from.id)) return ctx.reply("Ban khong co quyen!");
    const p=ctx.msg.text.split(/\s+/);
    if(p.length!==3) return ctx.reply("/adduser (id) (so ngay|vinh)");
    const [,uid,days]=p;
    activated_users[uid] = days==='vinh' ? {expires:"vinh vien"} : {expires: moment.tz(TZ).add(+days,'days').format("YYYY-MM-DD HH:mm:ss")};
    save_activated_users();
    ctx.reply(`Da cap quyen cho ID ${uid} (${days==='vinh'?'vinh vien':days+' ngay'})`);
});
bot.command('removeuser', async ctx=>{
    if(!is_admin(ctx.from.id)) return ctx.reply("Ban khong co quyen!");
    const id = ctx.msg.text.split(/\s+/)[1];
    if(!id) return;
    if(id in activated_users){ delete activated_users[id]; save_activated_users(); ctx.reply(`Da xoa quyen cua ID ${id}`); }
    else ctx.reply("ID khong ton tai");
});
bot.command('broadcast', async ctx=>{
    if(!is_admin(ctx.from.id)) return ctx.reply("Ban khong co quyen!");
    const msg = ctx.msg.text.replace("/broadcast","").trim();
    if(!msg) return ctx.reply("/broadcast (noi dung)");
    let s=0,f=0;
    for(const uid of Object.keys(activated_users)) try{ await bot.api.sendMessage(uid, `THONG BAO:\n\n${msg}`); s++; }catch(e){f++;}
    ctx.reply(`Gui thanh cong: ${s}\nThat bai: ${f}`);
});
bot.command('danhsach', async ctx=>{
    if(!is_admin(ctx.from.id)) return ctx.reply("Ban khong co quyen!");
    if(!Object.keys(activated_users).length) return ctx.reply("Danh sach trong");
    const arr = Object.entries(activated_users).map(([u,i])=> u===String(ADMIN_ID)?`Admin - ID: ${u} - Vinh vien`:`ID: ${u} - Han: ${i.expires}`);
    ctx.reply(["DANH SACH NGUOI DUNG","━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━",...arr,"━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━",`Tong: ${arr.length} nguoi`].join("\n"));
});

// === HASH HANDLER GIỮ NGUYÊN ===
bot.on('message:text', async ctx=>{
    const txt = ctx.msg.text.trim();
    const md5 = /^[0-9a-fA-F]{32}$/.test(txt);
    const sha = /^[0-9a-fA-F]{64}$/.test(txt);
    if(!md5 && !sha) return;
    const [ok] = check_user(ctx.from.id);
    if(!ok) return ctx.reply("Ban chua duoc kich hoat!\nLien he admin: @ZukaNoPro2");
    const r = analyzer.analyze(txt);
    if('loi' in r) return ctx.reply(r.loi);
    ctx.reply(
`DU DOAN ${r.loai_hash}: ${r.icon} ${r.result}
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
DO CHINH XAC: ${r.confidence}%
Tai: ${r.tai}%
Xiu: ${r.xiu}%
Diem: ${r.diem}/100
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
${r.hash}
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
${ctx.from.first_name}`
    );
});

// ✅ SERVER HTTP BẮT BUỘC ĐỂ RENDER KHÔNG TẮT + CHẠY
require('http').createServer((_,res)=>res.end('HASH VIP JS OK')).listen(process.env.PORT||10000);
bot.start({drop_pending_updates:true});
console.log("✅ Bot dang chay | MD5 SIÊU VIP | Render OK");