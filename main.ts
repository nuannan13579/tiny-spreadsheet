import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const at=s=>[s.charCodeAt(0)-64,+s.slice(1)];
const fl=Math.floor;
const E=c=>({e:c}),isE=v=>v&&typeof v=='object'&&!!v.e;
const fin=x=>Number.isFinite(x)?x:E('#NUM!');
const NRE=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/;
const toNum=v=>typeof v=='number'?v:v===null?0:isE(v)?v:typeof v=='boolean'?v?1:0:((m=>m?m[2]=='%'?+m[1]/100:+m[1]:E('#VALUE!'))(NRE.exec(v)));
const numTx=n=>n===0?'0':String(Number(n.toPrecision(15)));
const toTxt=v=>typeof v=='string'?v:v===null?'':isE(v)?v:typeof v=='boolean'?v?'TRUE':'FALSE':numTx(v);
const toBool=v=>{if(typeof v=='boolean')return v;if(isE(v))return v;if(v===null)return false;if(typeof v=='number')return v!==0;const u=v.toUpperCase();return u=='TRUE'?true:u=='FALSE'?false:E('#VALUE!')};
const rk=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const ord=(a,b)=>{if(a===null||b===null){if(a===null&&b===null)return 0;if(a===null)a=typeof b=='number'?0:typeof b=='string'?'':false;else b=typeof a=='number'?0:typeof a=='string'?'':false}const x=rk(a),y=rk(b);if(x!==y)return x<y?-1:1;if(x==1){const l=a.toLowerCase(),m=b.toLowerCase();return l<m?-1:l>m?1:0}return a<b?-1:a>b?1:0};
const days=(y,m,d)=>{y-=m<=2?1:0;const e=fl(y/400),o=y-e*400;return e*146097+o*365+fl(o/4)-fl(o/100)+fl((153*(m+(m>2?-3:9))+2)/5)+d-1-719468};
const civil=z=>{z+=719468;const e=fl(z/146097),de=z-e*146097,o=fl((de-fl(de/1460)+fl(de/36524)-fl(de/146096))/365),dy=de-(365*o+fl(o/4)-fl(o/100)),mp=fl((5*dy+2)/153),m=mp+(mp<10?3:-9);return[o+e*400+(m<=2?1:0),m,dy-fl((153*mp+2)/5)+1]};
const EP=days(1899,12,30);
const TOK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
function parse(s){
 const t=[];let m;TOK.lastIndex=0;
 while(TOK.lastIndex<s.length&&(m=TOK.exec(s)))t.push(m);
 let i=0;const op=v=>t[i]&&t[i][5]==v;
 const bin=(n,o)=>()=>{let a=n();while(t[i]&&o.includes(t[i][5]))a=['b',t[i++][5],a,n()];return a};
 const prim=()=>{
  const x=t[i++];
  if(x[1])return['l',+x[1]];
  if(x[2])return['l',x[2].slice(1,-1).replaceAll('""','"')];
  if(x[3]){const p=x[3].replaceAll('$','').split(':'),a=at(p[0]),b=at(p[1]||p[0]);return p[1]?['g',Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])]:['r',a[0],a[1]]}
  if(x[4]){const w=x[4].toUpperCase();if(!op('('))return w=='TRUE'?['l',true]:w=='FALSE'?['l',false]:['m',w];const A=[];for(i++;!op(')');op(',')&&i++)A.push(cmp());i++;return['f',w,A]}
  const e=cmp();i++;return e;
 };
 const un=()=>op('-')||op('+')?['n',t[i++][5],un()]:prim();
 const pc=()=>{let a=un();while(op('%')){i++;a=['p',a]}return a};
 const pw=bin(pc,['^']),pd=bin(pw,['*','/']),sm=bin(pd,['+','-']),cc=bin(sm,['&']);
 const cmp=bin(cc,['=','<>','<','>','<=','>=']);
 return cmp();
}
function wb(text){
 const cells=new Map(),od=[];
 for(const line of text.split('\n')){
  if(!line)continue;
  const j=line.indexOf('\t'),ref=line.slice(0,j),s=line.slice(j+1),cr=at(ref),x={c:cr[0],r:cr[1]};
  if(s[0]=='='){x.a=parse(s.slice(1));od.push(ref)}
  else x.v=s[0]=="'"?s.slice(1):s=='TRUE'?true:s=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
  cells.set(x.r*32+x.c,x);
 }
 const Fs=[...cells.values()].filter(x=>x.a);
 const names=(n,S,G)=>{const k=n[0];if(k=='r')S.push(n);else if(k=='g')G.push(n);else if(k=='b'){names(n[2],S,G);names(n[3],S,G)}else if(k=='n')names(n[2],S,G);else if(k=='p')names(n[1],S,G);else if(k=='f')for(const a of n[2])names(a,S,G)};
 const deps=new Map();
 for(const f of Fs){
  const S=[],G=[];names(f.a,S,G);const out=new Set();
  for(const s of S){const g=cells.get(s[2]*32+s[1]);if(g&&g.a)out.add(g)}
  for(const q of G)for(const g of Fs)if(g.c>=q[1]&&g.c<=q[3]&&g.r>=q[2]&&g.r<=q[4])out.add(g);
  deps.set(f,[...out]);
 }
 const circ=new Set();
 for(const f of Fs){
  const seen=new Set([f]),st=[f];let bad=false;
  while(st.length&&!bad){const x=st.pop();for(const y of deps.get(x)){if(y===f){bad=true;break}if(!seen.has(y)){seen.add(y);st.push(y)}}}
  if(bad)circ.add(f);
 }
 const get=(c,r)=>{const x=cells.get(r*32+c);if(!x)return null;if(!x.a)return x.v;if(circ.has(x))return E('#CIRC!');if(x.v===undefined){x.v=ev(x.a);if(x.v===null)x.v=0}return x.v};
 const rect=n=>n[0]=='g'?n:n[0]=='r'?['g',n[1],n[2],n[1],n[2]]:null;
 const cellsOf=q=>{const o=[];for(let r=q[2];r<=q[4];r++)for(let c=q[1];c<=q[3];c++)o.push(get(c,r));return o};
 const nums=a=>{const o=[];for(const n of a){const q=rect(n);if(q){for(const v of cellsOf(q)){if(isE(v))return v;if(typeof v=='number')o.push(v)}}else{const v=toNum(ev(n));if(isE(v))return v;o.push(v)}}return o};
 const whole=v=>isE(v)?v:Math.trunc(v);
 const cnt=(a,l,h)=>a.length>=l&&a.length<=h;
 const look=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x===null||isE(x)||rk(x)!=rk(v))continue;const o=ord(x,v);if(t==0){if(o==0)return k}else if(t==1?o<=0:o>=0)f=k;else break}return f};
 function side(a,l){if(!cnt(a,1,2))return E('#VALUE!');const t=toTxt(ev(a[0]));if(isE(t))return t;const n=a.length==2?whole(toNum(ev(a[1]))):1;if(isE(n))return n;if(n<0)return E('#VALUE!');return l?t.slice(0,n):n==0?'':t.slice(-n)}
 function part(a,k){if(!cnt(a,1,1))return E('#VALUE!');let n=toNum(ev(a[0]));if(isE(n))return n;n=fl(n);if(n<61||n>2958465)return E('#NUM!');return civil(n+EP)[k]}
 const F={
  SUM:a=>{const x=nums(a);if(isE(x))return x;let s=0;for(const v of x)s+=v;return fin(s)},
  AVERAGE:a=>{const x=nums(a);if(isE(x))return x;if(!x.length)return E('#DIV/0!');let s=0;for(const v of x)s+=v;return fin(s/x.length)},
  MIN:a=>{const x=nums(a);if(isE(x))return x;let m=x.length?x[0]:0;for(const v of x)if(v<m)m=v;return m},
  MAX:a=>{const x=nums(a);if(isE(x))return x;let m=x.length?x[0]:0;for(const v of x)if(v>m)m=v;return m},
  COUNT:a=>{let n=0;for(const x of a){const q=rect(x);if(q){for(const v of cellsOf(q))if(typeof v=='number')n++}else{const v=ev(x);if(typeof v=='number')n++;else if(typeof v=='boolean'||typeof v=='string'&&!isE(toNum(v)))n++}}return n},
  IF:a=>{if(!cnt(a,2,3))return E('#VALUE!');const c=toBool(ev(a[0]));if(isE(c))return c;return c?ev(a[1]):a.length==3?ev(a[2]):false},
  VLOOKUP:a=>{if(!cnt(a,3,4))return E('#VALUE!');const v=ev(a[0]);if(isE(v))return v;if(v===null)return E('#N/A');const q=rect(a[1]);if(!q)return E('#VALUE!');const c=whole(toNum(ev(a[2])));if(isE(c))return c;const p=a.length==4?toBool(ev(a[3])):true;if(isE(p))return p;if(c<1)return E('#VALUE!');if(c>q[3]-q[1]+1)return E('#REF!');const k=look(v,cellsOf(['g',q[1],q[2],q[1],q[4]]),p?1:0);if(k<0)return E('#N/A');return get(q[1]+c-1,q[2]+k)},
  INDEX:a=>{if(!cnt(a,2,3))return E('#VALUE!');const q=rect(a[0]);if(!q)return E('#VALUE!');let r=whole(toNum(ev(a[1])));if(isE(r))return r;let c=1;if(a.length==3){c=whole(toNum(ev(a[2])));if(isE(c))return c}else if(q[2]==q[4]&&q[3]>q[1]){c=r;r=1}if(r<1||c<1)return E('#VALUE!');if(r>q[4]-q[2]+1||c>q[3]-q[1]+1)return E('#REF!');return get(q[1]+c-1,q[2]+r-1)},
  MATCH:a=>{if(!cnt(a,2,3))return E('#VALUE!');const v=ev(a[0]);if(isE(v))return v;if(v===null)return E('#N/A');const q=rect(a[1]);if(!q)return E('#VALUE!');let t=1;if(a.length==3){t=whole(toNum(ev(a[2])));if(isE(t))return t;t=Math.sign(t)}if(q[2]!=q[4]&&q[1]!=q[3])return E('#N/A');const k=look(v,cellsOf(q),t);return k<0?E('#N/A'):k+1},
  CONCAT:a=>{let s='';for(const x of a){const q=rect(x);for(const v of q?cellsOf(q):[ev(x)]){const t=toTxt(v);if(isE(t))return t;s+=t}}return s},
  LEFT:a=>side(a,1),RIGHT:a=>side(a,0),
  LEN:a=>{if(!cnt(a,1,1))return E('#VALUE!');const t=toTxt(ev(a[0]));return isE(t)?t:t.length},
  DATE:a=>{if(!cnt(a,3,3))return E('#VALUE!');const p=[];for(const x of a){const v=whole(toNum(ev(x)));if(isE(v))return v;p.push(v)}const y=p[0],m=p[1],d=p[2];if(y<1900||y>9999)return E('#NUM!');const mo=y*12+m-1,yy=fl(mo/12),s=days(yy,mo-yy*12+1,1)+d-1-EP;if(s<61||s>2958465)return E('#NUM!');return s},
  YEAR:a=>part(a,0),MONTH:a=>part(a,1),DAY:a=>part(a,2)
 };
 function ev(n){
  const k=n[0];
  if(k=='l')return n[1];
  if(k=='r')return get(n[1],n[2]);
  if(k=='g')return E('#VALUE!');
  if(k=='m')return E('#NAME?');
  if(k=='n'){const v=ev(n[2]);if(n[1]=='+')return v;const x=toNum(v);return isE(x)?x:x==0?0:-x}
  if(k=='p'){const x=toNum(ev(n[1]));return isE(x)?x:x/100}
  if(k=='f'){const f=F[n[1]];return f?f(n[2]):E('#NAME?')}
  const a=ev(n[2]),b=ev(n[3]),o=n[1];
  if(o=='&'){const s=toTxt(a);if(isE(s))return s;const t=toTxt(b);return isE(t)?t:s+t}
  if(o=='='||o=='<>'||o=='<'||o=='>'||o=='<='||o=='>='){if(isE(a))return a;if(isE(b))return b;const d=ord(a,b);return o=='='?d==0:o=='<>'?d!=0:o=='<'?d<0:o=='>'?d>0:o=='<='?d<=0:d>=0}
  const x=toNum(a);if(isE(x))return x;const y=toNum(b);if(isE(y))return y;
  if(o=='+')return fin(x+y);if(o=='-')return fin(x-y);if(o=='*')return fin(x*y);
  if(o=='/')return y==0?E('#DIV/0!'):fin(x/y);
  if(x==0&&y==0)return E('#NUM!');if(x==0&&y<0)return E('#DIV/0!');
  const p=Math.pow(x,y);return Number.isNaN(p)?E('#NUM!'):fin(p);
 }
 const fmt=v=>isE(v)?v.e:typeof v=='boolean'?v?'TRUE':'FALSE':typeof v=='string'?JSON.stringify(v):v===null?'0':String(v===0?0:v);
 return od.map(ref=>{const cr=at(ref);return ref+'\t'+fmt(get(cr[0],cr[1]))+'\n'}).join('');
}
for(const id of readdirSync(I).sort()){
 mkdirSync(join(O,id),{recursive:true});
 writeFileSync(join(O,id,'values.txt'),wb(readFileSync(join(I,id,'workbook.txt'),'utf8')));
}
