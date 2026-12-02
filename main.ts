import fs from'node:fs';
const P=process.env,I=P.MAKEFUN_INPUT_DIR||'/input',O=P.MAKEFUN_OUTPUT_DIR||'/output';
const at=s=>[s.charCodeAt()-64,+s.slice(1)];
const E=c=>({e:c}),e=v=>v&&v.e;
const Q=x=>isFinite(x)?x:E('#NUM!');
const N=v=>typeof v=='number'?v:v===null?0:e(v)?v:typeof v=='boolean'?v?1:0:((m=>m?+m[1]/(m[4]?100:1):E('#VALUE!'))(/^\s*([+-]?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?)\s*(%?)\s*$/.exec(v)));
const S=v=>typeof v=='string'?v:v===null?'':e(v)?v:typeof v=='boolean'?v?'TRUE':'FALSE':!v?'0':+v.toPrecision(15)+'';
const B=v=>typeof v=='boolean'?v:e(v)?v:v===null?false:typeof v=='number'?v!==0:({TRUE:true,FALSE:false})[v.toUpperCase()]??E('#VALUE!');
const K=v=>typeof v=='number'?0:typeof v=='string'?1:2;
const z=(v,t)=>v==null?(typeof t=='number'?0:typeof t=='string'?'':false):v;
const C=(a,b)=>{a=z(a,b);b=z(b,a);const x=K(a),y=K(b);if(x-y)return x<y?-1:1;if(x==1)a=a.toLowerCase(),b=b.toLowerCase();return a<b?-1:a>b?1:0};function p(s){
const t=[...s.matchAll(/\s*(?:(\d+\.?\d*)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d?\d?(?::\$?[A-Z]\$?[1-9]\d?\d?)?)(?!\w)|([A-Za-z_]\w*)|(<>|<=|>=|[-+*/^&=<>%(),]))/g)];
let i=0;
const op=v=>t[i]&&t[i][5]==v;
const bin=(n,o)=>()=>{let a=n();while(t[i]&&o.includes(t[i][5]))a=[7,t[i++][5],a,n()];return a};
const prim=()=>{const x=t[i++];if(x[1])return[0,+x[1]];if(x[2])return[0,x[2].slice(1,-1).replaceAll('""','"')];if(x[3]){const p=x[3].replaceAll('$','').split(':'),a=at(p[0]),b=at(p[1]||p[0]);return p[1]?[2,a[0]<b[0]?a[0]:b[0],a[1]<b[1]?a[1]:b[1],a[0]>b[0]?a[0]:b[0],a[1]>b[1]?a[1]:b[1]]:[1,a[0],a[1]]}if(x[4]){const w=x[4].toUpperCase();if(!op('('))return w=='TRUE'?[0,true]:w=='FALSE'?[0,false]:[3,w];const G=[];for(i++;!op(')');op(',')&&i++)G.push(cmp());i++;return[6,w,G]}const e=cmp();i++;return e;};
const un=()=>op('-')||op('+')?[4,t[i++][5],un()]:prim();
const pc=()=>{let a=un();for(;op('%');i++)a=[5,0,a];return a};
const pw=bin(pc,['^']),pd=bin(pw,['*','/']),sm=bin(pd,['+','-']),cc=bin(sm,['&']);
const cmp=bin(cc,['=','<>','<','>','<=','>=']);
return cmp();}function wb(text){
const M=new Map();
for(const line of text.split('\n')){if(!line)continue;const[ref,s]=line.split('\t'),[c,r]=at(ref),x={c,r,ref};if(s[0]=='=')x.a=p(s.slice(1));else x.v=s[0]=="'"?s.slice(1):s=='TRUE'?true:s=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;M.set(x.r*32+x.c,x);}
const Fs=[...M.values()].filter(x=>x.a);
const names=(n,S,G)=>{const k=n[0];if(k==1)S.push(n);else if(k==2)G.push(n);else if(k==6)for(const a of n[2])names(a,S,G);else n[2]&&names(n[2],S,G),n[3]&&names(n[3],S,G)};
const deps=new Map();
for(const f of Fs){const S=[],G=[];names(f.a,S,G);const out=new Set();for(const s of S){const g=M.get(s[2]*32+s[1]);g?.a&&out.add(g)}for(const q of G)for(const g of Fs)if(g.c>=q[1]&&g.c<=q[3]&&g.r>=q[2]&&g.r<=q[4])out.add(g);deps.set(f,out);}
const reach=(f,t=f,s=new Set())=>{for(const y of deps.get(f))if(y==t||!s.has(y)&&s.add(y)&&reach(y,t,s))return 1;return 0};
const circ=new Set(Fs.filter(f=>reach(f)));
const g=(c,r)=>{const x=M.get(r*32+c);if(!x||!x.a)return x?x.v:null;if(circ.has(x))return E('#CIRC!');if(x.v==null&&(x.v=ev(x.a))===null)x.v=0;return x.v};
const V=n=>n[0]==2?n:n[0]==1?[2,n[1],n[2],n[1],n[2]]:null;
const L=q=>{const o=[];for(let r=q[2];r<=q[4];r++)for(let c=q[1];c<=q[3];c++)o.push(g(c,r));return o};
const W=v=>e(v)?v:Math.trunc(v);
const A=(a,l,h)=>a.length>=l&&a.length<=h;
const T=(v,l,t)=>{let f=-1;for(const[k,x]of l.entries()){if(x==null||e(x)||K(x)!=K(v))continue;const o=C(x,v);if(!t){if(!o)return k}else if(t==1?o<=0:o>=0)f=k;else break}return f};
function H(a,l){if(!A(a,1,2))return E('#VALUE!');const t=S(ev(a[0]));if(e(t))return t;const n=a.length==2?W(N(ev(a[1]))):1;if(e(n))return n;if(n<0)return E('#VALUE!');return l?t.slice(0,n):n==0?'':t.slice(-n)}
function P(a,k){if(!A(a,1,1))return E('#VALUE!');let n=N(ev(a[0]));if(e(n))return n;n=Math.floor(n);if(n<61||n>2958465)return E('#NUM!');const t=new Date((n-25569)*864e5);return[t.getUTCFullYear(),t.getUTCMonth()+1,t.getUTCDate()][k]}const G=(a,f)=>{const x=[];for(const n of a){const q=V(n);for(const v of q?L(q):[N(ev(n))]){if(e(v))return v;if(typeof v=='number')x.push(v)}}return f(x)};
const F={
SUM:a=>G(a,x=>Q(x.reduce((s,v)=>s+v,0))),
AVERAGE:a=>G(a,x=>x.length?Q(x.reduce((s,v)=>s+v,0)/x.length):E('#DIV/0!')),
MIN:a=>G(a,x=>x.reduce((m,v)=>v<m?v:m,x[0]??0)),
MAX:a=>G(a,x=>x.reduce((m,v)=>v>m?v:m,x[0]??0)),
COUNT:a=>{let n=0;for(const x of a){const q=V(x);for(const v of q?L(q):[ev(x)])if(typeof v=='number'||!q&&(typeof v=='boolean'||typeof v=='string'&&!e(N(v))))n++}return n},
IF:a=>{if(!A(a,2,3))return E('#VALUE!');const c=B(ev(a[0]));if(e(c))return c;return c?ev(a[1]):a.length==3?ev(a[2]):false},
VLOOKUP:a=>{if(!A(a,3,4))return E('#VALUE!');const v=ev(a[0]);if(e(v))return v;if(v===null)return E('#N/A');const q=V(a[1]);if(!q)return E('#VALUE!');const c=W(N(ev(a[2])));if(e(c))return c;const p=a.length==4?B(ev(a[3])):true;if(e(p))return p;if(c<1)return E('#VALUE!');if(c>q[3]-q[1]+1)return E('#REF!');const k=T(v,L([0,q[1],q[2],q[1],q[4]]),p?1:0);if(k<0)return E('#N/A');return g(q[1]+c-1,q[2]+k)},
INDEX:a=>{if(!A(a,2,3))return E('#VALUE!');const q=V(a[0]);if(!q)return E('#VALUE!');let r=W(N(ev(a[1])));if(e(r))return r;let c=1;if(a.length==3){c=W(N(ev(a[2])));if(e(c))return c}else if(q[2]==q[4]&&q[3]>q[1]){c=r;r=1}if(r<1||c<1)return E('#VALUE!');if(r>q[4]-q[2]+1||c>q[3]-q[1]+1)return E('#REF!');return g(q[1]+c-1,q[2]+r-1)},
MATCH:a=>{if(!A(a,2,3))return E('#VALUE!');const v=ev(a[0]);if(e(v))return v;if(v===null)return E('#N/A');const q=V(a[1]);if(!q)return E('#VALUE!');let t=1;if(a.length==3){t=W(N(ev(a[2])));if(e(t))return t;t=Math.sign(t)}if(q[2]!=q[4]&&q[1]!=q[3])return E('#N/A');const k=T(v,L(q),t);return k<0?E('#N/A'):k+1},
CONCAT:a=>{let s='';for(const x of a){const q=V(x);for(const v of q?L(q):[ev(x)]){const t=S(v);if(e(t))return t;s+=t}}return s},
LEFT:a=>H(a,1),RIGHT:a=>H(a,0),
LEN:a=>{if(!A(a,1,1))return E('#VALUE!');const t=S(ev(a[0]));return e(t)?t:t.length},
DATE:a=>{if(!A(a,3,3))return E('#VALUE!');const p=a.map(x=>W(N(ev(x))));const z=p.find(e);if(z)return z;const[y,m,d]=p;if(y<1900||y>9999)return E('#NUM!');const s=Math.floor(Date.UTC(y,m-1)/864e5)+25569+d-1;if(!(s>=61&&s<=2958465))return E('#NUM!');return s},
YEAR:a=>P(a,0),MONTH:a=>P(a,1),DAY:a=>P(a,2)};function ev(n){
const k=n[0];
if(k==0)return n[1];
if(k==1)return g(n[1],n[2]);
if(k==2||k==3)return E(k==2?'#VALUE!':'#NAME?');
if(k==4){const v=ev(n[2]);if(n[1]=='+')return v;const x=N(v);return e(x)?x:-x||0}
if(k==5){const x=N(ev(n[2]));return e(x)?x:x/100}
if(k==6){const f=F[n[1]];return f?f(n[2]):E('#NAME?')}
const a=ev(n[2]),b=ev(n[3]),o=n[1];
if(o=='&'){const s=S(a);if(e(s))return s;const t=S(b);return e(t)?t:s+t}
if('<=<>='.includes(o)){if(e(a))return a;if(e(b))return b;const d=C(a,b);return o=='='?d==0:o=='<>'?d!=0:o=='<'?d<0:o=='>'?d>0:o=='<='?d<=0:d>=0}
const x=N(a);if(e(x))return x;
const y=N(b);if(e(y))return y;
if(o=='+')return Q(x+y);
if(o=='-')return Q(x-y);
if(o=='*')return Q(x*y);
if(o=='/')return y==0?E('#DIV/0!'):Q(x/y);
if(x==0)return y==0?E('#NUM!'):y<0?E('#DIV/0!'):0;
const p=x**y;return p!=p?E('#NUM!'):Q(p);}
const f=v=>e(v)?v.e:typeof v=='boolean'?v?'TRUE':'FALSE':typeof v=='string'?JSON.stringify(v):''+(v||0);
return Fs.map(x=>x.ref+'\t'+f(g(x.c,x.r))+'\n').join('');
}
for(const id of fs.readdirSync(I)){fs.mkdirSync(O+'/'+id,{recursive:true});fs.writeFileSync(O+'/'+id+'/values.txt',wb(fs.readFileSync(I+'/'+id+'/workbook.txt','utf8')))}