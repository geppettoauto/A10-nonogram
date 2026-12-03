import {readFileSync,readdirSync,mkdirSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
function database(){
 const d={n:0,end:0,L:new Int32Array(4096),O:new Uint32Array(1024),push(a){
 if(this.n+2>=this.O.length){const b=new Uint32Array(this.O.length*2);b.set(this.O);this.O=b}
 if(this.end+a.length>this.L.length){const b=new Int32Array(Math.max(this.L.length*2,this.end+a.length));b.set(this.L);this.L=b}
 this.L.set(a,this.end);this.end+=a.length;this.O[++this.n+1]=this.end;
 }};return d;
}
function encode(w,h,clues){
 let N=w*h+1;const C=database();C.push([1]);let impossible=false;
 function add(...xs){const a=[];for(const x of xs){if(x===1||a.includes(-x))return;if(x!==-1&&!a.includes(x))a.push(x)}if(!a.length)impossible=true;else C.push(a)}
 function line(ids,clue){
 const n=ids.length,k=clue.length;if(!k){for(const x of ids)add(-x);return}
 const lo=[],hi=[],T=[];let p=0;
 for(let j=0;j<k;j++){lo[j]=p;p+=clue[j]+1}
 if(p-1>n){impossible=true;return}
 p=n;for(let j=k-1;j>=0;j--){hi[j]=p-clue[j];p=hi[j]-1}
 for(let j=0;j<k;j++){const a=[];for(let q=lo[j];q<hi[j];q++)a.push(++N);T.push(a)}
 const t=(j,p)=>p<lo[j]?-1:p>=hi[j]?1:T[j][p-lo[j]];
 for(let j=0;j<k;j++)for(let p=lo[j];p<hi[j];p++)add(-t(j,p),t(j,p+1));
 for(let j=0;j<k-1;j++)for(let p=lo[j+1];p<=hi[j+1];p++)add(-t(j+1,p),t(j,p-clue[j]-1));
 for(let p=0;p<n;p++){
 const x=ids[p];add(t(0,p),-x);add(-t(k-1,p-clue[k-1]),-x);
 for(let j=0;j<k;j++){add(-t(j,p),t(j,p-clue[j]),x);if(j+1<k)add(-t(j,p-clue[j]),t(j+1,p),-x)}
 }
}
 for(let y=0;y<h;y++)line(Array.from({length:w},(_,x)=>2+y*w+x),clues[y]);
 for(let x=0;x<w;x++)line(Array.from({length:h},(_,y)=>2+y*w+x),clues[h+x]);
 return {N,C,impossible};
}

function sat(N,C,limit,conflictLimit){
 const value=new Int8Array(N+1),level=new Int32Array(N+1),reason=new Int32Array(N+1),phase=new Int8Array(N+1).fill(1),activity=new Float64Array(N+1),seen=new Uint8Array(N+1),pos=new Int32Array(N+1),heap=[0],head=new Int32Array(2*N+2),trail=[],cuts=[];
 let next=new Int32Array(Math.max(1024,2*C.O.length)),L=C.L,O=C.O,q=0,work=0,conflicts=0,decisions=0,inc=1,restarts=0,nextRestart=128;
 const vi=l=>2*Math.abs(l)+(l<0?1:0),val=l=>l>0?value[l]:-value[-l];
 function higher(a,b){return activity[a]>activity[b]||(activity[a]===activity[b]&&a<b)}
 function swap(i,j){const a=heap[i],b=heap[j];heap[i]=b;heap[j]=a;pos[a]=j;pos[b]=i}
 function up(i){while(i>1&&higher(heap[i],heap[i>>1])){swap(i,i>>1);i>>=1}}
 function down(i){for(;;){let j=i*2;if(j>=heap.length)return;if(j+1<heap.length&&higher(heap[j+1],heap[j]))j++;if(!higher(heap[j],heap[i]))return;swap(i,j);i=j}}
 function insert(v){if(pos[v])return;pos[v]=heap.length;heap.push(v);up(pos[v])}
 function pop(){if(heap.length===1)return 0;const v=heap[1],t=heap.pop();pos[v]=0;if(heap.length>1){heap[1]=t;pos[t]=1;down(1)}return v}
 function enqueue(l,r){const v=Math.abs(l),s=l>0?1:-1;if(value[v])return value[v]===s;value[v]=s;phase[v]=s;reason[v]=r;level[v]=cuts.length;trail.push(l);return true}
 function watch(k){const a=O[k];if(O[k+1]-a<2)return;if(2*k+1>=next.length){const b=new Int32Array(next.length*2);b.set(next);next=b}for(let s=0;s<2;s++){const u=2*k+s,t=vi(L[a+s]);next[u]=head[t];head[t]=u}}
 for(let v=1;v<=N;v++)insert(v);
 for(let k=1;k<=C.n;k++){if(O[k+1]-O[k]===1){if(!enqueue(L[O[k]],k))return {status:'unsat',value,work,conflicts,decisions,restarts}}else watch(k)}
 function propagate(){while(q<trail.length){const l=-trail[q++],t=vi(l);let prev=0,u=head[t];while(u){work++;const k=u>>1,a=O[k],s=u&1,p=a+s,other=L[a+1-s],following=next[u];if(L[p]!==l)throw Error('Packed watch invariant');if(val(other)>0){prev=u;u=following;continue}let j=a+2,e=O[k+1];while(j<e&&val(L[j])<0){j++;work++}if(j<e){const b=L[j];L[j]=l;L[p]=b;if(prev)next[prev]=following;else head[t]=following;const v=vi(b);next[u]=head[v];head[v]=u;u=following;continue}if(!enqueue(other,k))return k;prev=u;u=following}}return 0}
 function backtrack(l){if(cuts.length<=l)return;const t=cuts[l];for(let i=trail.length-1;i>=t;i--){const v=Math.abs(trail[i]);value[v]=0;reason[v]=0;insert(v)}trail.length=t;cuts.length=l;q=Math.min(q,t)}
 function bump(v){activity[v]+=inc;if(pos[v])up(pos[v]);if(activity[v]>1e90){for(let j=1;j<=N;j++)activity[j]*=1e-80;inc*=1e-80}}
 function learn(k){let path=0,p=0,i=trail.length-1,a=[0];do{for(let j=O[k];j<O[k+1];j++){const x=L[j],v=Math.abs(x);if(v===Math.abs(p)||seen[v]||!level[v])continue;seen[v]=1;bump(v);if(level[v]===cuts.length)path++;else a.push(x)}while(i>=0&&!seen[Math.abs(trail[i])])i--;if(i<0)throw Error('Conflict analysis invariant');p=trail[i--];seen[Math.abs(p)]=0;path--;if(path){k=reason[Math.abs(p)];if(!k)throw Error('Missing implication reason')}}while(path);a[0]=-p;let b=0,j=1;for(let t=1;t<a.length;t++){const v=Math.abs(a[t]);seen[v]=0;if(level[v]>b){b=level[v];j=t}}if(a.length>1)[a[1],a[j]]=[a[j],a[1]];return {a,b}}
 let status='budget';
 for(;;){const k=propagate();if(k){conflicts++;if(!cuts.length){status='unsat';break}const {a,b}=learn(k);backtrack(b);C.push(a);L=C.L;O=C.O;watch(C.n);if(!enqueue(a[0],C.n))throw Error('Asserting clause failed');inc*=1.05;if(work>limit||conflicts>=conflictLimit)break;continue}if(work>limit||conflicts>=conflictLimit)break;
 if(conflicts>=nextRestart&&cuts.length){backtrack(0);restarts++;nextRestart=conflicts+Math.min(4096,128+restarts*64);continue}
 let v;do{v=pop()}while(v&&value[v]);if(!v){status='sat';break}cuts.push(trail.length);decisions++;enqueue(phase[v]*v,0);
 }
 return {status,value,work,conflicts,decisions,restarts};
}
export function solve(w,h,clues,limit=25000000,conflictLimit=30000){const e=encode(w,h,clues);if(e.impossible)return {status:'unsat',grid:new Uint8Array(w*h),variables:e.N,clauses:e.C.n,work:0,conflicts:0};const clauses=e.C.n,r=sat(e.N,e.C,limit,conflictLimit);return {...r,variables:e.N,clauses,learned:e.C.n-clauses,grid:Uint8Array.from(r.value.subarray(2,2+w*h),v=>v===1?1:0)}}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const id of readdirSync(I).sort()){
 const [head,...rest]=readFileSync(join(I,id,'puzzle.txt'),'utf8').trimEnd().split(/\r?\n/),[w,h]=head.split(' ').map(Number),clues=rest.map(s=>s.split(' ').map(Number).filter(Boolean));
 const r=solve(w,h,clues,Math.max(w,h)>=40?75000000:3000000);
 const out=Array.from({length:h},(_,y)=>Array.from(r.grid.subarray(y*w,(y+1)*w),v=>v?'#':'.').join('')).join('\n');
 mkdirSync(join(O,id),{recursive:true});writeFileSync(join(O,id,'solution.txt'),out);
 console.log(JSON.stringify({id,w,h,status:r.status,variables:r.variables,clauses:r.clauses,learned:r.learned,work:r.work,conflicts:r.conflicts,decisions:r.decisions,restarts:r.restarts,rss:process.memoryUsage().rss}));
}