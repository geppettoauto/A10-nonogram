import {readFileSync,readdirSync,mkdirSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
function solve(w,h,clues,limit){
 const N=w*h,L=w+h,g=new Uint8Array(N),pr=new Float64Array(N),pc=new Float64Array(N),lines=[];
 let work=0,nodes=0;
 for(let l=0;l<L;l++){
 const row=l<h,n=row?w:h,ids=Array.from({length:n},(_,i)=>row?l*w+i:i*w+l-h),z=[0],o=[-1];let gap=0,last=0;
 for(const len of clues[l]){for(let j=0;j<len;j++){const s=z.length;o[last]=s;z.push(-1);o.push(-1);last=s;}gap=z.length;z[last]=gap;z.push(gap);o.push(-1);last=gap;}
 const S=z.length,A=new Float64Array((n+1)*S),B=new Float64Array((n+1)*S);
 lines.push({n,ids,z,o,S,A,B,end:gap,alt:gap?gap-1:0,p:row?pr:pc});
 }
 const dirty=new Uint8Array(L),q=[];
 function put(l){if(!dirty[l]){dirty[l]=1;q.push(l);}}
 function all(){q.length=0;dirty.fill(0);for(let l=0;l<L;l++)put(l);}
 function set(i,v){g[i]=v;put(Math.floor(i/w));put(h+i%w);}
 function line(l){
 const {n,ids,z,o,S,A,B,end,alt,p}=lines[l];work+=n*S*3;if(work>limit)return -1;
 A.fill(0);B.fill(0);A[0]=1;B[n*S+end]=1;B[n*S+alt]=1;
 for(let i=0;i<n;i++){const a=i*S,b=a+S,v=g[ids[i]];for(let s=0;s<S;s++){const f=A[a+s];if(f){if(v!==2&&z[s]>=0)A[b+z[s]]+=f;if(v!==1&&o[s]>=0)A[b+o[s]]+=f;}}}
 if(!(A[n*S+end]+(alt===end?0:A[n*S+alt])))return 0;
 for(let i=n-1;i>=0;i--){const a=i*S,b=a+S,v=g[ids[i]];let f0=0,f1=0;for(let s=0;s<S;s++){const x=v!==2&&z[s]>=0?B[b+z[s]]:0,y=v!==1&&o[s]>=0?B[b+o[s]]:0;B[a+s]=x+y;f0+=A[a+s]*x;f1+=A[a+s]*y;}
 if(!v){if(!f0||!f1){g[ids[i]]=f1?2:1;put(l<h?h+ids[i]%w:Math.floor(ids[i]/w));}p[ids[i]]=f1/(f0+f1);}else p[ids[i]]=v-1;
 }return 1;
 }
 function prop(){while(q.length){const l=q.pop();dirty[l]=0;const r=line(l);if(r!==1)return r;}return 1;}
 function pick(){let best=-1,m=Infinity,v=2;for(let i=0;i<N;i++)if(!g[i]){const a=pr[i]*pc[i],b=(1-pr[i])*(1-pc[i]),s=Math.min(a,b);if(s<m){m=s;best=i;v=a>=b?2:1;}}return [best,v];}
 all();const stack=[];let best=g.slice(),known=0;
 while(true){let r=prop();if(r===-1)break;if(r===1){let n=0;for(const x of g)if(x)n++;if(n>known){known=n;best=g.slice();}const [i,v]=pick();if(i===-1)return {g,work,nodes,solved:true};stack.push([g.slice(),i,3-v]);nodes++;set(i,v);continue;}
 if(!stack.length)break;const [old,i,v]=stack.pop();g.set(old);all();set(i,v);
 }
 return {g:best,work,nodes,solved:false};
}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const ids=readdirSync(I).sort();let budget=420000000;
for(let j=0;j<ids.length;j++){
 const id=ids[j],a=readFileSync(join(I,id,'puzzle.txt'),'utf8').trimEnd().split(/\r?\n/),[w,h]=a[0].trim().split(/\s+/).map(Number),clues=a.slice(1,1+h+w).map(s=>s.trim().split(/\s+/).map(Number).filter(x=>x>0));
 const cap=Math.min(budget,Math.floor(budget/(ids.length-j)*1.5)),r=solve(w,h,clues,cap);budget=Math.max(0,budget-r.work);
 const out=Array.from({length:h},(_,y)=>Array.from(r.g.subarray(y*w,(y+1)*w),v=>v===2?'#':'.').join('')).join('\n')+'\n';
 mkdirSync(join(O,id),{recursive:true});writeFileSync(join(O,id,'solution.txt'),out);console.log(id,w,h,r.solved,r.work,r.nodes);
}