// MIT; independent integer reproduction of TASA Geneze II.
function audit(H) {
  function check(condition, message) { if (!condition) throw new Error(message); }
  function gcd(a,b) { while(b) { const t=a%b; a=b; b=t; } return a; }
  function matrix() { return Array.from({length:4},()=>[0,0,0,0]); }
  check(Number.isSafeInteger(H)&&H>=1&&H<=3000000,"supported horizon 1..3000000");
  const phi=new Uint32Array(H+1), composite=new Uint8Array(H+1);
  for(let n=1;n<=H;n++) phi[n]=n;
  // Divisor-sum inversion: sum_{d|n} phi(d)=n.
  // This is a separate numerical reference, not the native Pell generator.
  for(let d=1;d<=H;d++) {
    const v=phi[d];
    check(v>0,"positive capacity at "+d);
    for(let n=2*d;n<=H;n+=d) {
      phi[n]-=v;
      if(d>1) composite[n]=1;
    }
  }
  let O=0,E=0,primeCount=0,primeMismatches=0;
  const births=[0,0,0,0], primeBirths=[0,0,0,0], transitions=matrix(), primeTransitions=matrix(), primeResidue60=Array(60).fill(0);
  for(let k=1;k<=H;k++) {
    const v=phi[k], odd=k%2===1, prime=k>1&&!composite[k];
    if(odd) O+=v; else E+=v;
    if(prime!==(k>1&&v===k-1)) primeMismatches++;
    if(prime) {primeCount++;primeResidue60[k%60]++;}
    const b=odd?[v,v,v,v]:[0,2*v,0,2*v];
    const L=Math.floor(H/k);
    const mult=[Math.floor(L/4),Math.floor((L+3)/4),Math.floor((L+2)/4),Math.floor((L+1)/4)];
    for(let r=0;r<4;r++) {
      births[r]+=b[r];
      if(prime) primeBirths[r]+=b[r];
      for(let m=0;m<4;m++) {
        const amount=b[r]*mult[m], dst=(m*r)%4;
        transitions[r][dst]+=amount;
        if(prime) primeTransitions[r][dst]+=amount;
      }
    }
  }
  const occurrences=2*H*(H+1), unique=births.reduce((a,b)=>a+b,0);
  const localPhaseTotals=[0,0,0,0];
  for(let r=0;r<4;r++) for(let s=0;s<4;s++) localPhaseTotals[s]+=transitions[r][s];
  check(primeMismatches===0,"prime capacity mismatch");
  check(births[0]===O&&births[2]===O&&births[1]===O+2*E&&births[3]===O+2*E,"phase birth count");
  check(localPhaseTotals.every(x=>x===H*(H+1)/2),"phase occurrence counts");
  check(localPhaseTotals.reduce((a,b)=>a+b,0)===occurrences,"total occurrences");
  check(transitions[0][1]+transitions[0][3]+transitions[2][1]+transitions[2][3]===0,"A-to-B forbidden");
  // Direct enumeration of rational addresses, independent of aggregate formulas.
  const seen=new Set(), M=Math.min(H,128);
  let explicitChecks=0;
  for(let k=1;k<=M;k++) {
    const b=[0,0,0,0];
    for(let j=0;j<4*k;j++) {
      const g=gcd(j,4*k), key=(j/g)+"/"+(4*k/g);
      const fresh=!seen.has(key);
      check(fresh===(gcd(j,k)===1),"birth address mismatch");
      if(fresh) { b[j%4]++;seen.add(key); }
      explicitChecks++;
    }
    const v=phi[k], expected=k%2?[v,v,v,v]:[0,2*v,0,2*v];
    check(b.every((x,i)=>x===expected[i]),"explicit phase mismatch");
  }
  const out={horizon:H,primeCount,primeMismatches,oddTotientMass:O,evenTotientMass:E,rootOccurrences:occurrences,distinctRoots:unique,repeatedOccurrences:occurrences-unique,firstBirthByPhase:births,primeBirthByPhase:primeBirths,occurrencesByPhase:localPhaseTotals,transportMatrixIncludingBirth:transitions,primeOriginTransportMatrixIncludingBirth:primeTransitions,BtoA:transitions[1][0]+transitions[1][2]+transitions[3][0]+transitions[3][2],AtoB:0,primeResidue60,explicitAddressHorizon:M,explicitAddressChecks:explicitChecks};
  if(H===3000000) {
    check(primeCount===216816,"previous prime count");
    check(unique===10942689691864,"previous distinct count");
    check(occurrences===18000006000000,"previous occurrence count");
    check(out.BtoA===3000002947036,"previous polarity transfer count");
  }
  return out;
}
const result = audit(Number(process.argv[2] || 3000000));
console.log(JSON.stringify(result, null, 2));
