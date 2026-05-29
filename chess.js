/* ================================================
   chess.js  –  Main UI + Game Logic + AI Engine
   ================================================ */

/* ── Constants ── */
const EMPTY=0, PAWN=1, KNIGHT=2, BISHOP=3, ROOK=4, QUEEN=5, KING=6;
const WHITE=8, BLACK=16;

const SYM={
  [WHITE|KING]:'♚',[WHITE|QUEEN]:'♛',[WHITE|ROOK]:'♜',
  [WHITE|BISHOP]:'♝',[WHITE|KNIGHT]:'♞',[WHITE|PAWN]:'♟',
  [BLACK|KING]:'♚',[BLACK|QUEEN]:'♛',[BLACK|ROOK]:'♜',
  [BLACK|BISHOP]:'♝',[BLACK|KNIGHT]:'♞',[BLACK|PAWN]:'♟',
};
const CAP_SYM={[PAWN]:'♟',[KNIGHT]:'♞',[BISHOP]:'♝',[ROOK]:'♜',[QUEEN]:'♛'};
const VAL={[PAWN]:100,[KNIGHT]:320,[BISHOP]:330,[ROOK]:500,[QUEEN]:900,[KING]:20000};

/* Piece-Square Tables (white's POV, index 0=a8) */
const PST_PAWN=[
  0,  0,  0,  0,  0,  0,  0,  0,
 50, 50, 50, 50, 50, 50, 50, 50,
 10, 10, 20, 30, 30, 20, 10, 10,
  5,  5, 10, 25, 25, 10,  5,  5,
  0,  0,  0, 20, 20,  0,  0,  0,
  5, -5,-10,  0,  0,-10, -5,  5,
  5, 10, 10,-20,-20, 10, 10,  5,
  0,  0,  0,  0,  0,  0,  0,  0
];
const PST_KNIGHT=[
 -50,-40,-30,-30,-30,-30,-40,-50,
 -40,-20,  0,  0,  0,  0,-20,-40,
 -30,  0, 10, 15, 15, 10,  0,-30,
 -30,  5, 15, 20, 20, 15,  5,-30,
 -30,  0, 15, 20, 20, 15,  0,-30,
 -30,  5, 10, 15, 15, 10,  5,-30,
 -40,-20,  0,  5,  5,  0,-20,-40,
 -50,-40,-30,-30,-30,-30,-40,-50
];
const PST_BISHOP=[
 -20,-10,-10,-10,-10,-10,-10,-20,
 -10,  0,  0,  0,  0,  0,  0,-10,
 -10,  0,  5, 10, 10,  5,  0,-10,
 -10,  5,  5, 10, 10,  5,  5,-10,
 -10,  0, 10, 10, 10, 10,  0,-10,
 -10, 10, 10, 10, 10, 10, 10,-10,
 -10,  5,  0,  0,  0,  0,  5,-10,
 -20,-10,-10,-10,-10,-10,-10,-20
];
const PST_ROOK=[
  0,  0,  0,  0,  0,  0,  0,  0,
  5, 10, 10, 10, 10, 10, 10,  5,
 -5,  0,  0,  0,  0,  0,  0, -5,
 -5,  0,  0,  0,  0,  0,  0, -5,
 -5,  0,  0,  0,  0,  0,  0, -5,
 -5,  0,  0,  0,  0,  0,  0, -5,
 -5,  0,  0,  0,  0,  0,  0, -5,
  0,  0,  0,  5,  5,  0,  0,  0
];
const PST_QUEEN=[
 -20,-10,-10, -5, -5,-10,-10,-20,
 -10,  0,  0,  0,  0,  0,  0,-10,
 -10,  0,  5,  5,  5,  5,  0,-10,
  -5,  0,  5,  5,  5,  5,  0, -5,
   0,  0,  5,  5,  5,  5,  0, -5,
 -10,  5,  5,  5,  5,  5,  0,-10,
 -10,  0,  5,  0,  0,  0,  0,-10,
 -20,-10,-10, -5, -5,-10,-10,-20
];
const PST_KING_MID=[
 -30,-40,-40,-50,-50,-40,-40,-30,
 -30,-40,-40,-50,-50,-40,-40,-30,
 -30,-40,-40,-50,-50,-40,-40,-30,
 -30,-40,-40,-50,-50,-40,-40,-30,
 -20,-30,-30,-40,-40,-30,-30,-20,
 -10,-20,-20,-20,-20,-20,-20,-10,
  20, 20,  0,  0,  0,  0, 20, 20,
  20, 30, 10,  0,  0, 10, 30, 20
];
const PST_KING_END=[
 -50,-40,-30,-20,-20,-30,-40,-50,
 -30,-20,-10,  0,  0,-10,-20,-30,
 -30,-10, 20, 30, 30, 20,-10,-30,
 -30,-10, 30, 40, 40, 30,-10,-30,
 -30,-10, 30, 40, 40, 30,-10,-30,
 -30,-10, 20, 30, 30, 20,-10,-30,
 -30,-30,  0,  0,  0,  0,-30,-30,
 -50,-30,-30,-30,-30,-30,-30,-50
];

/* ── State ── */
let board=[], castling={[WHITE]:{k:true,q:true},[BLACK]:{k:true,q:true}};
let ep=null, turn=WHITE, gameOver=false, aiThinking=false;
let selSq=null, legalMvs=[];
let lastMove=null, moveHist=[], moveDisplay=[];
let capByAI=[], capByPlayer=[];
let scores={p:0,ai:0};
let depth=5; // Maximum strength — nearly unbeatable

/* ── AI Engine Logic ── */
let nodesAnalyzed=0;

function getPST(type,isEnd){
  if(type===PAWN)return PST_PAWN;
  if(type===KNIGHT)return PST_KNIGHT;
  if(type===BISHOP)return PST_BISHOP;
  if(type===ROOK)return PST_ROOK;
  if(type===QUEEN)return PST_QUEEN;
  if(type===KING)return isEnd?PST_KING_END:PST_KING_MID;
  return null;
}

/* ── Advanced Evaluation ── */
function countMobility(color, b, cr, epSq){
  let mob=0;
  for(let i=0;i<64;i++){
    if(b[i]===EMPTY||(b[i]&24)!==color)continue;
    mob+=pseudoMoves(i,color,b,cr,epSq).length;
  }
  return mob;
}

function isOpenFile(file,b){
  for(let r=0;r<8;r++){
    const p=b[r*8+file];
    if(p!==EMPTY&&(p&7)===PAWN)return false;
  }
  return true;
}

function evaluate(b, cr, epSq){
  let score=0, mat=0;
  // Material total for endgame detection
  for(let i=0;i<64;i++){const p=b[i];if(p!==EMPTY){const t=p&7;if(t!==KING)mat+=VAL[t];}}
  const isEnd=mat<2000;

  // Piece counters
  let wBishops=0, bBishops=0;
  const wPawns=new Array(8).fill(0), bPawns=new Array(8).fill(0);

  for(let i=0;i<64;i++){
    const p=b[i];if(p===EMPTY)continue;
    const color=p&24, type=p&7;
    const pst=getPST(type,isEnd);
    const pstVal=pst?(color===WHITE?pst[i]:pst[63-i]):0;
    const v=VAL[type]+pstVal;
    score+=color===BLACK?v:-v;

    if(type===BISHOP){color===WHITE?wBishops++:bBishops++;}
    if(type===PAWN){
      const file=i&7;
      color===WHITE?wPawns[file]++:bPawns[file]++;
    }
    // Rook on open/semi-open file bonus
    if(type===ROOK){
      const file=i&7;
      if(isOpenFile(file,b)){score+=color===BLACK?25:-25;}
    }
  }

  // Bishop pair bonus
  if(wBishops>=2)score-=30;
  if(bBishops>=2)score+=30;

  // Pawn structure
  for(let f=0;f<8;f++){
    // Doubled pawns penalty
    if(wPawns[f]>1)score+=(wPawns[f]-1)*20;
    if(bPawns[f]>1)score-=(bPawns[f]-1)*20;
    // Isolated pawns penalty
    const wNeighbour=(f>0?wPawns[f-1]:0)+(f<7?wPawns[f+1]:0);
    const bNeighbour=(f>0?bPawns[f-1]:0)+(f<7?bPawns[f+1]:0);
    if(wPawns[f]>0&&wNeighbour===0)score+=15;
    if(bPawns[f]>0&&bNeighbour===0)score-=15;
    // Passed pawn bonus
    for(let r=0;r<8;r++){
      if(b[r*8+f]===(WHITE|PAWN)){
        const rank=7-r; // 0=rank1,7=rank8
        let passed=true;
        for(let pr=r-1;pr>=0;pr--){
          for(let pf=f-1;pf<=f+1;pf++){
            if(pf>=0&&pf<8&&b[pr*8+pf]===(BLACK|PAWN)){passed=false;break;}
          }
          if(!passed)break;
        }
        if(passed)score-=(rank*rank*2); // bigger bonus near promotion
      }
      if(b[r*8+f]===(BLACK|PAWN)){
        const rank=r;
        let passed=true;
        for(let pr=r+1;pr<8;pr++){
          for(let pf=f-1;pf<=f+1;pf++){
            if(pf>=0&&pf<8&&b[pr*8+pf]===(WHITE|PAWN)){passed=false;break;}
          }
          if(!passed)break;
        }
        if(passed)score+=(rank*rank*2);
      }
    }
  }

  // Mobility bonus (if cr/epSq provided)
  if(cr){
    const wMob=countMobility(WHITE,b,cr,epSq);
    const bMob=countMobility(BLACK,b,cr,epSq);
    score+=(bMob-wMob)*3;
  }

  return score;
}

function orderMoves(moves,b){
  return moves.map(m=>{
    let s=0;
    if(b[m.to]!==EMPTY)s+=10*VAL[b[m.to]&7]-VAL[b[m.from]&7];
    if(m.flags==='promo')s+=VAL[m.promo||QUEEN];
    if(m.flags==='ck'||m.flags==='cq')s+=30;
    return{m,s};
  }).sort((a,b)=>b.s-a.s).map(x=>x.m);
}

function quiesce(alpha,beta,b,cr,epSq,depthRem){
  nodesAnalyzed++;
  const stand=evaluate(b, null, null);
  if(depthRem===0)return stand;
  if(stand>=beta)return beta;
  if(stand>alpha)alpha=stand;
  
  const color=BLACK;
  const caps=genLegal(color,b,cr,epSq).filter(m=>b[m.to]!==EMPTY||m.flags==='ep'||m.flags==='promo');
  for(const m of caps){
    const nb=[...b],ncr={[WHITE]:{...cr[WHITE]},[BLACK]:{...cr[BLACK]}};
    doApply(m,nb,ncr,epSq);
    const nep = epAfter(m,nb);
    const s=quiesce(alpha,beta,nb,ncr,nep,depthRem-1);
    if(s>=beta)return beta;
    if(s>alpha)alpha=s;
  }
  return alpha;
}

function minimax(depthRem,alpha,beta,maxing,b,cr,epSq){
  nodesAnalyzed++;
  const color=maxing?BLACK:WHITE;
  const moves=genLegal(color,b,cr,epSq);

  if(moves.length===0){
    const enemy=color===WHITE?BLACK:WHITE;
    if(isAttacked(kingOf(color,b),enemy,b))return maxing?-99000-depthRem:99000+depthRem;
    return 0;
  }
  if(depthRem===0)return quiesce(alpha,beta,b,cr,epSq,4);

  const ordered=orderMoves(moves,b);
  let best=maxing?-Infinity:Infinity;

  for(const m of ordered){
    const nb=[...b],ncr={[WHITE]:{...cr[WHITE]},[BLACK]:{...cr[BLACK]}};
    doApply(m,nb,ncr,epSq);
    const nep = epAfter(m,nb);
    const score=minimax(depthRem-1,alpha,beta,!maxing,nb,ncr,nep);
    if(maxing){if(score>best)best=score;alpha=Math.max(alpha,best);}
    else{if(score<best)best=score;beta=Math.min(beta,best);}
    if(beta<=alpha)break;
  }
  return best;
}

/* ── Run AI with iterative deepening ── */
function runAILogic(){
  const start = performance.now();
  nodesAnalyzed=0;
  const TIME_LIMIT=4500; // ms — use up to 4.5s for best move

  const crCopy={[WHITE]:{...castling[WHITE]},[BLACK]:{...castling[BLACK]}};
  const moves=genLegal(BLACK,board,crCopy,ep);

  if(moves.length===0){
    onAIComplete(null, 0, 0, performance.now()-start);
    return;
  }

  const ordered=orderMoves(moves,board);
  let bestMove=ordered[0], bestScore=-Infinity;

  // Iterative deepening: search depth 1..5, keep best from deepest completed
  for(let d=1;d<=depth;d++){
    if(performance.now()-start>TIME_LIMIT)break;
    let iterBest=-Infinity, iterMove=ordered[0];
    for(const m of ordered){
      if(performance.now()-start>TIME_LIMIT)break;
      const nb=[...board],ncr={[WHITE]:{...crCopy[WHITE]},[BLACK]:{...crCopy[BLACK]}};
      doApply(m,nb,ncr,ep);
      const nep=epAfter(m,nb);
      const score=minimax(d-1,-Infinity,Infinity,false,nb,ncr,nep);
      if(score>iterBest){iterBest=score;iterMove=m;}
    }
    bestMove=iterMove;
    bestScore=iterBest;
  }

  const elapsed=Math.round(performance.now()-start);
  onAIComplete(bestMove, bestScore, nodesAnalyzed, elapsed);
}

function onAIComplete(move,score,nodes,elapsed){
  document.getElementById('st-time').textContent=elapsed+'ms';
  document.getElementById('st-nodes').textContent=nodes?nodes.toLocaleString():'—';

  if(!move){ endGame('stalemate'); setThinking(false); return; }

  const cap=doApply(move,board,castling,ep);
  ep=epAfter(move,board);
  lastMove=move;

  if(cap&&(cap&7)!==KING)capByPlayer.push(cap&7);

  const nota=notation(move,cap,board);
  moveHist.push({...move});
  moveDisplay.push({nota,color:BLACK});

  renderBoard();
  renderCaptured();
  renderMoveList();
  updateEval(score);
  document.getElementById('st-moves').textContent=Math.ceil(moveDisplay.length/2);

  const st=gameStatus(WHITE);
  setThinking(false);
  if(st!=='ok'){ turn=WHITE; setTimeout(()=>endGame(st),120); return; }
  if(insufficientMaterial()){ turn=WHITE; setTimeout(()=>endGame('draw'),120); return; }

  turn=WHITE;
  document.getElementById('p-card').classList.add('active');
  document.getElementById('ai-card').classList.remove('active');
  updateStatus('دورك! اختر قطعة');
  highlightCheck();
}

/* ── Board init ── */
function initBoard(){
  board=new Array(64).fill(EMPTY);
  const back=[ROOK,KNIGHT,BISHOP,QUEEN,KING,BISHOP,KNIGHT,ROOK];
  for(let i=0;i<8;i++){
    board[i]=BLACK|back[i]; board[8+i]=BLACK|PAWN;
    board[48+i]=WHITE|PAWN; board[56+i]=WHITE|back[i];
  }
}

function newGame(){
  initBoard();
  castling={[WHITE]:{k:true,q:true},[BLACK]:{k:true,q:true}};
  ep=null; turn=WHITE; gameOver=false; aiThinking=false;
  selSq=null; legalMvs=[]; lastMove=null;
  moveHist=[]; moveDisplay=[]; capByAI=[]; capByPlayer=[];

  renderBoard();
  renderCaptured();
  renderMoveList();
  updateEval(0);
  updateStatus('اختر قطعتك للبدء');
  document.getElementById('p-card').classList.add('active');
  document.getElementById('ai-card').classList.remove('active');
  document.getElementById('st-moves').textContent='0';
  document.getElementById('st-time').textContent='—';
  document.getElementById('st-nodes').textContent='—';
  document.getElementById('overlay').classList.remove('on');
}

/* ── Render ── */
function renderBoard(){
  const el=document.getElementById('board');
  el.innerHTML='';
  el.setAttribute('dir','ltr');
  el.style.direction='ltr';
  const sqW=el.offsetWidth/8||65;

  for(let rank=0;rank<8;rank++){
    for(let file=0;file<8;file++){
      const idx=rank*8+file;
      const sq=document.createElement('div');
      sq.className='sq '+((rank+file)%2===0?'light':'dark');
      sq.id='sq'+idx;

      if(lastMove&&(idx===lastMove.from||idx===lastMove.to))sq.classList.add('last');

      if(board[idx]!==EMPTY){
        const p=document.createElement('span');
        p.className='piece ' + ((board[idx]&24)===WHITE?'white':'black');
        p.textContent=SYM[board[idx]];
        sq.appendChild(p);
      }
      sq.addEventListener('click',()=>onSqClick(idx));
      el.appendChild(sq);
    }
  }
  renderLabels();
  // Re-apply selection highlights
  if(selSq!==null){
    document.getElementById('sq'+selSq)?.classList.add('sel');
    legalMvs.forEach(m=>{
      const t=document.getElementById('sq'+m.to);
      if(!t)return;
      t.classList.add(board[m.to]!==EMPTY||m.flags==='ep'?'lc':'lm');
    });
  }
  highlightCheck();
}

function renderLabels(){
  const files=['a','b','c','d','e','f','g','h'];
  const sqW=document.getElementById('board').offsetWidth/8||65;
  ['top-files','bot-files'].forEach(id=>{
    const el=document.getElementById(id); el.innerHTML='';
    files.forEach(f=>{const d=document.createElement('div');d.className='lbl col';d.textContent=f;d.style.width=sqW+'px';el.appendChild(d);});
  });
  ['left-ranks','right-ranks'].forEach(id=>{
    const el=document.getElementById(id); el.innerHTML='';
    for(let r=8;r>=1;r--){const d=document.createElement('div');d.className='lbl row';d.textContent=r;d.style.height=sqW+'px';el.appendChild(d);}
  });
}

function renderCaptured(){
  const toStr=arr=>arr.map(t=>CAP_SYM[t]||'').join('')||'—';
  document.getElementById('cap-ai').textContent=toStr(capByAI);
  document.getElementById('cap-player').textContent=toStr(capByPlayer);
}

function renderMoveList(){
  const el=document.getElementById('move-list');
  if(moveDisplay.length===0){el.innerHTML='<div class="empty-msg">لم تبدأ اللعبة بعد...</div>';return;}
  let html='';
  for(let i=0;i<moveDisplay.length;i+=2){
    const n=Math.floor(i/2)+1;
    const w=moveDisplay[i]?.nota||'';
    const b2=moveDisplay[i+1]?.nota||'';
    html+=`<div class="move-row"><span class="move-num">${n}.</span><span class="move-w">${w}</span><span class="move-b">${b2}</span></div>`;
  }
  el.innerHTML=html;
  el.scrollTop=el.scrollHeight;
}

function highlightCheck(){
  document.querySelectorAll('.sq').forEach(s=>s.classList.remove('chk'));
  const kp=kingOf(turn,board);
  if(kp>=0&&isAttacked(kp,turn===WHITE?BLACK:WHITE,board)){
    document.getElementById('sq'+kp)?.classList.add('chk');
  }
}

/* ── Click handler ── */
function onSqClick(idx){
  if(gameOver||aiThinking||turn===BLACK)return;

  if(selSq!==null){
    const mv=legalMvs.find(m=>m.to===idx);
    if(mv){ doPlayerMove(mv); return; }
  }

  const pc=board[idx];
  if(pc!==EMPTY&&(pc&24)===WHITE){
    selSq=idx;
    legalMvs=genLegal(WHITE,board,castling,ep).filter(m=>m.from===idx);
    reHighlight();
    return;
  }
  selSq=null; legalMvs=[]; reHighlight();
}

function reHighlight(){
  document.querySelectorAll('.sq').forEach(s=>s.classList.remove('sel','lm','lc'));
  if(selSq===null)return;
  document.getElementById('sq'+selSq)?.classList.add('sel');
  legalMvs.forEach(m=>{
    const t=document.getElementById('sq'+m.to);
    if(!t)return;
    t.classList.add(board[m.to]!==EMPTY||m.flags==='ep'?'lc':'lm');
  });
}

function doPlayerMove(mv){
  if(mv.flags==='promo'){ showPromo(mv); return; }
  applyPlayerMove(mv);
}

function applyPlayerMove(mv){
  const cap=doApply(mv,board,castling,ep);
  ep=epAfter(mv,board);
  lastMove=mv;

  if(cap&&(cap&7)!==KING)capByAI.push(cap&7);

  const nota=notation(mv,cap,board);
  moveHist.push({...mv});
  moveDisplay.push({nota,color:WHITE});

  selSq=null; legalMvs=[];
  renderBoard(); renderCaptured(); renderMoveList();
  document.getElementById('st-moves').textContent=Math.ceil(moveDisplay.length/2);

  const st=gameStatus(BLACK);
  if(st!=='ok'){ turn=BLACK; endGame(st); return; }

  turn=BLACK;
  document.getElementById('ai-card').classList.add('active');
  document.getElementById('p-card').classList.remove('active');
  setThinking(true);
  updateStatus('الذكاء الاصطناعي يفكر...');

  setTimeout(() => runAILogic(), 50);
}

/* ── Apply move (mutates board) ── */
function doApply(m,b,cr,epSq){
  const piece=b[m.from], color=piece&24, type=piece&7;
  let captured=b[m.to];
  b[m.to]=piece; b[m.from]=EMPTY;

  if(m.flags==='ep'&&epSq!==null){
    const d=color===WHITE?8:-8;
    captured=b[epSq+d];
    b[epSq+d]=EMPTY;
  }
  if(m.flags==='promo')b[m.to]=color|(m.promo||QUEEN);
  if(m.flags==='ck'){const rf=color===WHITE?63:7,rt=color===WHITE?61:5;b[rt]=b[rf];b[rf]=EMPTY;}
  if(m.flags==='cq'){const rf=color===WHITE?56:0,rt=color===WHITE?59:3;b[rt]=b[rf];b[rf]=EMPTY;}

  if(type===KING){cr[color].k=false;cr[color].q=false;}
  if(m.from===0||m.to===0)cr[BLACK].q=false;
  if(m.from===7||m.to===7)cr[BLACK].k=false;
  if(m.from===56||m.to===56)cr[WHITE].q=false;
  if(m.from===63||m.to===63)cr[WHITE].k=false;
  return captured;
}

function epAfter(m,b){
  const piece=b[m.to], type=piece&7;
  if(type===PAWN&&Math.abs(m.to-m.from)===16)return(m.from+m.to)>>1;
  return null;
}

/* ── Undo ── */
function undoMove(){
  if(moveHist.length===0||aiThinking)return;
  const toReplay=moveHist.slice(0,Math.max(0,moveHist.length-2));
  initBoard();
  castling={[WHITE]:{k:true,q:true},[BLACK]:{k:true,q:true}};
  ep=null; capByAI=[]; capByPlayer=[]; moveHist=[]; moveDisplay=[]; lastMove=null;
  turn=WHITE;

  for(let i=0;i<toReplay.length;i++){
    const m=toReplay[i];
    const curColor=i%2===0?WHITE:BLACK;
    const cap=doApply(m,board,castling,ep);
    ep=epAfter(m,board);
    if(cap&&(cap&7)!==KING){
      if(curColor===WHITE)capByAI.push(cap&7);
      else capByPlayer.push(cap&7);
    }
    const nota=notation(m,cap,board);
    moveHist.push({...m});
    moveDisplay.push({nota,color:curColor});
    lastMove=m;
  }

  selSq=null; legalMvs=[];
  renderBoard(); renderCaptured(); renderMoveList();
  updateStatus('تم التراجع — دورك');
  document.getElementById('p-card').classList.add('active');
  document.getElementById('ai-card').classList.remove('active');
}

/* ── Move generation (main thread, for player) ── */
function isAttacked(sq,byColor,b){
  if(sq<0||sq>63)return false;
  const r=sq>>3, f=sq&7;
  const pd=byColor===BLACK?-1:1;
  for(const df of[-1,1]){const nr=r+pd,nf=f+df;if(nr>=0&&nr<8&&nf>=0&&nf<8&&b[nr*8+nf]===(byColor|PAWN))return true;}
  for(const[dr,df]of[[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]]){const nr=r+dr,nf=f+df;if(nr>=0&&nr<8&&nf>=0&&nf<8&&b[nr*8+nf]===(byColor|KNIGHT))return true;}
  for(const[dr,df]of[[-1,0],[1,0],[0,-1],[0,1]]){let nr=r+dr,nf=f+df;while(nr>=0&&nr<8&&nf>=0&&nf<8){const p=b[nr*8+nf];if(p!==EMPTY){if((p&24)===byColor&&((p&7)===ROOK||(p&7)===QUEEN))return true;break;}nr+=dr;nf+=df;}}
  for(const[dr,df]of[[-1,-1],[-1,1],[1,-1],[1,1]]){let nr=r+dr,nf=f+df;while(nr>=0&&nr<8&&nf>=0&&nf<8){const p=b[nr*8+nf];if(p!==EMPTY){if((p&24)===byColor&&((p&7)===BISHOP||(p&7)===QUEEN))return true;break;}nr+=dr;nf+=df;}}
  for(const[dr,df]of[[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]]){const nr=r+dr,nf=f+df;if(nr>=0&&nr<8&&nf>=0&&nf<8&&b[nr*8+nf]===(byColor|KING))return true;}
  return false;
}

function kingOf(color,b){for(let i=0;i<64;i++)if(b[i]===(color|KING))return i;return-1;}

function pseudoMoves(from,color,b,cr,epSq){
  const piece=b[from],type=piece&7,enemy=color===WHITE?BLACK:WHITE;
  const r=from>>3,f=from&7;
  const mv=[];
  const add=(to,flags='',promo=0)=>{if(to>=0&&to<=63)mv.push({from,to,flags,promo});};
  const slide=dirs=>{for(const[dr,df]of dirs){let nr=r+dr,nf=f+df;while(nr>=0&&nr<8&&nf>=0&&nf<8){const idx=nr*8+nf;if(b[idx]===EMPTY)add(idx);else{if((b[idx]&24)===enemy)add(idx);break;}nr+=dr;nf+=df;}}};

  if(type===PAWN){
    const dir=color===WHITE?-1:1,sR=color===WHITE?6:1,pR=color===WHITE?0:7;
    const fwd=from+dir*8;
    if(fwd>=0&&fwd<64&&b[fwd]===EMPTY){
      if((fwd>>3)===pR)[QUEEN,ROOK,BISHOP,KNIGHT].forEach(p=>add(fwd,'promo',p));
      else{add(fwd);const f2=from+dir*16;if(r===sR&&b[f2]===EMPTY)add(f2);}
    }
    for(const df of[-1,1]){const nf2=f+df;if(nf2<0||nf2>7)continue;const ci=(r+dir)*8+nf2;if(ci<0||ci>63)continue;
      if(b[ci]!==EMPTY&&(b[ci]&24)===enemy){if((ci>>3)===pR)[QUEEN,ROOK,BISHOP,KNIGHT].forEach(p=>add(ci,'promo',p));else add(ci);}
      if(epSq!==null&&ci===epSq)add(ci,'ep');}
  }
  if(type===KNIGHT)for(const[dr,df]of[[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]]){const nr=r+dr,nf=f+df;if(nr>=0&&nr<8&&nf>=0&&nf<8){const to=nr*8+nf;if(b[to]===EMPTY||(b[to]&24)===enemy)add(to);}}
  if(type===BISHOP)slide([[-1,-1],[-1,1],[1,-1],[1,1]]);
  if(type===ROOK)slide([[-1,0],[1,0],[0,-1],[0,1]]);
  if(type===QUEEN)slide([[-1,-1],[-1,1],[1,-1],[1,1],[-1,0],[1,0],[0,-1],[0,1]]);
  if(type===KING){
    for(const[dr,df]of[[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]]){const nr=r+dr,nf=f+df;if(nr>=0&&nr<8&&nf>=0&&nf<8){const to=nr*8+nf;if(b[to]===EMPTY||(b[to]&24)===enemy)add(to);}}
    const hr=color===WHITE?7:0;
    if(r===hr&&f===4&&!isAttacked(from,enemy,b)){
      if(cr[color].k&&b[hr*8+5]===EMPTY&&b[hr*8+6]===EMPTY&&!isAttacked(hr*8+5,enemy,b)&&!isAttacked(hr*8+6,enemy,b))add(hr*8+6,'ck');
      if(cr[color].q&&b[hr*8+3]===EMPTY&&b[hr*8+2]===EMPTY&&b[hr*8+1]===EMPTY&&!isAttacked(hr*8+3,enemy,b)&&!isAttacked(hr*8+2,enemy,b))add(hr*8+2,'cq');
    }
  }
  return mv;
}

function genLegal(color,b,cr,epSq){
  const enemy=color===WHITE?BLACK:WHITE;
  const res=[];
  for(let i=0;i<64;i++){
    if(b[i]===EMPTY||(b[i]&24)!==color)continue;
    for(const m of pseudoMoves(i,color,b,cr,epSq)){
      const nb=[...b],ncr={[WHITE]:{...cr[WHITE]},[BLACK]:{...cr[BLACK]}};
      const savedEp=epSq;
      doApply(m,nb,ncr,savedEp);
      if(!isAttacked(kingOf(color,nb),enemy,nb))res.push(m);
    }
  }
  return res;
}

/* ── Game status ── */
function gameStatus(color){
  const moves=genLegal(color,board,castling,ep);
  if(moves.length>0)return'ok';
  const enemy=color===WHITE?BLACK:WHITE;
  return isAttacked(kingOf(color,board),enemy,board)?'checkmate':'stalemate';
}

function insufficientMaterial(){
  const pieces=board.filter(p=>p!==EMPTY);
  if(pieces.length===2)return true;
  if(pieces.length===3){const t=pieces.map(p=>p&7);if(t.includes(KNIGHT)||t.includes(BISHOP))return true;}
  return false;
}

/* ── Notation ── */
function notation(m,cap,b){
  if(m.flags==='ck')return'O-O';
  if(m.flags==='cq')return'O-O-O';
  const files='abcdefgh';
  const piece=b[m.to], type=piece&7;
  const ff=files[m.from&7], tf=files[m.to&7], tr=8-(m.to>>3);
  if(type===PAWN){
    let s=(cap||(m.flags==='ep'))?(ff+'x'+tf+tr):(tf+tr);
    if(m.flags==='promo')s+='='+'QRBN'[[QUEEN,ROOK,BISHOP,KNIGHT].indexOf(m.promo)];
    return s;
  }
  const L={[KNIGHT]:'N',[BISHOP]:'B',[ROOK]:'R',[QUEEN]:'Q',[KING]:'K'}[type]||'?';
  return L+(cap?'x':'')+tf+tr;
}

/* ── Promotion dialog ── */
function showPromo(mv){
  const dlg=document.getElementById('promo-dlg');
  const cont=document.getElementById('promo-pieces');
  cont.innerHTML='';
  const pieces=turn===WHITE
    ?[[QUEEN,'♛'],[ROOK,'♜'],[BISHOP,'♝'],[KNIGHT,'♞']]
    :[[QUEEN,'♛'],[ROOK,'♜'],[BISHOP,'♝'],[KNIGHT,'♞']];
  pieces.forEach(([t,s])=>{
    const btn=document.createElement('div');
    btn.className='promo-btn piece '+ (turn===WHITE?'white':'black'); btn.textContent=s;
    btn.onclick=()=>{ dlg.classList.remove('on'); mv.promo=t; applyPlayerMove(mv); };
    cont.appendChild(btn);
  });
  dlg.classList.add('on');
}

/* ── Eval bar ── */
function updateEval(score){
  const fill=document.getElementById('eval-fill');
  const lbl=document.getElementById('eval-lbl');
  const desc=document.getElementById('eval-desc');
  const clamped=Math.max(-10,Math.min(10,score/100));
  fill.style.width=(50+clamped/10*50)+'%';
  const d=(score/100).toFixed(1);
  lbl.textContent=score>0?'+'+d:d;
  if(Math.abs(score)<30)desc.textContent='متوازن';
  else if(score>600)desc.textContent='AI يتفوق بشدة';
  else if(score>150)desc.textContent='AI يتفوق';
  else if(score<-600)desc.textContent='أنت تتفوق بشدة!';
  else if(score<-150)desc.textContent='أنت تتفوق';
  else desc.textContent=score>0?'AI أفضل قليلاً':'أنت أفضل قليلاً';
}

/* ── Status bar ── */
function updateStatus(txt){
  document.getElementById('status-txt').textContent=txt;
}

/* ── Thinking indicator ── */
function setThinking(val){
  aiThinking=val;
  const ring=document.getElementById('think-ring');
  const dot=document.getElementById('ai-dot');
  const lbl=document.getElementById('ai-badge-txt');
  if(val){ring.classList.add('on');dot.classList.add('thinking');lbl.textContent='يفكر...';}
  else{ring.classList.remove('on');dot.classList.remove('thinking');lbl.textContent='جاهز للعب';}
}

/* ── Game over modal ── */
function endGame(status){
  gameOver=true; setThinking(false);
  const icon=document.getElementById('m-icon');
  const title=document.getElementById('m-title');
  const sub=document.getElementById('m-sub');
  document.getElementById('m-moves').textContent=Math.ceil(moveDisplay.length/2);

  const svgs = {
    bot: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="11" width="18" height="10" rx="2"/><circle cx="12" cy="5" r="2"/><path d="M12 7v4"/><line x1="8" y1="16" x2="8" y2="16"/><line x1="16" y1="16" x2="16" y2="16"/></svg>',
    trophy: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M6 9H4.5a2.5 2.5 0 0 1 0-5H6"/><path d="M18 9h1.5a2.5 2.5 0 0 0 0-5H18"/><path d="M4 22h16"/><path d="M10 14.66V17c0 1.1-.9 2-2 2H4a2 2 0 0 1-2-2v-2.34c0-.6.3-1.2.7-1.55L10 14.66Z" stroke="none"/><path d="M8 21h8M12 17v4M17 4v8c0 2.8-2.2 5-5 5s-5-2.2-5-5V4"/></svg>',
    handshake: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M8 21h8"/><path d="M12 17v4"/><path d="M22 12a10 10 0 1 1-20 0 10 10 0 0 1 20 0z"/></svg>'
  };

  if(status==='checkmate'){
    if(turn===WHITE){
      icon.innerHTML=svgs.bot; title.textContent='كُش ملك! AI انتصر';
      sub.textContent='الذكاء الاصطناعي هزمك هذه المرة!\nلكن لا تستسلم، حاول مجدداً.';
      scores.ai++; document.getElementById('ai-score').textContent=scores.ai;
      updateStatus('كُش ملك — AI انتصر!');
    } else {
      icon.innerHTML=svgs.trophy; title.textContent='أنت انتصرت!';
      sub.textContent='مذهل! هزمت الذكاء الاصطناعي!\nهذا إنجاز نادر جداً.';
      scores.p++; document.getElementById('p-score').textContent=scores.p;
      updateStatus('كُش ملك — أنت تنتصر!');
    }
  } else if(status==='stalemate'){
    icon.innerHTML=svgs.handshake; title.textContent='تعادل!';
    sub.textContent='تعادل — لا حركات متاحة.';
    updateStatus('تعادل!');
  } else {
    icon.innerHTML=svgs.handshake; title.textContent='تعادل!';
    sub.textContent='تعادل بسبب نقص المواد.';
    updateStatus('تعادل!');
  }
  setTimeout(()=>document.getElementById('overlay').classList.add('on'),300);
}

function closeModal(){ document.getElementById('overlay').classList.remove('on'); }

function changeDiff(){ depth=parseInt(document.getElementById('diff').value); }

/* ── Start ── */
window.addEventListener('load',()=>{ newGame(); });
window.addEventListener('resize',()=>{ renderBoard(); });
