(() => {
  'use strict';

  const files = 'abcdefgh';
  const ranks = '87654321';
  const squares = Array.from({ length: 64 }, (_, i) => i);
  const pieceGlyph = { K: '♔', Q: '♕', k: '♚' };
  const ui = {
    board: document.querySelector('#board'),
    whiteTurn: document.querySelector('#white-turn'), blackTurn: document.querySelector('#black-turn'),
    placeQueen: document.querySelector('#place-queen'), placeBlackKing: document.querySelector('#place-black-king'),
    maxPosition: document.querySelector('#max-position-button'),
    queenPlacementStatus: document.querySelector('#queen-placement-status'), blackPlacementStatus: document.querySelector('#black-placement-status'),
    start: document.querySelector('#start-button'), newPosition: document.querySelector('#new-position-button'),
    validation: document.querySelector('#validation-message'), evaluation: document.querySelector('#evaluation'),
    detail: document.querySelector('#evaluation-detail'), turn: document.querySelector('#turn-label'),
    badge: document.querySelector('#position-badge'), moves: document.querySelector('#moves-list'),
    movesHint: document.querySelector('#moves-hint'), moveCount: document.querySelector('#move-count'),
    undo: document.querySelector('#undo-button'), reset: document.querySelector('#reset-button'),
    setup: document.querySelector('.setup-card'), anchorStage: document.querySelector('#anchor-stage'),
    calcStage: document.querySelector('#calc-stage'), piecesStage: document.querySelector('#pieces-stage'),
    chosenAnchor: document.querySelector('#chosen-anchor-square'),
    boardCaption: document.querySelector('#board-caption'), calcTitle: document.querySelector('#calc-title'),
    calcDetail: document.querySelector('#calc-detail'), sidePanel: document.querySelector('.side-panel'),
    workspace: document.querySelector('.workspace'), movesCard: document.querySelector('.moves-card'),
    mobileMovesToggle: document.querySelector('#mobile-moves-toggle'), boardEvaluation: document.querySelector('#board-evaluation')
  };

  let pos = { fixed: -1, queen: -1, black: -1, turn: 0 };
  let active = false, table = null, history = [], preview = null, maxPosition = null;
  let phase = 'anchor';
  let mobileMovesOpen = false;
  let placementMode = null;
  const tableCache = new Map();

  const name = sq => files[sq % 8] + (8 - Math.floor(sq / 8));
  const inside = (r, c) => r >= 0 && r < 8 && c >= 0 && c < 8;
  const rc = sq => [Math.floor(sq / 8), sq % 8];
  const adjacent = (a, b) => { const [ar, ac] = rc(a), [br, bc] = rc(b); return Math.max(Math.abs(ar-br), Math.abs(ac-bc)) <= 1; };
  const queenAttacks = (q, target, blocker = -1) => {
    const [qr, qc] = rc(q), [tr, tc] = rc(target);
    const dr = tr - qr, dc = tc - qc;
    if (!(dr === 0 || dc === 0 || Math.abs(dr) === Math.abs(dc)) || (dr === 0 && dc === 0)) return false;
    const sr = Math.sign(dr), sc = Math.sign(dc);
    let r = qr + sr, c = qc + sc;
    while (r !== tr || c !== tc) { if (r * 8 + c === blocker) return false; r += sr; c += sc; }
    return true;
  };
  const kingMoves = (k, fixed, q) => {
    const [r,c] = rc(k), result = [];
    for (let dr=-1; dr<=1; dr++) for (let dc=-1; dc<=1; dc++) {
      if (!dr && !dc) continue;
      const nr=r+dr, nc=c+dc; if (!inside(nr,nc)) continue;
      const s=nr*8+nc;
      if (s===fixed || adjacent(s,fixed) || queenAttacks(q,s,fixed)) continue;
      result.push(s);
    }
    return result;
  };
  const queenMoves = (q, black, fixed = -1) => {
    const [r,c]=rc(q), result=[];
    for (const [dr,dc] of [[1,0],[-1,0],[0,1],[0,-1],[1,1],[1,-1],[-1,1],[-1,-1]]) {
      let nr=r+dr,nc=c+dc;
      while(inside(nr,nc)) { const s=nr*8+nc; if(s===black||s===fixed) break; result.push(s); nr+=dr; nc+=dc; }
    }
    return result;
  };
  const id = (q,b,turn) => ((q*64+b)*2+turn);
  const decode = key => { const turn=key%2, pair=(key-turn)/2; return {q:Math.floor(pair/64),b:pair%64,turn}; };
  const isCheck = (q,b,fixed=-1) => queenAttacks(q,b,fixed);

  function validPosition(p) {
    if (p.fixed<0) return 'Сначала выберите поле неподвижного белого короля.';
    if (p.queen<0||p.black<0) return 'Сначала поставьте на доску белого ферзя и чёрного короля.';
    if (new Set([p.fixed,p.queen,p.black]).size !== 3) return 'Каждая фигура должна стоять на отдельном поле.';
    if (adjacent(p.fixed,p.black)) return 'Короли атакуют друг друга. Разместите их не ближе чем через одно поле.';
    if (p.turn === 0 && isCheck(p.queen,p.black,p.fixed)) return 'При ходе белых чёрный король не может находиться под шахом.';
    return '';
  }

  function placementError(piece,square){
    if(square===pos.fixed)return 'На этом поле стоит неподвижный белый король.';
    const other=piece==='Q'?pos.black:pos.queen;
    if(square===other)return 'На этом поле уже стоит другая фигура.';
    if(piece==='k'&&adjacent(pos.fixed,square))return 'Чёрный король не может стоять рядом с неподвижным белым королём.';
    const queen=piece==='Q'?square:pos.queen, black=piece==='k'?square:pos.black;
    if(pos.turn===0&&queen>=0&&black>=0&&isCheck(queen,black,pos.fixed))return 'При ходе белых чёрный король не может быть под шахом.';
    return '';
  }

  function buildTable(fixed) {
    const n=8192, status=new Int8Array(n), dist=new Int16Array(n), childCount=new Uint8Array(n), remaining=new Uint8Array(n), maxDist=new Int16Array(n), reverse=Array.from({length:n},()=>[]), legal=new Uint8Array(n);
    const queue=[], heapPush=entry=>{ queue.push(entry);let i=queue.length-1;while(i){const p=(i-1)>>1;if(queue[p][0]<=entry[0])break;queue[i]=queue[p];i=p;}queue[i]=entry; }, heapPop=()=>{const root=queue[0],last=queue.pop();if(queue.length){let i=0;while(true){let a=i*2+1,b=a+1;if(a>=queue.length)break;let c=b<queue.length&&queue[b][0]<queue[a][0]?b:a;if(queue[c][0]>=last[0])break;queue[i]=queue[c];i=c;}queue[i]=last;}return root;};
    for(const q of squares) for(const b of squares) {
      if(q===b||q===fixed||b===fixed||adjacent(fixed,b)) continue;
      for(let turn=0;turn<2;turn++){
        const u=id(q,b,turn); if(turn===0&&isCheck(q,b,fixed)) continue; legal[u]=1;
        const next=[];
        if(turn===0){for(const nq of queenMoves(q,b,fixed)){const v=id(nq,b,1);next.push(v);}}
        else {for(const nb of kingMoves(b,fixed,q)){if(nb===q){next.push(-1);continue;}const v=id(q,nb,0);next.push(v);}}
        childCount[u]=next.length; remaining[u]=next.length;
        if(turn===1&&!next.length){
          if(isCheck(q,b,fixed)){status[u]=1;dist[u]=0;heapPush([0,u]);}
          else status[u]=2;
        }
        for(const v of next) if(v>=0) reverse[v].push(u);
      }
    }
    // Eliminate states whose only possible continuations are forced wins for White.
    while(queue.length){const [d,v]=heapPop();if(status[v]!==1)continue;
      for(const u of reverse[v]){
        if(status[u])continue;
        const {turn}=decode(u);
        if(turn===0){status[u]=1;dist[u]=d+1;heapPush([d+1,u]);}
        else {remaining[u]--;if(d+1>maxDist[u])maxDist[u]=d+1;if(remaining[u]===0){status[u]=1;dist[u]=maxDist[u];heapPush([dist[u],u]);}}
      }
    }
    return {status,dist,legal};
  }

  function stateMoves(fixed,q,b,turn){
    if(turn===0)return queenMoves(q,b,fixed).map(nq=>({q:nq,b,turn:1,capture:false}));
    return kingMoves(b,fixed,q).map(nb=>({q:nb===q?-1:q,b:nb,turn:0,capture:nb===q}));
  }

  function verifyTable(fixed,t){
    let checked=0;const mismatches=[];
    const report=(q,b,turn,message)=>{if(mismatches.length<12)mismatches.push(`${name(q)} / ${name(b)}, ${turn===0?'ход белых':'ход чёрных'}: ${message}`);};
    for(const q of squares)for(const b of squares){
      const base=q!==b&&q!==fixed&&b!==fixed&&!adjacent(fixed,b);
      for(let turn=0;turn<2;turn++){
        const key=id(q,b,turn),expectedLegal=base&&!(turn===0&&isCheck(q,b,fixed));
        if(Boolean(t.legal[key])!==expectedLegal)report(q,b,turn,`ошибка допустимости состояния (таблица ${Boolean(t.legal[key])}, проверка ${expectedLegal})`);
        if(!expectedLegal)continue;
        checked++;
        const moves=stateMoves(fixed,q,b,turn);
        let expectedWin=false,expectedDist=0;
        if(turn===1&&moves.length===0){
          expectedWin=isCheck(q,b,fixed);expectedDist=0;
        }else if(turn===0){
          const wins=moves.filter(m=>!m.capture&&t.status[id(m.q,m.b,m.turn)]===1);
          if(wins.length){expectedWin=true;expectedDist=Math.min(...wins.map(m=>t.dist[id(m.q,m.b,m.turn)]+1));}
        }else{
          const hasDraw=moves.some(m=>m.capture||t.status[id(m.q,m.b,m.turn)]!==1);
          if(!hasDraw&&moves.length){expectedWin=true;expectedDist=Math.max(...moves.map(m=>t.dist[id(m.q,m.b,m.turn)]+1));}
        }
        const actualWin=t.status[key]===1,actualDist=t.dist[key];
        if(actualWin!==expectedWin)report(q,b,turn,`исход не совпал: таблица ${actualWin?'выигрыш белых':'ничья'}, по ходам ${expectedWin?'выигрыш белых':'ничья'}`);
        else if(actualWin&&actualDist!==expectedDist)report(q,b,turn,`дистанция до мата не совпала: таблица ${actualDist}, по ходам ${expectedDist} полуходов`);
      }
    }
    return {checked,mismatches};
  }

  function findMaxPosition(t){
    let best=null;
    for(let q=0;q<64;q++)for(let b=0;b<64;b++)for(let turn=0;turn<2;turn++){
      const key=id(q,b,turn);
      if(!t.legal[key]||t.status[key]!==1)continue;
      const d=t.dist[key];
      if(!best||d>best.d)best={q,b,turn,d};
    }
    return best;
  }

  function evalState(p) {
    if(!table) return {type:'none',label:'—'};
    if(p.queen<0)return {type:'draw',label:'Ничья',detail:'Ферзь потерян: остались только короли.',moves:[]};
    const k=id(p.queen,p.black,p.turn), moves=legalMoves(p);
    if(p.turn===1 && moves.length===0){
      if(isCheck(p.queen,p.black,p.fixed)) return {type:'mate',label:'Мат',detail:'Чёрные получили мат. Позиция завершена.'};
      return {type:'stalemate',label:'Пат',detail:'Ход чёрных, легальных ходов нет. Задайте новую расстановку или нажмите «Ход назад».',moves};
    }
    if(table.status[k]===1){const d=table.dist[k];return {type:'win',d,label:`Мат в ${d} ${d===1?'полуход':d<5?'полухода':'полуходов'}`,detail:'Белые форсируют мат при оптимальной игре обеих сторон.',moves};}
    return {type:'draw',label:'Ничья',detail:'Белые не могут форсировать мат при оптимальной защите.',moves};
  }

  function legalMoves(p) {
    if(p.turn===0) return queenMoves(p.queen,p.black,p.fixed).map(q=>({q,b:p.black,turn:1,fixed:p.fixed,from:p.queen,to:q,piece:'Q'}));
    return kingMoves(p.black,p.fixed,p.queen).map(b=>({q:b===p.queen?-1:p.queen,b,turn:0,fixed:p.fixed,from:p.black,to:b,piece:'k',capture:b===p.queen}));
  }
  function moveEval(m) {
    if(m.capture)return {kind:1,d:Infinity,text:'Ничья'};
    const after={fixed:m.fixed,queen:m.q,black:m.b,turn:m.turn};
    const k=id(after.queen,after.black,after.turn), ms=legalMoves(after);
    if(after.turn===1&&ms.length===0&&isCheck(after.queen,after.black,after.fixed))return {kind:0,d:1,text:'Мат в 1 полуход'};
    if(m.turn===1&&ms.length===0)return {kind:1,d:Infinity,text:'Пат'};
    if(table.status[k]===1){const d=table.dist[k];return {kind:0,d,text:`Мат в ${d} ${d===1?'полуход':d<5?'полухода':'полуходов'}`};}
    return {kind:1,d:Infinity,text:'Ничья'};
  }
  function compareMoves(a,b){
    const ea=moveEval(a),eb=moveEval(b);
    if(ea.kind!==eb.kind){
      if(pos.turn===0)return ea.kind-eb.kind; // White prefers mate, then draw.
      return eb.kind-ea.kind; // Black prefers draw over being mated.
    }
    if(ea.kind===0)return pos.turn===0?ea.d-eb.d:eb.d-ea.d;
    return 0;
  }

  function renderBoard(selected=null){
    ui.board.innerHTML='';
    for(let i=0;i<64;i++){
      const div=document.createElement('div');div.className=`square ${(Math.floor(i/8)+i%8)%2?'dark':'light'}`;div.setAttribute('role','gridcell');div.setAttribute('aria-label',name(i));
      if(phase==='anchor')div.classList.add('anchor-pick');
      if(phase==='setup'&&placementMode)div.classList.add(placementError(placementMode,i)?'placement-denied':'placement-allowed');
      if(i===pos.fixed)div.classList.add('fixed-square');
      if(selected){if(i===selected.from)div.classList.add('from-square');if(i===selected.to)div.classList.add('to-square');}
      const piece=i===pos.fixed&&pos.fixed>=0?'K':i===pos.queen&&pos.queen>=0?'Q':i===pos.black&&pos.black>=0?'k':null;
      if(piece){const span=document.createElement('span');span.className=`piece ${piece==='k'?'black':'white'}`;span.textContent=pieceGlyph[piece];div.appendChild(span);}
      if(i%8===0){const rank=document.createElement('span');rank.className='coordinate rank';rank.textContent=8-Math.floor(i/8);div.appendChild(rank);}
      if(Math.floor(i/8)===7){const file=document.createElement('span');file.className='coordinate file';file.textContent=files[i%8];div.appendChild(file);}
      if(phase==='anchor')div.addEventListener('click',()=>chooseAnchor(i));
      if(phase==='setup')div.addEventListener('click',()=>placePiece(i));
      ui.board.appendChild(div);
    }
  }
  function renderMoves(result){
    ui.moves.innerHTML='';
    if(!active){ui.moveCount.textContent='—';ui.movesHint.textContent=phase==='anchor'?'Сначала выберите поле неподвижного короля.':phase==='calculating'?'Ретроанализ выполняется до расстановки остальных фигур.':'После начала игры здесь появятся легальные ходы по убыванию оценки.';return;}
    const moves=result.moves||[];ui.moveCount.textContent=String(moves.length);
    if(result.type==='stalemate'){ui.movesHint.textContent='Легальных ходов нет.';return;}
    ui.movesHint.textContent=moves.length?'Выберите ход — доска покажет новую позицию.':'Легальных ходов нет.';
    moves.sort(compareMoves);
    moves.forEach((m,i)=>{
      const li=document.createElement('li');li.className=`move-row${i===0?' best':''}`;
      const number=document.createElement('span');number.className='move-rank';number.textContent=String(i+1).padStart(2,'0');
      const button=document.createElement('button');button.type='button';button.className='move-button move-san';button.textContent=`${m.piece==='Q'?'Ф':'К'}${name(m.from)}–${name(m.to)}`;button.setAttribute('aria-label',`Сделать ход ${button.textContent}`);button.addEventListener('click',()=>play(m));
      const ev=moveEval(m), score=document.createElement('span');score.className='move-eval';score.textContent=ev.text;
      li.append(number,button,score);ui.moves.appendChild(li);
    });
  }
  function render(){
    renderBoard(preview);
    let result;
    if(active)result=evalState(pos);
    else if(phase==='anchor')result={type:'none',label:'Выберите поле',detail:'Короля нужно разместить на пустой доске.'};
    else if(phase==='calculating')result={type:'none',label:'Расчёт таблицы',detail:'Оценки строятся для всех легальных положений ферзя и чёрного короля.'};
    else if(phase==='error')result={type:'mate',label:'Проверка не пройдена',detail:table?.verification?.mismatches?.[0]||'Таблица оценок не прошла проверку согласованности.'};
    else result={type:'none',label:'Расставьте фигуры',detail:table?.verification?`Проверка пройдена: ${table.verification.checked} легальных состояний согласованы с оценками ходов.`:'Таблица готова. Теперь задайте начальную позицию и сторону хода.'};
    ui.turn.textContent=phase==='game'?(pos.turn===0?'Ход белых':'Ход чёрных'):phase==='anchor'?'Выберите поле белого короля':phase==='calculating'?'Ретроанализ позиций':'Начальная расстановка';
    ui.boardCaption.textContent=phase==='anchor'?'ПУСТАЯ ДОСКА':phase==='calculating'?'РАСЧЁТ ТАБЛИЦЫ':phase==='setup'?'РАССТАНОВКА ФИГУР':'ТЕКУЩАЯ ПОЗИЦИЯ';
    ui.badge.textContent=phase==='anchor'?'Шаг 1 из 3':phase==='calculating'?'Расчёт…':phase==='setup'?'Таблица проверена':phase==='error'?'Ошибка проверки':result.type==='stalemate'?'Пат':result.type==='mate'?'Мат':active?'Игра идёт':'Подготовка';ui.badge.className=`position-badge${phase==='setup'||(active&&result.type!=='mate'&&result.type!=='stalemate')?' ready':''}${phase==='error'||result.type==='mate'?' error':''}`;
    ui.evaluation.textContent=result.label;ui.evaluation.className=`evaluation${result.type==='draw'||result.type==='stalemate'?' draw':''}${result.type==='mate'?' mate':''}`;
    ui.boardEvaluation.textContent=active?result.label:'';ui.boardEvaluation.className=`board-evaluation${active?'':' hidden'}${result.type==='draw'||result.type==='stalemate'?' draw':''}${result.type==='mate'?' mate':''}`;
    ui.detail.textContent=result.detail||'';renderMoves(result);
    ui.undo.disabled=history.length===0;
    ui.whiteTurn.classList.toggle('active',pos.turn===0);ui.blackTurn.classList.toggle('active',pos.turn===1);
    ui.anchorStage.classList.toggle('hidden',phase!=='anchor');ui.calcStage.classList.toggle('hidden',phase!=='calculating');ui.piecesStage.classList.toggle('hidden',phase!=='setup'&&phase!=='game');
    ui.start.classList.toggle('hidden',phase!=='setup');ui.newPosition.classList.toggle('hidden',phase!=='game');
    ui.whiteTurn.disabled=phase==='game'||(phase==='setup'&&pos.queen>=0&&pos.black>=0&&isCheck(pos.queen,pos.black,pos.fixed));ui.blackTurn.disabled=phase==='game';
    ui.start.disabled=phase==='setup'&&(Boolean(validPosition(pos))||Boolean(placementMode));
    ui.maxPosition.disabled=!maxPosition;ui.maxPosition.classList.toggle('hidden',phase!=='setup');
    ui.placeQueen.disabled=phase==='game';ui.placeBlackKing.disabled=phase==='game';
    ui.placeQueen.classList.toggle('selected',placementMode==='Q');ui.placeBlackKing.classList.toggle('selected',placementMode==='k');
    ui.placeQueen.setAttribute('aria-pressed',String(placementMode==='Q'));ui.placeBlackKing.setAttribute('aria-pressed',String(placementMode==='k'));
    ui.queenPlacementStatus.textContent=pos.queen>=0?`Поставлен на ${name(pos.queen)}`:'Выбрать и поставить';
    ui.blackPlacementStatus.textContent=pos.black>=0?`Поставлен на ${name(pos.black)}`:'Выбрать и поставить';
    ui.chosenAnchor.textContent=pos.fixed>=0?name(pos.fixed):'—';
    ui.sidePanel.classList.toggle('playing',active);ui.workspace.classList.toggle('playing',active);
    ui.movesCard.classList.toggle('mobile-open',active&&mobileMovesOpen);
    ui.mobileMovesToggle.setAttribute('aria-expanded',String(active&&mobileMovesOpen));
    ui.mobileMovesToggle.textContent=mobileMovesOpen?'Скрыть ходы ⌄':'Открыть ходы ⌃';
    syncPlacementCursor();
  }
  function chooseAnchor(square){
    if(phase!=='anchor')return;
    pos={fixed:square,queen:-1,black:-1,turn:0};phase='calculating';active=false;table=null;preview=null;placementMode=null;ui.validation.textContent='';
    render();
    setTimeout(()=>{
      table=tableCache.get(pos.fixed);
      if(!table)table=buildTable(pos.fixed);
      if(!table.verification){
        ui.calcTitle.textContent='Проверяю оценки по всем ходам';
        ui.calcDetail.textContent='Для каждого легального состояния сравниваю оценку с лучшим результатом из доступных ходов.';
        render();
        setTimeout(()=>finishTableCheck(),20);
      }else finishTableCheck();
    },30);
  }
  function finishTableCheck(){
    if(!table.verification)table.verification=verifyTable(pos.fixed,table);
    tableCache.set(pos.fixed,table);maxPosition=findMaxPosition(table);
    if(table.verification.mismatches.length){phase='error';active=false;render();return;}
    pos.queen=-1;pos.black=-1;placementMode=null;phase='setup';ui.calcTitle.textContent='Таблица рассчитана и проверена';
    ui.calcDetail.textContent=`Проверены ${table.verification.checked} легальных состояний: оценки согласованы с лучшими ходами.`;
    render();
  }
  function setPlacementMode(piece){
    if(phase!=='setup')return;
    placementMode=placementMode===piece?null:piece;ui.validation.textContent='';ui.validation.classList.remove('success');
    render();
  }
  function syncPlacementCursor(){
    document.body.classList.toggle('placing-fixed-king',phase==='anchor');
    document.body.classList.toggle('placing-queen',placementMode==='Q');
    document.body.classList.toggle('placing-black-king',placementMode==='k');
  }
  function placePiece(square){
    if(phase!=='setup'||!placementMode)return;
    const error=placementError(placementMode,square);
    if(error){ui.validation.textContent=error;ui.validation.classList.remove('success');return;}
    if(placementMode==='Q')pos.queen=square;else pos.black=square;
    placementMode=null;ui.validation.textContent='';ui.validation.classList.remove('success');render();
  }
  function placeMaxPosition(){
    if(phase!=='setup'||!maxPosition)return;
    pos={fixed:pos.fixed,queen:maxPosition.q,black:maxPosition.b,turn:maxPosition.turn};
    placementMode=null;
    const ending=maxPosition.d===1?'полуход':maxPosition.d<5?'полухода':'полуходов';
    ui.validation.textContent=`Позиция с максимальной оценкой: мат в ${maxPosition.d} ${ending}.`;
    ui.validation.classList.add('success');
    render();
  }
  function keepBoardVisible(){if(window.matchMedia('(max-width: 720px)').matches)window.scrollTo(0,0);}
  function start(){ui.validation.textContent=validPosition(pos);ui.validation.classList.remove('success');if(ui.validation.textContent){ui.badge.textContent='Нужно исправить';ui.badge.className='position-badge error';return;}ui.validation.textContent='';placementMode=null;active=true;phase='game';history=[];render();keepBoardVisible();}
  function play(move){history.push({...pos});pos={fixed:pos.fixed,queen:move.q,black:move.b,turn:move.turn};preview=null;mobileMovesOpen=false;render();keepBoardVisible();}
  function undo(){if(!history.length)return;pos=history.pop();preview=null;mobileMovesOpen=false;render();keepBoardVisible();}
  function chooseAnotherAnchor(){active=false;phase='anchor';table=null;history=[];preview=null;mobileMovesOpen=false;placementMode=null;pos={fixed:-1,queen:-1,black:-1,turn:0};ui.validation.textContent='';render();}
  function reset(){chooseAnotherAnchor();}

  ui.placeQueen.addEventListener('click',()=>setPlacementMode('Q'));
  ui.placeBlackKing.addEventListener('click',()=>setPlacementMode('k'));
  ui.maxPosition.addEventListener('click',placeMaxPosition);
  ui.whiteTurn.addEventListener('click',()=>{if(phase==='setup'&&!ui.whiteTurn.disabled){pos.turn=0;placementMode=null;ui.validation.textContent='';ui.validation.classList.remove('success');render();}});
  ui.blackTurn.addEventListener('click',()=>{if(phase==='setup'){pos.turn=1;placementMode=null;ui.validation.textContent='';ui.validation.classList.remove('success');render();}});
  ui.start.addEventListener('click',start);ui.newPosition.addEventListener('click',()=>{active=false;phase='setup';history=[];preview=null;mobileMovesOpen=false;placementMode=null;ui.validation.textContent='';render();});ui.undo.addEventListener('click',undo);ui.mobileMovesToggle.addEventListener('click',()=>{mobileMovesOpen=!mobileMovesOpen;render();});ui.reset.addEventListener('click',reset);
  render();
})();
