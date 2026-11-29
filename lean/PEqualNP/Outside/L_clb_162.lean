import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_162_aux

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
abbrev Signal := BitVec 16
def src : List Signal := [15,240,3840,61440,4369,8738,17476,34952]
def posWord : Signal := 855
def negWord : Signal := 64680
def mix (op : Bool) (a b : Signal) := if op then a ||| b else a &&& b
def useful (a : Signal) : Prop := a ≠ 0 ∧ a ≠ BitVec.allOnes 16
theorem onesRA (a : Signal) : a &&& 65535 = a := BitVec.and_allOnes
theorem onesLA (a : Signal) : 65535 &&& a = a := BitVec.allOnes_and
theorem onesRO (a : Signal) : a ||| 65535 = 65535 := BitVec.or_allOnes
theorem onesLO (a : Signal) : 65535 ||| a = 65535 := BitVec.allOnes_or

inductive Plan : Finset Signal → Nat → Prop
  | done : Plan {posWord,negWord} 0
  | step {S : Finset Signal} {k : Nat} (op : Bool) (a b : Signal)
      (okA : useful a) (okB : useful b) (used : mix op a b ∈ S)
      (freshA : mix op a b ≠ a) (freshB : mix op a b ≠ b) (tail : Plan S k) :
      Plan (insert a (insert b (S.erase (mix op a b)))) (k+1)

theorem planUseful {S : Finset Signal} {k : Nat} (h : Plan S k) : ∀ a ∈ S, useful a := by
  induction h with
  | done =>
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl <;> unfold useful <;> decide
  | step op a b ua ub used fa fb tail ih =>
    intro x hx
    simp only [mem_insert,mem_erase] at hx
    rcases hx with rfl | rfl | ⟨_,hx⟩
    · exact ua
    · exact ub
    · exact ih _ hx

theorem planSize {S : Finset Signal} {k : Nat} (h : Plan S k) : S.card ≤ k+2 := by
  induction h with
  | done => decide
  | step op a b ua ub used fa fb tail ih =>
    rename_i S k
    have h1 := card_insert_le a (insert b (S.erase (mix op a b)))
    have h2 := card_insert_le b (S.erase (mix op a b))
    have h3 := card_erase_add_one used
    omega

def gateWord (g : Gate) (w : List Signal) : Signal :=
  let vals := g.inputs.map (fun i => w.getD i 0)
  match vals with
  | [] => match g.op with | .and => BitVec.allOnes 16 | _ => 0
  | [a] => a
  | a::b::_ => mix (match g.op with | .or => true | _ => false) a b
def advance (w : List Signal) (g : Gate) := w ++ [gateWord g w]
def gated (g : Gate) := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
theorem lookupMem (w : List Signal) (i : Nat) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases hi : i < w.length
  · right; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem ..
  · left; exact List.getD_eq_default _ _ (by omega)

theorem newGate (w : List Signal) (g : Gate) (hg : gated g) (nz : useful (gateWord g w))
    (fresh : gateWord g w ∉ w) :
    ∃ op a b, a ∈ w ∧ b ∈ w ∧ useful a ∧ useful b ∧
      gateWord g w = mix op a b ∧ gateWord g w ≠ a ∧ gateWord g w ≠ b := by
  rcases g with ⟨kind,args⟩
  obtain ⟨op,len⟩ := hg
  change args.length ≤ 2 at len
  change kind = .and ∨ kind = .or at op
  cases args with
  | nil =>
    rcases op with rfl | rfl <;> simp [gateWord,useful] at nz
  | cons i rest =>
    cases rest with
    | nil =>
      have h := lookupMem w i
      change useful (w.getD i 0) at nz
      change w.getD i 0 ∉ w at fresh
      exact (nz.1 (h.resolve_right fresh)).elim
    | cons j rest =>
      have rem : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
      subst rest
      let a := w.getD i 0; let b := w.getD j 0
      let tag := match kind with | .or => true | _ => false
      have value : gateWord ⟨kind,[i,j]⟩ w = mix tag a b := rfl
      have ma : a ∈ w := by
        rcases lookupMem w i with h | h
        · change a = 0 at h
          rcases op with rfl | rfl <;> simp [mix,tag,h] at value <;> rw [value] at nz fresh
          · exact (nz.1 rfl).elim
          · rcases lookupMem w j with e | e
            · exact (nz.1 e).elim
            · exact (fresh e).elim
        · exact h
      have mb : b ∈ w := by
        rcases lookupMem w j with h | h
        · change b = 0 at h
          rcases op with rfl | rfl <;> simp [mix,tag,h] at value <;> rw [value] at nz fresh
          · exact (nz.1 rfl).elim
          · exact (fresh ma).elim
        · exact h
      have neA : gateWord ⟨kind,[i,j]⟩ w ≠ a := fun eq => fresh (eq ▸ ma)
      have neB : gateWord ⟨kind,[i,j]⟩ w ≠ b := fun eq => fresh (eq ▸ mb)
      have ua : useful a := by
        constructor
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact nz.1 (value.trans BitVec.zero_and)
          · exact neB (value.trans BitVec.zero_or)
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact neB (value.trans BitVec.allOnes_and)
          · exact nz.2 (value.trans BitVec.allOnes_or)
      have ub : useful b := by
        constructor
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact nz.1 (value.trans BitVec.and_zero)
          · exact neA (value.trans BitVec.or_zero)
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact neA (value.trans BitVec.and_allOnes)
          · exact nz.2 (value.trans BitVec.or_allOnes)
      exact ⟨tag,a,b,ma,mb,ua,ub,value,neA,neB⟩

theorem extractPlan (gs : List Gate) (w : List Signal) (mono : ∀ g ∈ gs, gated g)
    (outputs : posWord ∈ gs.foldl advance w ∧ negWord ∈ gs.foldl advance w) :
    ∃ S k, Plan S k ∧ S ⊆ w.toFinset ∧ k ≤ gs.length := by
  induction gs generalizing w with
  | nil =>
    exact ⟨_,0,Plan.done,by simpa [Finset.insert_subset_iff,Finset.singleton_subset_iff] using outputs,by simp⟩
  | cons g gs ih =>
    obtain ⟨S,k,h,Ssub,sz⟩ := ih (advance w g) (fun x hx => mono x (List.mem_cons_of_mem _ hx)) outputs
    have incl (x) (hx : x ∈ S) : x ∈ w ∨ x = gateWord g w := by simpa [advance,or_comm] using Ssub hx
    by_cases sub : S ⊆ w.toFinset
    · exact ⟨S,k,h,sub,by simp; omega⟩
    · obtain ⟨x,hx,out⟩ := not_subset.mp sub
      have eq : x = gateWord g w := (incl x hx).resolve_left (by simpa using out)
      subst x
      obtain ⟨op,a,b,ma,mb,ua,ub,val,fa,fb⟩ :=
        newGate w g (mono _ (by simp)) (planUseful h _ hx) (by simpa using out)
      refine ⟨_,k+1,Plan.step op a b ua ub (val ▸ hx) (val ▸ fa) (val ▸ fb) h,?_,by simp; omega⟩
      intro x xx
      simp only [mem_insert,mem_erase] at xx
      rcases xx with rfl | rfl | ⟨ne,mem⟩
      · simpa using ma
      · simpa using mb
      · exact List.mem_toFinset.mpr ((incl x mem).resolve_right (by simpa [val] using ne))

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def atRow (i : Fin 16) (w : Signal) := w.getLsbD i.val
theorem srcRows : ∀ u v : Fin 4, src.map (atRow ⟨4*u.val+v.val,by omega⟩) = oneEach u v := by decide
theorem mapGet (ws : List Signal) (j : Nat) (i : Fin 16) :
    (ws.map (atRow i)).getD j false = atRow i (ws.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[j]? <;> simp [atRow]
theorem advanceRow (w : List Signal) (i : Fin 16) (g : Gate) (hg : gated g) :
    atRow i (gateWord g w) =
      g.op.eval (g.inputs.map fun j => (w.map (atRow i)).getD j false) := by
  obtain ⟨op,len⟩ := hg
  rcases g with ⟨op',args⟩
  change op' = .and ∨ op' = .or at op
  change args.length ≤ 2 at len
  have ones : ∀ r : Fin 16, atRow r (BitVec.allOnes 16) = true := by decide
  have z : atRow i 0 = false := by simp [atRow]
  have aa (a b : Signal) : atRow i (a &&& b) = (atRow i a && atRow i b) := BitVec.getLsbD_and
  have oo (a b : Signal) : atRow i (a ||| b) = (atRow i a || atRow i b) := BitVec.getLsbD_or
  cases args with
  | nil => rcases op with rfl | rfl
           · exact ones i
           · exact z
  | cons a rest =>
    cases rest with
    | nil => rcases op with rfl | rfl <;> simp only [List.map_cons,List.map_nil,mapGet] <;> simp [gateWord,GateOp.eval]
    | cons b rest =>
      have e : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
      subst rest
      rcases op with rfl | rfl <;> simp only [List.map_cons,List.map_nil,mapGet] <;> simp [gateWord,GateOp.eval,mix,aa,oo]

def evalStep (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (fun j => w.getD j false))]
theorem foldRow (gs : List Gate) (w : List Signal) (i : Fin 16) (h : ∀ g ∈ gs, gated g) :
    (gs.foldl advance w).map (atRow i) = gs.foldl evalStep (w.map (atRow i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih _ (fun a ha => h _ (List.mem_cons_of_mem _ ha))]
    simp [advance,evalStep,advanceRow w i g (h _ (by simp))]
theorem monoGated (C : Circuit) (h : Monotone2 C) : ∀ g ∈ C.gates, gated g := by
  intro g hg; obtain ⟨op,len⟩ := h _ hg
  exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using op,len⟩
theorem evalWord (C : Circuit) (mono : Monotone2 C) (u v : Fin 4) :
    atRow ⟨4*u.val+v.val,by omega⟩ ((C.gates.foldl advance src).getD C.output 0) =
    C.eval (oneEach u v) := by
  rw [← mapGet,foldRow _ _ _ (monoGated _ mono),srcRows]
  rfl
theorem allRows (w z : Signal) (same : ∀ u v : Fin 4,
    atRow ⟨4*u.val+v.val,by omega⟩ w = atRow ⟨4*u.val+v.val,by omega⟩ z) : w=z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := same ⟨i/4,by omega⟩ ⟨i%4,by omega⟩
  simpa [atRow,show 4*(i/4)+i%4=i by omega] using h
theorem posTable : ∀ u v : Fin 4, atRow ⟨4*u.val+v.val,by omega⟩ posWord = (855 : Nat).testBit (4*u.val+v.val) := by decide
theorem negTable : ∀ u v : Fin 4, atRow ⟨4*u.val+v.val,by omega⟩ negWord = !(855 : Nat).testBit (4*u.val+v.val) := by decide

theorem extractCircuit (C : Circuit) (mono : Monotone2 C) (j : Nat)
    (hpos : Represents (fun u v : Fin 4 => (855 : Nat).testBit (4*u.val+v.val)) C)
    (hneg : Represents (fun u v : Fin 4 => !(855 : Nat).testBit (4*u.val+v.val)) {C with output:=j}) :
    ∃ S k, Plan S k ∧ S ⊆ src.toFinset ∧ k ≤ C.size := by
  have p : (C.gates.foldl advance src).getD C.output 0 = posWord := by
    exact allRows _ _ fun u v => (evalWord C mono u v).trans ((hpos u v).trans (posTable u v).symm)
  have n : (C.gates.foldl advance src).getD j 0 = negWord := by
    exact allRows _ _ fun u v => (evalWord {C with output:=j} mono u v).trans ((hneg u v).trans (negTable u v).symm)
  apply extractPlan C.gates src (monoGated C mono)
  constructor
  · have := lookupMem (C.gates.foldl advance src) C.output
    rw [p] at this; exact this.resolve_left (by decide)
  · have := lookupMem (C.gates.foldl advance src) j
    rw [n] at this; exact this.resolve_left (by decide)

open Finset
abbrev Edge := Fin 16 × Fin 16
def cuts (w : Signal) (e : Edge) : Prop := w.getLsbD e.1.val = true ∧ w.getLsbD e.2.val = false
def cross (e : Edge) : Prop := posWord.getLsbD e.1.val ≠ posWord.getLsbD e.2.val
def priv (S : Finset Signal) (w : Signal) (e : Edge) : Prop :=
  cross e ∧ cuts w e ∧ ∀ y ∈ S, cuts y e → y=w
def mixed (S : Finset Signal) (w : Signal) : Prop :=
  (∃ e, priv S w e ∧ posWord.getLsbD e.1.val = true) ∧
  (∃ e, priv S w e ∧ posWord.getLsbD e.1.val = false)
def conflict (S : Finset Signal) (x y : Signal) : Prop :=
  ∃ e f, priv S x e ∧ priv S y f ∧ (e.1=f.2 ∨ f.1=e.2)
theorem complementBits : ∀ i : Fin 16, negWord.getLsbD i.val = !(posWord.getLsbD i.val) := by decide
theorem mixCuts (op : Bool) (a b : Signal) (e : Edge) (hc : cuts (mix op a b) e) :
    cuts a e ∨ cuts b e := by
  cases op <;> unfold cuts at * <;> simp [mix] at hc <;> grind
theorem planCovers {S : Finset Signal} {k : Nat} (h : Plan S k) (e : Edge) (ne : cross e) :
    ∃ x ∈ S, cuts x e := by
  induction h with
  | done =>
    unfold cross at ne
    by_cases ha : posWord.getLsbD e.1.val = true
    · have hb : posWord.getLsbD e.2.val = false := by cases h : posWord.getLsbD e.2.val <;> simp_all
      exact ⟨posWord,by simp,ha,hb⟩
    · have aa := Bool.eq_false_iff.mpr ha
      have bb : posWord.getLsbD e.2.val = true := by cases h : posWord.getLsbD e.2.val <;> simp_all
      exact ⟨negWord,by simp,by rw [complementBits,aa]; rfl,by rw [complementBits,bb]; rfl⟩
  | step op a b ua ub used fa fb tail ih =>
    obtain ⟨x,hx,c⟩ := ih
    by_cases same : x=mix op a b
    · rw [same] at c
      rcases mixCuts op a b e c with ca | cb
      · exact ⟨a,by simp,ca⟩
      · exact ⟨b,by simp,cb⟩
    · exact ⟨x,by simp [hx,same],c⟩

def witnessEdges : List Edge := [(0,12),(4,12),(8,12),(12,0),(0,3),(1,3),(2,3),(3,0)]
theorem sourceCert : src.all (fun x => witnessEdges.any (fun e =>
    (posWord.getLsbD e.1.val != posWord.getLsbD e.2.val) &&
      src.all (fun z => !(z.getLsbD e.1.val) || z.getLsbD e.2.val || z == x))) = true := by decide
theorem sourceNeeded (x : Signal) (hx : x ∈ src) : ∃ i j : Fin 16, posWord.getLsbD i.val ≠ posWord.getLsbD j.val ∧
    ∀ z ∈ src, z.getLsbD i.val = true → z.getLsbD j.val = false → z=x := by
  obtain ⟨e,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp sourceCert x hx)
  obtain ⟨ne,rest⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨e.1,e.2,by simpa using ne,?_⟩
  intro z hz hi lo
  have valid := List.all_eq_true.mp rest z hz
  rw [hi,lo] at valid
  simpa using valid
theorem fullSource {S : Finset Signal} {k : Nat} (h : Plan S k) (sub : S ⊆ src.toFinset) :
    S=src.toFinset := by
  apply Subset.antisymm sub
  intro x hx
  obtain ⟨i,j,ne,un⟩ := sourceNeeded x (List.mem_toFinset.mp hx)
  obtain ⟨z,hz,up,dn⟩ := planCovers h (i,j) ne
  exact un z (List.mem_toFinset.mp (sub hz)) up dn ▸ hz

theorem impossibleSame {w : Signal} {e f : Edge} (a : cuts w e) (b : cuts w f)
    (bad : e.1=f.2 ∨ f.1=e.2) : False := by
  obtain ⟨ea,eb⟩ := a; obtain ⟨fa,fb⟩ := b
  rcases bad with eq | eq
  · rw [eq,fb] at ea; contradiction
  · rw [eq,eb] at fa; contradiction

theorem privateBound {S : Finset Signal} {k : Nat} (h : Plan S k) (B : Finset Signal)
    (sub : B ⊆ S) (mx : ∀ x ∈ B, mixed S x)
    (inc : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → conflict S x y) : S.card+B.card ≤ k+2 := by
  induction h generalizing B with
  | done =>
    have empty : B=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨⟨e,pe,ep⟩,⟨f,pf,fn⟩⟩ := mx x hx
      have mm := sub hx
      simp only [mem_insert,mem_singleton] at mm
      rcases mm with rfl | rfl
      · have hh := pf.2.1.1; rw [fn] at hh; contradiction
      · have hh := pe.2.1.1; rw [complementBits,ep] at hh; contradiction
    rw [empty]; decide
  | step op a b ua ub used fa fb tail ih =>
    classical
    rename_i T t
    let w := mix op a b
    let P := insert a (insert b (T.erase w))
    let K := ({a,b} : Finset Signal) ∩ T
    let G := B \ K
    let dest (x : Signal) := if x ∈ T then x else w
    have inT (x) : dest x ∈ T := by by_cases e : x ∈ T <;> simp [dest,e,w,used]
    have inP (x) (hx : x ∈ T) (ne : x ≠ w) : x ∈ P := by simp [P,hx,ne]
    have keep (v) (hv : v ∈ G) (inV : v ∈ T) : v ≠ a ∧ v ≠ b := by
      have no := (mem_sdiff.mp hv).2
      simp [K,inV] at no; exact no
    have transfer (v) (hv : v ∈ G) (e : Edge) (hp : priv P v e) :
        priv T (dest v) e := by
      obtain ⟨X,old,uniq⟩ := hp
      have who (z) (hz : z ∈ T) (cut : cuts z e) : z=dest v := by
        by_cases eq : z=w
        · have cw : cuts w e := eq ▸ cut
          rcases mixCuts op a b e cw with ca | cb
          · have same := uniq a (by simp [P]) ca
            have absent : v ∉ T := fun h => (keep v hv h).1 same.symm
            simpa [dest,absent] using eq
          · have same := uniq b (by simp [P]) cb
            have absent : v ∉ T := fun h => (keep v hv h).2 same.symm
            simpa [dest,absent] using eq
        · have same := uniq z (inP z hz eq) cut
          subst z; simp [dest,hz]
      obtain ⟨z,hz,cz⟩ := planCovers tail e X
      exact ⟨X,who z hz cz ▸ cz,who⟩
    have comp (x) (hx : x ∈ G) (y) (hy : y ∈ G) (ne : x ≠ y) : conflict T (dest x) (dest y) := by
      obtain ⟨e,f,p,q,opp⟩ := inc x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 ne
      exact ⟨e,f,transfer x hx e p,transfer y hy f q,opp⟩
    have inj : Set.InjOn dest (G : Set Signal) := by
      intro x hx y hy eq
      by_contra ne
      obtain ⟨e,f,p,q,opp⟩ := comp x hx y hy ne
      exact impossibleSame (eq ▸ p.2.1) q.2.1 opp
    have hl := ih (G.image dest) (by
      intro z hz; obtain ⟨x,_,rfl⟩ := mem_image.mp hz; exact inT x) (by
      intro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨⟨e,pe,ep⟩,⟨f,pf,fn⟩⟩ := mx x (mem_sdiff.mp hx).1
      exact ⟨⟨e,transfer x hx e pe,ep⟩,⟨f,transfer x hx f pf,fn⟩⟩) (by
      intro x hx y hy ne
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx; obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact comp v hv z hz (fun eq => ne (congrArg dest eq)))
    rw [card_image_iff.mpr inj] at hl
    have sum := card_sdiff_add_card_inter B K
    have cap := card_le_card (inter_subset_right : B ∩ K ⊆ K)
    have setEq : P = ({a,b} : Finset Signal) ∪ (T.erase w) := by ext x; simp [P,or_assoc]
    have intEq : ({a,b} : Finset Signal) ∩ T.erase w = K := by
      ext x
      simp only [K,mem_inter,mem_insert,mem_singleton,mem_erase]
      have na : a ≠ w := fa.symm
      have nb : b ≠ w := fb.symm
      grind
    have balance := card_union_add_card_inter ({a,b} : Finset Signal) (T.erase w)
    rw [←setEq,intEq] at balance
    have two := card_insert_le a ({b} : Finset Signal)
    rw [card_singleton] at two
    have erased := card_erase_add_one used
    change P.card+B.card ≤ t+1+2
    change T.card+(B \ K).card ≤ t+2 at hl
    change (T.erase w).card+1=T.card at erased
    omega

abbrev Grid := BitVec 256
def loc (e : Edge) : Nat := 16*e.1.val+e.2.val
def lit (g : Grid) (e : Edge) := g.getLsbD (loc e)
theorem locLt (e : Edge) : loc e < 256 := by unfold loc; omega
def flip (e : Edge) : Edge := (e.2,e.1)
structure Tile where
  val : Signal
  row : Grid
  col : Grid
deriving DecidableEq
def soundTile (s : Tile) : Prop := ∀ e : Edge,
    lit s.row e = s.val.getLsbD e.1.val ∧ lit s.col e = s.val.getLsbD e.2.val
def gateTile (op : Bool) (a b : Tile) : Tile :=
  if op then ⟨a.val ||| b.val,a.row ||| b.row,a.col ||| b.col⟩
  else ⟨a.val &&& b.val,a.row &&& b.row,a.col &&& b.col⟩
theorem tileVal (op : Bool) (a b : Tile) : (gateTile op a b).val=mix op a.val b.val := by cases op <;> rfl
theorem tileGateSound (op : Bool) {a b : Tile} (ha : soundTile a) (hb : soundTile b) :
    soundTile (gateTile op a b) := by
  intro e; obtain ⟨ar,ac⟩ := ha e; obtain ⟨br,bc⟩ := hb e
  unfold lit at *
  cases op <;> simp [gateTile,BitVec.getLsbD_or,BitVec.getLsbD_and,ar,br,ac,bc]
def cellHigh (x : Tile) := x.row &&& ~~~x.col
def cellLow (x : Tile) := x.col &&& ~~~x.row
theorem cellSpec {s : Tile} (h : soundTile s) (e : Edge) :
    (lit (cellHigh s) e = true ↔ cuts s.val e) ∧
    (lit (cellLow s) e = true ↔ cuts s.val (flip e)) := by
  obtain ⟨a,b⟩ := h e
  change s.row.getLsbD (loc e) = _ at a
  change s.col.getLsbD (loc e) = _ at b
  simp only [lit,cellHigh,cellLow,BitVec.getLsbD_and,BitVec.getLsbD_not,locLt,decide_true,a,b]
  simp only [cuts,flip]
  cases s.val.getLsbD e.1.val <;> cases s.val.getLsbD e.2.val <;> decide

def targetTile : Tile := ⟨855,
  0x000000000000000000000000ffffffff0000ffff0000ffff0000ffffffffffff,
  0x0357035703570357035703570357035703570357035703570357035703570357⟩
theorem targetValid : soundTile targetTile := by unfold soundTile; decide +kernel
def directions : Grid := targetTile.row ^^^ targetTile.col
theorem directionSpec (e : Edge) : lit directions e = true ↔ cross e := by
  obtain ⟨a,b⟩ := targetValid e
  change targetTile.row.getLsbD (loc e) = _ at a
  change targetTile.col.getLsbD (loc e) = _ at b
  simp only [directions,lit,BitVec.getLsbD_xor,a,b]
  change (xor (posWord.getLsbD e.1.val) (posWord.getLsbD e.2.val)) = true ↔ _
  unfold cross; cases posWord.getLsbD e.1.val <;> cases posWord.getLsbD e.2.val <;> decide
theorem crossFlip (e : Edge) : cross (flip e) ↔ cross e := ne_comm
theorem gridNonzero {g : Grid} (h : g ≠ 0) : ∃ i, i < 256 ∧ g.getLsbD i = true := by
  by_contra! bad
  apply h
  exact BitVec.eq_of_getLsbD_eq fun i hi => by simpa using bad i hi

def widen : Nat → Grid → Grid
  | 0,g => g
  | n+1,g => let w := widen n g; w ||| (w >>> (2^n : Nat))
theorem wideWitness (n : Nat) (g : Grid) (i : Nat) (h : (widen n g).getLsbD i = true) :
    ∃ j < 2^n, g.getLsbD (i+j) = true := by
  induction n generalizing i with
  | zero => exact ⟨0,by decide,by simpa [widen] using h⟩
  | succ n ih =>
    simp only [widen,BitVec.getLsbD_or,BitVec.getLsbD_ushiftRight,Bool.or_eq_true] at h
    rw [pow_succ]
    rcases h with h | h
    · obtain ⟨j,hj,bit⟩ := ih i h; exact ⟨j,by omega,bit⟩
    · obtain ⟨j,hj,bit⟩ := ih _ h
      exact ⟨2^n+j,by omega,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using bit⟩
def colZero : Grid := 0x0001000100010001000100010001000100010001000100010001000100010001
theorem colZeroSpec : ∀ i : Fin 256, colZero.getLsbD i.val = true → i.val % 16=0 := by decide +kernel
def project (g : Grid) := colZero &&& widen 4 g
theorem projectSpec (g : Grid) (i : Nat) (hi : i<256) (h : (project g).getLsbD i = true) :
    ∃ e : Edge, e.1.val=i/16 ∧ lit g e=true := by
  obtain ⟨base,wide⟩ := Bool.and_eq_true_iff.mp (show (colZero.getLsbD i && (widen 4 g).getLsbD i)=true from by
    simpa only [project,BitVec.getLsbD_and] using h)
  have aligned := colZeroSpec ⟨i,hi⟩ base
  change i%16=0 at aligned
  obtain ⟨j,hj,bit⟩ := wideWitness 4 g i wide
  have lt : j<16 := hj
  refine ⟨(⟨i/16,by omega⟩,⟨j,lt⟩),rfl,?_⟩
  change g.getLsbD (16*(i/16)+j) = true
  rwa [show 16*(i/16)=i by omega]

open Finset
def frontier (xs : List Tile) := (xs.map Tile.val).toFinset
def correct (xs : List Tile) := ∀ x ∈ xs, soundTile x
def masks (f : Tile → Grid) : List Tile → Grid × Grid
  | [] => (0,0)
  | a::xs => let p := masks f xs; (f a ||| p.1, p.2 ||| (f a &&& p.1))
theorem inUnion (f : Tile → Grid) {a : Tile} {xs : List Tile} (h : a ∈ xs) (i : Nat)
    (litA : (f a).getLsbD i = true) : (masks f xs).1.getLsbD i = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · simp only [masks,BitVec.getLsbD_or,litA,Bool.true_or]
    · simp only [masks,BitVec.getLsbD_or,ih ht,Bool.or_true]
theorem inTwice (f : Tile → Grid) {a b : Tile} {xs : List Tile} (ha : a ∈ xs) (hb : b ∈ xs)
    (ne : a≠b) (i : Nat) (A : (f a).getLsbD i=true) (B : (f b).getLsbD i=true) :
    (masks f xs).2.getLsbD i=true := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [masks,BitVec.getLsbD_or,BitVec.getLsbD_and,Bool.or_eq_true,Bool.and_eq_true]
    rcases List.mem_cons.mp ha with rfl | haTail
    · exact Or.inr ⟨A,inUnion f ((List.mem_cons.mp hb).resolve_left ne.symm) i B⟩
    · rcases List.mem_cons.mp hb with rfl | hbTail
      · exact Or.inr ⟨B,inUnion f haTail i A⟩
      · exact Or.inl (ih haTail hbTail)
theorem allCovered (xs : List Tile) (ok : correct xs) {k : Nat} (plan : Plan (frontier xs) k) :
    directions &&& (masks cellHigh xs).1 = directions := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h : directions.getLsbD i = true
  · let e : Edge := (⟨i/16,by omega⟩,⟨i%16,by omega⟩)
    have locEq : loc e=i := by dsimp [loc,e]; omega
    have cr := (directionSpec e).mp (by simpa only [lit,locEq] using h)
    obtain ⟨z,hz,cz⟩ := planCovers plan e cr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    have c := (cellSpec (ok a ha) e).1.mpr cz
    exact h ▸ (by simpa only [Bool.true_and] using inUnion cellHigh ha i (by simpa only [lit,locEq] using c))
  · cases eq : directions.getLsbD i <;> simp_all

def pickMask (f : Tile → Grid) (many : Grid) (a : Tile) := (directions &&& f a) &&& ~~~many
theorem picked (xs : List Tile) (ok : correct xs) (a : Tile) (ha : a∈xs) (e : Edge)
    (f : Tile → Grid) (edge : Edge) (cr : cross e → cross edge)
    (it : ∀ x ∈ xs, lit (f x) e = true ↔ cuts x.val edge)
    (bit : lit (pickMask f (masks f xs).2 a) e = true) : priv (frontier xs) a.val edge := by
  have lt := locLt e
  simp only [lit,pickMask,BitVec.getLsbD_and,BitVec.getLsbD_not,lt,decide_true,
    Bool.true_and,Bool.and_eq_true,Bool.not_eq_true'] at bit
  refine ⟨cr ((directionSpec e).mp bit.1.1),(it a ha).mp bit.1.2,?_⟩
  intro y hy c
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  by_contra ne
  have diff : a≠b := fun eq => ne (congrArg Tile.val eq.symm)
  have twice := inTwice f ha hb diff (loc e) bit.1.2 ((it b hb).mpr c)
  exact Bool.noConfusion (bit.2.symm.trans twice)

structure Mark where
  val : Signal
  highs : Grid
  lows : Grid
def mark (u v : Grid) (a : Tile) : Mark :=
  ⟨a.val,project (pickMask cellHigh u a),project (pickMask cellLow v a)⟩
def certified (S : Finset Signal) (m : Mark) : Prop :=
  m.val ∈ S ∧
  (∀ i < 256, m.highs.getLsbD i=true → ∃ e, priv S m.val e ∧ e.1.val=i/16) ∧
  (∀ i < 256, m.lows.getLsbD i=true → ∃ e, priv S m.val e ∧ e.2.val=i/16)
theorem markSound (xs : List Tile) (ok : correct xs) (a : Tile) (ha : a∈xs) :
    certified (frontier xs) (mark (masks cellHigh xs).2 (masks cellLow xs).2 a) := by
  refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),?_,?_⟩
  · intro i hi hh
    obtain ⟨e,eq,b⟩ := projectSpec _ i hi hh
    exact ⟨e,picked xs ok a ha e cellHigh e id (fun x hx => (cellSpec (ok x hx) e).1) b,eq⟩
  · intro i hi hh
    obtain ⟨e,eq,b⟩ := projectSpec _ i hi hh
    exact ⟨flip e,picked xs ok a ha e cellLow (flip e) (crossFlip e).mpr
      (fun x hx => (cellSpec (ok x hx) e).2) b,eq⟩
def both (a : Mark) := ((a.highs &&& targetTile.row) != 0) && ((a.highs &&& ~~~targetTile.row) != 0)
def clash (a b : Mark) := (a.highs &&& b.lows) != 0 || (b.highs &&& a.lows) != 0
theorem targetRow (i : Nat) (hi : i<256) :
    targetTile.row.getLsbD i = posWord.getLsbD (i/16) := by
  let e : Edge := (⟨i/16,by omega⟩,⟨i%16,by omega⟩)
  have eq : loc e=i := by dsimp [e,loc]; omega
  have h := (targetValid e).1
  change targetTile.row.getLsbD (loc e) = posWord.getLsbD (i/16) at h
  rwa [eq] at h
theorem bothSound {S : Finset Signal} {a : Mark} (h : certified S a) (b : both a = true) :
    mixed S a.val := by
  obtain ⟨p,n⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨i,hi,H⟩ := gridNonzero (bne_iff_ne.mp p)
  obtain ⟨j,hj,J⟩ := gridNonzero (bne_iff_ne.mp n)
  rw [BitVec.getLsbD_and,Bool.and_eq_true] at H J
  obtain ⟨e,pe,ee⟩ := h.2.1 i hi H.1
  obtain ⟨f,pf,ef⟩ := h.2.1 j hj J.1
  refine ⟨⟨e,pe,by rw [ee,←targetRow _ hi]; exact H.2⟩,
    ⟨f,pf,by rw [ef,←targetRow _ hj]; simpa only [BitVec.getLsbD_not,hj,decide_true,Bool.true_and,Bool.not_eq_true'] using J.2⟩⟩
theorem clashSound {S : Finset Signal} {a b : Mark} (ha : certified S a) (hb : certified S b)
    (c : clash a b=true) : conflict S a.val b.val := by
  have one (x y : Mark) (hx : certified S x) (hy : certified S y) (hit : x.highs &&& y.lows ≠ 0) :
      ∃ e f, priv S x.val e ∧ priv S y.val f ∧ e.1=f.2 := by
    obtain ⟨i,hi,H⟩ := gridNonzero hit
    rw [BitVec.getLsbD_and,Bool.and_eq_true] at H
    obtain ⟨e,pe,eq⟩ := hx.2.1 i hi H.1; obtain ⟨f,pf,ef⟩ := hy.2.2 i hi H.2
    exact ⟨e,f,pe,pf,Fin.ext (eq.trans ef.symm)⟩
  rcases Bool.or_eq_true_iff.mp c with left | right
  · obtain ⟨e,f,pe,pf,bad⟩ := one a b ha hb (bne_iff_ne.mp left)
    exact ⟨e,f,pe,pf,Or.inl bad⟩
  · obtain ⟨f,e,pf,pe,bad⟩ := one b a hb ha (bne_iff_ne.mp right)
    exact ⟨e,f,pe,pf,Or.inr bad⟩

open Finset

def clique : Nat → List Mark → Bool
  | 0,_ => true
  | n+1,ms => ms.any (fun a => clique n (ms.filter (clash a)))
theorem swapConflict {S : Finset Signal} {a b : Signal} (h : conflict S a b) : conflict S b a := by
  obtain ⟨e,f,p,q,bad⟩ := h
  exact ⟨f,e,q,p,bad.symm⟩
theorem cliqueGood (S : Finset Signal) (n : Nat) (ms : List Mark)
    (valid : ∀ m ∈ ms, certified S m ∧ mixed S m.val) (found : clique n ms=true) :
    ∃ B : Finset Signal, n ≤ B.card ∧ (∀ w ∈ B, ∃ m ∈ ms, m.val=w) ∧
      (∀ x ∈ B, ∀ y ∈ B, x≠y → conflict S x y) := by
  induction n generalizing ms with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨a,ha,child⟩ := List.any_eq_true.mp found
    obtain ⟨B,sz,mem,pairs⟩ := ih (ms.filter (clash a))
      (fun m hm => valid m (List.mem_filter.mp hm).1) child
    have compatible (y) (hy : y ∈ B) : conflict S a.val y := by
      obtain ⟨m,hm,rfl⟩ := mem y hy
      obtain ⟨mm,yes⟩ := List.mem_filter.mp hm
      exact clashSound (valid a ha).1 (valid m mm).1 yes
    have fresh : a.val ∉ B := by
      intro inside
      obtain ⟨e,f,p,q,bad⟩ := compatible _ inside
      exact impossibleSame p.2.1 q.2.1 bad
    refine ⟨insert a.val B,by rw [card_insert_of_notMem fresh]; omega,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | old
      · exact ⟨a,ha,rfl⟩
      · obtain ⟨m,hm,rfl⟩ := mem y old
        exact ⟨m,(List.mem_filter.mp hm).1,rfl⟩
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl | oldx <;> rcases mem_insert.mp hy with rfl | oldy
      · exact (ne rfl).elim
      · exact compatible _ oldy
      · exact swapConflict (compatible _ oldx)
      · exact pairs _ oldx _ oldy ne

def viable (k : Nat) (xs : List Tile) : Bool :=
  decide (xs.length ≤ k+2) &&
  (let cover := masks cellHigh xs
   directions &&& cover.1 == directions &&
   (let rev := masks cellLow xs
    let ms := (xs.map (mark cover.2 rev.2)).filter both
    !(clique (k+2-xs.length+1) ms)))
theorem viableOfPlan (xs : List Tile) {k b : Nat} (plan : Plan (frontier xs) b)
    (le : b≤k) (ok : correct xs) (nd : (xs.map Tile.val).Nodup) : viable k xs=true := by
  have card : (frontier xs).card = xs.length := by simp [frontier,List.toFinset_card_of_nodup nd]
  have cap := planSize plan
  have bounded : xs.length ≤ k+2 := by omega
  simp only [viable,bounded,decide_true,Bool.true_and,allCovered xs ok plan,beq_self_eq_true]
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro bad
  let f := mark (masks cellHigh xs).2 (masks cellLow xs).2
  let ms := (xs.map f).filter both
  have valid (m) (hm : m∈ms) : certified (frontier xs) m ∧ mixed (frontier xs) m.val := by
    obtain ⟨hin,bi⟩ := List.mem_filter.mp hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hin
    have good := markSound xs ok a ha
    exact ⟨good,bothSound good bi⟩
  obtain ⟨B,sz,hB,pairs⟩ := cliqueGood (frontier xs) (k+2-xs.length+1) ms valid bad
  have sub : B ⊆ frontier xs := by
    intro z hz; obtain ⟨m,hm,rfl⟩ := hB z hz; exact (valid m hm).1.1
  have mx : ∀ z ∈ B, mixed (frontier xs) z := by
    intro z hz; obtain ⟨m,hm,rfl⟩ := hB z hz; exact (valid m hm).2
  have lim := privateBound plan B sub mx pairs
  omega

abbrev State := List Tile
abbrev Book := List (List State)
def stateHash (s : State) := s.foldl (fun h x => h + (x.val.toNat * (x.val.toNat+139))) 0
def sameState (xs ys : State) := xs.all (fun x => ys.any (fun y => x.val==y.val)) &&
    ys.all (fun y => xs.any (fun x => x.val==y.val))
def listed (book : Book) (xs : State) :=
  (book.getD (stateHash xs % book.length) []).any (sameState xs)
def leftOver (xs : State) (a b : Tile) (da db : Bool) :=
  xs.filter (fun x => !(da && (x.val == a.val)) && !(db && (x.val == b.val)))
def withTile (xs : State) (a b z : Tile) (da db : Bool) := z::leftOver xs a b da db
def newSignal (xs : State) (z : Tile) :=
  z.val != 0 && z.val != 65535 && !(xs.any (fun x => x.val==z.val))
def checkDrops (k : Nat) (book : Book) (xs : State) (a b z : Tile) :=
  [false,true].all fun da => [false,true].all fun db =>
    let next := withTile xs a b z da db
    !(viable k next) || listed book next
def checkPair (k : Nat) (book : Book) (xs : State) (a b : Tile) :=
  [false,true].all fun op =>
    let z := gateTile op a b
    !(newSignal xs z) || checkDrops k book xs a b z
def baseTest (xs : State) :=
  !(xs.any (fun x => x.val==posWord) && xs.any (fun x => x.val==negWord))
def checked (k : Nat) (book : Book) (xs : State) := baseTest xs &&
  xs.all (fun a => xs.all (fun b => decide (a.val.toNat ≥ b.val.toNat) || checkPair k book xs a b))

open Finset

theorem frontMem (xs : State) (x : Signal) : x ∈ frontier xs ↔ ∃ a ∈ xs, a.val=x := by
  simp only [frontier,List.mem_toFinset,List.mem_map]
theorem sameFront {xs ys : State} (h : sameState xs ys=true) : frontier xs=frontier ys := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have sub (X Y : State) (inc : X.all (fun x => Y.any (fun y => x.val==y.val))=true) :
      frontier X ⊆ frontier Y := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := (frontMem ..).mp hw
    obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp inc x hx)
    exact (frontMem ..).mpr ⟨y,hy,(beq_iff_eq.mp eq).symm⟩
  apply Subset.antisymm (sub xs ys a)
  apply sub ys xs
  apply List.all_eq_true.mpr
  intro y hy
  obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp b y hy)
  exact List.any_eq_true.mpr ⟨x,hx,beq_iff_eq.mpr (beq_iff_eq.mp eq).symm⟩
theorem lookupListed (book : Book) (xs : State) (h : listed book xs=true) :
    ∃ group ∈ book, ∃ ys ∈ group, frontier xs=frontier ys := by
  let i := stateHash xs % book.length
  obtain ⟨ys,mem,eq⟩ := List.any_eq_true.mp h
  change ys ∈ book.getD i [] at mem
  by_cases hi : i<book.length
  · rw [List.getD_eq_getElem _ _ hi] at mem
    exact ⟨book[i],List.getElem_mem ..,ys,mem,sameFront eq⟩
  · rw [List.getD_eq_default _ _ (by omega)] at mem
    simp at mem
theorem baseImpossible (xs : State) (test : baseTest xs=true) (eq : frontier xs={posWord,negWord}) : False := by
  have mem (w : Signal) (h : w∈frontier xs) : xs.any (fun t => t.val==w)=true := by
    obtain ⟨a,ha,rfl⟩ := (frontMem ..).mp h
    exact List.any_eq_true.mpr ⟨a,ha,by simp⟩
  have hp := mem posWord (by rw [eq]; simp)
  have hn := mem negWord (by rw [eq]; simp)
  simp only [baseTest,hp,hn] at test
  contradiction

theorem leftMem (xs : State) (a b : Tile) (da db : Bool) (x : Signal) :
    x ∈ frontier (leftOver xs a b da db) ↔
    x ∈ frontier xs ∧ (da=true → x≠a.val) ∧ (db=true → x≠b.val) := by
  rw [frontMem,frontMem]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨h,f⟩ := List.mem_filter.mp hv
    refine ⟨⟨v,h,rfl⟩,?_⟩
    cases da <;> cases db <;> simpa using f
  · rintro ⟨⟨v,hv,rfl⟩,ap,bp⟩
    exact ⟨v,List.mem_filter.mpr ⟨hv,by cases da <;> cases db <;> simpa using And.intro ap bp⟩,rfl⟩
theorem withMem (xs : State) (a b z : Tile) (da db : Bool) (x : Signal) :
    x ∈ frontier (withTile xs a b z da db) ↔ x=z.val ∨
      (x ∈ frontier xs ∧ (da=true → x≠a.val) ∧ (db=true → x≠b.val)) := by
  have e : frontier (withTile xs a b z da db) = insert z.val (frontier (leftOver xs a b da db)) := by
    simp only [frontier,withTile,List.map_cons,List.toFinset_cons]
  rw [e,mem_insert,leftMem]
theorem nextCorrect (xs : State) (a b z : Tile) (da db : Bool) (ok : correct xs) (oz : soundTile z) :
    correct (withTile xs a b z da db) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | rest
  · exact oz
  · exact ok x (List.mem_filter.mp rest).1
theorem nextNodup (xs : State) (a b z : Tile) (da db : Bool)
    (nd : (xs.map Tile.val).Nodup) (fresh : z.val ∉ frontier xs) :
    ((withTile xs a b z da db).map Tile.val).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,nd.sublist (List.filter_sublist.map _)⟩
  intro hz
  exact fresh ((leftMem xs a b da db z.val).mp (List.mem_toFinset.mpr hz)).1

def excluded (k : Nat) (xs : State) := ∀ b ≤ k, ¬Plan (frontier xs) b
def bookExcluded (k : Nat) (book : Book) := ∀ g ∈ book, ∀ xs ∈ g, excluded k xs

theorem usePair (k : Nat) (book : Book) (xs : State) (a b : Tile) (T : Finset Signal) (op : Bool)
    (pair : checkPair k book xs a b=true) (tailSteps : Nat) (bound : tailSteps≤k) (tail : Plan T tailSteps)
    (tailUse : mix op a.val b.val ∈ T) (old : frontier xs = insert a.val (insert b.val (T.erase (mix op a.val b.val))))
    (fa : mix op a.val b.val ≠ a.val) (fb : mix op a.val b.val ≠ b.val)
    (ha : a∈xs) (hb : b∈xs) (ok : correct xs) (nd : (xs.map Tile.val).Nodup)
    (blocked : bookExcluded k book) : False := by
  classical
  let z := gateTile op a b
  have val : z.val = mix op a.val b.val := tileVal ..
  have use : z.val ∈ T := val ▸ tailUse
  have new : z.val ∉ frontier xs := by rw [old,val]; simp [fa,fb]
  have good := planUseful tail z.val use
  have no : xs.any (fun t => t.val==z.val) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨t,ht,eq⟩ := List.any_eq_true.mp h
    exact new ((frontMem ..).mpr ⟨t,ht,beq_iff_eq.mp eq⟩)
  have yes : newSignal xs z=true := by
    unfold newSignal
    simp only [no,Bool.not_false,Bool.and_true,Bool.and_eq_true,bne_iff_ne]
    exact good
  have check := List.all_eq_true.mp pair op (by cases op <;> simp)
  change (!newSignal xs z || checkDrops k book xs a b z)=true at check
  rw [yes] at check
  let da := decide (a.val ∉ T); let db := decide (b.val ∉ T)
  let next := withTile xs a b z da db
  have cs := List.all_eq_true.mp (List.all_eq_true.mp (show checkDrops k book xs a b z=true from check)
    da (by cases da <;> simp)) db (by cases db <;> simp)
  have eq : frontier next=T := by
    ext x
    rw [withMem,old]
    simp only [da,db,decide_eq_true_eq,mem_insert,mem_erase,←val]
    grind
  have ok' := nextCorrect xs a b z da db ok (tileGateSound op (ok _ ha) (ok _ hb))
  have nd' := nextNodup xs a b z da db nd new
  have plan : Plan (frontier next) tailSteps := eq ▸ tail
  have pass := viableOfPlan next plan bound ok' nd'
  change (!viable k next || listed book next)=true at cs
  rw [pass] at cs
  obtain ⟨g,hg,ys,hy,same⟩ := lookupListed book next (by simpa using cs)
  exact blocked g hg ys hy tailSteps bound (same ▸ plan)

theorem checkedSound (k : Nat) (book : Book) (xs : State) (ok : correct xs) (nd : (xs.map Tile.val).Nodup)
    (ck : checked k book xs=true) (blocked : bookExcluded k book) : excluded (k+1) xs := by
  obtain ⟨base,all⟩ := Bool.and_eq_true_iff.mp ck
  intro j bound p
  generalize heq : frontier xs = P at p
  cases p with
  | done => exact baseImpossible xs base heq
  | step op a b ua ub use fa fb tail =>
    rename_i T t
    obtain ⟨A,ha,ea⟩ := (frontMem xs a).mp (by rw [heq]; simp)
    obtain ⟨B,hb,eb⟩ := (frontMem xs b).mp (by rw [heq]; simp)
    subst a; subst b
    have diff : A.val ≠ B.val := by
      intro e
      have p : mix op A.val B.val=A.val := by rw [e]; cases op <;> simp [mix]
      exact fa p
    have choose (x y : Tile) (hx : x∈xs) (hy : y∈xs) (lt : x.val.toNat < y.val.toNat) :
        checkPair k book xs x y=true := by
      have p := List.all_eq_true.mp (List.all_eq_true.mp all x hx) y hy
      simpa only [show ¬ x.val.toNat ≥ y.val.toNat by omega,decide_false,Bool.false_or] using p
    by_cases lt : A.val.toNat < B.val.toNat
    · exact usePair k book xs A B T op (choose A B ha hb lt) t (by omega) tail use heq fa fb ha hb ok nd blocked
    · have lt' : B.val.toNat < A.val.toNat := by
        have ne : A.val.toNat ≠ B.val.toNat := fun e => diff (BitVec.eq_of_toNat_eq e)
        omega
      have sym : mix op B.val A.val = mix op A.val B.val := by cases op <;> simp [mix,BitVec.and_comm,BitVec.or_comm]
      apply usePair k book xs B A T op (choose B A hb ha lt') t (by omega) tail (by rwa [sym])
      · simpa only [sym,insert_comm B.val A.val] using heq
      · rwa [sym]
      · rwa [sym]
      · exact hb
      · exact ha
      · exact ok
      · exact nd
      · exact blocked

abbrev RealTile := {x : Tile // soundTile x}
def readTiles (ts : List RealTile) := ts.map Subtype.val
theorem readCorrect (ts : List RealTile) : correct (readTiles ts) := by
  intro x hx; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact a.property
def v0 : RealTile := ⟨⟨15,0xffffffffffffffff,0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f⟩,by unfold soundTile; decide +kernel⟩
def v1 : RealTile := ⟨⟨32,0xffff00000000000000000000,0x20002000200020002000200020002000200020002000200020002000200020⟩,by unfold soundTile; decide +kernel⟩
def v2 : RealTile := ⟨⟨64,0xffff000000000000000000000000,0x40004000400040004000400040004000400040004000400040004000400040⟩,by unfold soundTile; decide +kernel⟩
def v3 : RealTile := ⟨⟨79,0xffff00000000ffffffffffffffff,0x4f004f004f004f004f004f004f004f004f004f004f004f004f004f004f004f⟩,by unfold soundTile; decide +kernel⟩
def v4 : RealTile := ⟨⟨160,0xffff0000ffff00000000000000000000,0xa000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0⟩,by unfold soundTile; decide +kernel⟩
def v5 : RealTile := ⟨⟨240,0xffffffffffffffff0000000000000000,0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0⟩,by unfold soundTile; decide +kernel⟩
def v6 : RealTile := ⟨⟨255,0xffffffffffffffffffffffffffffffff,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff⟩,by unfold soundTile; decide +kernel⟩
def v7 : RealTile := ⟨⟨512,0xffff000000000000000000000000000000000000,0x200020002000200020002000200020002000200020002000200020002000200⟩,by unfold soundTile; decide +kernel⟩
def v8 : RealTile := ⟨⟨527,0xffff00000000000000000000ffffffffffffffff,0x20f020f020f020f020f020f020f020f020f020f020f020f020f020f020f020f⟩,by unfold soundTile; decide +kernel⟩
def v9 : RealTile := ⟨⟨1024,0xffff0000000000000000000000000000000000000000,0x400040004000400040004000400040004000400040004000400040004000400⟩,by unfold soundTile; decide +kernel⟩
def v10 : RealTile := ⟨⟨1056,0xffff0000000000000000ffff00000000000000000000,0x420042004200420042004200420042004200420042004200420042004200420⟩,by unfold soundTile; decide +kernel⟩
def v11 : RealTile := ⟨⟨1184,0xffff00000000ffff0000ffff00000000000000000000,0x4a004a004a004a004a004a004a004a004a004a004a004a004a004a004a004a0⟩,by unfold soundTile; decide +kernel⟩
def v12 : RealTile := ⟨⟨1264,0xffff00000000ffffffffffffffff0000000000000000,0x4f004f004f004f004f004f004f004f004f004f004f004f004f004f004f004f0⟩,by unfold soundTile; decide +kernel⟩
def v13 : RealTile := ⟨⟨3072,0xffffffff0000000000000000000000000000000000000000,0xc000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c00⟩,by unfold soundTile; decide +kernel⟩
def v14 : RealTile := ⟨⟨3104,0xffffffff0000000000000000ffff00000000000000000000,0xc200c200c200c200c200c200c200c200c200c200c200c200c200c200c200c20⟩,by unfold soundTile; decide +kernel⟩
def v15 : RealTile := ⟨⟨3840,0xffffffffffffffff00000000000000000000000000000000,0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00⟩,by unfold soundTile; decide +kernel⟩
def v16 : RealTile := ⟨⟨3855,0xffffffffffffffff0000000000000000ffffffffffffffff,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f⟩,by unfold soundTile; decide +kernel⟩
def v17 : RealTile := ⟨⟨3872,0xffffffffffffffff00000000ffff00000000000000000000,0xf200f200f200f200f200f200f200f200f200f200f200f200f200f200f200f20⟩,by unfold soundTile; decide +kernel⟩
def v18 : RealTile := ⟨⟨4369,0xffff000000000000ffff000000000000ffff000000000000ffff,0x1111111111111111111111111111111111111111111111111111111111111111⟩,by unfold soundTile; decide +kernel⟩
def v19 : RealTile := ⟨⟨4433,0xffff000000000000ffff0000ffff0000ffff000000000000ffff,0x1151115111511151115111511151115111511151115111511151115111511151⟩,by unfold soundTile; decide +kernel⟩
def v20 : RealTile := ⟨⟨4593,0xffff000000000000ffffffffffffffffffff000000000000ffff,0x11f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f1⟩,by unfold soundTile; decide +kernel⟩
def v21 : RealTile := ⟨⟨4881,0xffff00000000ffffffff000000000000ffff000000000000ffff,0x1311131113111311131113111311131113111311131113111311131113111311⟩,by unfold soundTile; decide +kernel⟩
def v22 : RealTile := ⟨⟨7953,0xffffffffffffffffffff000000000000ffff000000000000ffff,0x1f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f11⟩,by unfold soundTile; decide +kernel⟩
def v23 : RealTile := ⟨⟨8224,0xffff0000000000000000000000000000ffff00000000000000000000,0x2020202020202020202020202020202020202020202020202020202020202020⟩,by unfold soundTile; decide +kernel⟩
def v24 : RealTile := ⟨⟨8738,0xffff000000000000ffff000000000000ffff000000000000ffff0000,0x2222222222222222222222222222222222222222222222222222222222222222⟩,by unfold soundTile; decide +kernel⟩
def v25 : RealTile := ⟨⟨8751,0xffff000000000000ffff000000000000ffff0000ffffffffffffffff,0x222f222f222f222f222f222f222f222f222f222f222f222f222f222f222f222f⟩,by unfold soundTile; decide +kernel⟩
def v26 : RealTile := ⟨⟨8946,0xffff000000000000ffff0000ffffffffffffffff00000000ffff0000,0x22f222f222f222f222f222f222f222f222f222f222f222f222f222f222f222f2⟩,by unfold soundTile; decide +kernel⟩
def v27 : RealTile := ⟨⟨9248,0xffff00000000ffff0000000000000000ffff00000000000000000000,0x2420242024202420242024202420242024202420242024202420242024202420⟩,by unfold soundTile; decide +kernel⟩
def v28 : RealTile := ⟨⟨9762,0xffff00000000ffffffff000000000000ffff000000000000ffff0000,0x2622262226222622262226222622262226222622262226222622262226222622⟩,by unfold soundTile; decide +kernel⟩
def v29 : RealTile := ⟨⟨11296,0xffff0000ffffffff0000000000000000ffff00000000000000000000,0x2c202c202c202c202c202c202c202c202c202c202c202c202c202c202c202c20⟩,by unfold soundTile; decide +kernel⟩
def v30 : RealTile := ⟨⟨12066,0xffff0000ffffffffffffffff00000000ffff000000000000ffff0000,0x2f222f222f222f222f222f222f222f222f222f222f222f222f222f222f222f22⟩,by unfold soundTile; decide +kernel⟩
def v31 : RealTile := ⟨⟨13107,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff,0x3333333333333333333333333333333333333333333333333333333333333333⟩,by unfold soundTile; decide +kernel⟩
def v32 : RealTile := ⟨⟨17408,0xffff000000000000ffff0000000000000000000000000000000000000000,0x4400440044004400440044004400440044004400440044004400440044004400⟩,by unfold soundTile; decide +kernel⟩
def v33 : RealTile := ⟨⟨17440,0xffff000000000000ffff0000000000000000ffff00000000000000000000,0x4420442044204420442044204420442044204420442044204420442044204420⟩,by unfold soundTile; decide +kernel⟩
def v34 : RealTile := ⟨⟨17476,0xffff000000000000ffff000000000000ffff000000000000ffff00000000,0x4444444444444444444444444444444444444444444444444444444444444444⟩,by unfold soundTile; decide +kernel⟩
def v35 : RealTile := ⟨⟨17487,0xffff000000000000ffff000000000000ffff00000000ffffffffffffffff,0x444f444f444f444f444f444f444f444f444f444f444f444f444f444f444f444f⟩,by unfold soundTile; decide +kernel⟩
def v36 : RealTile := ⟨⟨17508,0xffff000000000000ffff000000000000ffffffff00000000ffff00000000,0x4464446444644464446444644464446444644464446444644464446444644464⟩,by unfold soundTile; decide +kernel⟩
def v37 : RealTile := ⟨⟨17568,0xffff000000000000ffff00000000ffff0000ffff00000000000000000000,0x44a044a044a044a044a044a044a044a044a044a044a044a044a044a044a044a0⟩,by unfold soundTile; decide +kernel⟩
def v38 : RealTile := ⟨⟨17652,0xffff000000000000ffff00000000ffffffffffffffff0000ffff00000000,0x44f444f444f444f444f444f444f444f444f444f444f444f444f444f444f444f4⟩,by unfold soundTile; decide +kernel⟩
def v39 : RealTile := ⟨⟨20292,0xffff00000000ffffffffffffffff0000ffff000000000000ffff00000000,0x4f444f444f444f444f444f444f444f444f444f444f444f444f444f444f444f44⟩,by unfold soundTile; decide +kernel⟩
def v40 : RealTile := ⟨⟨21845,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff,0x5555555555555555555555555555555555555555555555555555555555555555⟩,by unfold soundTile; decide +kernel⟩
def v41 : RealTile := ⟨⟨34952,0xffff000000000000ffff000000000000ffff000000000000ffff000000000000,0x8888888888888888888888888888888888888888888888888888888888888888⟩,by unfold soundTile; decide +kernel⟩
def v42 : RealTile := ⟨⟨34959,0xffff000000000000ffff000000000000ffff000000000000ffffffffffffffff,0x888f888f888f888f888f888f888f888f888f888f888f888f888f888f888f888f⟩,by unfold soundTile; decide +kernel⟩
def v43 : RealTile := ⟨⟨34984,0xffff000000000000ffff000000000000ffff0000ffff0000ffff000000000000,0x88a888a888a888a888a888a888a888a888a888a888a888a888a888a888a888a8⟩,by unfold soundTile; decide +kernel⟩
def v44 : RealTile := ⟨⟨35064,0xffff000000000000ffff000000000000ffffffffffffffffffff000000000000,0x88f888f888f888f888f888f888f888f888f888f888f888f888f888f888f888f8⟩,by unfold soundTile; decide +kernel⟩
def v45 : RealTile := ⟨⟨35976,0xffff000000000000ffffffff00000000ffff000000000000ffff000000000000,0x8c888c888c888c888c888c888c888c888c888c888c888c888c888c888c888c88⟩,by unfold soundTile; decide +kernel⟩
def v46 : RealTile := ⟨⟨36008,0xffff000000000000ffffffff00000000ffff0000ffff0000ffff000000000000,0x8ca88ca88ca88ca88ca88ca88ca88ca88ca88ca88ca88ca88ca88ca88ca88ca8⟩,by unfold soundTile; decide +kernel⟩
def v47 : RealTile := ⟨⟨36088,0xffff000000000000ffffffff00000000ffffffffffffffffffff000000000000,0x8cf88cf88cf88cf88cf88cf88cf88cf88cf88cf88cf88cf88cf88cf88cf88cf8⟩,by unfold soundTile; decide +kernel⟩
def v48 : RealTile := ⟨⟨36744,0xffff000000000000ffffffffffffffffffff000000000000ffff000000000000,0x8f888f888f888f888f888f888f888f888f888f888f888f888f888f888f888f88⟩,by unfold soundTile; decide +kernel⟩
def v49 : RealTile := ⟨⟨36776,0xffff000000000000ffffffffffffffffffff0000ffff0000ffff000000000000,0x8fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa8⟩,by unfold soundTile; decide +kernel⟩
def v50 : RealTile := ⟨⟨43176,0xffff0000ffff0000ffff000000000000ffff0000ffff0000ffff000000000000,0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8⟩,by unfold soundTile; decide +kernel⟩
def v51 : RealTile := ⟨⟨43690,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa⟩,by unfold soundTile; decide +kernel⟩
def v52 : RealTile := ⟨⟨44200,0xffff0000ffff0000ffffffff00000000ffff0000ffff0000ffff000000000000,0xaca8aca8aca8aca8aca8aca8aca8aca8aca8aca8aca8aca8aca8aca8aca8aca8⟩,by unfold soundTile; decide +kernel⟩
def v53 : RealTile := ⟨⟨44714,0xffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffff0000ffff0000,0xaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaa⟩,by unfold soundTile; decide +kernel⟩
def v54 : RealTile := ⟨⟨44970,0xffff0000ffff0000ffffffffffffffffffff0000ffff0000ffff0000ffff0000,0xafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaa⟩,by unfold soundTile; decide +kernel⟩
def v55 : RealTile := ⟨⟨52360,0xffffffff00000000ffffffff00000000ffff000000000000ffff000000000000,0xcc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88cc88⟩,by unfold soundTile; decide +kernel⟩
def v56 : RealTile := ⟨⟨52392,0xffffffff00000000ffffffff00000000ffff0000ffff0000ffff000000000000,0xcca8cca8cca8cca8cca8cca8cca8cca8cca8cca8cca8cca8cca8cca8cca8cca8⟩,by unfold soundTile; decide +kernel⟩
def v57 : RealTile := ⟨⟨52428,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc⟩,by unfold soundTile; decide +kernel⟩
def v58 : RealTile := ⟨⟨52460,0xffffffff00000000ffffffff00000000ffffffffffff0000ffffffff00000000,0xccecccecccecccecccecccecccecccecccecccecccecccecccecccecccecccec⟩,by unfold soundTile; decide +kernel⟩
def v59 : RealTile := ⟨⟨52476,0xffffffff00000000ffffffff00000000ffffffffffffffffffffffff00000000,0xccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfc⟩,by unfold soundTile; decide +kernel⟩
def v60 : RealTile := ⟨⟨61440,0xffffffffffffffff000000000000000000000000000000000000000000000000,0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000⟩,by unfold soundTile; decide +kernel⟩
def v61 : RealTile := ⟨⟨61472,0xffffffffffffffff000000000000000000000000ffff00000000000000000000,0xf020f020f020f020f020f020f020f020f020f020f020f020f020f020f020f020⟩,by unfold soundTile; decide +kernel⟩
def v62 : RealTile := ⟨⟨61600,0xffffffffffffffff0000000000000000ffff0000ffff00000000000000000000,0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0⟩,by unfold soundTile; decide +kernel⟩
def v63 : RealTile := ⟨⟨61680,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0⟩,by unfold soundTile; decide +kernel⟩
def v64 : RealTile := ⟨⟨61713,0xffffffffffffffff000000000000ffff000000000000ffff000000000000ffff,0xf111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111⟩,by unfold soundTile; decide +kernel⟩
def v65 : RealTile := ⟨⟨61986,0xffffffffffffffff00000000ffff000000000000ffff000000000000ffff0000,0xf222f222f222f222f222f222f222f222f222f222f222f222f222f222f222f222⟩,by unfold soundTile; decide +kernel⟩
def v66 : RealTile := ⟨⟨62464,0xffffffffffffffff0000ffff0000000000000000000000000000000000000000,0xf400f400f400f400f400f400f400f400f400f400f400f400f400f400f400f400⟩,by unfold soundTile; decide +kernel⟩
def v67 : RealTile := ⟨⟨62496,0xffffffffffffffff0000ffff0000000000000000ffff00000000000000000000,0xf420f420f420f420f420f420f420f420f420f420f420f420f420f420f420f420⟩,by unfold soundTile; decide +kernel⟩
def v68 : RealTile := ⟨⟨62532,0xffffffffffffffff0000ffff000000000000ffff000000000000ffff00000000,0xf444f444f444f444f444f444f444f444f444f444f444f444f444f444f444f444⟩,by unfold soundTile; decide +kernel⟩
def v69 : RealTile := ⟨⟨62564,0xffffffffffffffff0000ffff000000000000ffffffff00000000ffff00000000,0xf464f464f464f464f464f464f464f464f464f464f464f464f464f464f464f464⟩,by unfold soundTile; decide +kernel⟩
def v70 : RealTile := ⟨⟨62624,0xffffffffffffffff0000ffff00000000ffff0000ffff00000000000000000000,0xf4a0f4a0f4a0f4a0f4a0f4a0f4a0f4a0f4a0f4a0f4a0f4a0f4a0f4a0f4a0f4a0⟩,by unfold soundTile; decide +kernel⟩
def v71 : RealTile := ⟨⟨62704,0xffffffffffffffff0000ffff00000000ffffffffffffffff0000000000000000,0xf4f0f4f0f4f0f4f0f4f0f4f0f4f0f4f0f4f0f4f0f4f0f4f0f4f0f4f0f4f0f4f0⟩,by unfold soundTile; decide +kernel⟩
def v72 : RealTile := ⟨⟨62708,0xffffffffffffffff0000ffff00000000ffffffffffffffff0000ffff00000000,0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4⟩,by unfold soundTile; decide +kernel⟩
def v73 : RealTile := ⟨⟨63010,0xffffffffffffffff0000ffffffff000000000000ffff000000000000ffff0000,0xf622f622f622f622f622f622f622f622f622f622f622f622f622f622f622f622⟩,by unfold soundTile; decide +kernel⟩
def v74 : RealTile := ⟨⟨63624,0xffffffffffffffffffff000000000000ffff000000000000ffff000000000000,0xf888f888f888f888f888f888f888f888f888f888f888f888f888f888f888f888⟩,by unfold soundTile; decide +kernel⟩
def v75 : RealTile := ⟨⟨63656,0xffffffffffffffffffff000000000000ffff0000ffff0000ffff000000000000,0xf8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8f8a8⟩,by unfold soundTile; decide +kernel⟩
def v76 : RealTile := ⟨⟨63736,0xffffffffffffffffffff000000000000ffffffffffffffffffff000000000000,0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8⟩,by unfold soundTile; decide +kernel⟩
def v77 : RealTile := ⟨⟨64170,0xffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xfaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaafaaa⟩,by unfold soundTile; decide +kernel⟩
def v78 : RealTile := ⟨⟨64512,0xffffffffffffffffffffffff0000000000000000000000000000000000000000,0xfc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00⟩,by unfold soundTile; decide +kernel⟩
def v79 : RealTile := ⟨⟨64544,0xffffffffffffffffffffffff0000000000000000ffff00000000000000000000,0xfc20fc20fc20fc20fc20fc20fc20fc20fc20fc20fc20fc20fc20fc20fc20fc20⟩,by unfold soundTile; decide +kernel⟩
def v80 : RealTile := ⟨⟨64648,0xffffffffffffffffffffffff00000000ffff000000000000ffff000000000000,0xfc88fc88fc88fc88fc88fc88fc88fc88fc88fc88fc88fc88fc88fc88fc88fc88⟩,by unfold soundTile; decide +kernel⟩
def v81 : RealTile := ⟨⟨64680,0xffffffffffffffffffffffff00000000ffff0000ffff0000ffff000000000000,0xfca8fca8fca8fca8fca8fca8fca8fca8fca8fca8fca8fca8fca8fca8fca8fca8⟩,by unfold soundTile; decide +kernel⟩
def v82 : RealTile := ⟨⟨64716,0xffffffffffffffffffffffff00000000ffffffff00000000ffffffff00000000,0xfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfcccfccc⟩,by unfold soundTile; decide +kernel⟩
def v83 : RealTile := ⟨⟨64748,0xffffffffffffffffffffffff00000000ffffffffffff0000ffffffff00000000,0xfcecfcecfcecfcecfcecfcecfcecfcecfcecfcecfcecfcecfcecfcecfcecfcec⟩,by unfold soundTile; decide +kernel⟩
def v84 : RealTile := ⟨⟨64760,0xffffffffffffffffffffffff00000000ffffffffffffffffffff000000000000,0xfcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8⟩,by unfold soundTile; decide +kernel⟩
def v85 : RealTile := ⟨⟨64764,0xffffffffffffffffffffffff00000000ffffffffffffffffffffffff00000000,0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc⟩,by unfold soundTile; decide +kernel⟩
def v86 : RealTile := ⟨⟨65194,0xffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000,0xfeaafeaafeaafeaafeaafeaafeaafeaafeaafeaafeaafeaafeaafeaafeaafeaa⟩,by unfold soundTile; decide +kernel⟩
def v87 : RealTile := ⟨⟨65280,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00⟩,by unfold soundTile; decide +kernel⟩
def v88 : RealTile := ⟨⟨65312,0xffffffffffffffffffffffffffffffff00000000ffff00000000000000000000,0xff20ff20ff20ff20ff20ff20ff20ff20ff20ff20ff20ff20ff20ff20ff20ff20⟩,by unfold soundTile; decide +kernel⟩
def v89 : RealTile := ⟨⟨65314,0xffffffffffffffffffffffffffffffff00000000ffff000000000000ffff0000,0xff22ff22ff22ff22ff22ff22ff22ff22ff22ff22ff22ff22ff22ff22ff22ff22⟩,by unfold soundTile; decide +kernel⟩
def v90 : RealTile := ⟨⟨65416,0xffffffffffffffffffffffffffffffffffff000000000000ffff000000000000,0xff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88⟩,by unfold soundTile; decide +kernel⟩
def v91 : RealTile := ⟨⟨65448,0xffffffffffffffffffffffffffffffffffff0000ffff0000ffff000000000000,0xffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8⟩,by unfold soundTile; decide +kernel⟩
def v92 : RealTile := ⟨⟨65450,0xffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000,0xffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaa⟩,by unfold soundTile; decide +kernel⟩

open Finset
def swap12 (n : Nat) := if n=1 then 2 else if n=2 then 1 else n
def reorder (s : Fin 4) (i : Fin 16) : Fin 16 :=
  let r := i.val/4; let c := i.val % 4
  let a := if s.val≥2 then swap12 r else r
  let b := if s.val≥2 then swap12 c else c
  ⟨if s.val % 2=1 then 4*b+a else 4*a+b,by simp only [a,b,r,c,swap12]; split_ifs <;> omega⟩
theorem twiceOrder : ∀ s : Fin 4, ∀ i : Fin 16, reorder s (reorder s i)=i := by decide
def permWord (s : Fin 4) (x : Signal) : Signal :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 16 => x.getLsbD (reorder s i).val))).cast (by simp)
theorem permBit (s : Fin 4) (x : Signal) (i : Fin 16) :
    (permWord s x).getLsbD i.val = x.getLsbD (reorder s i).val := by
  simp only [permWord,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simp)]
  exact List.getElem_ofFn _
theorem invol (s : Fin 4) (x : Signal) : permWord s (permWord s x) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq := (permBit s (permWord s x) ⟨i,hi⟩).trans (permBit s x (reorder s ⟨i,hi⟩))
  simpa only [twiceOrder] using eq
theorem permInject (s : Fin 4) : Function.Injective (permWord s) := by
  intro x y eq
  simpa only [invol] using congrArg (permWord s) eq
theorem permFix : ∀ s : Fin 4, permWord s 0 = 0 ∧ permWord s 65535 = 65535 ∧
    permWord s posWord = posWord ∧ permWord s negWord=negWord := by decide +kernel
theorem permMix (s : Fin 4) (op : Bool) (x y : Signal) :
    permWord s (mix op x y) = mix op (permWord s x) (permWord s y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [permBit s _ ⟨i,hi⟩]
  cases op <;> simp only [mix,Bool.false_eq_true,if_false,if_true,Bool.true_eq,BitVec.getLsbD_and,BitVec.getLsbD_or,
    permBit s x ⟨i,hi⟩,permBit s y ⟨i,hi⟩]
theorem permUseful (s : Fin 4) {x : Signal} (h : useful x) : useful (permWord s x) := by
  obtain ⟨z,f,_⟩ := permFix s
  exact ⟨fun e => h.1 (permInject s (e.trans z.symm)),fun e => h.2 (permInject s (e.trans f.symm))⟩
theorem permPlan {P : Finset Signal} {k : Nat} (h : Plan P k) (s : Fin 4) :
    Plan (P.image (permWord s)) k := by
  induction h with
  | done =>
    simpa only [image_insert,image_singleton,(permFix s).2.2.1,(permFix s).2.2.2] using Plan.done
  | step op a b ua ub use fa fb tail ih =>
    rw [image_insert,image_insert,image_erase (permInject s),permMix]
    refine Plan.step op _ _ (permUseful _ ua) (permUseful _ ub) ?_ ?_ ?_ ih
    · rw [←permMix]; exact mem_image_of_mem _ use
    · rw [←permMix]; exact fun e => fa (permInject _ e)
    · rw [←permMix]; exact fun e => fb (permInject _ e)
def recode (s : Fin 4) (xs : State) : State := xs.map fun a => ⟨permWord s a.val,0,0⟩
theorem recodeFront (s : Fin 4) (xs : State) : frontier (recode s xs) = (frontier xs).image (permWord s) := by
  ext w
  simp only [frontMem,mem_image,List.mem_map,recode]
  constructor
  · rintro ⟨t,⟨a,ha,rfl⟩,eq⟩
    exact ⟨a.val,⟨a,ha,rfl⟩,eq⟩
  · rintro ⟨v,⟨a,ha,rfl⟩,eq⟩
    exact ⟨_,⟨a,ha,rfl⟩,eq⟩
def orbitHit (rep : Book) (xs : State) := listed rep xs ||
  [1,2,3].any (fun s : Fin 4 => listed rep (recode s xs))
theorem orbitExcluded (k : Nat) (rep : Book) (xs : State) (passed : orbitHit rep xs=true)
    (bound : bookExcluded k rep) : excluded k xs := by
  intro b le p
  rcases Bool.or_eq_true_iff.mp passed with h | h
  · obtain ⟨g,hg,ys,hy,eq⟩ := lookupListed rep xs h
    exact bound _ hg _ hy b le (eq ▸ p)
  · obtain ⟨s,_,h⟩ := List.any_eq_true.mp h
    obtain ⟨g,hg,ys,hy,eq⟩ := lookupListed rep _ h
    rw [recodeFront] at eq
    exact bound _ hg _ hy b le (eq ▸ permPlan p s)
theorem coverBook (k : Nat) (rep full : Book) (check : full.all (fun g => g.all (orbitHit rep))=true)
    (bound : bookExcluded k rep) : bookExcluded k full := by
  intro g hg xs hx
  exact orbitExcluded k rep xs (List.all_eq_true.mp (List.all_eq_true.mp check g hg) xs hx) bound

def auditRow (k : Nat) (prior : Book) (ts : List RealTile) :=
  let xs := readTiles ts
  decide (xs.map Tile.val).Nodup && checked k prior xs

theorem carryBook (k : Nat) (prior : Book) (raw : List (List (List RealTile)))
    (rows : raw.all (fun g => g.all (auditRow k prior))=true) (priorBlocked : bookExcluded k prior) :
    bookExcluded (k+1) (raw.map (List.map readTiles)) := by
  intro g hg xs hx
  obtain ⟨group,haveGroup,rfl⟩ := List.mem_map.mp hg
  obtain ⟨ts,haveTs,rfl⟩ := List.mem_map.mp hx
  obtain ⟨nd,ck⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp rows group haveGroup) ts haveTs)
  exact checkedSound k prior (readTiles ts) (readCorrect ts) (of_decide_eq_true nd) ck priorBlocked

def g0_0 : List (List RealTile) := []
def raw0 : List (List (List RealTile)) := [g0_0]
def book0 : Book := raw0.map (List.map readTiles)
def g1_0 : List (List RealTile) := []
def raw1 : List (List (List RealTile)) := [g1_0]
def book1 : Book := raw1.map (List.map readTiles)
def g2_0 : List (List RealTile) := []
def raw2 : List (List (List RealTile)) := [g2_0]
def book2 : Book := raw2.map (List.map readTiles)
def g3_0 : List (List RealTile) := [[v0,v18,v26,v39,v81]]
def raw3 : List (List (List RealTile)) := [g3_0]
def book3 : Book := raw3.map (List.map readTiles)
def g4_0 : List (List RealTile) := [[v0,v1,v18,v26,v39,v81],
 [v0,v15,v18,v26,v39,v81],
 [v0,v18,v26,v34,v39,v81],
 [v0,v18,v26,v39,v41,v79],
 [v0,v18,v26,v39,v43,v66],
 [v0,v18,v26,v39,v43,v80],
 [v0,v18,v26,v39,v45,v61],
 [v0,v18,v26,v39,v45,v75],
 [v0,v18,v26,v39,v56,v60],
 [v0,v18,v26,v39,v61,v80],
 [v0,v18,v26,v39,v66,v75],
 [v0,v18,v26,v39,v75,v80],
 [v0,v18,v26,v39,v83,v91],
 [v0,v18,v26,v39,v84,v86]]
def g4_1 : List (List RealTile) := [[v0,v5,v21,v30,v34,v81],
 [v0,v14,v18,v26,v39,v74],
 [v0,v15,v19,v24,v38,v81],
 [v0,v18,v26,v29,v39,v74],
 [v0,v18,v26,v30,v39,v81],
 [v0,v18,v26,v33,v39,v74],
 [v0,v18,v26,v37,v39,v74],
 [v0,v18,v26,v38,v39,v81],
 [v0,v18,v26,v39,v43,v67],
 [v0,v18,v26,v39,v43,v78],
 [v0,v18,v26,v39,v43,v81],
 [v0,v18,v26,v39,v45,v62],
 [v0,v18,v26,v39,v45,v67],
 [v0,v18,v26,v39,v45,v81],
 [v0,v18,v26,v39,v46,v61],
 [v0,v18,v26,v39,v46,v66],
 [v0,v18,v26,v39,v46,v75],
 [v0,v18,v26,v39,v46,v80],
 [v0,v18,v26,v39,v50,v66],
 [v0,v18,v26,v39,v55,v61],
 [v0,v18,v26,v39,v61,v81],
 [v0,v18,v26,v39,v66,v81],
 [v0,v18,v26,v39,v67,v75],
 [v0,v18,v26,v39,v67,v80],
 [v0,v18,v26,v39,v75,v81],
 [v0,v18,v26,v39,v80,v81],
 [v3,v15,v18,v24,v38,v81],
 [v5,v8,v18,v30,v34,v81]]
def g4_2 : List (List RealTile) := [[v0,v11,v18,v26,v39,v74],
 [v0,v18,v26,v27,v39,v74],
 [v0,v18,v26,v39,v41,v67],
 [v0,v18,v26,v39,v41,v81],
 [v0,v18,v26,v39,v46,v60],
 [v0,v18,v26,v39,v46,v67],
 [v0,v18,v26,v39,v46,v74],
 [v0,v18,v26,v39,v46,v81],
 [v0,v18,v26,v39,v60,v81],
 [v0,v18,v26,v39,v67,v74],
 [v0,v18,v26,v39,v67,v81],
 [v0,v18,v26,v39,v74,v81],
 [v0,v18,v26,v39,v81],
 [v0,v18,v26,v39,v85,v92]]
def g4_3 : List (List RealTile) := [[v0,v4,v18,v26,v39,v80],
 [v0,v5,v18,v31,v39,v81],
 [v0,v6,v18,v24,v39,v81],
 [v0,v9,v18,v26,v39,v75],
 [v0,v10,v18,v26,v39,v75],
 [v0,v10,v18,v26,v39,v80],
 [v0,v13,v18,v26,v39,v75],
 [v0,v15,v18,v26,v34,v81],
 [v0,v18,v23,v26,v39,v80],
 [v0,v18,v26,v32,v39,v75]]
def g4_4 : List (List RealTile) := [[v0,v5,v18,v26,v39,v81],
 [v0,v9,v18,v26,v39,v81],
 [v0,v10,v18,v26,v39,v74],
 [v0,v10,v18,v26,v39,v81],
 [v0,v15,v18,v26,v40,v81],
 [v0,v16,v18,v26,v34,v81],
 [v0,v18,v24,v26,v39,v81],
 [v0,v18,v26,v39,v41,v70],
 [v0,v18,v26,v39,v52,v60]]
def g4_5 : List (List RealTile) := [[v0,v5,v15,v31,v40,v81],
 [v6,v16,v18,v24,v34,v81]]
def g4_6 : List (List RealTile) := [[v0,v1,v18,v26,v39,v80],
 [v0,v5,v18,v24,v39,v81]]
def raw4 : List (List (List RealTile)) := [g4_0,g4_1,g4_2,g4_3,g4_4,g4_5,g4_6]
def book4 : Book := raw4.map (List.map readTiles)
def g5_0 : List (List RealTile) := [[v0,v1,v5,v18,v24,v39,v80],
 [v0,v1,v5,v18,v24,v39,v81],
 [v0,v1,v5,v18,v31,v39,v80],
 [v0,v1,v9,v18,v26,v39,v74],
 [v0,v1,v9,v18,v26,v39,v75],
 [v0,v1,v9,v18,v26,v39,v80],
 [v0,v1,v10,v18,v26,v39,v74],
 [v0,v1,v13,v18,v26,v39,v74],
 [v0,v1,v15,v18,v26,v34,v80],
 [v0,v1,v15,v18,v26,v34,v81],
 [v0,v1,v15,v18,v26,v39,v80],
 [v0,v1,v18,v26,v32,v39,v74],
 [v0,v1,v18,v26,v39,v41,v66],
 [v0,v1,v18,v26,v39,v41,v67],
 [v0,v1,v18,v26,v39,v41,v78],
 [v0,v1,v18,v26,v39,v43,v66],
 [v0,v1,v18,v26,v39,v45,v60],
 [v0,v1,v18,v26,v39,v45,v61],
 [v0,v1,v18,v26,v39,v45,v66],
 [v0,v1,v18,v26,v39,v46,v60],
 [v0,v1,v18,v26,v39,v55,v60],
 [v0,v1,v18,v26,v39,v60,v80],
 [v0,v1,v18,v26,v39,v66,v74],
 [v0,v1,v18,v26,v39,v66,v80],
 [v0,v1,v18,v26,v39,v80],
 [v0,v2,v15,v18,v24,v38,v81],
 [v0,v4,v5,v18,v24,v39,v80],
 [v0,v4,v9,v18,v26,v39,v74],
 [v0,v4,v15,v18,v26,v34,v80],
 [v0,v4,v18,v26,v39,v41,v66],
 [v0,v4,v18,v26,v39,v45,v60],
 [v0,v5,v7,v18,v30,v34,v81],
 [v0,v5,v9,v18,v24,v39,v75],
 [v0,v5,v9,v18,v24,v39,v81],
 [v0,v5,v9,v18,v31,v39,v75],
 [v0,v5,v10,v18,v24,v39,v74],
 [v0,v5,v10,v18,v24,v39,v75],
 [v0,v5,v10,v18,v24,v39,v80],
 [v0,v5,v10,v18,v24,v39,v81],
 [v0,v5,v10,v18,v31,v39,v74],
 [v0,v5,v10,v21,v30,v34,v74],
 [v0,v5,v11,v18,v24,v39,v74],
 [v0,v5,v13,v18,v24,v39,v75],
 [v0,v5,v14,v18,v24,v39,v74],
 [v0,v5,v15,v18,v24,v34,v81],
 [v0,v5,v15,v18,v24,v39,v81],
 [v0,v5,v15,v18,v24,v68,v81],
 [v0,v5,v15,v18,v31,v34,v81],
 [v0,v5,v15,v18,v34,v65,v81],
 [v0,v5,v15,v18,v65,v68,v81],
 [v0,v5,v15,v24,v34,v64,v81],
 [v0,v5,v18,v23,v24,v39,v80],
 [v0,v5,v18,v24,v27,v39,v74],
 [v0,v5,v18,v24,v29,v39,v74],
 [v0,v5,v18,v24,v32,v39,v75],
 [v0,v5,v18,v24,v33,v39,v74],
 [v0,v5,v18,v24,v37,v39,v74],
 [v0,v5,v18,v24,v39,v41,v67],
 [v0,v5,v18,v24,v39,v41,v70],
 [v0,v5,v18,v24,v39,v41,v79],
 [v0,v5,v18,v24,v39,v43,v66],
 [v0,v5,v18,v24,v39,v43,v67],
 [v0,v5,v18,v24,v39,v43,v78],
 [v0,v5,v18,v24,v39,v45,v61],
 [v0,v5,v18,v24,v39,v45,v62],
 [v0,v5,v18,v24,v39,v45,v67],
 [v0,v5,v18,v24,v39,v46,v60],
 [v0,v5,v18,v24,v39,v46,v61],
 [v0,v5,v18,v24,v39,v46,v66],
 [v0,v5,v18,v24,v39,v46,v67],
 [v0,v5,v18,v24,v39,v50,v66],
 [v0,v5,v18,v24,v39,v52,v60],
 [v0,v5,v18,v24,v39,v55,v61],
 [v0,v5,v18,v24,v39,v56,v60],
 [v0,v5,v18,v24,v39,v60,v81],
 [v0,v5,v18,v24,v39,v61,v80],
 [v0,v5,v18,v24,v39,v61,v81],
 [v0,v5,v18,v24,v39,v66,v75],
 [v0,v5,v18,v24,v39,v66,v81],
 [v0,v5,v18,v24,v39,v67,v74],
 [v0,v5,v18,v24,v39,v67,v75],
 [v0,v5,v18,v24,v39,v67,v80],
 [v0,v5,v18,v24,v39,v67,v81],
 [v0,v5,v18,v24,v39,v81],
 [v0,v5,v18,v31,v39,v41,v67],
 [v0,v5,v18,v31,v39,v43,v66],
 [v0,v5,v18,v31,v39,v45,v61],
 [v0,v5,v18,v31,v39,v46,v60],
 [v0,v5,v21,v30,v34,v41,v67],
 [v0,v5,v21,v30,v34,v46,v60],
 [v0,v9,v10,v18,v26,v39,v74],
 [v0,v9,v15,v18,v26,v34,v75],
 [v0,v9,v15,v18,v26,v34,v81],
 [v0,v9,v15,v18,v26,v39,v75],
 [v0,v9,v18,v23,v26,v39,v74],
 [v0,v9,v18,v26,v39,v41,v61],
 [v0,v9,v18,v26,v39,v41,v62],
 [v0,v9,v18,v26,v39,v41,v67],
 [v0,v9,v18,v26,v39,v43,v60],
 [v0,v9,v18,v26,v39,v43,v61],
 [v0,v9,v18,v26,v39,v43,v66],
 [v0,v9,v18,v26,v39,v45,v61],
 [v0,v9,v18,v26,v39,v46,v60],
 [v0,v9,v18,v26,v39,v50,v60],
 [v0,v9,v18,v26,v39,v60,v75],
 [v0,v9,v18,v26,v39,v61,v74],
 [v0,v9,v18,v26,v39,v61,v75],
 [v0,v9,v18,v26,v39,v75],
 [v0,v10,v15,v18,v26,v34,v74],
 [v0,v10,v15,v18,v26,v34,v75],
 [v0,v10,v15,v18,v26,v34,v80],
 [v0,v10,v15,v18,v26,v34,v81],
 [v0,v10,v15,v18,v26,v39,v74],
 [v0,v10,v15,v19,v24,v38,v74],
 [v0,v10,v18,v26,v39,v41,v60],
 [v0,v10,v18,v26,v39,v41,v61],
 [v0,v10,v18,v26,v39,v41,v66],
 [v0,v10,v18,v26,v39,v41,v67],
 [v0,v10,v18,v26,v39,v43,v60],
 [v0,v10,v18,v26,v39,v45,v60],
 [v0,v10,v18,v26,v39,v46,v60],
 [v0,v10,v18,v26,v39,v60,v74],
 [v0,v10,v18,v26,v39,v74],
 [v0,v11,v15,v18,v26,v34,v74],
 [v0,v11,v18,v26,v39,v41,v60],
 [v0,v13,v15,v18,v26,v34,v75],
 [v0,v13,v18,v26,v39,v41,v61],
 [v0,v13,v18,v26,v39,v43,v60],
 [v0,v14,v15,v18,v26,v34,v74],
 [v0,v14,v18,v26,v39,v41,v60],
 [v0,v15,v18,v23,v26,v34,v80],
 [v0,v15,v18,v26,v27,v34,v74],
 [v0,v15,v18,v26,v29,v34,v74],
 [v0,v15,v18,v26,v32,v34,v75],
 [v0,v15,v18,v26,v33,v34,v74],
 [v0,v15,v18,v26,v34,v37,v74],
 [v0,v15,v18,v26,v34,v41,v67],
 [v0,v15,v18,v26,v34,v41,v70],
 [v0,v15,v18,v26,v34,v41,v79],
 [v0,v15,v18,v26,v34,v43,v66],
 [v0,v15,v18,v26,v34,v43,v67],
 [v0,v15,v18,v26,v34,v43,v78],
 [v0,v15,v18,v26,v34,v45,v61],
 [v0,v15,v18,v26,v34,v45,v62],
 [v0,v15,v18,v26,v34,v45,v67],
 [v0,v15,v18,v26,v34,v46,v60],
 [v0,v15,v18,v26,v34,v46,v61],
 [v0,v15,v18,v26,v34,v46,v66],
 [v0,v15,v18,v26,v34,v46,v67],
 [v0,v15,v18,v26,v34,v50,v66],
 [v0,v15,v18,v26,v34,v52,v60],
 [v0,v15,v18,v26,v34,v55,v61],
 [v0,v15,v18,v26,v34,v56,v60],
 [v0,v15,v18,v26,v34,v60,v81],
 [v0,v15,v18,v26,v34,v61,v80],
 [v0,v15,v18,v26,v34,v61,v81],
 [v0,v15,v18,v26,v34,v66,v75],
 [v0,v15,v18,v26,v34,v66,v81],
 [v0,v15,v18,v26,v34,v67,v74],
 [v0,v15,v18,v26,v34,v67,v75],
 [v0,v15,v18,v26,v34,v67,v80],
 [v0,v15,v18,v26,v34,v67,v81],
 [v0,v15,v18,v26,v34,v81],
 [v0,v15,v18,v26,v39,v41,v67],
 [v0,v15,v18,v26,v39,v43,v66],
 [v0,v15,v18,v26,v39,v45,v61],
 [v0,v15,v18,v26,v39,v46,v60],
 [v0,v15,v19,v24,v38,v41,v67],
 [v0,v15,v19,v24,v38,v46,v60],
 [v0,v18,v23,v26,v39,v41,v66],
 [v0,v18,v23,v26,v39,v45,v60],
 [v0,v18,v26,v27,v39,v41,v60],
 [v0,v18,v26,v32,v39,v41,v61],
 [v0,v18,v26,v32,v39,v43,v60],
 [v0,v18,v26,v33,v39,v41,v60],
 [v0,v18,v26,v39,v41,v60,v67],
 [v0,v18,v26,v39,v41,v61,v66],
 [v0,v18,v26,v39,v41,v61,v67],
 [v0,v18,v26,v39,v41,v66,v67],
 [v0,v18,v26,v39,v41,v67],
 [v0,v18,v26,v39,v43,v60,v66],
 [v0,v18,v26,v39,v43,v66],
 [v0,v18,v26,v39,v45,v60,v61],
 [v0,v18,v26,v39,v45,v61],
 [v0,v18,v26,v39,v46,v60],
 [v3,v10,v15,v18,v24,v38,v74],
 [v3,v15,v18,v24,v38,v41,v67],
 [v3,v15,v18,v24,v38,v46,v60],
 [v5,v8,v10,v18,v30,v34,v74],
 [v5,v8,v18,v30,v34,v41,v67],
 [v5,v8,v18,v30,v34,v46,v60],
 [v5,v15,v18,v24,v34,v42,v81]]
def g5_1 : List (List RealTile) := []
def g5_2 : List (List RealTile) := [[v0,v5,v18,v24,v39,v84,v86],
 [v0,v5,v18,v26,v39,v51,v80],
 [v0,v5,v18,v26,v39,v53,v80],
 [v0,v5,v18,v26,v39,v77,v80],
 [v0,v5,v18,v26,v39,v80,v86],
 [v0,v9,v18,v26,v39,v76,v77],
 [v0,v15,v18,v26,v34,v84,v86],
 [v0,v18,v24,v26,v39,v44,v80],
 [v0,v18,v24,v26,v39,v47,v80],
 [v0,v18,v24,v26,v39,v76,v80],
 [v0,v18,v24,v26,v39,v80,v84],
 [v0,v18,v26,v39,v44,v51,v66],
 [v0,v18,v26,v39,v47,v53,v60]]
def g5_3 : List (List RealTile) := []
def g5_4 : List (List RealTile) := [[v0,v1,v15,v18,v26,v40,v80],
 [v0,v5,v15,v18,v24,v40,v81],
 [v0,v9,v15,v18,v26,v40,v75],
 [v0,v10,v15,v18,v26,v40,v74],
 [v0,v15,v18,v26,v40,v41,v67],
 [v0,v15,v18,v26,v40,v43,v66],
 [v0,v15,v18,v26,v40,v45,v61],
 [v0,v15,v18,v26,v40,v46,v60]]
def g5_5 : List (List RealTile) := []
def g5_6 : List (List RealTile) := [[v0,v1,v6,v18,v24,v39,v80],
 [v0,v1,v16,v18,v26,v34,v80],
 [v0,v5,v16,v18,v24,v34,v81],
 [v0,v6,v9,v18,v24,v39,v75],
 [v0,v6,v10,v18,v24,v39,v74],
 [v0,v6,v15,v18,v24,v34,v81],
 [v0,v6,v18,v24,v39,v41,v67],
 [v0,v6,v18,v24,v39,v43,v66],
 [v0,v6,v18,v24,v39,v45,v61],
 [v0,v6,v18,v24,v39,v46,v60],
 [v0,v9,v16,v18,v26,v34,v75],
 [v0,v10,v16,v18,v26,v34,v74],
 [v0,v15,v18,v26,v35,v39,v75],
 [v0,v16,v18,v26,v34,v41,v67],
 [v0,v16,v18,v26,v34,v43,v66],
 [v0,v16,v18,v26,v34,v45,v61],
 [v0,v16,v18,v26,v34,v46,v60],
 [v0,v18,v24,v26,v38,v39,v80],
 [v0,v18,v26,v28,v38,v39,v74],
 [v0,v18,v26,v30,v39,v72,v74],
 [v0,v18,v26,v38,v39,v74,v89],
 [v0,v18,v26,v39,v41,v72,v89],
 [v1,v6,v16,v18,v24,v34,v80],
 [v6,v9,v16,v18,v24,v34,v75],
 [v6,v10,v16,v18,v24,v34,v74],
 [v6,v16,v18,v24,v34,v41,v67],
 [v6,v16,v18,v24,v34,v43,v66],
 [v6,v16,v18,v24,v34,v45,v61],
 [v6,v16,v18,v24,v34,v46,v60]]
def g5_7 : List (List RealTile) := []
def g5_8 : List (List RealTile) := [[v0,v1,v5,v15,v31,v40,v80],
 [v0,v5,v9,v15,v31,v40,v75],
 [v0,v5,v10,v15,v31,v40,v74],
 [v0,v5,v15,v31,v40,v41,v67],
 [v0,v5,v15,v31,v40,v43,v66],
 [v0,v5,v15,v31,v40,v45,v61],
 [v0,v5,v15,v31,v40,v46,v60]]
def g5_9 : List (List RealTile) := []
def g5_10 : List (List RealTile) := [[v0,v5,v18,v24,v26,v39,v80],
 [v0,v5,v18,v26,v28,v39,v80],
 [v0,v5,v18,v26,v30,v39,v80],
 [v0,v5,v18,v26,v39,v65,v80],
 [v0,v5,v18,v26,v39,v73,v80],
 [v0,v12,v18,v24,v26,v39,v80],
 [v0,v12,v18,v26,v28,v39,v74],
 [v0,v12,v18,v26,v30,v39,v74],
 [v0,v18,v24,v26,v39,v63,v80],
 [v0,v18,v24,v26,v39,v71,v80],
 [v0,v18,v26,v39,v41,v71,v73],
 [v0,v18,v26,v39,v45,v63,v65]]
def g5_11 : List (List RealTile) := []
def g5_12 : List (List RealTile) := [[v0,v5,v18,v24,v38,v39,v81],
 [v0,v10,v18,v26,v38,v39,v74],
 [v0,v15,v18,v26,v34,v38,v81],
 [v0,v15,v18,v26,v38,v39,v75],
 [v0,v17,v18,v26,v38,v39,v74],
 [v0,v18,v26,v38,v39,v41,v67],
 [v0,v18,v26,v38,v39,v46,v60]]
def g5_13 : List (List RealTile) := []
def g5_14 : List (List RealTile) := []
def g5_15 : List (List RealTile) := []
def g5_16 : List (List RealTile) := [[v0,v1,v5,v18,v26,v39,v80],
 [v0,v5,v9,v18,v26,v39,v75],
 [v0,v5,v10,v18,v26,v39,v74],
 [v0,v5,v15,v18,v26,v34,v81],
 [v0,v5,v18,v26,v39,v41,v67],
 [v0,v5,v18,v26,v39,v43,v66],
 [v0,v5,v18,v26,v39,v45,v61],
 [v0,v5,v18,v26,v39,v46,v60],
 [v0,v18,v24,v34,v44,v48,v81]]
def g5_17 : List (List RealTile) := []
def g5_18 : List (List RealTile) := []
def g5_19 : List (List RealTile) := []
def g5_20 : List (List RealTile) := [[v0,v1,v18,v26,v39,v82,v90],
 [v0,v5,v18,v24,v39,v83,v91],
 [v0,v15,v18,v26,v34,v83,v91],
 [v0,v15,v18,v26,v39,v57,v75],
 [v0,v15,v18,v26,v39,v58,v75],
 [v0,v15,v18,v26,v39,v75,v82],
 [v0,v15,v18,v26,v39,v75,v83],
 [v0,v18,v26,v34,v39,v48,v75],
 [v0,v18,v26,v34,v39,v49,v75],
 [v0,v18,v26,v34,v39,v75,v90],
 [v0,v18,v26,v34,v39,v75,v91],
 [v0,v18,v26,v39,v48,v57,v61],
 [v0,v18,v26,v39,v49,v58,v60]]
def g5_21 : List (List RealTile) := []
def g5_22 : List (List RealTile) := [[v0,v5,v18,v25,v26,v39,v80],
 [v0,v18,v20,v24,v26,v39,v80],
 [v0,v18,v26,v30,v34,v39,v75],
 [v0,v18,v26,v30,v36,v39,v74]]
def g5_23 : List (List RealTile) := []
def g5_24 : List (List RealTile) := [[v0,v1,v18,v26,v39,v41,v80],
 [v0,v1,v18,v26,v39,v45,v74],
 [v0,v1,v18,v26,v39,v45,v80],
 [v0,v1,v18,v26,v39,v74,v80],
 [v0,v5,v18,v24,v34,v48,v81],
 [v0,v5,v18,v24,v39,v41,v81],
 [v0,v5,v18,v24,v39,v43,v80],
 [v0,v5,v18,v24,v39,v43,v81],
 [v0,v5,v18,v24,v39,v45,v75],
 [v0,v5,v18,v24,v39,v45,v81],
 [v0,v5,v18,v24,v39,v46,v74],
 [v0,v5,v18,v24,v39,v46,v75],
 [v0,v5,v18,v24,v39,v46,v80],
 [v0,v5,v18,v24,v39,v46,v81],
 [v0,v5,v18,v24,v39,v74,v81],
 [v0,v5,v18,v24,v39,v75,v80],
 [v0,v5,v18,v24,v39,v75,v81],
 [v0,v5,v18,v24,v39,v80,v81],
 [v0,v9,v18,v26,v39,v41,v75],
 [v0,v9,v18,v26,v39,v43,v74],
 [v0,v9,v18,v26,v39,v43,v75],
 [v0,v9,v18,v26,v39,v74,v75],
 [v0,v10,v18,v26,v39,v41,v74],
 [v0,v15,v18,v24,v34,v44,v81],
 [v0,v15,v18,v26,v34,v41,v81],
 [v0,v15,v18,v26,v34,v43,v80],
 [v0,v15,v18,v26,v34,v43,v81],
 [v0,v15,v18,v26,v34,v45,v75],
 [v0,v15,v18,v26,v34,v45,v81],
 [v0,v15,v18,v26,v34,v46,v74],
 [v0,v15,v18,v26,v34,v46,v75],
 [v0,v15,v18,v26,v34,v46,v80],
 [v0,v15,v18,v26,v34,v46,v81],
 [v0,v15,v18,v26,v34,v74,v81],
 [v0,v15,v18,v26,v34,v75,v80],
 [v0,v15,v18,v26,v34,v75,v81],
 [v0,v15,v18,v26,v34,v80,v81],
 [v0,v18,v22,v26,v34,v39,v75],
 [v0,v18,v26,v39,v41,v43,v66],
 [v0,v18,v26,v39,v41,v45,v61],
 [v0,v18,v26,v39,v41,v46,v60],
 [v0,v18,v26,v39,v43,v45,v60],
 [v0,v18,v26,v39,v43,v46,v60],
 [v0,v18,v26,v39,v45,v46,v60]]
def g5_25 : List (List RealTile) := []
def g5_26 : List (List RealTile) := [[v0,v1,v18,v24,v26,v39,v80],
 [v0,v5,v18,v24,v30,v39,v81],
 [v0,v9,v18,v24,v26,v39,v75],
 [v0,v10,v18,v24,v26,v39,v74],
 [v0,v10,v18,v26,v30,v39,v74],
 [v0,v15,v18,v24,v26,v34,v81],
 [v0,v15,v18,v26,v30,v34,v81],
 [v0,v18,v24,v26,v39,v41,v67],
 [v0,v18,v24,v26,v39,v43,v66],
 [v0,v18,v24,v26,v39,v45,v61],
 [v0,v18,v24,v26,v39,v46,v60],
 [v0,v18,v26,v30,v39,v41,v67],
 [v0,v18,v26,v30,v39,v46,v60]]
def g5_27 : List (List RealTile) := []
def g5_28 : List (List RealTile) := [[v0,v1,v18,v26,v34,v39,v80],
 [v0,v5,v18,v24,v34,v39,v81],
 [v0,v9,v18,v26,v34,v39,v75],
 [v0,v10,v18,v26,v34,v39,v74],
 [v0,v15,v18,v26,v34,v39,v75],
 [v0,v15,v18,v26,v36,v39,v75],
 [v0,v15,v18,v26,v39,v68,v75],
 [v0,v15,v18,v26,v39,v69,v75],
 [v0,v17,v18,v26,v34,v39,v75],
 [v0,v17,v18,v26,v36,v39,v74],
 [v0,v18,v26,v34,v39,v41,v67],
 [v0,v18,v26,v34,v39,v43,v66],
 [v0,v18,v26,v34,v39,v45,v61],
 [v0,v18,v26,v34,v39,v46,v60],
 [v0,v18,v26,v34,v39,v75,v87],
 [v0,v18,v26,v34,v39,v75,v88],
 [v0,v18,v26,v39,v41,v69,v88],
 [v0,v18,v26,v39,v43,v68,v87]]
def g5_29 : List (List RealTile) := []
def g5_30 : List (List RealTile) := [[v0,v5,v18,v24,v39,v85,v92],
 [v0,v5,v18,v26,v39,v82,v92],
 [v0,v15,v18,v26,v34,v85,v92],
 [v0,v15,v18,v26,v39,v77,v85],
 [v0,v18,v24,v26,v39,v85,v90],
 [v0,v18,v26,v30,v39,v59,v74],
 [v0,v18,v26,v30,v39,v74,v85],
 [v0,v18,v26,v34,v39,v76,v92],
 [v0,v18,v26,v38,v39,v54,v74],
 [v0,v18,v26,v38,v39,v74,v92],
 [v0,v18,v26,v39,v54,v59,v60]]
def g5_31 : List (List RealTile) := []
def raw5 : List (List (List RealTile)) := [g5_0,g5_1,g5_2,g5_3,g5_4,g5_5,g5_6,g5_7,g5_8,g5_9,g5_10,g5_11,g5_12,g5_13,g5_14,g5_15,g5_16,g5_17,g5_18,g5_19,g5_20,g5_21,g5_22,g5_23,g5_24,g5_25,g5_26,g5_27,g5_28,g5_29,g5_30,g5_31]
def book5 : Book := raw5.map (List.map readTiles)
def g6_0 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v39,v75],
 [v0,v1,v5,v9,v18,v31,v39,v74],
 [v0,v1,v5,v10,v18,v24,v39,v74],
 [v0,v1,v5,v15,v18,v24,v34,v81],
 [v0,v1,v5,v15,v18,v31,v34,v80],
 [v0,v1,v5,v18,v24,v39,v41,v67],
 [v0,v1,v5,v18,v24,v39,v43,v66],
 [v0,v1,v5,v18,v24,v39,v45,v61],
 [v0,v1,v5,v18,v24,v39,v46,v60],
 [v0,v1,v5,v18,v31,v39,v41,v66],
 [v0,v1,v5,v18,v31,v39,v45,v60],
 [v0,v1,v9,v15,v18,v26,v34,v74],
 [v0,v1,v9,v15,v18,v26,v34,v80],
 [v0,v1,v9,v15,v18,v26,v39,v74],
 [v0,v1,v9,v18,v26,v39,v41,v60],
 [v0,v1,v9,v18,v26,v39,v41,v66],
 [v0,v1,v9,v18,v26,v39,v45,v60],
 [v0,v1,v9,v18,v26,v39,v60,v74],
 [v0,v1,v9,v18,v26,v39,v74],
 [v0,v1,v13,v15,v18,v26,v34,v74],
 [v0,v1,v13,v18,v26,v39,v41,v60],
 [v0,v1,v15,v18,v26,v32,v34,v74],
 [v0,v1,v15,v18,v26,v34,v41,v66],
 [v0,v1,v15,v18,v26,v34,v41,v78],
 [v0,v1,v15,v18,v26,v34,v45,v60],
 [v0,v1,v15,v18,v26,v34,v45,v66],
 [v0,v1,v15,v18,v26,v34,v55,v60],
 [v0,v1,v15,v18,v26,v34,v60,v80],
 [v0,v1,v15,v18,v26,v34,v66,v74],
 [v0,v1,v15,v18,v26,v34,v66,v80],
 [v0,v1,v15,v18,v26,v34,v80],
 [v0,v1,v15,v18,v26,v39,v41,v66],
 [v0,v1,v15,v18,v26,v39,v45,v60],
 [v0,v1,v18,v26,v32,v39,v41,v60],
 [v0,v1,v18,v26,v39,v41,v60,v66],
 [v0,v1,v18,v26,v39,v41,v66],
 [v0,v1,v18,v26,v39,v45,v60],
 [v0,v4,v9,v15,v18,v26,v34,v74],
 [v0,v4,v9,v18,v26,v39,v41,v60],
 [v0,v4,v15,v18,v26,v34,v41,v66],
 [v0,v4,v15,v18,v26,v34,v45,v60],
 [v0,v5,v9,v15,v18,v31,v34,v75],
 [v0,v5,v9,v18,v24,v39,v43,v61],
 [v0,v5,v9,v18,v24,v39,v61,v75],
 [v0,v5,v9,v18,v31,v39,v41,v61],
 [v0,v5,v9,v18,v31,v39,v43,v60],
 [v0,v5,v10,v15,v18,v24,v34,v75],
 [v0,v5,v10,v15,v18,v24,v34,v81],
 [v0,v5,v10,v15,v18,v31,v34,v74],
 [v0,v5,v10,v18,v24,v39,v41,v61],
 [v0,v5,v10,v18,v24,v39,v41,v67],
 [v0,v5,v10,v18,v24,v39,v43,v60],
 [v0,v5,v10,v18,v24,v39,v46,v60],
 [v0,v5,v10,v18,v31,v39,v41,v60],
 [v0,v5,v15,v18,v24,v34,v43,v67],
 [v0,v5,v15,v18,v24,v34,v46,v61],
 [v0,v5,v15,v18,v24,v34,v46,v67],
 [v0,v5,v15,v18,v24,v34,v61,v81],
 [v0,v5,v15,v18,v24,v34,v67,v75],
 [v0,v5,v15,v18,v24,v34,v67,v81],
 [v0,v5,v15,v18,v31,v34,v41,v67],
 [v0,v5,v15,v18,v31,v34,v43,v66],
 [v0,v5,v15,v18,v31,v34,v45,v61],
 [v0,v5,v15,v18,v31,v34,v46,v60],
 [v0,v5,v15,v22,v31,v34,v75],
 [v0,v5,v18,v24,v39,v41,v61,v67],
 [v0,v5,v18,v24,v39,v80],
 [v0,v9,v10,v15,v18,v26,v34,v74],
 [v0,v9,v10,v18,v26,v39,v41,v60],
 [v0,v9,v15,v18,v23,v26,v34,v74],
 [v0,v9,v15,v18,v26,v34,v41,v61],
 [v0,v9,v15,v18,v26,v34,v41,v62],
 [v0,v9,v15,v18,v26,v34,v41,v67],
 [v0,v9,v15,v18,v26,v34,v43,v60],
 [v0,v9,v15,v18,v26,v34,v43,v66],
 [v0,v9,v15,v18,v26,v34,v45,v61],
 [v0,v9,v15,v18,v26,v34,v46,v60],
 [v0,v9,v15,v18,v26,v34,v50,v60],
 [v0,v9,v15,v18,v26,v34,v60,v75],
 [v0,v9,v15,v18,v26,v34,v61,v74],
 [v0,v9,v15,v18,v26,v34,v75],
 [v0,v9,v15,v18,v26,v39,v41,v61],
 [v0,v9,v15,v18,v26,v39,v43,v60],
 [v0,v9,v18,v23,v26,v39,v41,v60],
 [v0,v9,v18,v26,v39,v41,v60,v61],
 [v0,v9,v18,v26,v39,v41,v61],
 [v0,v9,v18,v26,v39,v43,v60],
 [v0,v10,v15,v18,v26,v34,v41,v60],
 [v0,v10,v15,v18,v26,v34,v41,v66],
 [v0,v10,v15,v18,v26,v34,v45,v60],
 [v0,v10,v15,v18,v26,v34,v60,v74],
 [v0,v10,v15,v18,v26,v34,v74],
 [v0,v10,v15,v18,v26,v39,v41,v60],
 [v0,v10,v18,v26,v39,v41,v60],
 [v0,v11,v15,v18,v26,v34,v41,v60],
 [v0,v13,v15,v18,v26,v34,v41,v61],
 [v0,v13,v15,v18,v26,v34,v43,v60],
 [v0,v14,v15,v18,v26,v34,v41,v60],
 [v0,v15,v18,v23,v26,v34,v41,v66],
 [v0,v15,v18,v23,v26,v34,v45,v60],
 [v0,v15,v18,v26,v27,v34,v41,v60],
 [v0,v15,v18,v26,v32,v34,v41,v61],
 [v0,v15,v18,v26,v32,v34,v43,v60],
 [v0,v15,v18,v26,v33,v34,v41,v60],
 [v0,v15,v18,v26,v34,v41,v60,v67],
 [v0,v15,v18,v26,v34,v41,v61,v66],
 [v0,v15,v18,v26,v34,v41,v66,v67],
 [v0,v15,v18,v26,v34,v41,v67],
 [v0,v15,v18,v26,v34,v43,v60,v66],
 [v0,v15,v18,v26,v34,v43,v66],
 [v0,v15,v18,v26,v34,v45,v60,v61],
 [v0,v15,v18,v26,v34,v45,v61],
 [v0,v15,v18,v26,v34,v46,v60],
 [v0,v15,v18,v26,v34,v75],
 [v0,v15,v18,v26,v34,v75,v87]]
def g6_1 : List (List RealTile) := []
def g6_2 : List (List RealTile) := [[v0,v5,v9,v18,v24,v39,v76,v77],
 [v0,v5,v15,v18,v24,v34,v84,v86],
 [v0,v5,v18,v24,v26,v39,v41,v80],
 [v0,v5,v18,v24,v26,v39,v45,v74],
 [v0,v5,v18,v24,v26,v39,v45,v80],
 [v0,v5,v18,v24,v26,v39,v74,v80],
 [v0,v5,v18,v24,v39,v44,v51,v66],
 [v0,v5,v18,v24,v39,v47,v53,v60],
 [v0,v6,v15,v18,v24,v34,v39,v75],
 [v0,v9,v18,v24,v26,v39,v44,v74],
 [v0,v9,v18,v24,v26,v39,v74,v76],
 [v0,v15,v18,v24,v26,v34,v44,v80],
 [v0,v15,v18,v24,v26,v34,v47,v80],
 [v0,v15,v18,v24,v26,v34,v76,v80],
 [v0,v15,v18,v24,v26,v34,v80,v84],
 [v0,v18,v24,v26,v39,v41,v44,v66],
 [v0,v18,v24,v26,v39,v44,v45,v60],
 [v0,v18,v24,v26,v39,v45,v47,v60]]
def g6_3 : List (List RealTile) := []
def g6_4 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v40,v80],
 [v0,v5,v9,v15,v18,v24,v40,v75],
 [v0,v5,v10,v15,v18,v24,v40,v74],
 [v0,v5,v15,v18,v24,v40,v41,v67],
 [v0,v5,v15,v18,v24,v40,v43,v66],
 [v0,v5,v15,v18,v24,v40,v45,v61],
 [v0,v5,v15,v18,v24,v40,v46,v60],
 [v0,v5,v15,v20,v24,v40,v80],
 [v0,v5,v15,v31,v34,v40,v75]]
def g6_5 : List (List RealTile) := []
def g6_6 : List (List RealTile) := [[v0,v1,v6,v9,v18,v24,v39,v74],
 [v0,v1,v6,v15,v18,v24,v34,v80],
 [v0,v1,v6,v18,v24,v39,v41,v66],
 [v0,v1,v6,v18,v24,v39,v45,v60],
 [v0,v1,v9,v16,v18,v26,v34,v74],
 [v0,v1,v15,v18,v26,v35,v39,v74],
 [v0,v1,v16,v18,v26,v34,v41,v66],
 [v0,v1,v16,v18,v26,v34,v45,v60],
 [v0,v5,v18,v24,v28,v38,v39,v74],
 [v0,v5,v18,v24,v30,v39,v72,v74],
 [v0,v5,v18,v24,v38,v39,v74,v89],
 [v0,v5,v18,v24,v39,v41,v72,v89],
 [v0,v6,v9,v15,v18,v24,v34,v75],
 [v0,v6,v9,v18,v24,v39,v41,v61],
 [v0,v6,v9,v18,v24,v39,v43,v60],
 [v0,v6,v10,v15,v18,v24,v34,v74],
 [v0,v6,v10,v18,v24,v39,v41,v60],
 [v0,v6,v15,v18,v24,v34,v41,v67],
 [v0,v6,v15,v18,v24,v34,v43,v66],
 [v0,v6,v15,v18,v24,v34,v45,v61],
 [v0,v6,v15,v18,v24,v34,v46,v60],
 [v0,v9,v16,v18,v26,v34,v41,v61],
 [v0,v9,v16,v18,v26,v34,v43,v60],
 [v0,v10,v16,v18,v26,v34,v41,v60],
 [v0,v15,v16,v18,v26,v34,v75],
 [v0,v15,v18,v26,v34,v35,v75],
 [v0,v15,v18,v26,v35,v39,v41,v61],
 [v0,v15,v18,v26,v35,v39,v43,v60],
 [v1,v6,v9,v16,v18,v24,v34,v74],
 [v1,v6,v16,v18,v24,v34,v41,v66],
 [v1,v6,v16,v18,v24,v34,v45,v60],
 [v6,v9,v16,v18,v24,v34,v41,v61],
 [v6,v9,v16,v18,v24,v34,v43,v60],
 [v6,v10,v16,v18,v24,v34,v41,v60],
 [v6,v15,v16,v18,v24,v34,v75],
 [v6,v15,v18,v24,v34,v35,v75]]
def g6_7 : List (List RealTile) := []
def g6_8 : List (List RealTile) := [[v0,v1,v5,v9,v15,v31,v40,v74],
 [v0,v1,v5,v15,v31,v40,v41,v66],
 [v0,v1,v5,v15,v31,v40,v45,v60],
 [v0,v5,v9,v15,v31,v40,v41,v61],
 [v0,v5,v9,v15,v31,v40,v43,v60],
 [v0,v5,v10,v15,v31,v40,v41,v60]]
def g6_9 : List (List RealTile) := []
def g6_10 : List (List RealTile) := [[v0,v5,v12,v18,v24,v28,v39,v74],
 [v0,v5,v12,v18,v24,v30,v39,v74],
 [v0,v5,v18,v24,v39,v41,v71,v73],
 [v0,v5,v18,v24,v39,v45,v63,v65],
 [v0,v15,v18,v26,v30,v38,v40,v74]]
def g6_11 : List (List RealTile) := []
def g6_12 : List (List RealTile) := [[v0,v1,v15,v18,v26,v38,v39,v74],
 [v0,v5,v15,v18,v26,v34,v39,v75],
 [v0,v5,v17,v18,v26,v34,v39,v74],
 [v0,v5,v18,v24,v38,v39,v80],
 [v0,v5,v21,v30,v34,v38,v74],
 [v0,v10,v15,v18,v26,v34,v38,v74],
 [v0,v10,v18,v26,v38,v39,v41,v60],
 [v0,v15,v17,v18,v26,v34,v38,v74],
 [v0,v15,v18,v26,v34,v38,v41,v67],
 [v0,v15,v18,v26,v34,v38,v46,v60],
 [v0,v15,v18,v26,v34,v38,v75],
 [v0,v15,v18,v26,v38,v39,v41,v61],
 [v0,v15,v18,v26,v38,v39,v43,v60],
 [v0,v17,v18,v26,v38,v39,v41,v60],
 [v5,v8,v18,v30,v34,v38,v74]]
def g6_13 : List (List RealTile) := []
def g6_14 : List (List RealTile) := [[v0,v5,v15,v18,v24,v26,v40,v80]]
def g6_15 : List (List RealTile) := []
def g6_16 : List (List RealTile) := [[v0,v1,v5,v9,v18,v26,v39,v74],
 [v0,v1,v5,v15,v18,v26,v34,v80],
 [v0,v1,v5,v18,v26,v39,v41,v66],
 [v0,v1,v5,v18,v26,v39,v45,v60],
 [v0,v5,v9,v15,v18,v26,v34,v75],
 [v0,v5,v9,v18,v26,v39,v41,v61],
 [v0,v5,v9,v18,v26,v39,v43,v60],
 [v0,v5,v10,v15,v18,v26,v34,v74],
 [v0,v5,v10,v18,v26,v39,v41,v60],
 [v0,v5,v12,v18,v24,v39,v80],
 [v0,v5,v15,v18,v26,v34,v41,v67],
 [v0,v5,v15,v18,v26,v34,v43,v66],
 [v0,v5,v15,v18,v26,v34,v45,v61],
 [v0,v5,v15,v18,v26,v34,v46,v60],
 [v0,v5,v18,v24,v39,v63,v80],
 [v0,v5,v18,v24,v39,v71,v80],
 [v0,v18,v24,v34,v44,v46,v48,v60]]
def g6_17 : List (List RealTile) := []
def g6_18 : List (List RealTile) := []
def g6_19 : List (List RealTile) := []
def g6_20 : List (List RealTile) := [[v0,v1,v15,v18,v26,v34,v82,v90],
 [v0,v1,v15,v18,v26,v39,v57,v74],
 [v0,v1,v15,v18,v26,v39,v74,v82],
 [v0,v1,v18,v26,v34,v39,v48,v74],
 [v0,v1,v18,v26,v34,v39,v74,v90],
 [v0,v1,v18,v26,v39,v48,v57,v60],
 [v0,v5,v15,v18,v24,v34,v83,v91],
 [v0,v5,v15,v18,v24,v39,v58,v75],
 [v0,v5,v15,v18,v24,v39,v75,v83],
 [v0,v5,v18,v24,v34,v39,v49,v75],
 [v0,v5,v18,v24,v34,v39,v75,v91],
 [v0,v5,v18,v24,v39,v49,v58,v60],
 [v0,v15,v18,v26,v34,v39,v41,v75],
 [v0,v15,v18,v26,v34,v39,v43,v74],
 [v0,v15,v18,v26,v34,v39,v74,v75],
 [v0,v15,v18,v26,v34,v48,v57,v61],
 [v0,v15,v18,v26,v34,v57,v75],
 [v0,v15,v18,v26,v34,v75,v82],
 [v0,v15,v18,v26,v39,v41,v57,v61],
 [v0,v15,v18,v26,v39,v43,v57,v60],
 [v0,v18,v26,v34,v39,v41,v48,v61],
 [v0,v18,v26,v34,v39,v43,v48,v60]]
def g6_21 : List (List RealTile) := []
def g6_22 : List (List RealTile) := [[v0,v5,v9,v18,v25,v26,v39,v74],
 [v0,v5,v15,v18,v25,v26,v34,v80],
 [v0,v5,v18,v24,v30,v34,v39,v75],
 [v0,v5,v18,v24,v30,v36,v39,v74],
 [v0,v5,v18,v25,v26,v39,v41,v66],
 [v0,v5,v18,v25,v26,v39,v45,v60],
 [v0,v9,v18,v20,v24,v26,v39,v74],
 [v0,v15,v18,v20,v24,v26,v34,v80],
 [v0,v18,v20,v24,v26,v39,v41,v66],
 [v0,v18,v20,v24,v26,v39,v45,v60]]
def g6_23 : List (List RealTile) := []
def g6_24 : List (List RealTile) := [[v0,v1,v9,v18,v26,v39,v41,v74],
 [v0,v1,v15,v18,v26,v34,v41,v80],
 [v0,v1,v15,v18,v26,v34,v45,v74],
 [v0,v1,v15,v18,v26,v34,v45,v80],
 [v0,v1,v15,v18,v26,v34,v74,v80],
 [v0,v1,v18,v22,v26,v34,v39,v74],
 [v0,v1,v18,v26,v39,v41,v45,v60],
 [v0,v5,v9,v18,v24,v39,v43,v75],
 [v0,v5,v15,v18,v24,v34,v43,v81],
 [v0,v5,v15,v18,v24,v34,v46,v75],
 [v0,v5,v15,v18,v24,v34,v46,v81],
 [v0,v5,v15,v18,v24,v34,v75,v81],
 [v0,v5,v18,v24,v39,v43,v46,v60],
 [v0,v9,v15,v18,v26,v34,v41,v75],
 [v0,v9,v15,v18,v26,v34,v43,v74],
 [v0,v9,v15,v18,v26,v34,v74,v75],
 [v0,v9,v18,v26,v39,v41,v43,v60],
 [v0,v10,v15,v18,v26,v34,v41,v74],
 [v0,v15,v18,v26,v34,v41,v43,v66],
 [v0,v15,v18,v26,v34,v41,v45,v61],
 [v0,v15,v18,v26,v34,v41,v46,v60],
 [v0,v15,v18,v26,v34,v43,v45,v60],
 [v0,v15,v18,v26,v34,v45,v46,v60],
 [v0,v15,v18,v26,v34,v48,v75],
 [v0,v15,v18,v26,v34,v75,v90],
 [v0,v18,v22,v26,v34,v39,v41,v61],
 [v0,v18,v22,v26,v34,v39,v43,v60]]
def g6_25 : List (List RealTile) := []
def g6_26 : List (List RealTile) := [[v0,v5,v10,v18,v24,v30,v39,v74],
 [v0,v5,v15,v18,v24,v30,v34,v81],
 [v0,v5,v18,v24,v30,v39,v41,v67],
 [v0,v5,v18,v24,v30,v39,v46,v60],
 [v0,v5,v18,v24,v31,v39,v80]]
def g6_27 : List (List RealTile) := []
def g6_28 : List (List RealTile) := [[v0,v1,v5,v18,v24,v34,v39,v80],
 [v0,v1,v15,v18,v26,v34,v39,v75],
 [v0,v1,v15,v18,v26,v36,v39,v74],
 [v0,v1,v17,v18,v26,v34,v39,v74],
 [v0,v5,v9,v18,v24,v34,v39,v75],
 [v0,v5,v10,v18,v24,v34,v39,v74],
 [v0,v5,v15,v18,v24,v34,v39,v75],
 [v0,v5,v15,v18,v24,v39,v68,v75],
 [v0,v5,v18,v24,v34,v39,v41,v67],
 [v0,v5,v18,v24,v34,v39,v43,v66],
 [v0,v5,v18,v24,v34,v39,v45,v61],
 [v0,v5,v18,v24,v34,v39,v46,v60],
 [v0,v5,v18,v24,v34,v39,v75,v87],
 [v0,v5,v18,v24,v39,v43,v68,v87],
 [v0,v15,v17,v18,v26,v34,v36,v74],
 [v0,v15,v18,v22,v26,v34,v75],
 [v0,v15,v18,v26,v34,v36,v75],
 [v0,v15,v18,v26,v34,v39,v43,v61],
 [v0,v15,v18,v26,v34,v39,v61,v75],
 [v0,v15,v18,v26,v34,v41,v69,v88],
 [v0,v15,v18,v26,v34,v69,v75],
 [v0,v15,v18,v26,v36,v39,v41,v61],
 [v0,v15,v18,v26,v36,v39,v43,v60],
 [v0,v15,v18,v26,v39,v41,v61,v69],
 [v0,v17,v18,v26,v34,v39,v41,v61],
 [v0,v17,v18,v26,v34,v39,v43,v60],
 [v0,v17,v18,v26,v36,v39,v41,v60],
 [v0,v18,v26,v34,v39,v41,v61,v88]]
def g6_29 : List (List RealTile) := []
def g6_30 : List (List RealTile) := [[v0,v5,v15,v18,v26,v34,v82,v92],
 [v0,v5,v15,v18,v26,v39,v77,v82],
 [v0,v5,v18,v24,v30,v39,v59,v74],
 [v0,v5,v18,v24,v30,v39,v74,v85],
 [v0,v5,v18,v26,v34,v39,v54,v74],
 [v0,v5,v18,v26,v34,v39,v74,v92],
 [v0,v5,v18,v26,v39,v54,v57,v60],
 [v0,v15,v18,v26,v34,v38,v54,v74],
 [v0,v15,v18,v26,v34,v38,v74,v92],
 [v0,v15,v18,v26,v34,v39,v76,v77],
 [v0,v15,v18,v26,v34,v54,v59,v60],
 [v0,v15,v18,v26,v34,v77,v85],
 [v0,v15,v18,v26,v38,v39,v51,v74],
 [v0,v15,v18,v26,v38,v39,v74,v77],
 [v0,v15,v18,v26,v39,v51,v59,v60],
 [v0,v18,v26,v34,v39,v44,v54,v60],
 [v0,v18,v26,v38,v39,v41,v54,v60]]
def g6_31 : List (List RealTile) := []
def g6_32 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v39,v74],
 [v0,v1,v5,v9,v18,v24,v39,v80],
 [v0,v1,v5,v13,v18,v24,v39,v74],
 [v0,v1,v5,v15,v18,v24,v34,v80],
 [v0,v1,v5,v15,v18,v24,v39,v80],
 [v0,v1,v5,v15,v18,v24,v68,v80],
 [v0,v1,v5,v15,v18,v34,v65,v80],
 [v0,v1,v5,v15,v24,v34,v64,v80],
 [v0,v1,v5,v18,v24,v32,v39,v74],
 [v0,v1,v5,v18,v24,v39,v41,v66],
 [v0,v1,v5,v18,v24,v39,v41,v78],
 [v0,v1,v5,v18,v24,v39,v45,v60],
 [v0,v1,v5,v18,v24,v39,v45,v66],
 [v0,v1,v5,v18,v24,v39,v55,v60],
 [v0,v1,v5,v18,v24,v39,v60,v80],
 [v0,v1,v5,v18,v24,v39,v66,v74],
 [v0,v1,v5,v18,v24,v39,v66,v80],
 [v0,v1,v5,v18,v24,v39,v80],
 [v0,v1,v9,v15,v18,v26,v34,v75],
 [v0,v1,v9,v18,v26,v39,v41,v61],
 [v0,v1,v9,v18,v26,v39,v43,v60],
 [v0,v1,v10,v15,v18,v26,v34,v74],
 [v0,v1,v10,v18,v26,v39,v41,v60],
 [v0,v1,v15,v18,v26,v34,v41,v67],
 [v0,v1,v15,v18,v26,v34,v43,v66],
 [v0,v1,v15,v18,v26,v34,v45,v61],
 [v0,v1,v15,v18,v26,v34,v46,v60],
 [v0,v2,v10,v15,v18,v24,v38,v74],
 [v0,v2,v15,v18,v24,v38,v41,v67],
 [v0,v2,v15,v18,v24,v38,v46,v60],
 [v0,v4,v5,v9,v18,v24,v39,v74],
 [v0,v4,v5,v15,v18,v24,v34,v80],
 [v0,v4,v5,v18,v24,v39,v41,v66],
 [v0,v4,v5,v18,v24,v39,v45,v60],
 [v0,v5,v7,v10,v18,v30,v34,v74],
 [v0,v5,v7,v18,v30,v34,v41,v67],
 [v0,v5,v7,v18,v30,v34,v46,v60],
 [v0,v5,v9,v10,v18,v24,v39,v74],
 [v0,v5,v9,v15,v18,v24,v34,v75],
 [v0,v5,v9,v15,v18,v24,v34,v81],
 [v0,v5,v9,v15,v18,v24,v39,v75],
 [v0,v5,v9,v15,v18,v24,v68,v75],
 [v0,v5,v9,v15,v18,v34,v65,v75],
 [v0,v5,v9,v15,v24,v34,v64,v75],
 [v0,v5,v9,v18,v23,v24,v39,v74],
 [v0,v5,v9,v18,v24,v39,v41,v61],
 [v0,v5,v9,v18,v24,v39,v41,v62],
 [v0,v5,v9,v18,v24,v39,v41,v67],
 [v0,v5,v9,v18,v24,v39,v43,v60],
 [v0,v5,v9,v18,v24,v39,v43,v66],
 [v0,v5,v9,v18,v24,v39,v45,v61],
 [v0,v5,v9,v18,v24,v39,v46,v60],
 [v0,v5,v9,v18,v24,v39,v50,v60],
 [v0,v5,v9,v18,v24,v39,v60,v75],
 [v0,v5,v9,v18,v24,v39,v61,v74],
 [v0,v5,v9,v18,v24,v39,v75],
 [v0,v5,v10,v15,v18,v24,v34,v74],
 [v0,v5,v10,v15,v18,v24,v34,v80],
 [v0,v5,v10,v15,v18,v24,v39,v74],
 [v0,v5,v10,v15,v18,v24,v68,v74],
 [v0,v5,v10,v15,v18,v34,v65,v74],
 [v0,v5,v10,v15,v24,v34,v64,v74],
 [v0,v5,v10,v18,v24,v39,v41,v60],
 [v0,v5,v10,v18,v24,v39,v41,v66],
 [v0,v5,v10,v18,v24,v39,v45,v60],
 [v0,v5,v10,v18,v24,v39,v60,v74],
 [v0,v5,v10,v18,v24,v39,v74],
 [v0,v5,v10,v21,v30,v34,v41,v60],
 [v0,v5,v11,v15,v18,v24,v34,v74],
 [v0,v5,v11,v18,v24,v39,v41,v60],
 [v0,v5,v13,v15,v18,v24,v34,v75],
 [v0,v5,v13,v18,v24,v39,v41,v61],
 [v0,v5,v13,v18,v24,v39,v43,v60],
 [v0,v5,v14,v15,v18,v24,v34,v74],
 [v0,v5,v14,v18,v24,v39,v41,v60],
 [v0,v5,v15,v18,v23,v24,v34,v80],
 [v0,v5,v15,v18,v24,v27,v34,v74],
 [v0,v5,v15,v18,v24,v27,v68,v74],
 [v0,v5,v15,v18,v24,v29,v34,v74],
 [v0,v5,v15,v18,v24,v32,v34,v75],
 [v0,v5,v15,v18,v24,v33,v34,v74],
 [v0,v5,v15,v18,v24,v34,v37,v74],
 [v0,v5,v15,v18,v24,v34,v41,v67],
 [v0,v5,v15,v18,v24,v34,v41,v70],
 [v0,v5,v15,v18,v24,v34,v41,v79],
 [v0,v5,v15,v18,v24,v34,v43,v66],
 [v0,v5,v15,v18,v24,v34,v43,v78],
 [v0,v5,v15,v18,v24,v34,v45,v61],
 [v0,v5,v15,v18,v24,v34,v45,v62],
 [v0,v5,v15,v18,v24,v34,v45,v67],
 [v0,v5,v15,v18,v24,v34,v46,v60],
 [v0,v5,v15,v18,v24,v34,v46,v66],
 [v0,v5,v15,v18,v24,v34,v50,v66],
 [v0,v5,v15,v18,v24,v34,v52,v60],
 [v0,v5,v15,v18,v24,v34,v55,v61],
 [v0,v5,v15,v18,v24,v34,v56,v60],
 [v0,v5,v15,v18,v24,v34,v60,v81],
 [v0,v5,v15,v18,v24,v34,v61,v80],
 [v0,v5,v15,v18,v24,v34,v66,v75],
 [v0,v5,v15,v18,v24,v34,v66,v81],
 [v0,v5,v15,v18,v24,v34,v67,v74],
 [v0,v5,v15,v18,v24,v34,v67,v80],
 [v0,v5,v15,v18,v24,v34,v81],
 [v0,v5,v15,v18,v24,v39,v41,v67],
 [v0,v5,v15,v18,v24,v39,v43,v66],
 [v0,v5,v15,v18,v24,v39,v45,v61],
 [v0,v5,v15,v18,v24,v39,v46,v60],
 [v0,v5,v15,v18,v24,v41,v67,v68],
 [v0,v5,v15,v18,v24,v43,v66,v68],
 [v0,v5,v15,v18,v24,v45,v61,v68],
 [v0,v5,v15,v18,v24,v46,v60,v68],
 [v0,v5,v15,v18,v24,v52,v60,v68],
 [v0,v5,v15,v18,v33,v34,v65,v74],
 [v0,v5,v15,v18,v34,v41,v65,v67],
 [v0,v5,v15,v18,v34,v43,v65,v66],
 [v0,v5,v15,v18,v34,v45,v61,v65],
 [v0,v5,v15,v18,v34,v46,v60,v65],
 [v0,v5,v15,v18,v34,v56,v60,v65],
 [v0,v5,v15,v18,v41,v65,v67,v68],
 [v0,v5,v15,v24,v34,v41,v64,v67],
 [v0,v5,v15,v24,v34,v43,v64,v66],
 [v0,v5,v15,v24,v34,v45,v61,v64],
 [v0,v5,v15,v24,v34,v46,v60,v64],
 [v0,v5,v18,v23,v24,v39,v41,v66],
 [v0,v5,v18,v23,v24,v39,v45,v60],
 [v0,v5,v18,v24,v27,v39,v41,v60],
 [v0,v5,v18,v24,v32,v39,v41,v61],
 [v0,v5,v18,v24,v32,v39,v43,v60],
 [v0,v5,v18,v24,v33,v39,v41,v60],
 [v0,v5,v18,v24,v39,v41,v60,v67],
 [v0,v5,v18,v24,v39,v41,v61,v66],
 [v0,v5,v18,v24,v39,v41,v66,v67],
 [v0,v5,v18,v24,v39,v41,v67],
 [v0,v5,v18,v24,v39,v43,v60,v66],
 [v0,v5,v18,v24,v39,v43,v66],
 [v0,v5,v18,v24,v39,v45,v60,v61],
 [v0,v5,v18,v24,v39,v45,v61],
 [v0,v5,v18,v24,v39,v46,v60],
 [v0,v9,v15,v18,v26,v34,v43,v61],
 [v0,v9,v15,v18,v26,v34,v61,v75],
 [v0,v10,v15,v18,v26,v34,v41,v61],
 [v0,v10,v15,v18,v26,v34,v41,v67],
 [v0,v10,v15,v18,v26,v34,v43,v60],
 [v0,v10,v15,v18,v26,v34,v46,v60],
 [v0,v10,v15,v19,v24,v38,v41,v60],
 [v0,v15,v17,v18,v26,v34,v75],
 [v0,v15,v18,v26,v34,v40,v75],
 [v0,v15,v18,v26,v34,v41,v61,v67],
 [v0,v15,v18,v26,v34,v75,v88],
 [v0,v18,v24,v26,v30,v38,v39,v74],
 [v1,v5,v15,v18,v24,v34,v42,v80],
 [v3,v10,v15,v18,v24,v38,v41,v60],
 [v5,v8,v10,v18,v30,v34,v41,v60],
 [v5,v9,v15,v18,v24,v34,v42,v75],
 [v5,v10,v15,v18,v24,v34,v42,v74],
 [v5,v15,v18,v24,v34,v41,v42,v67],
 [v5,v15,v18,v24,v34,v42,v43,v66],
 [v5,v15,v18,v24,v34,v42,v45,v61],
 [v5,v15,v18,v24,v34,v42,v46,v60]]
def g6_33 : List (List RealTile) := []
def g6_34 : List (List RealTile) := [[v0,v5,v9,v18,v26,v39,v51,v74],
 [v0,v5,v9,v18,v26,v39,v74,v77],
 [v0,v5,v15,v18,v26,v34,v51,v80],
 [v0,v5,v15,v18,v26,v34,v53,v80],
 [v0,v5,v15,v18,v26,v34,v77,v80],
 [v0,v5,v15,v18,v26,v34,v80,v86],
 [v0,v5,v15,v24,v31,v40,v80],
 [v0,v5,v18,v26,v39,v41,v51,v66],
 [v0,v5,v18,v26,v39,v45,v51,v60],
 [v0,v5,v18,v26,v39,v45,v53,v60],
 [v0,v9,v15,v18,v26,v34,v76,v77],
 [v0,v9,v18,v26,v39,v44,v51,v60],
 [v0,v15,v18,v26,v34,v44,v51,v66],
 [v0,v15,v18,v26,v34,v47,v53,v60],
 [v0,v15,v18,v26,v34,v76,v92],
 [v0,v18,v26,v30,v34,v38,v39,v74]]
def g6_35 : List (List RealTile) := []
def g6_36 : List (List RealTile) := [[v0,v1,v9,v15,v18,v26,v40,v74],
 [v0,v1,v15,v18,v26,v40,v41,v66],
 [v0,v1,v15,v18,v26,v40,v45,v60],
 [v0,v5,v18,v24,v39,v85,v90],
 [v0,v9,v15,v18,v26,v40,v41,v61],
 [v0,v9,v15,v18,v26,v40,v43,v60],
 [v0,v10,v15,v18,v26,v40,v41,v60]]
def g6_37 : List (List RealTile) := []
def g6_38 : List (List RealTile) := [[v0,v1,v5,v16,v18,v24,v34,v80],
 [v0,v5,v9,v16,v18,v24,v34,v75],
 [v0,v5,v10,v16,v18,v24,v34,v74],
 [v0,v5,v15,v18,v24,v35,v39,v75],
 [v0,v5,v16,v18,v24,v34,v41,v67],
 [v0,v5,v16,v18,v24,v34,v43,v66],
 [v0,v5,v16,v18,v24,v34,v45,v61],
 [v0,v5,v16,v18,v24,v34,v46,v60],
 [v0,v5,v18,v24,v25,v39,v80],
 [v0,v5,v18,v24,v26,v34,v39,v80],
 [v0,v5,v18,v26,v28,v34,v39,v74],
 [v0,v5,v18,v26,v30,v39,v68,v74],
 [v0,v5,v18,v26,v34,v39,v74,v89],
 [v0,v5,v18,v26,v39,v41,v68,v89],
 [v0,v5,v18,v30,v31,v38,v39,v74],
 [v0,v9,v18,v24,v26,v38,v39,v74],
 [v0,v15,v18,v24,v26,v34,v38,v80],
 [v0,v15,v18,v24,v26,v39,v72,v74],
 [v0,v15,v18,v26,v28,v34,v38,v74],
 [v0,v15,v18,v26,v30,v34,v72,v74],
 [v0,v15,v18,v26,v30,v38,v39,v74],
 [v0,v15,v18,v26,v34,v38,v74,v89],
 [v0,v15,v18,v26,v34,v41,v72,v89],
 [v0,v15,v18,v26,v38,v39,v65,v74],
 [v0,v15,v18,v26,v39,v41,v65,v72],
 [v0,v18,v24,v26,v38,v39,v41,v66],
 [v0,v18,v24,v26,v38,v39,v45,v60],
 [v0,v18,v24,v26,v38,v39,v74,v87],
 [v0,v18,v24,v26,v39,v41,v72,v87],
 [v0,v18,v26,v28,v38,v39,v41,v60],
 [v0,v18,v26,v30,v34,v39,v63,v74],
 [v0,v18,v26,v30,v38,v39,v60,v74],
 [v0,v18,v26,v30,v38,v39,v74],
 [v0,v18,v26,v30,v39,v41,v60,v72],
 [v0,v18,v26,v34,v39,v41,v63,v89],
 [v0,v18,v26,v38,v39,v41,v60,v89],
 [v5,v16,v18,v24,v25,v34,v80]]
def g6_39 : List (List RealTile) := []
def g6_40 : List (List RealTile) := [[v0,v5,v18,v24,v39,v44,v80],
 [v0,v5,v18,v24,v39,v47,v80],
 [v0,v5,v18,v24,v39,v76,v80],
 [v0,v5,v18,v24,v39,v80,v84]]
def g6_41 : List (List RealTile) := []
def g6_42 : List (List RealTile) := [[v0,v5,v9,v18,v24,v26,v39,v74],
 [v0,v5,v9,v18,v24,v26,v39,v80],
 [v0,v5,v9,v18,v26,v28,v39,v74],
 [v0,v5,v9,v18,v26,v30,v39,v74],
 [v0,v5,v9,v18,v26,v39,v65,v74],
 [v0,v5,v13,v18,v24,v26,v39,v74],
 [v0,v5,v15,v18,v24,v26,v34,v80],
 [v0,v5,v15,v18,v24,v26,v39,v80],
 [v0,v5,v15,v18,v26,v28,v34,v80],
 [v0,v5,v15,v18,v26,v30,v34,v80],
 [v0,v5,v15,v18,v26,v34,v65,v80],
 [v0,v5,v15,v18,v26,v34,v73,v80],
 [v0,v5,v18,v24,v26,v32,v39,v74],
 [v0,v5,v18,v24,v26,v39,v41,v66],
 [v0,v5,v18,v24,v26,v39,v41,v78],
 [v0,v5,v18,v24,v26,v39,v45,v60],
 [v0,v5,v18,v24,v26,v39,v45,v66],
 [v0,v5,v18,v24,v26,v39,v55,v60],
 [v0,v5,v18,v24,v26,v39,v60,v80],
 [v0,v5,v18,v24,v26,v39,v66,v74],
 [v0,v5,v18,v24,v26,v39,v66,v80],
 [v0,v5,v18,v24,v26,v39,v80],
 [v0,v5,v18,v26,v28,v39,v41,v66],
 [v0,v5,v18,v26,v28,v39,v45,v60],
 [v0,v5,v18,v26,v30,v39,v41,v66],
 [v0,v5,v18,v26,v30,v39,v45,v60],
 [v0,v5,v18,v26,v39,v41,v65,v66],
 [v0,v5,v18,v26,v39,v41,v66,v73],
 [v0,v5,v18,v26,v39,v45,v60,v65],
 [v0,v9,v12,v18,v24,v26,v39,v74],
 [v0,v9,v18,v24,v26,v39,v63,v74],
 [v0,v9,v18,v26,v39,v41,v63,v65],
 [v0,v12,v15,v18,v24,v26,v34,v80],
 [v0,v12,v15,v18,v24,v26,v39,v74],
 [v0,v12,v15,v18,v26,v28,v34,v74],
 [v0,v12,v15,v18,v26,v30,v34,v74],
 [v0,v12,v18,v24,v26,v39,v41,v66],
 [v0,v12,v18,v24,v26,v39,v45,v60],
 [v0,v12,v18,v26,v28,v39,v41,v60],
 [v0,v12,v18,v26,v30,v39,v41,v60],
 [v0,v15,v18,v24,v26,v34,v63,v80],
 [v0,v15,v18,v24,v26,v34,v71,v80],
 [v0,v15,v18,v26,v34,v41,v71,v73],
 [v0,v15,v18,v26,v34,v45,v63,v65],
 [v0,v18,v24,v26,v39,v41,v63,v66],
 [v0,v18,v24,v26,v39,v41,v66,v71],
 [v0,v18,v24,v26,v39,v45,v60,v63]]
def g6_43 : List (List RealTile) := []
def g6_44 : List (List RealTile) := [[v0,v5,v10,v18,v24,v38,v39,v74],
 [v0,v5,v15,v18,v24,v34,v38,v81],
 [v0,v5,v15,v18,v24,v38,v39,v75],
 [v0,v5,v17,v18,v24,v38,v39,v74],
 [v0,v5,v18,v24,v38,v39,v41,v67],
 [v0,v5,v18,v24,v38,v39,v46,v60],
 [v0,v6,v18,v24,v30,v38,v39,v74],
 [v0,v16,v18,v26,v30,v34,v38,v74],
 [v6,v16,v18,v24,v30,v34,v38,v74]]
def g6_45 : List (List RealTile) := []
def g6_46 : List (List RealTile) := [[v0,v5,v15,v30,v31,v38,v40,v74],
 [v0,v5,v18,v24,v39,v82,v92]]
def g6_47 : List (List RealTile) := []
def g6_48 : List (List RealTile) := [[v0,v5,v16,v18,v24,v26,v34,v80]]
def g6_49 : List (List RealTile) := []
def g6_50 : List (List RealTile) := [[v0,v5,v18,v24,v39,v51,v80],
 [v0,v5,v18,v24,v39,v53,v80],
 [v0,v5,v18,v24,v39,v77,v80],
 [v0,v5,v18,v24,v39,v80,v86],
 [v0,v20,v22,v24,v30,v34,v38,v74]]
def g6_51 : List (List RealTile) := []
def g6_52 : List (List RealTile) := [[v0,v1,v5,v18,v24,v39,v82,v90],
 [v0,v5,v15,v18,v24,v39,v57,v75],
 [v0,v5,v15,v18,v24,v39,v75,v82],
 [v0,v5,v18,v24,v34,v39,v48,v75],
 [v0,v5,v18,v24,v34,v39,v75,v90],
 [v0,v5,v18,v24,v39,v48,v57,v61],
 [v0,v15,v18,v26,v34,v39,v43,v75],
 [v0,v15,v18,v26,v34,v49,v58,v60],
 [v0,v15,v18,v26,v34,v58,v75],
 [v0,v15,v18,v26,v34,v75,v83],
 [v0,v15,v18,v26,v39,v43,v58,v60],
 [v0,v18,v26,v34,v39,v43,v49,v60]]
def g6_53 : List (List RealTile) := []
def g6_54 : List (List RealTile) := [[v0,v1,v18,v26,v30,v34,v39,v74],
 [v0,v5,v6,v18,v24,v39,v80],
 [v0,v5,v18,v26,v30,v38,v39,v74],
 [v0,v15,v18,v24,v26,v34,v39,v75],
 [v0,v15,v18,v24,v26,v36,v39,v74],
 [v0,v15,v18,v26,v30,v34,v36,v74],
 [v0,v18,v26,v30,v34,v39,v41,v61],
 [v0,v18,v26,v30,v34,v39,v43,v60],
 [v0,v18,v26,v30,v36,v39,v41,v60],
 [v5,v6,v16,v18,v24,v34,v80],
 [v5,v15,v18,v25,v30,v35,v38,v74]]
def g6_55 : List (List RealTile) := []
def g6_56 : List (List RealTile) := [[v0,v1,v5,v18,v24,v34,v48,v80],
 [v0,v1,v5,v18,v24,v39,v41,v80],
 [v0,v1,v5,v18,v24,v39,v45,v74],
 [v0,v1,v5,v18,v24,v39,v45,v80],
 [v0,v1,v5,v18,v24,v39,v74,v80],
 [v0,v1,v15,v18,v24,v34,v44,v80],
 [v0,v5,v9,v18,v24,v34,v48,v75],
 [v0,v5,v9,v18,v24,v39,v41,v75],
 [v0,v5,v9,v18,v24,v39,v43,v74],
 [v0,v5,v9,v18,v24,v39,v74,v75],
 [v0,v5,v10,v18,v24,v34,v48,v74],
 [v0,v5,v10,v18,v24,v39,v41,v74],
 [v0,v5,v11,v18,v24,v34,v48,v74],
 [v0,v5,v15,v18,v24,v34,v41,v81],
 [v0,v5,v15,v18,v24,v34,v43,v80],
 [v0,v5,v15,v18,v24,v34,v45,v75],
 [v0,v5,v15,v18,v24,v34,v45,v81],
 [v0,v5,v15,v18,v24,v34,v46,v74],
 [v0,v5,v15,v18,v24,v34,v46,v80],
 [v0,v5,v15,v18,v24,v34,v74,v81],
 [v0,v5,v15,v18,v24,v34,v75,v80],
 [v0,v5,v15,v18,v24,v34,v80,v81],
 [v0,v5,v18,v22,v24,v34,v39,v75],
 [v0,v5,v18,v24,v34,v41,v48,v67],
 [v0,v5,v18,v24,v34,v41,v48,v70],
 [v0,v5,v18,v24,v34,v43,v48,v66],
 [v0,v5,v18,v24,v34,v45,v48,v61],
 [v0,v5,v18,v24,v34,v46,v48,v60],
 [v0,v5,v18,v24,v39,v41,v43,v66],
 [v0,v5,v18,v24,v39,v41,v45,v61],
 [v0,v5,v18,v24,v39,v41,v46,v60],
 [v0,v5,v18,v24,v39,v43,v45,v60],
 [v0,v5,v18,v24,v39,v45,v46,v60],
 [v0,v9,v15,v18,v24,v34,v44,v75],
 [v0,v9,v15,v18,v26,v34,v43,v75],
 [v0,v10,v15,v18,v24,v34,v44,v74],
 [v0,v14,v15,v18,v24,v34,v44,v74],
 [v0,v15,v18,v24,v34,v41,v44,v67],
 [v0,v15,v18,v24,v34,v41,v44,v79],
 [v0,v15,v18,v24,v34,v43,v44,v66],
 [v0,v15,v18,v24,v34,v44,v45,v61],
 [v0,v15,v18,v24,v34,v44,v46,v60],
 [v0,v15,v18,v26,v34,v43,v46,v60],
 [v0,v15,v18,v26,v34,v49,v75],
 [v0,v15,v18,v26,v34,v75,v91]]
def g6_57 : List (List RealTile) := []
def g6_58 : List (List RealTile) := [[v0,v1,v9,v18,v24,v26,v39,v74],
 [v0,v1,v15,v18,v24,v26,v34,v80],
 [v0,v1,v18,v24,v26,v39,v41,v66],
 [v0,v1,v18,v24,v26,v39,v45,v60],
 [v0,v5,v18,v24,v28,v39,v80],
 [v0,v5,v18,v24,v30,v39,v80],
 [v0,v5,v18,v24,v39,v65,v80],
 [v0,v5,v18,v24,v39,v73,v80],
 [v0,v9,v15,v18,v24,v26,v34,v75],
 [v0,v9,v18,v24,v26,v39,v41,v61],
 [v0,v9,v18,v24,v26,v39,v43,v60],
 [v0,v10,v15,v18,v24,v26,v34,v74],
 [v0,v10,v15,v18,v26,v30,v34,v74],
 [v0,v10,v18,v24,v26,v39,v41,v60],
 [v0,v10,v18,v26,v30,v39,v41,v60],
 [v0,v15,v18,v24,v26,v34,v41,v67],
 [v0,v15,v18,v24,v26,v34,v43,v66],
 [v0,v15,v18,v24,v26,v34,v45,v61],
 [v0,v15,v18,v24,v26,v34,v46,v60],
 [v0,v15,v18,v26,v30,v34,v41,v67],
 [v0,v15,v18,v26,v30,v34,v46,v60],
 [v0,v15,v18,v26,v30,v34,v75],
 [v0,v15,v19,v24,v30,v38,v74],
 [v3,v15,v18,v24,v30,v38,v74]]
def g6_59 : List (List RealTile) := []
def g6_60 : List (List RealTile) := [[v0,v1,v9,v18,v26,v34,v39,v74],
 [v0,v1,v15,v18,v26,v34,v39,v74],
 [v0,v1,v15,v18,v26,v39,v68,v74],
 [v0,v1,v18,v26,v34,v39,v41,v66],
 [v0,v1,v18,v26,v34,v39,v45,v60],
 [v0,v1,v18,v26,v34,v39,v74,v87],
 [v0,v1,v18,v26,v39,v41,v68,v87],
 [v0,v4,v15,v18,v26,v34,v39,v74],
 [v0,v5,v15,v18,v24,v36,v39,v75],
 [v0,v5,v15,v18,v24,v39,v69,v75],
 [v0,v5,v15,v18,v31,v34,v39,v75],
 [v0,v5,v17,v18,v24,v34,v39,v75],
 [v0,v5,v17,v18,v24,v36,v39,v74],
 [v0,v5,v18,v20,v24,v39,v80],
 [v0,v5,v18,v24,v34,v39,v75,v88],
 [v0,v5,v18,v24,v39,v41,v69,v88],
 [v0,v9,v18,v26,v34,v39,v41,v61],
 [v0,v9,v18,v26,v34,v39,v43,v60],
 [v0,v10,v18,v26,v34,v39,v41,v60],
 [v0,v15,v18,v23,v26,v34,v39,v74],
 [v0,v15,v18,v26,v34,v39,v41,v61],
 [v0,v15,v18,v26,v34,v39,v41,v62],
 [v0,v15,v18,v26,v34,v39,v43,v60],
 [v0,v15,v18,v26,v34,v39,v50,v60],
 [v0,v15,v18,v26,v34,v39,v60,v75],
 [v0,v15,v18,v26,v34,v39,v61,v74],
 [v0,v15,v18,v26,v34,v39,v75],
 [v0,v15,v18,v26,v34,v43,v68,v87],
 [v0,v15,v18,v26,v34,v68,v75],
 [v0,v15,v18,v26,v39,v41,v61,v68],
 [v0,v15,v18,v26,v39,v43,v60,v68],
 [v0,v18,v26,v34,v39,v41,v61,v87],
 [v0,v18,v26,v34,v39,v43,v60,v87]]
def g6_61 : List (List RealTile) := []
def g6_62 : List (List RealTile) := [[v0,v5,v15,v18,v24,v34,v85,v92],
 [v0,v5,v15,v18,v24,v39,v77,v85],
 [v0,v5,v18,v24,v26,v39,v82,v90],
 [v0,v5,v18,v24,v34,v39,v76,v92],
 [v0,v5,v18,v24,v38,v39,v54,v74],
 [v0,v5,v18,v24,v38,v39,v74,v92],
 [v0,v5,v18,v24,v39,v54,v59,v60],
 [v0,v5,v18,v26,v30,v39,v57,v74],
 [v0,v5,v18,v26,v30,v39,v74,v82],
 [v0,v15,v18,v24,v26,v34,v85,v90],
 [v0,v15,v18,v24,v26,v39,v59,v74],
 [v0,v15,v18,v24,v26,v39,v74,v85],
 [v0,v15,v18,v26,v30,v34,v59,v74],
 [v0,v15,v18,v26,v30,v34,v74,v85],
 [v0,v18,v24,v26,v34,v39,v76,v90],
 [v0,v18,v24,v26,v38,v39,v48,v74],
 [v0,v18,v24,v26,v38,v39,v74,v90],
 [v0,v18,v24,v26,v39,v48,v59,v60],
 [v0,v18,v26,v30,v34,v39,v44,v74],
 [v0,v18,v26,v30,v34,v39,v74,v76],
 [v0,v18,v26,v30,v38,v39,v41,v74],
 [v0,v18,v26,v30,v39,v41,v59,v60]]
def g6_63 : List (List RealTile) := []
def raw6 : List (List (List RealTile)) := [g6_0,g6_1,g6_2,g6_3,g6_4,g6_5,g6_6,g6_7,g6_8,g6_9,g6_10,g6_11,g6_12,g6_13,g6_14,g6_15,g6_16,g6_17,g6_18,g6_19,g6_20,g6_21,g6_22,g6_23,g6_24,g6_25,g6_26,g6_27,g6_28,g6_29,g6_30,g6_31,g6_32,g6_33,g6_34,g6_35,g6_36,g6_37,g6_38,g6_39,g6_40,g6_41,g6_42,g6_43,g6_44,g6_45,g6_46,g6_47,g6_48,g6_49,g6_50,g6_51,g6_52,g6_53,g6_54,g6_55,g6_56,g6_57,g6_58,g6_59,g6_60,g6_61,g6_62,g6_63]
def book6 : Book := raw6.map (List.map readTiles)
def g7_0 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v74],
 [v0,v1,v5,v18,v24,v30,v34,v39,v74],
 [v0,v1,v9,v18,v26,v34,v39,v41,v60],
 [v0,v1,v15,v18,v26,v34,v39,v74],
 [v0,v5,v9,v12,v18,v24,v39,v74],
 [v0,v5,v9,v15,v18,v24,v34,v76,v77],
 [v0,v5,v9,v18,v24,v38,v39,v74],
 [v0,v5,v10,v15,v18,v24,v34,v46,v60],
 [v0,v5,v10,v18,v24,v38,v39,v41,v60],
 [v0,v5,v11,v18,v24,v34,v41,v48,v60],
 [v0,v5,v12,v15,v18,v24,v34,v80],
 [v0,v5,v13,v18,v24,v26,v39,v41,v60],
 [v0,v5,v15,v18,v24,v25,v38,v39,v74],
 [v0,v5,v15,v18,v24,v30,v35,v38,v74],
 [v0,v5,v15,v18,v24,v34,v38,v80],
 [v0,v5,v15,v18,v26,v28,v34,v45,v60],
 [v0,v5,v15,v18,v26,v34,v41,v68,v89],
 [v0,v5,v15,v18,v31,v34,v75],
 [v0,v5,v18,v24,v26,v39,v41,v60,v66],
 [v0,v5,v18,v26,v30,v34,v39,v41,v74],
 [v0,v5,v18,v30,v31,v38,v39,v41,v60],
 [v0,v14,v15,v18,v24,v34,v41,v44,v60],
 [v0,v15,v18,v26,v30,v34,v38,v60,v74],
 [v1,v5,v9,v15,v18,v24,v34,v42,v74]]
def g7_1 : List (List RealTile) := []
def g7_2 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v39,v74],
 [v0,v1,v5,v15,v18,v26,v34,v41,v66],
 [v0,v1,v5,v18,v24,v34,v39,v48,v74],
 [v0,v1,v9,v15,v18,v26,v34,v43,v60],
 [v0,v2,v15,v18,v24,v30,v38,v74],
 [v0,v4,v15,v18,v26,v34,v74],
 [v0,v5,v9,v10,v15,v18,v24,v34,v74],
 [v0,v5,v9,v15,v18,v24,v34,v41,v75],
 [v0,v5,v9,v15,v24,v31,v40,v74],
 [v0,v5,v10,v16,v18,v24,v34,v41,v60],
 [v0,v5,v15,v18,v24,v34,v46,v60],
 [v0,v5,v15,v18,v24,v39,v43,v58,v60],
 [v0,v5,v15,v31,v34,v40,v41,v61],
 [v0,v5,v18,v24,v26,v39,v41,v66],
 [v0,v5,v18,v24,v32,v39,v74],
 [v0,v5,v18,v24,v38,v39,v41,v60,v89],
 [v0,v15,v16,v18,v26,v34,v41,v61],
 [v0,v15,v18,v26,v30,v34,v38,v74],
 [v0,v15,v18,v26,v34,v35,v43,v60],
 [v0,v15,v18,v26,v34,v36,v41,v61],
 [v0,v15,v18,v26,v34,v41,v61,v68],
 [v0,v15,v18,v26,v34,v41,v61,v88],
 [v5,v15,v18,v25,v30,v35,v38,v41,v60],
 [v5,v16,v18,v24,v25,v34,v45,v60]]
def g7_3 : List (List RealTile) := []
def g7_4 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v39,v41,v74],
 [v0,v1,v5,v15,v18,v24,v34,v41,v80],
 [v0,v1,v9,v15,v18,v26,v40,v41,v60],
 [v0,v5,v9,v15,v18,v24,v41,v61,v68],
 [v0,v5,v9,v18,v24,v26,v39,v60,v74],
 [v0,v5,v9,v18,v26,v39,v41,v60,v65],
 [v0,v5,v10,v15,v18,v24,v34,v41,v60],
 [v0,v5,v15,v18,v22,v24,v34,v75],
 [v0,v5,v15,v18,v24,v26,v34,v60,v80],
 [v0,v5,v15,v18,v24,v34,v44,v51,v66],
 [v0,v5,v15,v18,v24,v34,v49,v75],
 [v0,v5,v15,v18,v24,v34,v75,v83],
 [v0,v5,v18,v24,v30,v34,v38,v48,v74],
 [v0,v5,v18,v26,v28,v34,v39,v41,v60],
 [v0,v5,v18,v26,v34,v39,v41,v54,v60],
 [v0,v9,v18,v20,v24,v26,v39,v41,v60],
 [v0,v12,v15,v18,v24,v26,v34,v74],
 [v0,v15,v18,v24,v26,v34,v38,v74,v90],
 [v0,v15,v18,v24,v26,v34,v41,v44,v66],
 [v0,v15,v18,v24,v26,v34,v45,v47,v60],
 [v0,v15,v18,v24,v26,v38,v39,v60,v74],
 [v0,v15,v18,v26,v34,v39,v41,v43,v60],
 [v0,v15,v18,v26,v34,v74,v75],
 [v0,v15,v18,v26,v38,v39,v41,v60,v65],
 [v5,v10,v15,v18,v24,v34,v41,v42,v60]]
def g7_5 : List (List RealTile) := []
def g7_6 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v26,v34,v74],
 [v0,v1,v5,v15,v18,v24,v34,v45,v74],
 [v0,v1,v5,v15,v18,v24,v34,v66,v80],
 [v0,v1,v15,v18,v26,v39,v41,v57,v60],
 [v0,v1,v18,v26,v34,v39,v41,v60,v87],
 [v0,v5,v9,v18,v24,v26,v39,v74],
 [v0,v5,v10,v15,v18,v24,v39,v41,v60],
 [v0,v5,v11,v15,v18,v24,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v80],
 [v0,v5,v15,v18,v24,v34,v41,v61,v67],
 [v0,v5,v15,v18,v24,v68,v75],
 [v0,v5,v15,v18,v26,v34,v45,v60,v65],
 [v0,v5,v15,v18,v31,v34,v39,v41,v61],
 [v0,v5,v15,v30,v31,v34,v40,v74],
 [v0,v5,v18,v24,v38,v39,v74,v87],
 [v0,v5,v18,v24,v39,v41,v63,v66],
 [v0,v5,v18,v24,v39,v45,v53,v60],
 [v0,v9,v12,v18,v24,v26,v39,v41,v60],
 [v0,v9,v15,v18,v26,v34,v43,v60],
 [v0,v9,v18,v24,v26,v38,v39,v41,v60],
 [v0,v15,v17,v18,v26,v34,v41,v61],
 [v0,v15,v18,v20,v24,v26,v34,v45,v60],
 [v0,v15,v18,v24,v26,v38,v39,v74]]
def g7_7 : List (List RealTile) := []
def g7_8 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v75],
 [v0,v1,v5,v13,v18,v24,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v39,v74],
 [v0,v1,v5,v18,v24,v39,v41,v60,v66],
 [v0,v1,v15,v18,v26,v32,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v43,v66],
 [v0,v5,v9,v15,v18,v24,v34,v50,v60],
 [v0,v5,v9,v18,v24,v34,v43,v48,v60],
 [v0,v5,v9,v18,v24,v39,v74,v76],
 [v0,v5,v15,v18,v24,v34,v35,v75],
 [v0,v5,v15,v18,v24,v34,v39,v76,v77],
 [v0,v5,v15,v18,v24,v34,v43,v68,v87],
 [v0,v5,v15,v18,v24,v34,v47,v53,v60],
 [v0,v5,v15,v18,v24,v34,v76,v80],
 [v0,v5,v15,v18,v24,v38,v39,v41,v61],
 [v0,v5,v15,v22,v31,v34,v41,v61],
 [v0,v5,v16,v18,v24,v30,v34,v38,v74],
 [v0,v5,v18,v24,v28,v39,v45,v60],
 [v0,v5,v18,v24,v39,v41,v68,v89],
 [v0,v5,v18,v26,v30,v34,v39,v60,v74],
 [v0,v9,v15,v18,v24,v26,v34,v44,v74],
 [v0,v12,v15,v18,v24,v26,v34,v45,v60],
 [v0,v15,v18,v24,v26,v34,v36,v74],
 [v0,v15,v18,v24,v26,v34,v38,v45,v60],
 [v0,v15,v18,v26,v34,v43,v74]]
def g7_9 : List (List RealTile) := []
def g7_10 : List (List RealTile) := [[v0,v1,v5,v17,v18,v24,v34,v39,v74],
 [v0,v1,v5,v18,v24,v39,v41,v66],
 [v0,v1,v6,v9,v18,v24,v39,v41,v60],
 [v0,v1,v15,v18,v26,v34,v39,v43,v60],
 [v0,v5,v9,v15,v18,v24,v34,v60,v75],
 [v0,v5,v9,v18,v24,v26,v39,v45,v60],
 [v0,v5,v9,v18,v24,v39,v63,v74],
 [v0,v5,v10,v15,v18,v26,v34,v41,v60],
 [v0,v5,v12,v15,v18,v24,v30,v34,v74],
 [v0,v5,v15,v18,v23,v24,v34,v41,v66],
 [v0,v5,v15,v18,v24,v34,v39,v41,v75],
 [v0,v5,v15,v18,v24,v34,v63,v80],
 [v0,v5,v15,v19,v24,v30,v34,v74],
 [v0,v5,v15,v21,v24,v34,v38,v74],
 [v0,v5,v18,v24,v26,v39,v48,v57,v60],
 [v0,v5,v18,v24,v30,v39,v41,v59,v60],
 [v0,v5,v18,v24,v39,v55,v60],
 [v0,v5,v18,v26,v30,v34,v39,v74],
 [v0,v15,v18,v26,v30,v34,v74,v76],
 [v0,v18,v26,v30,v34,v38,v39,v41,v60],
 [v5,v15,v18,v24,v30,v34,v38,v42,v74]]
def g7_11 : List (List RealTile) := []
def g7_12 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v39,v60,v74],
 [v0,v1,v5,v15,v18,v24,v34,v60,v80],
 [v0,v1,v6,v15,v18,v24,v34,v45,v60],
 [v0,v1,v15,v18,v24,v34,v41,v44,v66],
 [v0,v4,v5,v9,v18,v24,v39,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v75],
 [v0,v5,v9,v16,v18,v24,v34,v43,v60],
 [v0,v5,v15,v18,v24,v30,v38,v39,v74],
 [v0,v5,v15,v18,v24,v35,v39,v43,v60],
 [v0,v5,v15,v18,v24,v36,v39,v41,v61],
 [v0,v5,v15,v18,v24,v39,v41,v61,v68],
 [v0,v5,v15,v18,v34,v41,v65,v72,v89],
 [v0,v5,v15,v18,v34,v45,v63,v65],
 [v0,v5,v18,v24,v26,v34,v39,v74,v90],
 [v0,v5,v18,v24,v34,v48,v80],
 [v0,v5,v18,v24,v39,v41,v66,v71],
 [v0,v15,v18,v26,v30,v34,v63,v74],
 [v0,v15,v18,v26,v34,v43,v60,v87],
 [v0,v18,v24,v26,v38,v39,v41,v60,v87],
 [v5,v6,v16,v18,v24,v34,v45,v60]]
def g7_13 : List (List RealTile) := []
def g7_14 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v39,v74],
 [v0,v1,v5,v10,v18,v24,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v80],
 [v0,v1,v5,v15,v18,v26,v34,v39,v74],
 [v0,v1,v5,v15,v18,v31,v34,v41,v66],
 [v0,v1,v5,v15,v18,v34,v45,v60,v65],
 [v0,v4,v5,v15,v18,v24,v34,v45,v60],
 [v0,v5,v9,v15,v18,v23,v24,v34,v74],
 [v0,v5,v9,v15,v18,v24,v34,v43,v60],
 [v0,v5,v15,v18,v24,v30,v34,v36,v74],
 [v0,v5,v15,v18,v24,v34,v85,v90],
 [v0,v5,v15,v18,v24,v39,v72,v74],
 [v0,v5,v17,v18,v24,v34,v39,v74],
 [v0,v5,v18,v24,v30,v34,v39,v43,v60],
 [v0,v5,v18,v24,v30,v38,v39,v41,v74],
 [v0,v5,v18,v24,v31,v39,v41,v66],
 [v0,v5,v18,v24,v39,v41,v66],
 [v0,v5,v18,v24,v39,v45,v60,v65],
 [v0,v5,v18,v24,v39,v82,v90],
 [v0,v15,v18,v26,v30,v38,v40,v41,v60],
 [v0,v15,v18,v26,v34,v39,v43,v60],
 [v5,v8,v15,v18,v24,v34,v38,v74],
 [v5,v9,v15,v18,v24,v34,v42,v43,v60]]
def g7_15 : List (List RealTile) := []
def g7_16 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v39,v75],
 [v0,v1,v9,v15,v18,v24,v34,v44,v74],
 [v0,v1,v15,v18,v26,v30,v34,v74],
 [v0,v5,v9,v15,v18,v24,v39,v43,v60],
 [v0,v5,v13,v15,v18,v24,v34,v41,v61],
 [v0,v5,v15,v18,v24,v30,v68,v72,v74],
 [v0,v5,v15,v18,v24,v34,v39,v50,v60],
 [v0,v5,v15,v18,v24,v34,v41,v61,v66],
 [v0,v5,v15,v18,v24,v34,v41,v71,v73],
 [v0,v5,v15,v18,v24,v34,v71,v80],
 [v0,v5,v15,v18,v26,v30,v34,v38,v74],
 [v0,v5,v15,v18,v26,v30,v34,v74,v82],
 [v0,v5,v15,v18,v26,v34,v41,v66,v73],
 [v0,v5,v15,v18,v26,v34,v74,v92],
 [v0,v5,v16,v18,v24,v34,v80],
 [v0,v5,v18,v24,v26,v34,v39,v45,v60],
 [v0,v5,v18,v24,v34,v39,v43,v48,v60],
 [v0,v5,v18,v26,v30,v39,v41,v57,v60],
 [v0,v9,v18,v24,v26,v39,v41,v60,v63],
 [v0,v15,v18,v24,v26,v34,v39,v44,v74],
 [v0,v15,v18,v26,v30,v34,v41,v60,v72],
 [v0,v15,v18,v26,v34,v41,v61],
 [v0,v15,v18,v26,v34,v43,v75],
 [v5,v6,v15,v18,v24,v30,v34,v35,v74]]
def g7_17 : List (List RealTile) := []
def g7_18 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v31,v34,v74],
 [v0,v1,v5,v9,v18,v24,v39,v45,v60],
 [v0,v1,v5,v18,v24,v39,v48,v57,v60],
 [v0,v1,v9,v15,v18,v26,v34,v41,v66],
 [v0,v1,v15,v18,v26,v34,v38,v74],
 [v0,v1,v15,v18,v26,v34,v41,v68,v87],
 [v0,v1,v15,v18,v26,v34,v48,v74],
 [v0,v1,v15,v18,v26,v34,v74,v82],
 [v0,v5,v9,v18,v24,v31,v39,v74],
 [v0,v5,v9,v18,v24,v39,v41,v43,v60],
 [v0,v5,v9,v18,v24,v39,v74],
 [v0,v5,v10,v18,v24,v39,v41,v60],
 [v0,v5,v12,v18,v24,v28,v39,v41,v60],
 [v0,v5,v15,v18,v24,v31,v34,v80],
 [v0,v5,v15,v18,v24,v34,v39,v60,v75],
 [v0,v5,v15,v18,v24,v34,v69,v75],
 [v0,v5,v15,v18,v24,v34,v75,v87],
 [v0,v5,v15,v18,v24,v34,v80],
 [v0,v5,v15,v18,v24,v34,v80,v86],
 [v0,v5,v18,v24,v28,v38,v39,v41,v60],
 [v0,v5,v18,v24,v38,v39,v41,v54,v60],
 [v0,v6,v9,v15,v18,v24,v34,v41,v61],
 [v0,v15,v18,v24,v26,v34,v45,v60,v63],
 [v0,v15,v18,v24,v26,v34,v74,v85],
 [v1,v6,v15,v18,v24,v34,v35,v74],
 [v3,v15,v18,v24,v38,v74],
 [v5,v15,v18,v24,v34,v42,v80]]
def g7_19 : List (List RealTile) := []
def g7_20 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v41,v66,v68],
 [v0,v1,v5,v18,v24,v34,v39,v74,v90],
 [v0,v1,v9,v18,v24,v26,v39,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v41,v67],
 [v0,v5,v9,v15,v18,v24,v34,v61,v74],
 [v0,v5,v9,v15,v18,v26,v34,v43,v60],
 [v0,v5,v9,v15,v18,v34,v41,v61,v65],
 [v0,v5,v9,v18,v26,v39,v41,v51,v60],
 [v0,v5,v15,v17,v18,v24,v34,v38,v74],
 [v0,v5,v15,v18,v24,v26,v38,v39,v74],
 [v0,v5,v15,v18,v24,v26,v39,v74,v82],
 [v0,v5,v15,v18,v24,v26,v40,v45,v60],
 [v0,v5,v15,v18,v24,v34,v39,v75],
 [v0,v5,v15,v18,v24,v34,v43,v45,v60],
 [v0,v5,v15,v18,v24,v39,v80],
 [v0,v5,v15,v18,v26,v30,v34,v68,v74],
 [v0,v6,v15,v18,v24,v34,v75],
 [v0,v6,v18,v24,v30,v38,v39,v41,v60],
 [v0,v10,v15,v18,v24,v34,v41,v44,v60],
 [v0,v15,v18,v24,v26,v39,v41,v60,v72],
 [v0,v15,v18,v26,v38,v39,v41,v51,v60],
 [v0,v18,v26,v30,v34,v39,v41,v60,v63]]
def g7_21 : List (List RealTile) := []
def g7_22 : List (List RealTile) := [[v0,v1,v5,v15,v31,v34,v40,v74],
 [v0,v1,v9,v16,v18,v26,v34,v41,v60],
 [v0,v1,v15,v16,v18,v26,v34,v74],
 [v0,v1,v15,v18,v24,v26,v34,v45,v60],
 [v0,v1,v15,v18,v26,v34,v36,v74],
 [v0,v1,v15,v18,v26,v34,v68,v74],
 [v0,v1,v15,v18,v26,v35,v39,v41,v60],
 [v0,v5,v10,v15,v18,v24,v34,v41,v61],
 [v0,v5,v10,v15,v18,v31,v34,v41,v60],
 [v0,v5,v15,v18,v23,v24,v34,v39,v74],
 [v0,v5,v15,v18,v24,v34,v39,v43,v60],
 [v0,v5,v15,v18,v26,v28,v34,v41,v66],
 [v0,v5,v15,v18,v26,v34,v45,v51,v60],
 [v0,v5,v15,v18,v34,v65,v75],
 [v0,v5,v18,v22,v24,v34,v39,v41,v61],
 [v0,v5,v18,v24,v26,v32,v39,v41,v60],
 [v0,v5,v18,v24,v30,v38,v39,v60,v74],
 [v0,v5,v18,v24,v39,v41,v72,v87],
 [v0,v5,v18,v24,v39,v41,v80],
 [v0,v5,v18,v24,v39,v44,v45,v60],
 [v0,v5,v18,v24,v39,v48,v59,v60],
 [v0,v5,v18,v30,v31,v34,v39,v74]]
def g7_23 : List (List RealTile) := []
def g7_24 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v68,v74],
 [v0,v1,v5,v9,v18,v24,v39,v43,v60],
 [v0,v1,v5,v18,v24,v34,v39,v45,v60],
 [v0,v1,v9,v15,v18,v26,v34,v41,v60],
 [v0,v1,v18,v26,v30,v34,v39,v41,v60],
 [v0,v5,v9,v18,v25,v26,v39,v41,v60],
 [v0,v5,v15,v17,v18,v24,v34,v36,v74],
 [v0,v5,v15,v18,v24,v26,v39,v68,v74],
 [v0,v5,v15,v18,v24,v30,v34,v74,v85],
 [v0,v5,v15,v18,v26,v39,v41,v65,v68],
 [v0,v5,v15,v18,v33,v34,v41,v60,v65],
 [v0,v5,v17,v18,v24,v34,v39,v43,v60],
 [v0,v5,v18,v24,v30,v38,v39,v74],
 [v0,v5,v18,v24,v30,v39,v74,v82],
 [v0,v5,v18,v24,v34,v39,v74,v89],
 [v0,v5,v18,v24,v39,v41,v66,v73],
 [v0,v5,v18,v24,v39,v45,v74],
 [v0,v5,v18,v24,v39,v66,v80],
 [v5,v15,v18,v25,v30,v34,v35,v74],
 [v5,v16,v18,v24,v25,v34,v41,v66]]
def g7_25 : List (List RealTile) := []
def g7_26 : List (List RealTile) := [[v0,v1,v5,v15,v18,v31,v34,v39,v74],
 [v0,v1,v9,v15,v18,v26,v39,v41,v60],
 [v0,v1,v15,v17,v18,v26,v34,v74],
 [v0,v1,v18,v26,v34,v39,v41,v48,v60],
 [v0,v5,v9,v15,v18,v24,v34,v45,v61],
 [v0,v5,v9,v15,v18,v26,v28,v34,v74],
 [v0,v5,v10,v15,v18,v24,v30,v34,v74],
 [v0,v5,v15,v18,v24,v26,v34,v41,v78],
 [v0,v5,v15,v18,v24,v34,v48,v57,v61],
 [v0,v5,v15,v18,v25,v26,v34,v45,v60],
 [v0,v5,v18,v24,v38,v39,v48,v74],
 [v0,v6,v15,v18,v24,v34,v39,v41,v61],
 [v0,v9,v10,v15,v18,v26,v34,v41,v60],
 [v0,v15,v18,v22,v24,v26,v34,v38,v74],
 [v0,v15,v18,v24,v30,v34,v38,v44,v74],
 [v0,v15,v18,v26,v34,v41,v57,v61]]
def g7_27 : List (List RealTile) := []
def g7_28 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v38,v39,v74],
 [v0,v1,v5,v15,v18,v24,v39,v74,v82],
 [v0,v1,v5,v15,v18,v24,v40,v45,v60],
 [v0,v1,v5,v15,v22,v31,v34,v74],
 [v0,v1,v5,v15,v24,v34,v45,v60,v64],
 [v0,v5,v9,v15,v18,v24,v34,v61,v75],
 [v0,v5,v9,v18,v24,v39,v43,v60],
 [v0,v5,v10,v15,v18,v24,v34,v38,v74],
 [v0,v5,v10,v15,v18,v24,v41,v60,v68],
 [v0,v5,v13,v15,v18,v24,v26,v34,v74],
 [v0,v5,v15,v18,v24,v26,v34,v66,v74],
 [v0,v5,v15,v18,v24,v27,v34,v41,v60],
 [v0,v5,v15,v18,v24,v34,v39,v61,v74],
 [v0,v5,v15,v18,v24,v34,v73,v80],
 [v0,v5,v15,v18,v24,v34,v80,v84],
 [v0,v5,v15,v18,v26,v34,v39,v43,v60],
 [v0,v5,v15,v18,v26,v34,v41,v65,v66],
 [v0,v5,v15,v18,v30,v31,v34,v38,v74],
 [v0,v5,v15,v24,v31,v38,v40,v74],
 [v0,v5,v18,v24,v30,v39,v68,v74],
 [v0,v9,v15,v18,v24,v26,v34,v41,v61],
 [v0,v15,v18,v20,v24,v26,v34,v41,v66],
 [v5,v9,v16,v18,v24,v25,v34,v74]]
def g7_29 : List (List RealTile) := []
def g7_30 : List (List RealTile) := [[v0,v1,v5,v18,v24,v32,v39,v41,v60],
 [v0,v1,v15,v18,v26,v34,v41,v45,v60],
 [v0,v5,v7,v10,v18,v30,v34,v41,v60],
 [v0,v5,v9,v18,v24,v34,v39,v41,v61],
 [v0,v5,v15,v18,v24,v34,v38,v74,v89],
 [v0,v5,v15,v18,v24,v34,v41,v69,v88],
 [v0,v5,v15,v20,v24,v40,v45,v60],
 [v0,v5,v18,v24,v28,v39,v41,v66],
 [v0,v5,v18,v24,v39,v45,v51,v60],
 [v0,v5,v18,v24,v39,v60,v80],
 [v0,v9,v15,v18,v24,v34,v43,v44,v60],
 [v0,v12,v15,v18,v24,v26,v34,v41,v66],
 [v0,v15,v18,v24,v26,v34,v38,v41,v66],
 [v0,v15,v18,v24,v26,v34,v75],
 [v0,v15,v18,v26,v30,v34,v43,v60],
 [v0,v18,v24,v26,v30,v38,v39,v41,v60],
 [v3,v15,v18,v24,v30,v38,v41,v60]]
def g7_31 : List (List RealTile) := []
def g7_32 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v36,v39,v74],
 [v0,v1,v5,v15,v18,v24,v39,v68,v74],
 [v0,v1,v15,v18,v26,v34,v39,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v43,v61],
 [v0,v5,v9,v15,v18,v24,v34,v46,v60],
 [v0,v5,v9,v15,v18,v26,v34,v65,v74],
 [v0,v5,v9,v15,v18,v31,v34,v43,v60],
 [v0,v5,v9,v18,v24,v26,v39,v41,v66],
 [v0,v5,v12,v15,v18,v24,v39,v74],
 [v0,v5,v15,v18,v24,v31,v38,v39,v74],
 [v0,v5,v15,v18,v24,v34,v53,v80],
 [v0,v5,v16,v18,v26,v30,v34,v74],
 [v0,v5,v18,v24,v26,v39,v41,v68,v87],
 [v0,v5,v18,v24,v39,v80],
 [v0,v9,v15,v18,v20,v24,v26,v34,v74],
 [v0,v9,v15,v18,v26,v34,v44,v51,v60],
 [v0,v15,v18,v24,v26,v34,v59,v74],
 [v0,v15,v18,v26,v34,v38,v43,v60],
 [v0,v15,v18,v26,v34,v40,v41,v61],
 [v0,v15,v18,v26,v34,v43,v48,v60],
 [v0,v16,v18,v26,v30,v34,v38,v41,v60],
 [v0,v18,v24,v26,v38,v39,v41,v48,v60],
 [v6,v15,v16,v18,v24,v34,v41,v61],
 [v6,v15,v18,v24,v34,v35,v43,v60]]
def g7_33 : List (List RealTile) := []
def g7_34 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v41,v78],
 [v0,v1,v6,v15,v18,v24,v34,v41,v66],
 [v0,v1,v17,v18,v26,v34,v39,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v41,v62],
 [v0,v5,v9,v15,v18,v24,v40,v41,v61],
 [v0,v5,v9,v15,v24,v34,v41,v61,v64],
 [v0,v5,v9,v18,v24,v28,v39,v74],
 [v0,v5,v15,v18,v24,v26,v34,v45,v66],
 [v0,v5,v15,v18,v24,v28,v34,v80],
 [v0,v5,v15,v18,v24,v30,v38,v68,v74],
 [v0,v5,v18,v22,v24,v26,v34,v39,v74],
 [v0,v5,v18,v24,v25,v39,v45,v60],
 [v0,v5,v18,v24,v30,v34,v39,v44,v74],
 [v0,v9,v12,v15,v18,v24,v26,v34,v74],
 [v0,v9,v15,v18,v24,v26,v34,v38,v74],
 [v0,v12,v15,v18,v26,v30,v34,v41,v60],
 [v0,v15,v18,v24,v34,v44,v80],
 [v5,v6,v16,v18,v24,v34,v41,v66]]
def g7_35 : List (List RealTile) := []
def g7_36 : List (List RealTile) := [[v0,v1,v5,v13,v15,v18,v24,v34,v74],
 [v0,v1,v5,v15,v18,v24,v34,v66,v74],
 [v0,v1,v5,v15,v18,v34,v41,v65,v66],
 [v0,v1,v15,v18,v26,v34,v74],
 [v0,v1,v15,v18,v26,v34,v74,v90],
 [v0,v4,v5,v15,v18,v24,v34,v41,v66],
 [v0,v5,v9,v15,v18,v24,v26,v34,v80],
 [v0,v5,v9,v18,v26,v30,v39,v41,v60],
 [v0,v5,v10,v15,v18,v24,v34,v41,v74],
 [v0,v5,v15,v18,v24,v26,v34,v74,v80],
 [v0,v5,v15,v18,v24,v30,v34,v75],
 [v0,v5,v15,v18,v24,v34,v39,v61,v75],
 [v0,v5,v15,v18,v24,v34,v82,v92],
 [v0,v5,v15,v18,v24,v36,v39,v74],
 [v0,v5,v15,v18,v24,v39,v41,v57,v61],
 [v0,v5,v15,v18,v41,v65,v68,v72,v89],
 [v0,v5,v15,v24,v34,v64,v75],
 [v0,v5,v15,v31,v34,v40,v43,v60],
 [v0,v5,v18,v24,v34,v39,v41,v61,v87],
 [v0,v5,v18,v24,v34,v48,v54,v59,v60],
 [v0,v5,v18,v24,v39,v41,v65,v66],
 [v0,v15,v16,v18,v26,v34,v43,v60],
 [v0,v15,v18,v24,v26,v34,v39,v41,v61],
 [v0,v15,v18,v26,v30,v38,v39,v41,v60],
 [v0,v15,v18,v26,v34,v36,v43,v60],
 [v0,v15,v18,v26,v34,v43,v60,v68],
 [v0,v15,v18,v26,v34,v76,v77],
 [v0,v15,v19,v24,v38,v74],
 [v0,v15,v20,v22,v24,v34,v38,v74]]
def g7_37 : List (List RealTile) := []
def g7_38 : List (List RealTile) := [[v0,v1,v6,v9,v15,v18,v24,v34,v74],
 [v0,v1,v9,v18,v26,v39,v41,v60],
 [v0,v5,v9,v15,v18,v24,v43,v60,v68],
 [v0,v5,v9,v18,v24,v26,v39,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v59,v74],
 [v0,v5,v15,v18,v24,v32,v34,v41,v61],
 [v0,v5,v15,v18,v24,v34,v38,v75],
 [v0,v5,v15,v18,v24,v34,v45,v46,v60],
 [v0,v5,v15,v18,v24,v34,v48,v75],
 [v0,v5,v15,v18,v24,v34,v75,v82],
 [v0,v5,v15,v18,v24,v39,v77,v82],
 [v0,v5,v15,v18,v26,v30,v34,v45,v60],
 [v0,v5,v16,v18,v24,v26,v34,v45,v60],
 [v0,v5,v18,v24,v26,v34,v39,v41,v66],
 [v0,v5,v18,v24,v30,v39,v41,v60,v72],
 [v0,v5,v18,v24,v34,v39,v44,v54,v60],
 [v0,v5,v18,v24,v34,v48,v57,v61],
 [v0,v5,v21,v30,v34,v74],
 [v0,v9,v15,v18,v23,v26,v34,v41,v60],
 [v0,v12,v15,v18,v24,v26,v39,v41,v60],
 [v0,v15,v18,v22,v26,v34,v41,v61],
 [v0,v15,v18,v26,v30,v34,v36,v41,v60],
 [v0,v15,v18,v26,v34,v41,v75],
 [v5,v6,v9,v16,v18,v24,v34,v74],
 [v6,v15,v16,v18,v24,v34,v38,v74]]
def g7_39 : List (List RealTile) := []
def g7_40 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v34,v65,v74],
 [v0,v1,v5,v9,v18,v24,v39,v41,v66],
 [v0,v1,v5,v18,v24,v39,v41,v68,v87],
 [v0,v1,v15,v18,v26,v34,v45,v60],
 [v0,v4,v5,v9,v15,v18,v24,v34,v74],
 [v0,v5,v9,v18,v24,v39,v65,v74],
 [v0,v5,v15,v18,v24,v26,v34,v45,v60],
 [v0,v5,v15,v18,v24,v34,v39,v43,v61],
 [v0,v5,v15,v18,v24,v34,v65,v80],
 [v0,v5,v15,v18,v26,v34,v39,v65,v74],
 [v0,v5,v15,v18,v31,v34,v39,v43,v60],
 [v0,v5,v18,v24,v28,v34,v39,v74],
 [v0,v5,v18,v24,v34,v38,v48,v54,v74],
 [v0,v5,v18,v24,v34,v39,v54,v74],
 [v0,v15,v17,v18,v26,v34,v43,v60],
 [v0,v15,v18,v20,v24,v26,v34,v39,v74],
 [v0,v15,v18,v24,v26,v34,v38,v74,v87],
 [v0,v15,v18,v24,v26,v34,v41,v63,v66],
 [v0,v15,v18,v26,v34,v39,v44,v51,v60]]
def g7_41 : List (List RealTile) := []
def g7_42 : List (List RealTile) := [[v0,v1,v5,v10,v15,v18,v24,v34,v74],
 [v0,v1,v5,v15,v18,v24,v34,v45,v66],
 [v0,v1,v5,v18,v22,v24,v34,v39,v74],
 [v0,v1,v5,v18,v24,v34,v45,v48,v60],
 [v0,v1,v9,v15,v18,v26,v34,v41,v61],
 [v0,v5,v9,v15,v18,v24,v34,v74,v75],
 [v0,v5,v9,v18,v24,v26,v34,v39,v74],
 [v0,v5,v15,v16,v18,v24,v34,v75],
 [v0,v5,v15,v18,v24,v26,v34,v45,v80],
 [v0,v5,v15,v18,v24,v26,v39,v45,v60],
 [v0,v5,v15,v18,v24,v26,v40,v41,v66],
 [v0,v5,v15,v18,v24,v34,v36,v75],
 [v0,v5,v15,v18,v24,v34,v39,v41,v62],
 [v0,v5,v15,v18,v24,v34,v41,v43,v66],
 [v0,v5,v15,v18,v24,v34,v54,v59,v60],
 [v0,v5,v15,v18,v24,v34,v68,v75],
 [v0,v5,v15,v18,v24,v34,v75,v88],
 [v0,v5,v15,v18,v24,v38,v39,v43,v60],
 [v0,v5,v15,v18,v24,v68,v80],
 [v0,v5,v15,v18,v26,v34,v77,v82],
 [v0,v5,v15,v20,v24,v30,v34,v40,v74],
 [v0,v5,v15,v22,v31,v34,v43,v60],
 [v0,v6,v10,v15,v18,v24,v34,v41,v60],
 [v0,v9,v15,v18,v24,v26,v34,v74,v76],
 [v0,v15,v18,v24,v26,v34,v38,v39,v74],
 [v0,v15,v18,v24,v26,v36,v39,v41,v60],
 [v0,v15,v18,v26,v34,v35,v41,v61],
 [v5,v8,v18,v30,v34,v74],
 [v5,v15,v16,v18,v24,v25,v34,v38,v74]]
def g7_43 : List (List RealTile) := []
def g7_44 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v80],
 [v0,v1,v5,v15,v18,v24,v34,v74,v80],
 [v0,v1,v15,v18,v24,v26,v34,v41,v66],
 [v0,v1,v15,v18,v26,v34,v75],
 [v0,v5,v6,v18,v24,v39,v45,v60],
 [v0,v5,v10,v15,v18,v24,v34,v60,v74],
 [v0,v5,v10,v15,v18,v34,v41,v60,v65],
 [v0,v5,v15,v17,v18,v26,v34,v74],
 [v0,v5,v15,v18,v24,v30,v34,v41,v67],
 [v0,v5,v15,v18,v24,v34,v43,v46,v60],
 [v0,v5,v15,v18,v24,v34,v76,v92],
 [v0,v5,v15,v18,v26,v30,v34,v57,v74],
 [v0,v5,v15,v18,v26,v34,v41,v51,v66],
 [v0,v5,v18,v22,v24,v30,v34,v38,v74],
 [v0,v5,v18,v24,v26,v39,v41,v45,v60],
 [v0,v5,v18,v24,v38,v39,v74,v90],
 [v0,v5,v18,v24,v39,v41,v44,v66],
 [v0,v5,v18,v24,v39,v45,v47,v60],
 [v0,v9,v15,v18,v24,v26,v34,v63,v74],
 [v0,v9,v15,v18,v26,v34,v41,v60,v61],
 [v0,v9,v15,v18,v26,v34,v41,v63,v65],
 [v0,v15,v17,v18,v26,v34,v38,v41,v60],
 [v0,v15,v18,v26,v34,v38,v65,v74],
 [v0,v15,v18,v26,v34,v50,v60]]
def g7_45 : List (List RealTile) := []
def g7_46 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v39,v41,v60],
 [v0,v1,v5,v16,v18,v24,v34,v45,v60],
 [v0,v1,v5,v18,v24,v34,v39,v41,v66],
 [v0,v1,v6,v15,v18,v24,v34,v39,v74],
 [v0,v1,v15,v18,v26,v34,v57,v74],
 [v0,v5,v9,v15,v18,v24,v26,v40,v74],
 [v0,v5,v9,v15,v18,v24,v34,v43,v74],
 [v0,v5,v9,v15,v18,v26,v34,v74,v77],
 [v0,v5,v10,v15,v18,v24,v34,v74],
 [v0,v5,v12,v15,v18,v24,v28,v34,v74],
 [v0,v5,v15,v17,v18,v24,v34,v75],
 [v0,v5,v15,v18,v24,v28,v34,v38,v74],
 [v0,v5,v15,v18,v24,v34,v38,v41,v67],
 [v0,v5,v15,v18,v24,v34,v38,v54,v74],
 [v0,v5,v15,v18,v24,v34,v41,v72,v89],
 [v0,v5,v15,v18,v24,v36,v39,v43,v60],
 [v0,v5,v15,v18,v24,v39,v43,v60,v68],
 [v0,v5,v15,v18,v24,v39,v74,v85],
 [v0,v5,v15,v18,v24,v43,v68,v87],
 [v0,v5,v18,v20,v24,v39,v45,v60],
 [v0,v5,v18,v24,v30,v39,v45,v60],
 [v0,v9,v15,v18,v26,v34,v41,v61],
 [v0,v15,v18,v23,v26,v34,v39,v41,v60],
 [v0,v15,v18,v24,v26,v34,v41,v66,v71],
 [v0,v15,v18,v26,v34,v60,v75],
 [v5,v15,v18,v24,v25,v35,v38,v74]]
def g7_47 : List (List RealTile) := []
def g7_48 : List (List RealTile) := [[v0,v1,v5,v9,v15,v31,v40,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v43,v66],
 [v0,v1,v5,v15,v18,v24,v34,v45,v60],
 [v0,v1,v9,v15,v18,v24,v26,v34,v74],
 [v0,v4,v5,v15,v18,v24,v34,v39,v74],
 [v0,v5,v9,v10,v18,v24,v39,v41,v60],
 [v0,v5,v9,v15,v18,v26,v34,v51,v74],
 [v0,v5,v9,v18,v24,v34,v41,v48,v61],
 [v0,v5,v9,v18,v24,v39,v44,v74],
 [v0,v5,v12,v18,v24,v39,v45,v60],
 [v0,v5,v15,v18,v24,v26,v39,v57,v74],
 [v0,v5,v15,v18,v24,v34,v44,v80],
 [v0,v5,v15,v18,v25,v26,v34,v41,v66],
 [v0,v5,v15,v18,v26,v34,v54,v57,v60],
 [v0,v5,v18,v24,v26,v34,v39,v74,v87],
 [v0,v5,v18,v24,v38,v39,v45,v60],
 [v0,v6,v15,v18,v24,v30,v34,v38,v74],
 [v0,v15,v17,v18,v26,v34,v36,v41,v60],
 [v0,v15,v18,v26,v34,v75],
 [v0,v15,v19,v24,v30,v38,v41,v60],
 [v0,v18,v26,v30,v38,v39,v41,v60],
 [v1,v5,v15,v18,v24,v34,v42,v45,v60]]
def g7_49 : List (List RealTile) := []
def g7_50 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v34,v39,v74],
 [v0,v1,v5,v15,v18,v24,v34,v45,v80],
 [v0,v1,v5,v15,v18,v24,v39,v45,v60],
 [v0,v1,v5,v15,v18,v24,v40,v41,v66],
 [v0,v1,v5,v15,v24,v34,v41,v64,v66],
 [v0,v1,v15,v18,v26,v34,v39,v41,v61],
 [v0,v5,v10,v15,v18,v24,v34,v45,v60],
 [v0,v5,v13,v15,v18,v24,v34,v43,v60],
 [v0,v5,v15,v18,v24,v26,v32,v34,v74],
 [v0,v5,v15,v18,v24,v34,v39,v74,v75],
 [v0,v5,v15,v18,v24,v34,v43,v60,v66],
 [v0,v5,v15,v18,v24,v34,v77,v85],
 [v0,v5,v15,v18,v26,v30,v34,v40,v74],
 [v0,v5,v15,v18,v30,v34,v38,v65,v74],
 [v0,v5,v15,v24,v31,v40,v45,v60],
 [v0,v5,v18,v24,v34,v39,v41,v63,v89],
 [v0,v5,v18,v24,v34,v48,v75],
 [v0,v10,v15,v18,v26,v30,v34,v41,v60],
 [v0,v15,v18,v20,v24,v30,v34,v38,v74],
 [v0,v15,v18,v23,v26,v34,v74],
 [v0,v15,v18,v24,v26,v34,v39,v74,v76],
 [v0,v15,v18,v26,v30,v34,v44,v74],
 [v0,v15,v18,v26,v34,v43,v60]]
def g7_51 : List (List RealTile) := []
def g7_52 : List (List RealTile) := [[v0,v1,v5,v9,v18,v26,v39,v41,v60],
 [v0,v1,v5,v18,v24,v39,v41,v45,v60],
 [v0,v1,v15,v18,v26,v34,v40,v74],
 [v0,v1,v15,v18,v26,v38,v39,v41,v60],
 [v0,v2,v10,v15,v18,v24,v38,v41,v60],
 [v0,v5,v9,v15,v18,v25,v26,v34,v74],
 [v0,v5,v9,v16,v18,v24,v34,v41,v61],
 [v0,v5,v15,v18,v24,v27,v41,v60,v68],
 [v0,v5,v15,v18,v24,v34,v43,v66],
 [v0,v5,v15,v18,v24,v34,v75,v91],
 [v0,v5,v15,v18,v24,v35,v39,v41,v61],
 [v0,v5,v15,v20,v24,v40,v41,v66],
 [v0,v5,v17,v18,v26,v34,v39,v41,v60],
 [v0,v5,v18,v24,v30,v39,v57,v74],
 [v0,v5,v18,v24,v39,v41,v51,v66],
 [v0,v5,v18,v24,v39,v41,v78],
 [v0,v5,v21,v30,v34,v38,v41,v60],
 [v0,v6,v9,v15,v18,v24,v34,v43,v60],
 [v0,v10,v15,v18,v24,v26,v34,v41,v60],
 [v0,v10,v15,v18,v26,v34,v38,v41,v60],
 [v0,v15,v18,v24,v26,v34,v39,v63,v74],
 [v0,v15,v18,v26,v34,v39,v41,v60,v61],
 [v0,v15,v18,v26,v34,v39,v41,v63,v65],
 [v0,v15,v18,v26,v34,v41,v61,v69],
 [v0,v15,v18,v26,v34,v41,v61,v87],
 [v0,v18,v24,v26,v34,v39,v44,v48,v60],
 [v0,v18,v24,v34,v44,v48,v54,v59,v60],
 [v1,v6,v9,v16,v18,v24,v34,v41,v60],
 [v1,v6,v15,v16,v18,v24,v34,v74]]
def g7_53 : List (List RealTile) := []
def g7_54 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v40,v74],
 [v0,v1,v5,v9,v15,v24,v34,v64,v74],
 [v0,v1,v5,v15,v18,v26,v34,v45,v60],
 [v0,v5,v9,v15,v18,v24,v34,v41,v61],
 [v0,v5,v9,v15,v18,v24,v34,v43,v75],
 [v0,v5,v9,v15,v18,v34,v43,v60,v65],
 [v0,v5,v9,v18,v24,v39,v44,v51,v60],
 [v0,v5,v9,v18,v24,v39,v74,v77],
 [v0,v5,v10,v18,v24,v34,v39,v41,v60],
 [v0,v5,v13,v18,v24,v39,v74],
 [v0,v5,v15,v18,v24,v34,v39,v43,v74],
 [v0,v5,v15,v18,v24,v34,v49,v58,v60],
 [v0,v5,v15,v18,v24,v34,v77,v80],
 [v0,v5,v15,v18,v24,v38,v39,v65,v74],
 [v0,v5,v15,v18,v26,v34,v39,v74,v77],
 [v0,v5,v15,v18,v26,v34,v74,v89],
 [v0,v5,v18,v24,v26,v39,v45,v60],
 [v0,v5,v18,v24,v30,v34,v39,v41,v61],
 [v0,v5,v18,v24,v39,v66,v74],
 [v0,v9,v18,v24,v26,v39,v41,v44,v60],
 [v0,v15,v18,v24,v30,v34,v44,v59,v74],
 [v0,v15,v18,v26,v34,v38,v41,v60,v89],
 [v0,v15,v18,v26,v34,v39,v41,v61],
 [v0,v15,v18,v26,v34,v44,v54,v60],
 [v5,v9,v15,v18,v24,v34,v41,v42,v61]]
def g7_55 : List (List RealTile) := []
def g7_56 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v39,v57,v74],
 [v0,v1,v5,v18,v24,v34,v39,v74,v87],
 [v0,v1,v9,v15,v18,v26,v34,v41,v74],
 [v0,v1,v15,v18,v24,v26,v34,v39,v74],
 [v0,v1,v15,v18,v26,v36,v39,v41,v60],
 [v0,v1,v15,v18,v26,v39,v41,v60,v68],
 [v0,v5,v6,v18,v24,v30,v34,v39,v74],
 [v0,v5,v7,v18,v30,v34,v38,v74],
 [v0,v5,v9,v15,v18,v24,v39,v41,v61],
 [v0,v5,v9,v15,v20,v24,v40,v74],
 [v0,v5,v9,v18,v24,v39,v51,v74],
 [v0,v5,v10,v15,v18,v24,v34,v43,v60],
 [v0,v5,v12,v18,v24,v30,v39,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v46,v60],
 [v0,v5,v15,v18,v24,v34,v41,v66,v67],
 [v0,v5,v15,v18,v24,v34,v51,v80],
 [v0,v5,v15,v18,v24,v34,v75],
 [v0,v5,v15,v18,v24,v34,v75,v90],
 [v0,v5,v15,v18,v26,v34,v39,v51,v74],
 [v0,v5,v18,v22,v24,v34,v39,v43,v60],
 [v0,v5,v18,v24,v25,v39,v41,v66],
 [v0,v5,v18,v24,v34,v39,v41,v48,v61],
 [v0,v5,v18,v24,v34,v39,v43,v49,v60],
 [v0,v5,v18,v24,v39,v54,v57,v60],
 [v0,v15,v18,v24,v26,v34,v41,v72,v87],
 [v0,v15,v18,v24,v26,v34,v44,v45,v60],
 [v0,v15,v18,v24,v26,v34,v48,v59,v60],
 [v0,v15,v18,v24,v26,v34,v76,v90],
 [v0,v15,v18,v26,v34,v51,v59,v60],
 [v0,v15,v18,v26,v34,v61,v74],
 [v5,v8,v18,v30,v34,v38,v41,v60],
 [v5,v15,v18,v24,v34,v42,v75]]
def g7_57 : List (List RealTile) := []
def g7_58 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v32,v34,v74],
 [v0,v1,v15,v18,v22,v26,v34,v74],
 [v0,v5,v10,v15,v18,v24,v40,v41,v60],
 [v0,v5,v10,v15,v24,v34,v41,v60,v64],
 [v0,v5,v14,v15,v18,v24,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v55,v60],
 [v0,v5,v15,v18,v24,v33,v34,v41,v60],
 [v0,v5,v15,v18,v24,v34,v38,v46,v60],
 [v0,v5,v15,v18,v34,v65,v80],
 [v0,v5,v15,v30,v31,v38,v40,v41,v60],
 [v0,v5,v18,v20,v24,v30,v34,v39,v74],
 [v0,v5,v18,v24,v34,v39,v76,v90],
 [v0,v5,v18,v24,v39,v45,v60,v63],
 [v0,v15,v18,v24,v26,v30,v34,v38,v74],
 [v0,v15,v18,v24,v26,v38,v40,v74],
 [v0,v15,v18,v24,v34,v44,v54,v59,v60],
 [v0,v15,v18,v26,v34,v38,v74,v77],
 [v0,v18,v26,v30,v34,v39,v41,v44,v60]]
def g7_59 : List (List RealTile) := []
def g7_60 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v41,v67],
 [v0,v1,v13,v15,v18,v26,v34,v41,v60],
 [v0,v1,v15,v18,v26,v34,v41,v60,v66],
 [v0,v5,v9,v15,v18,v26,v34,v41,v61],
 [v0,v5,v9,v18,v23,v24,v39,v41,v60],
 [v0,v5,v9,v18,v24,v25,v39,v74],
 [v0,v5,v15,v18,v24,v25,v34,v80],
 [v0,v5,v15,v18,v24,v34,v41,v45,v61],
 [v0,v5,v15,v18,v24,v39,v59,v74],
 [v0,v5,v15,v18,v25,v26,v34,v39,v74],
 [v0,v5,v15,v18,v26,v30,v34,v35,v74],
 [v0,v5,v15,v18,v26,v30,v34,v41,v66],
 [v0,v5,v16,v18,v24,v26,v34,v41,v66],
 [v0,v5,v18,v24,v30,v34,v38,v39,v74],
 [v0,v5,v18,v24,v30,v36,v39,v41,v60],
 [v0,v5,v18,v24,v34,v39,v41,v61,v88],
 [v0,v5,v18,v24,v34,v39,v74,v92],
 [v0,v5,v18,v24,v39,v45,v66],
 [v0,v5,v20,v22,v24,v30,v34,v74],
 [v0,v6,v15,v18,v24,v34,v39,v43,v60],
 [v0,v15,v18,v24,v26,v34,v38,v48,v74],
 [v0,v15,v18,v24,v26,v34,v72,v74],
 [v0,v15,v18,v26,v34,v38,v51,v74],
 [v0,v15,v18,v26,v34,v41,v65,v72],
 [v0,v15,v18,v26,v34,v43,v57,v60],
 [v0,v18,v24,v26,v34,v39,v41,v63,v87],
 [v0,v20,v22,v24,v30,v34,v38,v41,v60]]
def g7_61 : List (List RealTile) := []
def g7_62 : List (List RealTile) := [[v0,v1,v5,v18,v24,v39,v45,v60],
 [v0,v1,v15,v18,v26,v34,v35,v74],
 [v0,v1,v15,v18,v26,v34,v41,v66],
 [v0,v5,v9,v18,v24,v39,v80],
 [v0,v5,v10,v15,v18,v24,v34,v41,v67],
 [v0,v5,v15,v18,v23,v24,v34,v45,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v66],
 [v0,v5,v15,v18,v24,v26,v34,v82,v90],
 [v0,v5,v15,v18,v24,v34,v39,v41,v61],
 [v0,v5,v15,v18,v24,v34,v39,v43,v75],
 [v0,v5,v15,v18,v24,v34,v41,v60,v67],
 [v0,v5,v15,v18,v24,v39,v41,v61,v69],
 [v0,v5,v15,v18,v26,v34,v75],
 [v0,v5,v18,v24,v39,v74,v80],
 [v0,v5,v18,v26,v30,v38,v39,v41,v60],
 [v0,v5,v18,v26,v34,v39,v41,v60,v89],
 [v0,v9,v15,v18,v24,v26,v34,v43,v60],
 [v0,v15,v18,v26,v30,v34,v41,v59,v60],
 [v5,v6,v16,v18,v24,v30,v34,v74],
 [v6,v16,v18,v24,v30,v34,v38,v41,v60]]
def g7_63 : List (List RealTile) := []
def g7_64 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v39,v41,v61],
 [v0,v1,v5,v9,v18,v31,v39,v41,v60],
 [v0,v1,v5,v18,v24,v34,v41,v48,v66],
 [v0,v1,v9,v15,v18,v26,v34,v60,v74],
 [v0,v1,v15,v18,v24,v34,v44,v45,v60],
 [v0,v1,v15,v18,v26,v34,v39,v41,v74],
 [v0,v4,v9,v15,v18,v26,v34,v41,v60],
 [v0,v5,v9,v15,v18,v26,v30,v34,v74],
 [v0,v5,v9,v16,v18,v24,v26,v34,v74],
 [v0,v5,v9,v18,v24,v34,v39,v43,v60],
 [v0,v5,v15,v18,v24,v26,v35,v39,v74],
 [v0,v5,v15,v18,v24,v26,v39,v41,v66],
 [v0,v5,v15,v18,v24,v30,v38,v40,v74],
 [v0,v5,v15,v18,v24,v34,v41,v67],
 [v0,v5,v15,v24,v30,v34,v38,v64,v74],
 [v0,v5,v17,v18,v24,v34,v39,v41,v61],
 [v0,v15,v16,v18,v24,v26,v34,v38,v74],
 [v0,v15,v18,v24,v34,v44,v51,v66],
 [v0,v15,v18,v26,v34,v61,v75]]
def g7_65 : List (List RealTile) := []
def g7_66 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v45,v61],
 [v0,v1,v5,v15,v18,v24,v34,v55,v60],
 [v0,v1,v5,v15,v18,v31,v34,v45,v60],
 [v0,v1,v9,v15,v18,v26,v34,v74],
 [v0,v1,v10,v15,v18,v26,v34,v41,v60],
 [v0,v1,v18,v22,v26,v34,v39,v41,v60],
 [v0,v5,v6,v18,v24,v39,v41,v66],
 [v0,v5,v9,v15,v18,v24,v26,v34,v74],
 [v0,v5,v9,v18,v24,v39,v41,v60,v61],
 [v0,v5,v9,v18,v24,v39,v41,v63,v65],
 [v0,v5,v15,v18,v24,v30,v34,v72,v74],
 [v0,v5,v15,v18,v24,v34,v38,v74,v92],
 [v0,v5,v15,v18,v24,v34,v41,v46,v60],
 [v0,v5,v15,v18,v24,v34,v57,v75],
 [v0,v5,v15,v18,v24,v39,v51,v59,v60],
 [v0,v5,v17,v18,v24,v38,v39,v41,v60],
 [v0,v5,v18,v24,v26,v30,v34,v39,v74],
 [v0,v5,v18,v24,v31,v39,v45,v60],
 [v0,v5,v18,v24,v39,v45,v60],
 [v0,v5,v18,v26,v30,v39,v41,v60,v68],
 [v0,v15,v18,v24,v26,v39,v41,v59,v60],
 [v0,v15,v18,v26,v30,v34,v38,v41,v74],
 [v0,v15,v18,v26,v34,v40,v43,v60],
 [v0,v15,v18,v26,v34,v41,v63,v89],
 [v0,v15,v18,v26,v34,v43,v58,v60],
 [v3,v5,v15,v18,v24,v30,v34,v74],
 [v6,v15,v16,v18,v24,v34,v43,v60]]
def g7_67 : List (List RealTile) := []
def g7_68 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v34,v48,v74],
 [v0,v1,v5,v16,v18,v24,v34,v41,v66],
 [v0,v5,v9,v15,v18,v24,v26,v39,v74],
 [v0,v5,v9,v15,v18,v24,v40,v43,v60],
 [v0,v5,v9,v15,v24,v34,v43,v60,v64],
 [v0,v5,v9,v18,v24,v39,v41,v61],
 [v0,v5,v15,v18,v24,v34,v45,v60,v61],
 [v0,v5,v15,v18,v24,v34,v45,v63,v65],
 [v0,v5,v15,v18,v24,v38,v39,v74,v77],
 [v0,v5,v15,v18,v26,v34,v39,v41,v61],
 [v0,v5,v18,v20,v24,v39,v41,v66],
 [v0,v5,v18,v24,v26,v34,v39,v48,v74],
 [v0,v5,v18,v24,v30,v34,v39,v74,v76],
 [v0,v5,v18,v24,v30,v39,v41,v66],
 [v0,v5,v18,v24,v34,v39,v80],
 [v0,v5,v18,v24,v39,v45,v80],
 [v0,v15,v18,v26,v34,v43,v61]]
def g7_69 : List (List RealTile) := []
def g7_70 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v41,v66],
 [v0,v1,v5,v15,v18,v24,v34,v82,v90],
 [v0,v1,v9,v15,v18,v26,v34,v45,v60],
 [v0,v1,v15,v18,v26,v34,v48,v57,v60],
 [v0,v5,v6,v9,v18,v24,v39,v74],
 [v0,v5,v6,v15,v18,v24,v34,v80],
 [v0,v5,v9,v18,v24,v26,v39,v41,v74],
 [v0,v5,v12,v18,v24,v39,v41,v66],
 [v0,v5,v15,v18,v24,v26,v34,v41,v80],
 [v0,v5,v15,v18,v24,v34,v45,v61],
 [v0,v5,v15,v18,v24,v34,v47,v80],
 [v0,v5,v15,v18,v24,v38,v39,v51,v74],
 [v0,v5,v15,v18,v24,v39,v41,v65,v72],
 [v0,v5,v15,v18,v24,v39,v43,v57,v60],
 [v0,v5,v15,v18,v24,v41,v68,v72,v89],
 [v0,v5,v15,v18,v25,v30,v34,v38,v74],
 [v0,v5,v15,v18,v26,v28,v34,v74],
 [v0,v5,v15,v18,v26,v34,v54,v74],
 [v0,v5,v15,v18,v34,v38,v65,v74,v89],
 [v0,v5,v15,v22,v24,v31,v34,v38,v74],
 [v0,v5,v17,v18,v24,v36,v39,v41,v60],
 [v0,v5,v18,v24,v30,v34,v39,v63,v74],
 [v0,v5,v18,v24,v34,v39,v43,v60,v87],
 [v0,v5,v18,v24,v38,v39,v41,v66],
 [v0,v6,v15,v18,v24,v38,v39,v74],
 [v0,v9,v15,v18,v24,v34,v41,v44,v61],
 [v0,v9,v15,v18,v26,v34,v41,v43,v60],
 [v0,v10,v15,v18,v26,v34,v41,v60],
 [v0,v12,v15,v18,v26,v28,v34,v41,v60],
 [v0,v15,v18,v24,v26,v34,v39,v43,v60],
 [v0,v15,v18,v24,v26,v38,v39,v41,v74],
 [v0,v15,v18,v26,v28,v34,v38,v41,v60],
 [v0,v15,v18,v26,v30,v34,v41,v61],
 [v0,v15,v18,v26,v34,v38,v41,v54,v60],
 [v0,v15,v18,v26,v34,v41,v62],
 [v1,v5,v15,v18,v24,v34,v41,v42,v66]]
def g7_71 : List (List RealTile) := []
def g7_72 : List (List RealTile) := [[v0,v1,v5,v9,v16,v18,v24,v34,v74],
 [v0,v1,v5,v15,v18,v24,v34,v46,v60],
 [v0,v1,v5,v15,v18,v24,v35,v39,v74],
 [v0,v1,v5,v15,v18,v24,v39,v41,v66],
 [v0,v1,v5,v15,v18,v24,v45,v60,v68],
 [v0,v1,v15,v18,v26,v34,v39,v60,v74],
 [v0,v1,v15,v18,v26,v34,v74,v87],
 [v0,v4,v15,v18,v26,v34,v39,v41,v60],
 [v0,v5,v9,v15,v18,v31,v34,v41,v61],
 [v0,v5,v9,v18,v20,v24,v39,v74],
 [v0,v5,v9,v18,v24,v30,v39,v74],
 [v0,v5,v9,v18,v26,v28,v39,v41,v60],
 [v0,v5,v10,v15,v18,v24,v34,v41,v66],
 [v0,v5,v10,v18,v24,v30,v39,v41,v60],
 [v0,v5,v10,v18,v24,v34,v41,v48,v60],
 [v0,v5,v15,v18,v20,v24,v34,v80],
 [v0,v5,v15,v18,v24,v26,v34,v45,v74],
 [v0,v5,v15,v18,v24,v26,v34,v66,v80],
 [v0,v5,v15,v18,v24,v30,v34,v80],
 [v0,v5,v15,v18,v24,v32,v34,v43,v60],
 [v0,v5,v15,v18,v24,v34,v40,v75],
 [v0,v5,v15,v18,v24,v34,v58,v75],
 [v0,v5,v15,v18,v24,v40,v80],
 [v0,v5,v15,v18,v26,v30,v34,v39,v74],
 [v0,v5,v15,v18,v26,v34,v45,v53,v60],
 [v0,v5,v15,v18,v26,v39,v51,v57,v60],
 [v0,v5,v15,v24,v31,v40,v41,v66],
 [v0,v5,v15,v24,v34,v64,v80],
 [v0,v15,v18,v22,v26,v34,v43,v60],
 [v0,v15,v18,v24,v34,v44,v75],
 [v0,v15,v18,v26,v34,v38,v41,v61],
 [v0,v15,v18,v26,v34,v41,v48,v61],
 [v0,v15,v18,v26,v34,v43,v49,v60],
 [v6,v15,v18,v24,v34,v35,v41,v61]]
def g7_73 : List (List RealTile) := []
def raw7 : List (List (List RealTile)) := [g7_0,g7_1,g7_2,g7_3,g7_4,g7_5,g7_6,g7_7,g7_8,g7_9,g7_10,g7_11,g7_12,g7_13,g7_14,g7_15,g7_16,g7_17,g7_18,g7_19,g7_20,g7_21,g7_22,g7_23,g7_24,g7_25,g7_26,g7_27,g7_28,g7_29,g7_30,g7_31,g7_32,g7_33,g7_34,g7_35,g7_36,g7_37,g7_38,g7_39,g7_40,g7_41,g7_42,g7_43,g7_44,g7_45,g7_46,g7_47,g7_48,g7_49,g7_50,g7_51,g7_52,g7_53,g7_54,g7_55,g7_56,g7_57,g7_58,g7_59,g7_60,g7_61,g7_62,g7_63,g7_64,g7_65,g7_66,g7_67,g7_68,g7_69,g7_70,g7_71,g7_72,g7_73]
def book7 : Book := raw7.map (List.map readTiles)
def g8_0 : List (List RealTile) := [[v0,v1,v15,v18,v26,v34,v41,v60],
 [v0,v5,v9,v18,v24,v39,v45,v60],
 [v0,v5,v15,v18,v24,v34,v60,v80],
 [v0,v5,v15,v18,v24,v39,v57,v74],
 [v0,v5,v18,v24,v34,v48,v54,v74],
 [v0,v5,v18,v30,v31,v34,v39,v41,v60],
 [v0,v15,v18,v20,v24,v34,v38,v74],
 [v5,v8,v15,v18,v24,v34,v74]]
def g8_1 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v41,v60,v66],
 [v0,v1,v5,v18,v24,v30,v34,v39,v41,v60],
 [v0,v5,v15,v17,v18,v26,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v35,v74],
 [v0,v5,v15,v18,v24,v36,v39,v41,v60],
 [v0,v5,v15,v18,v26,v30,v34,v40,v41,v60],
 [v0,v5,v15,v18,v26,v30,v34,v41,v57,v60],
 [v0,v5,v15,v20,v24,v34,v40,v74],
 [v0,v5,v18,v24,v30,v34,v39,v41,v60,v63],
 [v0,v5,v18,v24,v30,v39,v41,v60,v68]]
def g8_2 : List (List RealTile) := [[v0,v1,v9,v15,v18,v26,v34,v41,v60],
 [v0,v1,v15,v17,v18,v26,v34,v41,v60],
 [v0,v1,v15,v18,v22,v26,v34,v41,v60],
 [v0,v1,v15,v18,v26,v34,v38,v41,v60],
 [v0,v5,v9,v15,v18,v24,v26,v34,v60,v74],
 [v0,v5,v9,v15,v18,v24,v34,v41,v63,v65],
 [v0,v5,v9,v18,v24,v28,v39,v41,v60],
 [v0,v5,v15,v16,v18,v24,v34,v41,v61],
 [v0,v5,v15,v18,v25,v30,v34,v74]]
def g8_3 : List (List RealTile) := [[v0,v5,v15,v18,v24,v34,v41,v61],
 [v0,v5,v15,v18,v24,v34,v41,v66,v73],
 [v0,v5,v15,v18,v24,v38,v39,v41,v51,v60],
 [v0,v5,v15,v18,v26,v30,v34,v74],
 [v0,v5,v16,v18,v26,v30,v34,v41,v60],
 [v1,v5,v9,v15,v18,v24,v34,v41,v42,v60]]
def g8_4 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v39,v41,v57,v60],
 [v0,v5,v9,v18,v24,v34,v39,v74],
 [v0,v5,v15,v18,v24,v34,v39,v44,v51,v60],
 [v0,v5,v15,v18,v24,v34,v41,v66,v71],
 [v0,v5,v15,v18,v24,v34,v41,v80],
 [v0,v5,v15,v18,v24,v34,v43,v74],
 [v0,v5,v15,v18,v24,v39,v41,v66],
 [v0,v5,v15,v18,v24,v41,v68,v72,v87],
 [v0,v5,v15,v18,v26,v34,v51,v57,v60],
 [v0,v5,v15,v18,v26,v34,v65,v74],
 [v0,v5,v15,v30,v31,v34,v40,v41,v60],
 [v0,v5,v18,v22,v24,v34,v39,v74]]
def g8_5 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v39,v74],
 [v0,v5,v9,v15,v18,v24,v34,v41,v61],
 [v0,v5,v9,v18,v24,v34,v48,v74],
 [v0,v5,v9,v18,v24,v39,v74],
 [v0,v5,v15,v17,v18,v24,v34,v41,v61],
 [v0,v5,v15,v18,v20,v24,v30,v34,v74],
 [v0,v5,v15,v18,v20,v24,v34,v45,v60],
 [v0,v5,v15,v18,v22,v24,v34,v41,v61],
 [v0,v5,v15,v18,v24,v30,v34,v45,v60],
 [v0,v5,v15,v18,v24,v32,v34,v74],
 [v0,v5,v15,v18,v24,v34,v38,v41,v54,v60],
 [v0,v5,v15,v18,v24,v34,v38,v41,v61],
 [v0,v5,v15,v18,v24,v34,v39,v63,v74],
 [v0,v5,v15,v18,v24,v34,v45,v53,v60],
 [v0,v5,v15,v18,v24,v39,v68,v74],
 [v0,v5,v15,v18,v26,v28,v34,v41,v60],
 [v0,v5,v18,v24,v34,v38,v48,v74],
 [v0,v15,v18,v26,v30,v34,v41,v44,v60],
 [v5,v15,v16,v18,v24,v25,v34,v74]]
def g8_6 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v48,v74],
 [v0,v5,v9,v15,v18,v24,v26,v34,v41,v74],
 [v0,v5,v9,v15,v18,v24,v31,v34,v74],
 [v0,v5,v13,v15,v18,v24,v34,v74],
 [v0,v5,v15,v18,v24,v31,v34,v38,v74],
 [v0,v5,v15,v18,v24,v34,v39,v43,v60],
 [v0,v5,v15,v18,v24,v34,v45,v60,v65],
 [v0,v5,v15,v18,v24,v34,v74,v85],
 [v0,v5,v15,v18,v24,v39,v41,v59,v60],
 [v0,v5,v15,v18,v26,v30,v34,v41,v60,v68],
 [v0,v15,v18,v26,v34,v38,v41,v51,v60]]
def g8_7 : List (List RealTile) := [[v0,v1,v15,v18,v24,v26,v34,v39,v41,v60],
 [v0,v1,v15,v18,v26,v34,v40,v41,v60],
 [v0,v1,v15,v18,v26,v34,v41,v57,v60],
 [v0,v5,v9,v15,v18,v26,v28,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v74,v90],
 [v0,v5,v15,v18,v24,v34,v43,v48,v60],
 [v0,v5,v15,v18,v24,v34,v44,v54,v60],
 [v0,v5,v15,v18,v24,v41,v65,v68,v72],
 [v0,v15,v18,v24,v26,v34,v39,v41,v60,v63]]
def g8_8 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v34,v39,v41,v60],
 [v0,v1,v5,v15,v18,v31,v34,v39,v41,v60],
 [v0,v1,v5,v17,v18,v24,v34,v39,v41,v60],
 [v0,v1,v5,v18,v22,v24,v34,v39,v41,v60],
 [v0,v5,v6,v15,v18,v24,v34,v41,v66],
 [v0,v5,v9,v12,v18,v24,v39,v41,v60],
 [v0,v5,v15,v18,v24,v25,v38,v39,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v41,v60,v72],
 [v0,v5,v15,v18,v24,v34,v45,v80],
 [v0,v5,v15,v24,v30,v34,v38,v41,v60,v64],
 [v0,v5,v15,v24,v34,v41,v61,v64],
 [v0,v15,v18,v24,v26,v34,v41,v63,v87],
 [v0,v15,v18,v24,v26,v34,v74,v76],
 [v0,v15,v18,v26,v34,v44,v51,v60],
 [v0,v18,v24,v34,v44,v48,v59,v60],
 [v5,v9,v16,v18,v24,v25,v34,v41,v60],
 [v5,v15,v18,v24,v34,v41,v42,v66]]
def g8_9 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v34,v41,v48,v60],
 [v0,v1,v5,v9,v18,v24,v39,v41,v60],
 [v0,v1,v5,v10,v15,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v32,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v68,v87],
 [v0,v1,v5,v15,v18,v24,v39,v41,v60,v68],
 [v0,v1,v15,v18,v26,v34,v74],
 [v0,v5,v9,v15,v18,v24,v26,v39,v41,v60],
 [v0,v5,v9,v18,v24,v39,v41,v60,v63],
 [v0,v5,v15,v18,v24,v26,v38,v39,v41,v60],
 [v0,v5,v15,v18,v24,v34,v39,v51,v74],
 [v0,v5,v15,v18,v24,v35,v39,v74],
 [v0,v5,v18,v24,v26,v34,v39,v41,v60,v87],
 [v0,v6,v15,v18,v24,v38,v39,v41,v60]]
def g8_10 : List (List RealTile) := [[v0,v1,v5,v13,v15,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v41,v68,v87],
 [v0,v5,v15,v17,v18,v24,v34,v38,v41,v60],
 [v0,v5,v15,v18,v24,v34,v38,v74,v87],
 [v0,v5,v15,v18,v24,v34,v40,v41,v61],
 [v0,v5,v15,v18,v24,v34,v41,v57,v61],
 [v0,v5,v15,v18,v24,v34,v45,v60],
 [v0,v5,v15,v18,v24,v38,v39,v60,v74],
 [v0,v5,v15,v18,v26,v30,v34,v35,v41,v60],
 [v0,v5,v18,v24,v34,v39,v41,v60,v89],
 [v0,v15,v18,v26,v34,v43,v60],
 [v1,v5,v15,v18,v24,v34,v42,v74],
 [v1,v6,v15,v16,v18,v24,v34,v41,v60]]
def g8_11 : List (List RealTile) := [[v0,v5,v15,v18,v24,v26,v34,v41,v60,v66],
 [v0,v5,v15,v18,v24,v30,v38,v40,v41,v60],
 [v0,v5,v15,v18,v24,v34,v43,v58,v60],
 [v0,v5,v18,v24,v26,v30,v34,v39,v41,v60],
 [v0,v5,v18,v24,v30,v34,v39,v41,v44,v60],
 [v5,v15,v18,v24,v34,v42,v43,v60]]
def g8_12 : List (List RealTile) := [[v0,v1,v15,v18,v26,v34,v41,v60,v68],
 [v0,v5,v7,v15,v18,v24,v34,v38,v74],
 [v0,v5,v9,v15,v18,v20,v24,v34,v74],
 [v0,v5,v9,v15,v18,v24,v30,v34,v74],
 [v0,v5,v15,v18,v24,v30,v34,v38,v74],
 [v0,v5,v15,v18,v24,v30,v34,v74,v82],
 [v0,v5,v15,v18,v24,v34,v38,v45,v60],
 [v0,v5,v15,v18,v24,v34,v54,v74],
 [v0,v5,v15,v18,v24,v34,v76,v77],
 [v0,v5,v16,v18,v24,v30,v34,v38,v41,v60],
 [v0,v5,v18,v24,v30,v34,v39,v60,v74],
 [v0,v15,v18,v24,v26,v34,v38,v41,v60,v87]]
def g8_13 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v35,v39,v41,v60],
 [v0,v2,v15,v18,v24,v38,v74],
 [v0,v5,v9,v15,v18,v24,v34,v65,v74],
 [v0,v5,v9,v18,v24,v39,v41,v51,v60],
 [v0,v5,v12,v15,v18,v24,v30,v34,v41,v60],
 [v0,v5,v15,v18,v24,v34,v38,v65,v74],
 [v0,v5,v15,v18,v24,v34,v41,v62],
 [v0,v5,v15,v18,v26,v34,v74,v77],
 [v0,v5,v18,v24,v34,v39,v41,v66],
 [v0,v5,v18,v24,v39,v48,v57,v60]]
def g8_14 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v26,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v36,v39,v41,v60],
 [v0,v5,v15,v18,v24,v25,v34,v39,v74],
 [v0,v5,v15,v18,v24,v26,v39,v41,v57,v60],
 [v0,v5,v15,v18,v24,v28,v34,v38,v41,v60],
 [v0,v5,v15,v18,v24,v38,v39,v41,v74],
 [v0,v5,v18,v24,v34,v41,v48,v66],
 [v0,v5,v18,v24,v39,v41,v66],
 [v0,v9,v15,v18,v20,v24,v26,v34,v41,v60],
 [v0,v15,v18,v24,v26,v30,v34,v38,v41,v60],
 [v0,v15,v18,v24,v26,v34,v41,v61],
 [v0,v15,v18,v24,v30,v34,v38,v41,v44,v60],
 [v0,v15,v18,v24,v34,v41,v44,v61],
 [v5,v6,v16,v18,v24,v30,v34,v41,v60]]
def g8_15 : List (List RealTile) := [[v0,v5,v9,v15,v18,v23,v24,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v39,v74],
 [v0,v5,v15,v18,v24,v31,v34,v41,v66],
 [v0,v5,v15,v18,v24,v34,v39,v44,v74],
 [v0,v5,v15,v18,v24,v34,v41,v61,v68],
 [v0,v5,v15,v18,v30,v31,v34,v38,v41,v60],
 [v0,v5,v15,v18,v31,v34,v41,v61],
 [v0,v5,v15,v24,v30,v34,v64,v74],
 [v0,v5,v15,v24,v34,v45,v60,v64],
 [v0,v5,v18,v22,v24,v30,v34,v38,v41,v60]]
def g8_16 : List (List RealTile) := [[v0,v1,v5,v18,v24,v34,v48,v74],
 [v0,v1,v15,v18,v26,v34,v35,v41,v60],
 [v0,v5,v9,v18,v24,v39,v41,v66],
 [v0,v5,v15,v16,v18,v24,v34,v38,v74],
 [v0,v5,v15,v18,v24,v26,v34,v48,v74],
 [v0,v5,v15,v18,v24,v28,v34,v45,v60],
 [v0,v5,v15,v18,v24,v30,v38,v41,v60,v68],
 [v0,v5,v15,v18,v24,v34,v43,v75],
 [v0,v5,v15,v18,v24,v41,v61,v68],
 [v0,v5,v15,v18,v26,v34,v41,v60,v89],
 [v0,v5,v18,v24,v30,v34,v39,v41,v74],
 [v3,v15,v18,v24,v38,v41,v60],
 [v5,v15,v18,v24,v25,v35,v38,v41,v60]]
def g8_17 : List (List RealTile) := [[v0,v1,v5,v15,v22,v31,v34,v41,v60],
 [v0,v1,v15,v18,v26,v34,v36,v41,v60],
 [v0,v2,v5,v15,v18,v24,v30,v34,v74],
 [v0,v4,v5,v15,v18,v24,v34,v39,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v74],
 [v0,v5,v15,v17,v18,v24,v34,v74],
 [v0,v5,v15,v18,v24,v30,v34,v40,v74],
 [v0,v5,v15,v18,v24,v30,v34,v57,v74],
 [v0,v5,v15,v18,v24,v34,v74,v75],
 [v0,v5,v15,v18,v34,v41,v65,v72],
 [v0,v5,v18,v24,v34,v43,v48,v60],
 [v0,v5,v18,v24,v39,v41,v45,v60],
 [v0,v9,v15,v18,v24,v34,v44,v51,v60],
 [v0,v15,v18,v24,v26,v34,v39,v41,v44,v60]]
def g8_18 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v41,v61],
 [v0,v5,v9,v15,v18,v26,v34,v41,v51,v60],
 [v0,v5,v9,v18,v24,v25,v39,v41,v60],
 [v0,v5,v9,v18,v24,v26,v34,v39,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v36,v41,v60],
 [v0,v5,v15,v18,v24,v40,v45,v60],
 [v0,v5,v15,v18,v26,v30,v34,v60,v74],
 [v0,v5,v18,v22,v24,v26,v34,v39,v41,v60],
 [v0,v15,v16,v18,v24,v26,v34,v38,v41,v60],
 [v5,v6,v15,v16,v18,v24,v34,v74]]
def g8_19 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v39,v43,v60],
 [v0,v1,v6,v15,v18,v24,v34,v39,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v38,v74],
 [v0,v5,v9,v18,v24,v26,v39,v41,v60],
 [v0,v5,v9,v18,v24,v39,v41,v44,v60],
 [v0,v5,v15,v18,v22,v24,v34,v38,v74],
 [v0,v5,v15,v18,v24,v26,v32,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v68,v87],
 [v0,v5,v15,v18,v24,v26,v39,v41,v60,v68],
 [v0,v5,v15,v18,v24,v34,v35,v41,v61],
 [v0,v5,v16,v18,v24,v30,v34,v74],
 [v0,v5,v16,v18,v24,v34,v45,v60],
 [v5,v8,v18,v30,v34,v41,v60]]
def g8_20 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v39,v60,v74],
 [v0,v5,v9,v15,v18,v24,v34,v41,v60,v61],
 [v0,v5,v9,v18,v24,v39,v60,v74],
 [v0,v5,v13,v15,v18,v24,v26,v34,v41,v60],
 [v0,v5,v15,v18,v24,v30,v35,v38,v41,v60],
 [v0,v5,v15,v18,v24,v34,v36,v41,v61],
 [v0,v5,v15,v18,v24,v34,v41,v68,v89],
 [v0,v5,v15,v18,v24,v34,v66,v80],
 [v3,v5,v15,v18,v24,v30,v34,v41,v60]]
def g8_21 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v74,v87],
 [v0,v1,v5,v15,v18,v26,v34,v74],
 [v0,v4,v15,v18,v26,v34,v41,v60],
 [v0,v5,v15,v18,v20,v24,v34,v41,v66],
 [v0,v5,v15,v18,v24,v28,v34,v74],
 [v0,v5,v15,v18,v24,v30,v34,v41,v66],
 [v0,v5,v15,v18,v24,v30,v41,v60,v68,v72],
 [v0,v5,v15,v18,v24,v34,v41,v63,v89],
 [v0,v5,v15,v18,v24,v41,v68,v89],
 [v0,v9,v15,v18,v24,v26,v34,v38,v41,v60],
 [v0,v15,v18,v20,v24,v26,v34,v74],
 [v0,v15,v18,v22,v24,v26,v34,v38,v41,v60],
 [v0,v15,v18,v24,v30,v34,v44,v74],
 [v0,v15,v18,v24,v34,v44,v45,v60],
 [v5,v6,v9,v16,v18,v24,v34,v41,v60],
 [v5,v6,v15,v18,v24,v30,v34,v35,v41,v60]]
def g8_22 : List (List RealTile) := [[v0,v1,v5,v15,v31,v34,v40,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v74,v77],
 [v0,v5,v9,v15,v24,v34,v64,v74],
 [v0,v5,v12,v15,v18,v24,v34,v45,v60],
 [v0,v5,v15,v18,v23,v24,v34,v74],
 [v0,v5,v15,v18,v24,v30,v34,v68,v74],
 [v0,v5,v15,v18,v24,v34,v38,v74,v77],
 [v0,v5,v15,v18,v24,v34,v41,v65,v66],
 [v0,v5,v15,v18,v24,v34,v43,v60,v87],
 [v0,v5,v15,v18,v24,v34,v72,v74],
 [v0,v5,v15,v18,v26,v30,v34,v41,v74],
 [v0,v5,v15,v18,v26,v34,v43,v60],
 [v0,v5,v15,v18,v30,v31,v34,v74],
 [v0,v5,v15,v18,v30,v34,v38,v41,v60,v65],
 [v0,v5,v15,v18,v34,v41,v61,v65],
 [v0,v5,v15,v24,v34,v38,v64,v74],
 [v0,v5,v18,v22,v24,v30,v34,v74],
 [v5,v15,v18,v24,v25,v34,v35,v74]]
def g8_23 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v30,v34,v74],
 [v0,v1,v5,v15,v18,v24,v34,v45,v60],
 [v0,v1,v15,v18,v26,v34,v43,v60],
 [v0,v5,v6,v18,v24,v30,v34,v39,v41,v60],
 [v0,v5,v9,v15,v18,v24,v28,v34,v74],
 [v0,v5,v9,v15,v18,v25,v26,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v35,v39,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v41,v59,v60],
 [v0,v5,v15,v18,v24,v30,v34,v63,v74],
 [v0,v5,v15,v18,v24,v30,v68,v74],
 [v0,v5,v15,v18,v24,v34,v45,v60,v63],
 [v0,v5,v15,v18,v24,v45,v60,v68],
 [v0,v5,v15,v21,v24,v34,v38,v41,v60]]
def g8_24 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v39,v41,v74],
 [v0,v1,v15,v18,v26,v34,v60,v74],
 [v0,v5,v9,v18,v24,v39,v41,v74],
 [v0,v5,v12,v15,v18,v24,v28,v34,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v43,v60],
 [v0,v5,v15,v18,v26,v30,v34,v39,v41,v60],
 [v0,v5,v18,v24,v34,v39,v74,v90],
 [v0,v15,v18,v24,v26,v34,v41,v60,v72]]
def g8_25 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v45,v60],
 [v0,v5,v9,v15,v18,v24,v40,v74],
 [v0,v5,v9,v15,v18,v34,v41,v63,v65],
 [v0,v5,v15,v17,v18,v24,v34,v36,v41,v60],
 [v0,v5,v15,v18,v24,v34,v38,v41,v60,v89],
 [v0,v5,v15,v18,v24,v34,v39,v41,v43,v60],
 [v0,v5,v15,v18,v24,v38,v40,v74],
 [v0,v5,v15,v18,v26,v34,v39,v41,v60,v65],
 [v0,v5,v15,v18,v26,v34,v51,v74]]
def g8_26 : List (List RealTile) := [[v0,v1,v5,v9,v15,v24,v34,v41,v60,v64],
 [v0,v5,v9,v16,v18,v24,v34,v74],
 [v0,v5,v15,v18,v24,v30,v34,v35,v74],
 [v0,v5,v15,v18,v24,v34,v41,v66],
 [v0,v5,v15,v18,v24,v34,v43,v49,v60],
 [v0,v5,v15,v18,v24,v34,v43,v61],
 [v0,v5,v15,v18,v24,v34,v51,v59,v60],
 [v0,v6,v15,v18,v24,v30,v34,v38,v41,v60],
 [v0,v6,v15,v18,v24,v34,v41,v61]]
def g8_27 : List (List RealTile) := [[v0,v1,v5,v15,v16,v18,v24,v34,v74],
 [v0,v5,v6,v15,v18,v24,v34,v39,v74],
 [v0,v5,v12,v15,v18,v24,v34,v74],
 [v0,v5,v15,v18,v24,v30,v34,v38,v60,v74],
 [v0,v5,v15,v18,v24,v34,v39,v74,v76],
 [v0,v5,v15,v18,v24,v34,v45,v51,v60],
 [v0,v5,v15,v18,v24,v34,v61,v74],
 [v0,v5,v15,v18,v24,v34,v75],
 [v0,v5,v18,v24,v38,v39,v41,v48,v60],
 [v0,v15,v18,v24,v26,v38,v40,v41,v60],
 [v1,v6,v15,v18,v24,v34,v35,v41,v60]]
def g8_28 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v74],
 [v0,v1,v15,v18,v26,v34,v41,v74],
 [v0,v5,v15,v16,v18,v24,v34,v43,v60],
 [v0,v5,v15,v18,v24,v31,v38,v39,v41,v60],
 [v0,v5,v15,v18,v24,v34,v38,v41,v66],
 [v0,v5,v15,v18,v24,v34,v74,v80],
 [v0,v5,v18,v24,v34,v39,v44,v48,v60],
 [v0,v9,v15,v18,v24,v34,v44,v74],
 [v0,v15,v18,v24,v26,v34,v38,v74],
 [v0,v15,v18,v24,v34,v38,v44,v74]]
def g8_29 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v40,v41,v60],
 [v0,v5,v9,v12,v15,v18,v24,v34,v74],
 [v0,v5,v9,v15,v18,v24,v34,v44,v51,v60],
 [v0,v5,v15,v18,v24,v34,v43,v60],
 [v0,v5,v15,v18,v24,v34,v45,v47,v60],
 [v0,v5,v15,v18,v24,v34,v76,v90],
 [v0,v5,v15,v18,v30,v34,v65,v74],
 [v0,v5,v15,v18,v34,v45,v60,v65],
 [v0,v5,v18,v24,v39,v41,v60,v66],
 [v0,v12,v15,v18,v24,v26,v34,v41,v60],
 [v0,v15,v18,v26,v34,v41,v43,v60]]
def g8_30 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v74],
 [v0,v1,v5,v9,v16,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v17,v18,v24,v34,v74],
 [v0,v1,v5,v15,v18,v22,v24,v34,v74],
 [v0,v1,v5,v15,v18,v24,v34,v38,v74],
 [v0,v1,v5,v15,v18,v24,v34,v74,v82],
 [v0,v1,v15,v18,v26,v34,v39,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v63,v74],
 [v0,v5,v9,v15,v18,v24,v68,v74],
 [v0,v5,v15,v18,v24,v26,v34,v39,v60,v74],
 [v0,v5,v15,v18,v24,v34,v39,v41,v63,v65],
 [v0,v5,v15,v18,v24,v34,v45,v66],
 [v0,v5,v15,v18,v24,v34,v55,v60],
 [v0,v5,v15,v18,v24,v38,v68,v74],
 [v0,v5,v15,v18,v24,v39,v41,v65,v68],
 [v0,v5,v15,v18,v25,v26,v34,v74],
 [v0,v5,v15,v18,v41,v65,v68,v72],
 [v0,v5,v15,v21,v24,v34,v74],
 [v0,v15,v20,v22,v24,v34,v38,v41,v60]]
def g8_31 : List (List RealTile) := [[v0,v1,v15,v18,v26,v34,v41,v48,v60],
 [v0,v5,v6,v9,v18,v24,v39,v41,v60],
 [v0,v5,v7,v18,v30,v34,v38,v41,v60],
 [v0,v5,v9,v15,v18,v24,v26,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v43,v60],
 [v0,v5,v15,v17,v18,v24,v34,v43,v60],
 [v0,v5,v15,v18,v22,v24,v34,v43,v60],
 [v0,v5,v15,v18,v24,v26,v34,v74,v87],
 [v0,v5,v15,v18,v24,v30,v34,v38,v41,v74],
 [v0,v5,v15,v18,v24,v34,v38,v43,v60],
 [v0,v5,v15,v24,v34,v41,v64,v66],
 [v0,v9,v12,v15,v18,v24,v26,v34,v41,v60],
 [v5,v15,v18,v25,v30,v34,v35,v41,v60]]
def g8_32 : List (List RealTile) := [[v0,v1,v9,v15,v18,v24,v26,v34,v41,v60],
 [v0,v1,v9,v15,v18,v24,v34,v41,v44,v60],
 [v0,v5,v15,v18,v24,v25,v34,v45,v60],
 [v0,v5,v15,v18,v24,v28,v34,v41,v66],
 [v0,v5,v15,v18,v24,v34,v36,v74],
 [v0,v5,v15,v18,v24,v34,v74,v89],
 [v0,v5,v15,v18,v24,v34,v77,v82],
 [v0,v5,v18,v24,v34,v48,v54,v57,v60],
 [v0,v9,v15,v18,v24,v26,v34,v41,v60,v63]]
def g8_33 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v31,v34,v41,v60],
 [v0,v1,v5,v15,v24,v34,v64,v74],
 [v0,v5,v15,v18,v24,v26,v30,v34,v74],
 [v0,v5,v15,v18,v24,v26,v34,v45,v60],
 [v0,v5,v15,v18,v24,v30,v34,v44,v74],
 [v0,v5,v15,v18,v24,v34,v39,v41,v61],
 [v0,v5,v15,v18,v24,v34,v44,v45,v60],
 [v0,v5,v18,v24,v34,v39,v48,v74],
 [v0,v15,v19,v24,v38,v41,v60]]
def g8_34 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v41,v60,v68],
 [v0,v5,v9,v15,v18,v24,v34,v51,v74],
 [v0,v5,v15,v18,v24,v26,v34,v39,v41,v74],
 [v0,v5,v15,v18,v24,v30,v38,v39,v41,v60],
 [v0,v5,v15,v18,v24,v31,v34,v39,v74],
 [v0,v5,v15,v18,v24,v34,v38,v51,v74],
 [v0,v5,v15,v18,v24,v34,v41,v48,v61],
 [v0,v5,v15,v18,v24,v34,v74,v92],
 [v0,v5,v15,v18,v24,v35,v38,v74],
 [v0,v5,v15,v18,v24,v40,v41,v66],
 [v0,v5,v15,v24,v34,v43,v60,v64],
 [v0,v5,v18,v26,v30,v34,v39,v41,v60],
 [v0,v15,v18,v24,v26,v34,v36,v41,v60],
 [v0,v15,v18,v24,v30,v34,v41,v44,v59,v60],
 [v0,v15,v18,v26,v34,v41,v63,v65],
 [v3,v5,v15,v18,v24,v34,v74]]
def g8_35 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v40,v74],
 [v0,v1,v5,v15,v18,v24,v34,v57,v74],
 [v0,v5,v9,v15,v18,v24,v26,v34,v45,v60],
 [v0,v5,v15,v18,v24,v38,v39,v41,v60,v65],
 [v0,v5,v15,v18,v24,v68,v72,v74],
 [v0,v5,v16,v18,v24,v34,v41,v66],
 [v5,v6,v15,v18,v24,v34,v35,v74]]
def g8_36 : List (List RealTile) := [[v0,v5,v9,v15,v18,v34,v65,v74],
 [v0,v5,v15,v18,v24,v34,v40,v43,v60],
 [v0,v5,v15,v18,v24,v34,v43,v57,v60],
 [v0,v5,v15,v18,v34,v38,v65,v74],
 [v0,v5,v15,v22,v24,v31,v34,v38,v41,v60],
 [v0,v5,v18,v20,v24,v30,v34,v39,v41,v60],
 [v0,v18,v24,v34,v44,v48,v54,v60]]
def g8_37 : List (List RealTile) := [[v0,v1,v5,v18,v24,v34,v39,v41,v48,v60],
 [v0,v5,v15,v16,v18,v24,v26,v34,v74],
 [v0,v5,v15,v18,v24,v34,v59,v74],
 [v0,v5,v15,v19,v24,v30,v34,v41,v60],
 [v0,v5,v18,v24,v32,v39,v41,v60],
 [v0,v5,v18,v24,v34,v39,v41,v63,v87],
 [v0,v5,v18,v24,v39,v41,v68,v87],
 [v0,v15,v18,v24,v34,v41,v44,v66],
 [v0,v15,v18,v24,v34,v44,v51,v59,v60],
 [v0,v15,v18,v26,v30,v34,v38,v41,v60],
 [v0,v15,v18,v26,v34,v41,v61]]
def g8_38 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v48,v57,v60],
 [v0,v5,v7,v18,v30,v34,v74],
 [v0,v5,v9,v18,v24,v31,v39,v41,v60],
 [v0,v5,v12,v15,v18,v24,v34,v41,v66],
 [v0,v5,v13,v18,v24,v39,v41,v60],
 [v0,v5,v15,v18,v24,v34,v45,v74],
 [v0,v5,v15,v18,v24,v34,v80],
 [v0,v15,v18,v26,v34,v38,v41,v60,v65],
 [v5,v15,v18,v24,v30,v34,v38,v41,v42,v60],
 [v5,v15,v18,v24,v34,v41,v42,v61]]
def g8_39 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v41,v66],
 [v0,v1,v15,v18,v24,v26,v34,v74],
 [v0,v1,v15,v18,v24,v34,v44,v74],
 [v0,v5,v9,v15,v18,v24,v25,v34,v74],
 [v0,v5,v9,v15,v18,v24,v26,v40,v41,v60],
 [v0,v5,v15,v18,v24,v25,v34,v38,v74],
 [v0,v5,v15,v18,v24,v34,v38,v74,v90],
 [v0,v5,v15,v18,v24,v34,v41,v63,v66],
 [v0,v5,v15,v18,v24,v34,v50,v60],
 [v0,v5,v15,v18,v24,v34,v61,v75],
 [v0,v5,v15,v18,v24,v41,v66,v68],
 [v0,v5,v15,v18,v34,v41,v65,v68,v89],
 [v0,v15,v18,v20,v24,v30,v34,v38,v41,v60],
 [v0,v15,v18,v24,v26,v34,v41,v59,v60],
 [v0,v15,v18,v24,v26,v34,v63,v74]]
def g8_40 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v34,v41,v60,v65],
 [v0,v1,v5,v15,v18,v24,v34,v68,v74],
 [v0,v1,v5,v15,v18,v24,v34,v75],
 [v0,v1,v5,v15,v18,v31,v34,v74],
 [v0,v5,v9,v15,v18,v24,v26,v34,v74],
 [v0,v5,v9,v15,v18,v24,v34,v44,v74],
 [v0,v5,v9,v15,v18,v24,v34,v80],
 [v0,v5,v9,v16,v18,v24,v26,v34,v41,v60],
 [v0,v5,v15,v18,v20,v24,v34,v39,v74],
 [v0,v5,v15,v18,v22,v24,v26,v34,v74],
 [v0,v5,v15,v18,v24,v26,v34,v38,v74],
 [v0,v5,v15,v18,v24,v26,v34,v74,v82],
 [v0,v5,v15,v18,v24,v30,v34,v39,v74],
 [v0,v5,v15,v18,v24,v34,v48,v59,v60],
 [v0,v5,v15,v18,v34,v41,v63,v65,v89],
 [v0,v5,v15,v18,v41,v65,v68,v89],
 [v0,v5,v15,v20,v24,v30,v34,v40,v41,v60],
 [v0,v6,v15,v18,v24,v34,v38,v74],
 [v0,v15,v18,v24,v26,v34,v43,v60],
 [v0,v15,v18,v24,v34,v43,v44,v60]]
def g8_41 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v41,v66],
 [v0,v1,v5,v15,v18,v24,v68,v74],
 [v0,v5,v15,v18,v24,v34,v39,v65,v74],
 [v0,v5,v15,v18,v24,v34,v43,v60,v68],
 [v0,v5,v15,v18,v24,v39,v45,v60],
 [v0,v5,v15,v18,v31,v34,v43,v60]]
def g8_42 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v41,v45,v60],
 [v0,v1,v5,v15,v18,v26,v34,v39,v41,v60],
 [v0,v4,v5,v9,v15,v18,v24,v34,v41,v60],
 [v0,v5,v9,v15,v24,v31,v40,v41,v60],
 [v0,v5,v15,v18,v24,v34,v60,v75],
 [v0,v5,v15,v18,v24,v39,v51,v57,v60],
 [v0,v5,v15,v18,v24,v43,v60,v68],
 [v0,v5,v15,v24,v31,v38,v40,v41,v60],
 [v0,v5,v18,v24,v38,v39,v41,v60,v87],
 [v0,v9,v15,v18,v24,v26,v34,v41,v44,v60],
 [v0,v15,v18,v20,v24,v26,v34,v39,v41,v60]]
def g8_43 : List (List RealTile) := [[v0,v5,v15,v18,v23,v24,v34,v39,v41,v60],
 [v0,v5,v15,v18,v24,v34,v41,v51,v66],
 [v0,v5,v15,v22,v24,v31,v34,v74],
 [v0,v5,v18,v24,v30,v34,v38,v39,v41,v60],
 [v0,v5,v18,v24,v34,v39,v41,v54,v60],
 [v0,v15,v18,v24,v26,v34,v38,v60,v74]]
def g8_44 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v43,v60],
 [v0,v1,v5,v15,v18,v24,v34,v35,v74],
 [v0,v1,v6,v9,v15,v18,v24,v34,v41,v60],
 [v0,v5,v9,v18,v20,v24,v39,v41,v60],
 [v0,v5,v9,v18,v24,v30,v39,v41,v60],
 [v0,v5,v10,v15,v18,v24,v30,v34,v41,v60],
 [v0,v5,v15,v18,v24,v34,v41,v72,v87],
 [v0,v5,v15,v18,v24,v34,v54,v57,v60],
 [v0,v5,v15,v18,v24,v39,v41,v60,v72],
 [v0,v5,v15,v18,v34,v38,v41,v60,v65,v89],
 [v0,v5,v18,v24,v30,v34,v38,v41,v48,v60],
 [v0,v5,v18,v24,v30,v38,v39,v41,v60],
 [v0,v5,v18,v24,v34,v41,v48,v61]]
def g8_45 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v60,v74],
 [v0,v1,v5,v15,v18,v24,v34,v36,v74],
 [v0,v5,v6,v15,v18,v24,v30,v34,v74],
 [v0,v5,v6,v15,v18,v24,v34,v45,v60],
 [v0,v5,v9,v18,v24,v39,v41,v60,v65],
 [v0,v5,v15,v18,v24,v26,v34,v40,v74],
 [v0,v5,v15,v18,v24,v26,v34,v57,v74],
 [v0,v5,v15,v18,v24,v30,v34,v74,v76],
 [v0,v5,v15,v18,v24,v34,v35,v43,v60],
 [v0,v5,v15,v18,v24,v34,v41,v61,v88],
 [v0,v5,v15,v18,v26,v34,v41,v65,v68],
 [v0,v5,v15,v18,v34,v41,v65,v66],
 [v0,v5,v20,v22,v24,v30,v34,v41,v60],
 [v5,v15,v18,v24,v30,v34,v42,v74],
 [v5,v15,v18,v24,v34,v42,v45,v60]]
def g8_46 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v39,v41,v61],
 [v0,v1,v15,v18,v26,v34,v41,v60,v87],
 [v0,v5,v15,v18,v24,v34,v36,v43,v60],
 [v0,v5,v15,v18,v24,v34,v41,v61,v69],
 [v0,v5,v15,v18,v24,v34,v41,v75],
 [v0,v5,v15,v18,v26,v34,v39,v41,v51,v60],
 [v0,v5,v18,v24,v34,v38,v41,v48,v54,v60],
 [v5,v8,v15,v18,v24,v34,v38,v41,v60]]
def g8_47 : List (List RealTile) := [[v0,v1,v5,v15,v18,v34,v65,v74],
 [v0,v5,v15,v18,v24,v34,v38,v39,v74],
 [v0,v5,v15,v18,v24,v34,v41,v65,v72],
 [v0,v5,v18,v24,v26,v34,v39,v41,v48,v60],
 [v0,v15,v18,v23,v26,v34,v41,v60],
 [v0,v15,v18,v24,v26,v34,v38,v41,v74]]
def g8_48 : List (List RealTile) := [[v0,v1,v5,v18,v24,v34,v48,v57,v60],
 [v0,v1,v15,v18,v26,v30,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v39,v74],
 [v0,v5,v9,v15,v20,v24,v40,v41,v60],
 [v0,v5,v15,v18,v24,v25,v34,v41,v66],
 [v0,v5,v15,v18,v24,v26,v34,v48,v57,v60],
 [v0,v5,v15,v18,v24,v34,v38,v48,v74],
 [v0,v5,v15,v18,v24,v34,v39,v41,v60,v61],
 [v0,v5,v15,v18,v24,v38,v39,v74],
 [v0,v5,v15,v18,v24,v39,v74,v82],
 [v0,v5,v15,v18,v25,v30,v34,v38,v41,v60],
 [v0,v5,v15,v18,v34,v43,v60,v65],
 [v0,v5,v15,v24,v31,v34,v40,v74],
 [v0,v5,v17,v18,v24,v34,v39,v41,v60],
 [v0,v5,v18,v24,v34,v39,v74,v87],
 [v0,v5,v18,v24,v34,v44,v48,v54,v60],
 [v0,v15,v18,v24,v34,v44,v54,v60],
 [v0,v15,v18,v24,v34,v44,v59,v74],
 [v0,v15,v18,v26,v30,v34,v41,v60,v63]]
def g8_49 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v41,v74],
 [v0,v1,v5,v15,v18,v24,v34,v39,v41,v60],
 [v0,v4,v5,v15,v18,v24,v34,v74],
 [v0,v5,v9,v15,v18,v26,v30,v34,v41,v60],
 [v0,v5,v9,v18,v24,v39,v41,v60],
 [v0,v5,v10,v15,v18,v24,v34,v41,v60],
 [v0,v5,v12,v15,v18,v24,v39,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v66],
 [v0,v5,v15,v18,v24,v34,v41,v44,v66],
 [v0,v5,v15,v18,v24,v34,v41,v61,v87],
 [v0,v5,v15,v18,v24,v34,v82,v90],
 [v0,v5,v15,v18,v26,v30,v34,v38,v41,v60],
 [v0,v5,v15,v18,v26,v34,v41,v54,v60],
 [v0,v5,v15,v18,v26,v34,v41,v61],
 [v0,v5,v15,v20,v22,v24,v34,v74],
 [v0,v5,v18,v24,v30,v39,v41,v57,v60],
 [v0,v5,v21,v30,v34,v41,v60],
 [v0,v15,v18,v24,v26,v34,v38,v39,v41,v60],
 [v0,v15,v18,v24,v26,v34,v44,v74]]
def g8_50 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v74,v90],
 [v0,v1,v15,v18,v26,v34,v41,v61],
 [v0,v5,v9,v15,v18,v24,v34,v41,v43,v60],
 [v0,v5,v9,v15,v18,v26,v34,v41,v60,v65],
 [v0,v5,v15,v18,v24,v26,v34,v68,v74],
 [v0,v5,v15,v18,v24,v34,v39,v74,v77],
 [v0,v5,v15,v18,v24,v34,v66,v74],
 [v0,v5,v18,v24,v30,v34,v39,v74],
 [v0,v5,v18,v24,v34,v39,v45,v60],
 [v0,v5,v18,v24,v34,v48,v59,v60],
 [v0,v15,v18,v24,v26,v34,v38,v41,v48,v60],
 [v0,v15,v18,v24,v26,v38,v39,v41,v60]]
def g8_51 : List (List RealTile) := [[v0,v1,v6,v15,v18,v24,v34,v74],
 [v0,v5,v9,v10,v15,v18,v24,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v26,v34,v41,v66],
 [v0,v5,v9,v18,v24,v38,v39,v41,v60],
 [v0,v5,v10,v15,v18,v24,v34,v38,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v41,v61],
 [v0,v5,v15,v18,v24,v34,v41,v78],
 [v0,v5,v15,v18,v25,v26,v34,v39,v41,v60],
 [v0,v5,v15,v18,v34,v65,v74,v89],
 [v0,v5,v15,v19,v24,v34,v74],
 [v0,v5,v18,v24,v30,v34,v48,v74],
 [v0,v5,v18,v24,v34,v45,v48,v60],
 [v0,v5,v18,v24,v39,v45,v60],
 [v0,v15,v18,v24,v34,v44,v48,v59,v60],
 [v5,v15,v16,v18,v24,v25,v34,v38,v41,v60]]
def g8_52 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v38,v39,v41,v60],
 [v0,v1,v5,v18,v24,v34,v39,v41,v60,v87],
 [v0,v1,v15,v16,v18,v26,v34,v41,v60],
 [v0,v2,v15,v18,v24,v30,v38,v41,v60],
 [v0,v5,v6,v9,v15,v18,v24,v34,v74],
 [v0,v5,v9,v15,v18,v24,v34,v74,v76],
 [v0,v5,v15,v18,v24,v26,v34,v41,v45,v60],
 [v0,v5,v15,v18,v24,v31,v34,v45,v60],
 [v0,v5,v18,v24,v28,v34,v39,v41,v60],
 [v0,v6,v15,v18,v24,v34,v43,v60],
 [v0,v15,v18,v24,v26,v34,v44,v48,v60],
 [v0,v15,v18,v26,v34,v41,v60,v61],
 [v5,v9,v15,v18,v24,v34,v42,v74],
 [v5,v15,v18,v24,v34,v38,v42,v74],
 [v6,v15,v16,v18,v24,v34,v38,v41,v60]]
def raw8 : List (List (List RealTile)) := [g8_0,g8_1,g8_2,g8_3,g8_4,g8_5,g8_6,g8_7,g8_8,g8_9,g8_10,g8_11,g8_12,g8_13,g8_14,g8_15,g8_16,g8_17,g8_18,g8_19,g8_20,g8_21,g8_22,g8_23,g8_24,g8_25,g8_26,g8_27,g8_28,g8_29,g8_30,g8_31,g8_32,g8_33,g8_34,g8_35,g8_36,g8_37,g8_38,g8_39,g8_40,g8_41,g8_42,g8_43,g8_44,g8_45,g8_46,g8_47,g8_48,g8_49,g8_50,g8_51,g8_52]
def book8 : Book := raw8.map (List.map readTiles)
def g9_0 : List (List RealTile) := [[v0,v4,v5,v15,v18,v24,v34,v41,v60],
 [v0,v5,v6,v15,v18,v24,v30,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v45,v60],
 [v0,v5,v15,v16,v18,v24,v26,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v30,v34,v41,v60],
 [v0,v5,v15,v18,v24,v34,v40,v74],
 [v0,v5,v15,v18,v24,v34,v41,v45,v60],
 [v0,v5,v15,v18,v24,v34,v41,v59,v60],
 [v0,v5,v15,v18,v24,v34,v41,v63,v87],
 [v0,v5,v15,v18,v24,v34,v43,v60],
 [v0,v5,v15,v18,v24,v34,v63,v74],
 [v0,v5,v15,v18,v24,v34,v74,v76],
 [v0,v5,v15,v18,v24,v34,v74,v82],
 [v0,v5,v15,v18,v24,v34,v74,v87],
 [v0,v5,v15,v18,v24,v34,v74,v90],
 [v0,v5,v15,v20,v22,v24,v34,v41,v60],
 [v0,v5,v16,v18,v24,v30,v34,v41,v60]]
def g9_1 : List (List RealTile) := []
def g9_2 : List (List RealTile) := [[v0,v1,v5,v15,v16,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v30,v34,v41,v60],
 [v0,v1,v6,v15,v18,v24,v34,v41,v60],
 [v0,v1,v15,v18,v24,v26,v34,v41,v60],
 [v0,v2,v5,v15,v18,v24,v30,v34,v41,v60],
 [v0,v5,v6,v9,v15,v18,v24,v34,v41,v60],
 [v0,v5,v6,v15,v18,v24,v34,v39,v41,v60],
 [v0,v5,v9,v15,v18,v24,v25,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v26,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v30,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v41,v51,v60],
 [v0,v5,v9,v15,v18,v24,v34,v41,v60,v65],
 [v0,v5,v9,v16,v18,v24,v34,v41,v60],
 [v0,v5,v15,v16,v18,v24,v34,v38,v41,v60],
 [v0,v5,v15,v18,v24,v25,v34,v38,v41,v60],
 [v0,v5,v15,v18,v24,v25,v34,v39,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v38,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v39,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v48,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v60,v68],
 [v0,v5,v15,v18,v24,v26,v34,v41,v74],
 [v0,v5,v15,v18,v24,v28,v34,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v38,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v39,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v41,v44,v60],
 [v0,v5,v15,v18,v24,v30,v34,v41,v60,v68],
 [v0,v5,v15,v18,v24,v30,v34,v41,v74],
 [v0,v5,v15,v18,v24,v30,v41,v60,v68],
 [v0,v5,v15,v18,v24,v31,v34,v74],
 [v0,v5,v15,v18,v24,v34,v35,v74],
 [v0,v5,v15,v18,v24,v34,v38,v41,v51,v60],
 [v0,v5,v15,v18,v24,v34,v38,v41,v60,v65],
 [v0,v5,v15,v18,v24,v34,v39,v41,v51,v60],
 [v0,v5,v15,v18,v24,v34,v39,v41,v60,v65],
 [v0,v5,v15,v18,v24,v34,v41,v60,v89],
 [v0,v5,v15,v18,v24,v34,v41,v65,v68],
 [v0,v5,v15,v18,v24,v41,v65,v68],
 [v0,v5,v18,v24,v30,v34,v39,v41,v60],
 [v0,v5,v18,v24,v30,v34,v41,v48,v60],
 [v0,v5,v18,v24,v34,v41,v48,v54,v60],
 [v0,v6,v15,v18,v24,v34,v38,v41,v60],
 [v0,v15,v18,v24,v26,v34,v38,v41,v60],
 [v0,v15,v18,v24,v26,v34,v41,v44,v60],
 [v0,v15,v18,v24,v30,v34,v41,v44,v60],
 [v5,v6,v15,v18,v24,v34,v35,v41,v60],
 [v5,v15,v18,v24,v25,v34,v35,v41,v60],
 [v5,v15,v18,v24,v30,v34,v41,v42,v60]]
def g9_3 : List (List RealTile) := []
def g9_4 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v17,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v38,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v48,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v60,v68],
 [v0,v1,v5,v15,v18,v24,v34,v41,v61],
 [v0,v1,v5,v15,v18,v24,v34,v41,v74],
 [v0,v1,v5,v15,v18,v24,v41,v60,v68],
 [v0,v1,v5,v18,v24,v34,v41,v48,v60],
 [v0,v1,v15,v18,v24,v34,v41,v44,v60],
 [v0,v2,v15,v18,v24,v38,v41,v60],
 [v0,v5,v7,v15,v18,v24,v34,v38,v41,v60],
 [v0,v5,v9,v12,v15,v18,v24,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v38,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v41,v44,v60],
 [v0,v5,v9,v15,v18,v24,v34,v41,v66],
 [v0,v5,v9,v15,v18,v24,v34,v41,v74],
 [v0,v5,v9,v15,v18,v24,v39,v41,v60],
 [v0,v5,v9,v15,v18,v24,v41,v60,v68],
 [v0,v5,v9,v18,v24,v34,v39,v41,v60],
 [v0,v5,v9,v18,v24,v34,v41,v48,v60],
 [v0,v5,v9,v18,v24,v39,v41,v60],
 [v0,v5,v15,v18,v24,v34,v38,v39,v41,v60],
 [v0,v5,v15,v18,v24,v34,v38,v41,v48,v60],
 [v0,v5,v15,v18,v24,v34,v38,v41,v74],
 [v0,v5,v15,v18,v24,v34,v39,v41,v44,v60],
 [v0,v5,v15,v18,v24,v34,v39,v41,v74],
 [v0,v5,v15,v18,v24,v38,v39,v41,v60],
 [v0,v5,v15,v18,v24,v38,v41,v60,v68],
 [v0,v5,v15,v18,v24,v39,v41,v60,v68],
 [v0,v5,v15,v18,v34,v41,v63,v65],
 [v0,v5,v15,v18,v34,v65,v74],
 [v0,v5,v15,v19,v24,v34,v41,v60],
 [v0,v5,v15,v20,v24,v34,v40,v41,v60],
 [v0,v5,v15,v24,v34,v64,v74],
 [v0,v5,v18,v24,v34,v38,v41,v48,v60],
 [v0,v5,v18,v24,v34,v39,v41,v48,v60],
 [v0,v9,v15,v18,v24,v34,v41,v44,v60],
 [v0,v15,v18,v24,v34,v38,v41,v44,v60],
 [v1,v5,v15,v18,v24,v34,v41,v42,v60],
 [v5,v9,v15,v18,v24,v34,v41,v42,v60],
 [v5,v15,v18,v24,v34,v38,v41,v42,v60]]
def g9_5 : List (List RealTile) := []
def g9_6 : List (List RealTile) := [[v0,v5,v15,v18,v20,v24,v30,v34,v41,v60],
 [v0,v5,v15,v18,v22,v24,v26,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v57,v60],
 [v0,v5,v15,v18,v24,v30,v34,v41,v57,v60],
 [v0,v5,v15,v18,v30,v31,v34,v41,v60],
 [v0,v5,v15,v18,v34,v41,v60,v65,v89],
 [v0,v5,v15,v22,v24,v31,v34,v41,v60],
 [v0,v5,v18,v22,v24,v30,v34,v41,v60],
 [v0,v15,v18,v20,v24,v26,v34,v41,v60]]
def g9_7 : List (List RealTile) := []
def g9_8 : List (List RealTile) := [[v0,v1,v5,v15,v18,v22,v24,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v36,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v57,v60],
 [v0,v1,v5,v15,v18,v31,v34,v41,v60],
 [v0,v5,v9,v15,v18,v20,v24,v34,v41,v60],
 [v0,v5,v15,v18,v20,v24,v34,v39,v41,v60],
 [v0,v5,v15,v18,v22,v24,v34,v38,v41,v60],
 [v0,v5,v15,v18,v24,v34,v45,v60],
 [v0,v5,v15,v18,v24,v39,v41,v57,v60],
 [v0,v5,v15,v18,v24,v41,v60,v68,v72],
 [v0,v5,v15,v21,v24,v34,v41,v60],
 [v0,v5,v18,v22,v24,v34,v39,v41,v60],
 [v0,v15,v18,v20,v24,v34,v38,v41,v60]]
def g9_9 : List (List RealTile) := []
def g9_10 : List (List RealTile) := [[v0,v5,v6,v15,v18,v24,v34,v74],
 [v0,v5,v15,v16,v18,v24,v34,v74],
 [v0,v5,v15,v18,v24,v25,v34,v74],
 [v0,v5,v15,v18,v24,v26,v34,v40,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v60,v87],
 [v0,v5,v15,v18,v24,v26,v34,v60,v74],
 [v0,v5,v15,v18,v24,v26,v34,v74],
 [v0,v5,v15,v18,v24,v30,v34,v40,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v41,v60,v63],
 [v0,v5,v15,v18,v24,v30,v34,v60,v74],
 [v0,v5,v15,v18,v24,v30,v34,v74],
 [v0,v5,v15,v18,v24,v34,v41,v54,v60],
 [v0,v5,v15,v18,v24,v34,v41,v63,v65],
 [v0,v5,v15,v18,v24,v34,v44,v51,v60],
 [v0,v5,v15,v18,v24,v34,v51,v74],
 [v0,v5,v15,v18,v24,v34,v65,v74],
 [v0,v5,v15,v18,v24,v34,v74,v77],
 [v0,v5,v15,v24,v31,v34,v40,v41,v60],
 [v0,v15,v18,v24,v26,v34,v41,v60,v63],
 [v0,v15,v18,v24,v34,v44,v51,v60],
 [v5,v6,v15,v16,v18,v24,v34,v41,v60],
 [v5,v15,v16,v18,v24,v25,v34,v41,v60]]
def g9_11 : List (List RealTile) := []
def g9_12 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v40,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v60,v87],
 [v0,v1,v5,v15,v18,v24,v34,v43,v60],
 [v0,v1,v5,v15,v18,v24,v34,v60,v74],
 [v0,v1,v5,v15,v18,v24,v34,v74],
 [v0,v2,v5,v15,v18,v24,v34,v74],
 [v0,v5,v7,v15,v18,v24,v34,v74],
 [v0,v5,v9,v15,v18,v24,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v41,v60,v63],
 [v0,v5,v9,v15,v18,v24,v34,v60,v74],
 [v0,v5,v9,v15,v18,v24,v34,v74],
 [v0,v5,v9,v15,v18,v24,v40,v41,v60],
 [v0,v5,v12,v15,v18,v24,v34,v41,v60],
 [v0,v5,v13,v15,v18,v24,v34,v41,v60],
 [v0,v5,v15,v17,v18,v24,v34,v41,v60],
 [v0,v5,v15,v18,v23,v24,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v35,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v35,v41,v60],
 [v0,v5,v15,v18,v24,v34,v38,v41,v60,v87],
 [v0,v5,v15,v18,v24,v34,v38,v60,v74],
 [v0,v5,v15,v18,v24,v34,v38,v74],
 [v0,v5,v15,v18,v24,v34,v39,v41,v60,v63],
 [v0,v5,v15,v18,v24,v34,v39,v60,v74],
 [v0,v5,v15,v18,v24,v34,v39,v74],
 [v0,v5,v15,v18,v24,v34,v41,v43,v60],
 [v0,v5,v15,v18,v24,v34,v41,v60,v61],
 [v0,v5,v15,v18,v24,v34,v41,v60,v66],
 [v0,v5,v15,v18,v24,v34,v41,v61],
 [v0,v5,v15,v18,v24,v34,v41,v66],
 [v0,v5,v15,v18,v24,v34,v41,v68,v87],
 [v0,v5,v15,v18,v24,v34,v44,v48,v60],
 [v0,v5,v15,v18,v24,v34,v44,v74],
 [v0,v5,v15,v18,v24,v34,v48,v74],
 [v0,v5,v15,v18,v24,v34,v68,v74],
 [v0,v5,v15,v18,v24,v38,v40,v41,v60],
 [v0,v5,v15,v18,v24,v41,v68,v87],
 [v0,v5,v15,v18,v24,v68,v74],
 [v0,v5,v18,v24,v34,v39,v41,v60,v87],
 [v0,v5,v18,v24,v34,v44,v48,v60],
 [v0,v5,v18,v24,v34,v48,v74],
 [v0,v15,v18,v24,v34,v41,v44,v59,v60],
 [v0,v15,v18,v24,v34,v44,v48,v60],
 [v0,v15,v18,v24,v34,v44,v74],
 [v0,v18,v24,v34,v44,v48,v60],
 [v3,v5,v15,v18,v24,v34,v41,v60],
 [v5,v8,v15,v18,v24,v34,v41,v60],
 [v5,v15,v18,v24,v34,v42,v74]]
def g9_13 : List (List RealTile) := []
def g9_14 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v35,v41,v60],
 [v0,v5,v9,v15,v18,v24,v28,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v31,v34,v41,v60],
 [v0,v5,v15,v18,v24,v31,v34,v38,v41,v60],
 [v0,v5,v15,v18,v24,v31,v34,v39,v41,v60],
 [v0,v5,v15,v18,v24,v34,v51,v57,v60],
 [v0,v5,v15,v18,v24,v35,v38,v41,v60],
 [v0,v5,v15,v18,v24,v35,v39,v41,v60],
 [v0,v5,v15,v18,v25,v26,v34,v41,v60],
 [v0,v5,v15,v18,v25,v30,v34,v41,v60],
 [v0,v5,v15,v18,v26,v30,v34,v41,v60],
 [v0,v5,v15,v18,v26,v34,v41,v51,v60],
 [v0,v5,v15,v18,v26,v34,v41,v60,v65],
 [v0,v5,v15,v18,v30,v34,v41,v60,v65],
 [v0,v5,v15,v24,v30,v34,v41,v60,v64]]
def g9_15 : List (List RealTile) := []
def g9_16 : List (List RealTile) := [[v0,v1,v5,v15,v18,v26,v34,v41,v60],
 [v0,v1,v5,v15,v18,v34,v41,v60,v65],
 [v0,v1,v5,v15,v24,v34,v41,v60,v64],
 [v0,v1,v15,v18,v26,v34,v41,v60],
 [v0,v5,v7,v18,v30,v34,v41,v60],
 [v0,v5,v9,v15,v18,v34,v41,v60,v65],
 [v0,v5,v9,v15,v24,v34,v41,v60,v64],
 [v0,v5,v15,v18,v20,v24,v34,v74],
 [v0,v5,v15,v18,v22,v24,v34,v74],
 [v0,v5,v15,v18,v24,v32,v34,v41,v60],
 [v0,v5,v15,v18,v24,v34,v36,v41,v60],
 [v0,v5,v15,v18,v24,v34,v41,v60,v72],
 [v0,v5,v15,v18,v24,v34,v48,v57,v60],
 [v0,v5,v15,v18,v24,v34,v57,v74],
 [v0,v5,v15,v18,v34,v38,v41,v60,v65],
 [v0,v5,v15,v18,v34,v41,v65,v68],
 [v0,v5,v15,v18,v41,v65,v68],
 [v0,v5,v15,v24,v34,v38,v41,v60,v64],
 [v0,v5,v18,v24,v34,v48,v57,v60]]
def g9_17 : List (List RealTile) := []
def g9_18 : List (List RealTile) := []
def g9_19 : List (List RealTile) := []
def raw9 : List (List (List RealTile)) := [g9_0,g9_1,g9_2,g9_3,g9_4,g9_5,g9_6,g9_7,g9_8,g9_9,g9_10,g9_11,g9_12,g9_13,g9_14,g9_15,g9_16,g9_17,g9_18,g9_19]
def book9 : Book := raw9.map (List.map readTiles)
def g10_0 : List (List RealTile) := [[v0,v2,v5,v15,v18,v24,v34,v41,v60],
 [v0,v5,v9,v15,v18,v24,v34,v41,v60],
 [v0,v5,v15,v18,v24,v34,v41,v51,v60]]
def g10_1 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v41,v60],
 [v0,v5,v6,v15,v18,v24,v34,v41,v60],
 [v0,v5,v7,v15,v18,v24,v34,v41,v60],
 [v0,v5,v15,v16,v18,v24,v34,v41,v60],
 [v0,v5,v15,v18,v20,v24,v34,v41,v60],
 [v0,v5,v15,v18,v22,v24,v34,v41,v60],
 [v0,v5,v15,v18,v24,v25,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v41,v60],
 [v0,v5,v15,v18,v24,v31,v34,v41,v60],
 [v0,v5,v15,v18,v24,v34,v35,v41,v60],
 [v0,v5,v15,v18,v24,v34,v38,v41,v60],
 [v0,v5,v15,v18,v24,v34,v39,v41,v60],
 [v0,v5,v15,v18,v24,v34,v40,v41,v60],
 [v0,v5,v15,v18,v24,v34,v41,v44,v60],
 [v0,v5,v15,v18,v24,v34,v41,v48,v60],
 [v0,v5,v15,v18,v24,v34,v41,v57,v60],
 [v0,v5,v15,v18,v24,v34,v41,v60,v63],
 [v0,v5,v15,v18,v24,v34,v41,v60,v65],
 [v0,v5,v15,v18,v24,v34,v41,v60,v68],
 [v0,v5,v15,v18,v24,v34,v41,v60,v87],
 [v0,v5,v15,v18,v24,v34,v41,v74],
 [v0,v5,v15,v18,v24,v34,v60,v74],
 [v0,v5,v15,v18,v24,v34,v74],
 [v0,v5,v15,v18,v34,v41,v60,v65],
 [v0,v5,v18,v24,v34,v41,v48,v60],
 [v0,v15,v18,v24,v34,v41,v44,v60],
 [v5,v15,v18,v24,v34,v41,v42,v60]]
def g10_2 : List (List RealTile) := [[v0,v5,v15,v18,v24,v41,v60,v68],
 [v0,v5,v15,v24,v34,v41,v60,v64]]
def raw10 : List (List (List RealTile)) := [g10_0,g10_1,g10_2]
def book10 : Book := raw10.map (List.map readTiles)
def g11_0 : List (List RealTile) := [[v0,v5,v15,v18,v24,v34,v41,v60]]
def raw11 : List (List (List RealTile)) := [g11_0]
def book11 : Book := raw11.map (List.map readTiles)

def r3_0 : List (List RealTile) := [[v0,v18,v26,v39,v81]]
def repRaw3 : List (List (List RealTile)) := [r3_0]
def repBook3 : Book := repRaw3.map (List.map readTiles)
def r4_0 : List (List RealTile) := [[v0,v1,v18,v26,v39,v80],
 [v0,v1,v18,v26,v39,v81],
 [v0,v4,v18,v26,v39,v80],
 [v0,v5,v15,v31,v40,v81],
 [v0,v5,v18,v24,v39,v81],
 [v0,v5,v18,v26,v39,v81],
 [v0,v5,v18,v31,v39,v81],
 [v0,v5,v21,v30,v34,v81],
 [v0,v10,v18,v26,v39,v74],
 [v0,v10,v18,v26,v39,v75],
 [v0,v10,v18,v26,v39,v81],
 [v0,v11,v18,v26,v39,v74],
 [v0,v18,v26,v29,v39,v74],
 [v0,v18,v26,v39,v41,v67],
 [v0,v18,v26,v39,v41,v70],
 [v0,v18,v26,v39,v41,v81],
 [v0,v18,v26,v39,v43,v66],
 [v0,v18,v26,v39,v43,v67],
 [v0,v18,v26,v39,v43,v78],
 [v0,v18,v26,v39,v43,v80],
 [v0,v18,v26,v39,v43,v81],
 [v0,v18,v26,v39,v46,v67],
 [v0,v18,v26,v39,v46,v74],
 [v0,v18,v26,v39,v46,v75],
 [v0,v18,v26,v39,v46,v81],
 [v0,v18,v26,v39,v74,v81],
 [v0,v18,v26,v39,v75,v80],
 [v0,v18,v26,v39,v75,v81],
 [v0,v18,v26,v39,v81],
 [v0,v18,v26,v39,v83,v91]]
def r4_1 : List (List RealTile) := []
def r4_2 : List (List RealTile) := [[v0,v18,v26,v30,v39,v81],
 [v0,v18,v26,v39,v85,v92]]
def r4_3 : List (List RealTile) := []
def repRaw4 : List (List (List RealTile)) := [r4_0,r4_1,r4_2,r4_3]
def repBook4 : Book := repRaw4.map (List.map readTiles)
def r5_0 : List (List RealTile) := [[v0,v1,v5,v18,v31,v39,v80],
 [v0,v1,v15,v18,v26,v34,v80],
 [v0,v1,v18,v26,v39,v41,v67],
 [v0,v1,v18,v26,v39,v41,v78],
 [v0,v1,v18,v26,v39,v82,v90],
 [v0,v4,v5,v18,v24,v39,v80],
 [v0,v5,v10,v15,v31,v40,v74],
 [v0,v5,v10,v18,v24,v39,v75],
 [v0,v5,v10,v18,v24,v39,v80],
 [v0,v5,v15,v18,v24,v34,v81],
 [v0,v5,v15,v18,v65,v68,v81],
 [v0,v5,v15,v24,v34,v64,v81],
 [v0,v18,v26,v39,v41,v43,v66],
 [v0,v18,v26,v39,v41,v61,v66],
 [v0,v18,v26,v39,v43,v66],
 [v0,v18,v26,v39,v43,v68,v87]]
def r5_1 : List (List RealTile) := []
def r5_2 : List (List RealTile) := [[v0,v1,v5,v15,v31,v40,v80],
 [v0,v1,v9,v18,v26,v39,v74],
 [v0,v1,v10,v18,v26,v39,v74],
 [v0,v1,v13,v18,v26,v39,v74],
 [v0,v5,v15,v18,v24,v68,v81],
 [v0,v5,v18,v26,v30,v39,v80],
 [v0,v5,v18,v26,v39,v43,v66],
 [v0,v5,v18,v26,v39,v45,v61],
 [v0,v5,v18,v26,v39,v51,v80],
 [v0,v5,v18,v26,v39,v53,v80],
 [v0,v5,v18,v26,v39,v73,v80],
 [v0,v5,v18,v26,v39,v80,v86],
 [v0,v11,v18,v26,v39,v41,v60],
 [v0,v18,v26,v39,v41,v46,v60],
 [v0,v18,v26,v39,v41,v67],
 [v0,v18,v26,v39,v41,v72,v89]]
def r5_3 : List (List RealTile) := []
def r5_4 : List (List RealTile) := [[v0,v1,v5,v18,v24,v39,v81],
 [v0,v1,v15,v18,v26,v39,v80],
 [v0,v4,v15,v18,v26,v34,v80],
 [v0,v5,v15,v18,v24,v39,v81],
 [v0,v5,v18,v24,v39,v41,v79],
 [v0,v5,v18,v24,v39,v43,v66],
 [v0,v5,v18,v24,v39,v43,v80],
 [v0,v5,v18,v24,v39,v45,v75],
 [v0,v5,v18,v24,v39,v75,v80],
 [v0,v5,v18,v24,v39,v83,v91],
 [v0,v5,v18,v24,v39,v84,v86],
 [v0,v5,v18,v26,v39,v41,v67],
 [v0,v5,v18,v26,v39,v46,v60],
 [v0,v5,v18,v26,v39,v82,v92],
 [v0,v10,v18,v26,v39,v41,v60],
 [v0,v10,v18,v26,v39,v41,v67],
 [v0,v10,v18,v26,v39,v41,v74],
 [v0,v10,v18,v26,v39,v74]]
def r5_5 : List (List RealTile) := []
def r5_6 : List (List RealTile) := [[v0,v1,v18,v26,v39,v41,v66],
 [v0,v1,v18,v26,v39,v41,v80],
 [v0,v1,v18,v26,v39,v45,v74],
 [v0,v1,v18,v26,v39,v74,v80],
 [v0,v1,v18,v26,v39,v80],
 [v0,v2,v15,v18,v24,v38,v81],
 [v0,v5,v10,v18,v26,v39,v74],
 [v0,v5,v11,v18,v24,v39,v74],
 [v0,v5,v18,v24,v39,v41,v67],
 [v0,v5,v18,v24,v39,v41,v81],
 [v0,v5,v18,v24,v39,v46,v67],
 [v0,v5,v18,v24,v39,v46,v74],
 [v0,v5,v18,v24,v39,v46,v81],
 [v0,v5,v18,v24,v39,v74,v81],
 [v0,v5,v18,v24,v39,v81],
 [v0,v5,v18,v24,v39,v85,v92],
 [v0,v12,v18,v26,v30,v39,v74],
 [v0,v18,v26,v30,v39,v59,v74]]
def r5_7 : List (List RealTile) := []
def r5_8 : List (List RealTile) := [[v0,v1,v5,v18,v26,v39,v80],
 [v0,v1,v9,v18,v26,v39,v75],
 [v0,v1,v15,v18,v26,v34,v81],
 [v0,v1,v15,v18,v26,v40,v80],
 [v0,v5,v10,v18,v24,v39,v74],
 [v0,v5,v10,v18,v24,v39,v81],
 [v0,v5,v15,v18,v24,v40,v81],
 [v0,v5,v18,v24,v39,v41,v70],
 [v0,v5,v18,v26,v28,v39,v80],
 [v0,v5,v18,v31,v39,v43,v66],
 [v0,v5,v18,v31,v39,v45,v61],
 [v0,v5,v21,v30,v34,v41,v67],
 [v0,v5,v21,v30,v34,v46,v60],
 [v0,v18,v26,v30,v39,v41,v67],
 [v0,v18,v26,v30,v39,v74,v85],
 [v0,v18,v26,v39,v41,v61,v67]]
def r5_9 : List (List RealTile) := []
def r5_10 : List (List RealTile) := [[v0,v1,v5,v18,v24,v39,v80],
 [v0,v4,v18,v26,v39,v41,v66],
 [v0,v4,v18,v26,v39,v45,v60],
 [v0,v5,v10,v21,v30,v34,v74],
 [v0,v5,v15,v31,v40,v43,v66],
 [v0,v5,v18,v25,v26,v39,v80],
 [v0,v5,v18,v26,v39,v65,v80],
 [v0,v5,v18,v26,v39,v77,v80],
 [v0,v5,v18,v31,v39,v41,v67],
 [v0,v5,v18,v31,v39,v46,v60],
 [v0,v10,v18,v26,v30,v39,v74],
 [v0,v10,v18,v26,v39,v41,v61],
 [v0,v18,v26,v39,v41,v69,v88]]
def r5_11 : List (List RealTile) := []
def r5_12 : List (List RealTile) := [[v0,v1,v18,v26,v39,v43,v66],
 [v0,v1,v18,v26,v39,v45,v66],
 [v0,v1,v18,v26,v39,v45,v80],
 [v0,v5,v10,v18,v31,v39,v74],
 [v0,v5,v14,v18,v24,v39,v74],
 [v0,v5,v15,v31,v40,v41,v67],
 [v0,v5,v15,v31,v40,v46,v60],
 [v0,v5,v18,v24,v26,v39,v80],
 [v0,v5,v18,v24,v29,v39,v74],
 [v0,v5,v18,v24,v30,v39,v81],
 [v0,v5,v18,v24,v39,v43,v67],
 [v0,v5,v18,v24,v39,v43,v78],
 [v0,v5,v18,v24,v39,v43,v81],
 [v0,v5,v18,v24,v39,v45,v62],
 [v0,v5,v18,v24,v39,v45,v67],
 [v0,v5,v18,v24,v39,v45,v81],
 [v0,v5,v18,v24,v39,v46,v75],
 [v0,v5,v18,v24,v39,v46,v80],
 [v0,v5,v18,v24,v39,v75,v81],
 [v0,v5,v18,v24,v39,v80,v81],
 [v0,v12,v18,v26,v28,v39,v74]]
def r5_13 : List (List RealTile) := []
def repRaw5 : List (List (List RealTile)) := [r5_0,r5_1,r5_2,r5_3,r5_4,r5_5,r5_6,r5_7,r5_8,r5_9,r5_10,r5_11,r5_12,r5_13]
def repBook5 : Book := repRaw5.map (List.map readTiles)
def r6_0 : List (List RealTile) := [[v0,v1,v9,v18,v26,v39,v41,v61],
 [v0,v1,v18,v26,v39,v41,v45,v60],
 [v0,v5,v15,v18,v24,v35,v39,v75],
 [v0,v5,v15,v18,v24,v39,v43,v66],
 [v0,v5,v15,v18,v24,v39,v68,v75],
 [v0,v5,v15,v18,v24,v39,v75,v82],
 [v0,v5,v15,v18,v24,v40,v43,v66],
 [v0,v5,v15,v18,v24,v41,v67,v68],
 [v0,v5,v15,v18,v24,v45,v61,v68],
 [v0,v5,v15,v18,v41,v65,v67,v68],
 [v0,v5,v15,v24,v34,v46,v60,v64],
 [v0,v5,v17,v18,v24,v38,v39,v74],
 [v0,v5,v18,v24,v26,v39,v41,v66],
 [v0,v5,v18,v24,v26,v39,v41,v80],
 [v0,v5,v18,v24,v30,v39,v41,v67],
 [v0,v5,v18,v25,v26,v39,v41,v66],
 [v0,v5,v18,v26,v30,v39,v41,v66],
 [v0,v5,v18,v26,v39,v41,v65,v66]]
def r6_1 : List (List RealTile) := []
def r6_2 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v39,v80],
 [v0,v1,v5,v15,v18,v24,v40,v80],
 [v0,v1,v5,v15,v31,v40,v45,v60],
 [v0,v1,v5,v18,v24,v39,v45,v66],
 [v0,v1,v5,v18,v24,v39,v45,v80],
 [v0,v1,v13,v15,v18,v26,v34,v74],
 [v0,v1,v15,v18,v26,v34,v82,v90],
 [v0,v1,v15,v18,v26,v36,v39,v74],
 [v0,v5,v10,v18,v24,v39,v41,v61],
 [v0,v5,v10,v21,v30,v34,v41,v60],
 [v0,v5,v15,v18,v24,v34,v43,v78],
 [v0,v5,v18,v26,v39,v45,v51,v60],
 [v0,v5,v18,v26,v39,v45,v53,v60],
 [v0,v10,v18,v26,v30,v39,v41,v60],
 [v0,v12,v18,v26,v30,v39,v41,v60]]
def r6_3 : List (List RealTile) := []
def r6_4 : List (List RealTile) := [[v0,v1,v5,v18,v31,v39,v41,v66],
 [v0,v1,v15,v18,v26,v34,v39,v75],
 [v0,v1,v15,v18,v26,v34,v41,v66],
 [v0,v1,v15,v18,v26,v34,v41,v67],
 [v0,v1,v15,v18,v26,v34,v41,v80],
 [v0,v1,v18,v26,v39,v41,v66],
 [v0,v2,v10,v15,v18,v24,v38,v74],
 [v0,v4,v5,v18,v24,v39,v41,v66],
 [v0,v5,v6,v18,v24,v39,v80],
 [v0,v5,v10,v15,v18,v24,v39,v74],
 [v0,v5,v10,v15,v18,v24,v40,v74],
 [v0,v5,v12,v18,v24,v28,v39,v74],
 [v0,v5,v15,v18,v24,v34,v41,v67],
 [v0,v5,v15,v18,v24,v34,v41,v81],
 [v0,v5,v15,v18,v24,v34,v75,v80],
 [v0,v5,v15,v18,v24,v34,v75,v81],
 [v0,v5,v15,v18,v24,v43,v66,v68],
 [v0,v5,v18,v24,v30,v39,v59,v74],
 [v0,v5,v18,v24,v30,v39,v72,v74],
 [v0,v5,v18,v24,v39,v41,v67],
 [v0,v5,v18,v26,v39,v41,v68,v89],
 [v0,v5,v18,v26,v39,v54,v57,v60],
 [v0,v18,v26,v30,v38,v39,v41,v74],
 [v0,v20,v22,v24,v30,v34,v38,v74]]
def r6_5 : List (List RealTile) := []
def r6_6 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v39,v75],
 [v0,v1,v5,v15,v18,v24,v68,v80],
 [v0,v1,v5,v18,v24,v39,v45,v74],
 [v0,v1,v5,v18,v24,v39,v74,v80],
 [v0,v1,v5,v18,v26,v39,v45,v60],
 [v0,v1,v15,v18,v26,v38,v39,v74],
 [v0,v5,v10,v18,v31,v39,v41,v60],
 [v0,v5,v11,v18,v24,v34,v48,v74],
 [v0,v5,v15,v18,v24,v39,v46,v60],
 [v0,v5,v15,v18,v24,v39,v77,v85],
 [v0,v5,v15,v18,v24,v40,v46,v60],
 [v0,v5,v15,v20,v24,v40,v80],
 [v0,v5,v15,v30,v31,v38,v40,v74],
 [v0,v5,v18,v24,v39,v51,v80],
 [v0,v5,v18,v24,v39,v53,v80],
 [v0,v5,v18,v24,v39,v76,v80],
 [v0,v5,v18,v24,v39,v80,v84],
 [v0,v10,v18,v26,v39,v41,v60]]
def r6_7 : List (List RealTile) := []
def r6_8 : List (List RealTile) := [[v0,v1,v13,v18,v26,v39,v41,v60],
 [v0,v1,v15,v18,v26,v34,v43,v66],
 [v0,v4,v15,v18,v26,v34,v39,v74],
 [v0,v4,v15,v18,v26,v34,v45,v60],
 [v0,v5,v10,v15,v18,v24,v34,v81],
 [v0,v5,v10,v15,v18,v24,v68,v74],
 [v0,v5,v10,v18,v24,v30,v39,v74],
 [v0,v5,v12,v18,v24,v30,v39,v74],
 [v0,v5,v12,v18,v24,v39,v80],
 [v0,v5,v15,v18,v24,v34,v43,v66],
 [v0,v5,v15,v18,v24,v34,v43,v67],
 [v0,v5,v15,v18,v24,v34,v43,v80],
 [v0,v5,v15,v18,v24,v34,v43,v81],
 [v0,v5,v18,v24,v39,v43,v66],
 [v0,v5,v18,v24,v39,v44,v80],
 [v0,v5,v18,v24,v39,v82,v92],
 [v0,v5,v18,v26,v34,v39,v74,v92]]
def r6_9 : List (List RealTile) := []
def r6_10 : List (List RealTile) := [[v0,v1,v5,v9,v18,v31,v39,v74],
 [v0,v1,v5,v15,v18,v24,v34,v80],
 [v0,v1,v5,v15,v18,v24,v34,v81],
 [v0,v1,v5,v15,v18,v26,v34,v80],
 [v0,v1,v5,v15,v18,v34,v65,v80],
 [v0,v1,v5,v18,v24,v39,v41,v78],
 [v0,v1,v5,v18,v24,v39,v80],
 [v0,v1,v9,v18,v26,v39,v74],
 [v0,v5,v15,v18,v24,v34,v46,v67],
 [v0,v5,v15,v18,v24,v34,v46,v81],
 [v0,v5,v15,v18,v24,v39,v69,v75],
 [v0,v5,v15,v18,v24,v39,v75,v83],
 [v0,v5,v15,v18,v24,v46,v60,v68],
 [v0,v5,v18,v24,v30,v39,v46,v60],
 [v0,v5,v18,v24,v30,v39,v74,v85],
 [v0,v5,v18,v24,v39,v41,v45,v61],
 [v0,v5,v18,v24,v39,v41,v61,v66],
 [v0,v5,v18,v24,v39,v41,v61,v67],
 [v0,v5,v18,v26,v30,v38,v39,v74]]
def r6_11 : List (List RealTile) := []
def r6_12 : List (List RealTile) := [[v0,v1,v5,v15,v31,v40,v41,v66],
 [v0,v1,v10,v15,v18,v26,v34,v74],
 [v0,v1,v15,v18,v26,v39,v45,v60],
 [v0,v1,v15,v18,v26,v39,v57,v74],
 [v0,v1,v15,v18,v26,v40,v45,v60],
 [v0,v5,v10,v15,v18,v24,v34,v74],
 [v0,v5,v10,v18,v24,v39,v74],
 [v0,v5,v11,v15,v18,v24,v34,v74],
 [v0,v5,v15,v18,v24,v26,v39,v80],
 [v0,v5,v15,v18,v24,v26,v40,v80],
 [v0,v5,v15,v18,v24,v36,v39,v75],
 [v0,v5,v18,v24,v26,v39,v45,v66],
 [v0,v5,v18,v24,v26,v39,v45,v80],
 [v0,v5,v18,v26,v28,v39,v45,v60],
 [v0,v5,v18,v26,v34,v39,v54,v74],
 [v0,v5,v18,v26,v39,v41,v51,v66]]
def r6_13 : List (List RealTile) := []
def r6_14 : List (List RealTile) := [[v0,v1,v5,v13,v18,v24,v39,v74],
 [v0,v1,v5,v18,v24,v39,v82,v90],
 [v0,v5,v10,v15,v31,v40,v41,v60],
 [v0,v5,v10,v18,v24,v39,v41,v66],
 [v0,v5,v10,v18,v24,v39,v41,v67],
 [v0,v5,v15,v18,v24,v34,v46,v74],
 [v0,v5,v17,v18,v26,v34,v39,v74],
 [v0,v5,v18,v24,v39,v41,v43,v66],
 [v0,v5,v18,v24,v39,v41,v72,v89]]
def r6_15 : List (List RealTile) := []
def r6_16 : List (List RealTile) := [[v0,v1,v5,v18,v24,v39,v41,v66],
 [v0,v1,v5,v18,v24,v39,v41,v67],
 [v0,v1,v5,v18,v24,v39,v41,v80],
 [v0,v1,v5,v18,v26,v39,v41,v66],
 [v0,v1,v9,v18,v26,v39,v41,v60],
 [v0,v1,v9,v18,v26,v39,v41,v74],
 [v0,v1,v15,v18,v26,v34,v45,v66],
 [v0,v1,v15,v18,v26,v34,v45,v80],
 [v0,v1,v15,v18,v26,v35,v39,v74],
 [v0,v1,v15,v18,v26,v39,v68,v74],
 [v0,v1,v15,v18,v26,v39,v74,v82],
 [v0,v1,v18,v26,v39,v41,v68,v87],
 [v0,v5,v14,v18,v24,v39,v41,v60],
 [v0,v5,v15,v18,v24,v38,v39,v75],
 [v0,v5,v15,v18,v26,v39,v77,v82],
 [v0,v5,v15,v24,v31,v40,v80],
 [v0,v5,v15,v24,v34,v41,v64,v67],
 [v0,v5,v18,v24,v26,v39,v45,v74],
 [v0,v5,v18,v24,v26,v39,v74,v80],
 [v0,v5,v18,v24,v39,v44,v51,v66],
 [v0,v5,v18,v25,v26,v39,v45,v60],
 [v0,v5,v18,v26,v30,v39,v45,v60],
 [v0,v5,v18,v26,v30,v39,v57,v74],
 [v0,v5,v18,v26,v39,v45,v60,v65]]
def r6_17 : List (List RealTile) := []
def r6_18 : List (List RealTile) := [[v0,v1,v5,v9,v15,v31,v40,v74],
 [v0,v1,v5,v9,v18,v24,v39,v80],
 [v0,v1,v10,v18,v26,v39,v41,v60],
 [v0,v4,v15,v18,v26,v34,v41,v66],
 [v0,v5,v10,v18,v24,v39,v41,v60],
 [v0,v5,v10,v18,v24,v39,v41,v74],
 [v0,v5,v10,v18,v26,v39,v41,v60],
 [v0,v5,v11,v18,v24,v39,v41,v60],
 [v0,v5,v18,v24,v39,v41,v69,v88]]
def r6_19 : List (List RealTile) := []
def r6_20 : List (List RealTile) := [[v0,v1,v5,v18,v24,v39,v43,v66],
 [v0,v1,v5,v18,v31,v39,v45,v60],
 [v0,v1,v15,v18,v26,v34,v39,v74],
 [v0,v1,v15,v18,v26,v34,v45,v74],
 [v0,v1,v15,v18,v26,v34,v74,v80],
 [v0,v4,v5,v18,v24,v39,v45,v60],
 [v0,v5,v15,v18,v24,v26,v34,v80],
 [v0,v5,v15,v18,v24,v29,v34,v74],
 [v0,v5,v15,v18,v24,v30,v34,v81],
 [v0,v5,v15,v18,v24,v34,v74,v81],
 [v0,v5,v15,v24,v34,v43,v64,v66],
 [v0,v5,v18,v24,v26,v39,v41,v78],
 [v0,v5,v18,v24,v26,v39,v80],
 [v0,v5,v18,v24,v30,v39,v80],
 [v0,v5,v18,v24,v39,v41,v46,v60],
 [v0,v5,v18,v24,v39,v43,v68,v87],
 [v0,v5,v18,v26,v30,v39,v68,v74],
 [v0,v5,v18,v26,v30,v39,v74,v82]]
def r6_21 : List (List RealTile) := []
def r6_22 : List (List RealTile) := [[v0,v1,v5,v9,v18,v24,v39,v74],
 [v0,v1,v5,v9,v18,v26,v39,v74],
 [v0,v1,v5,v15,v24,v34,v64,v80],
 [v0,v1,v15,v18,v26,v39,v41,v66],
 [v0,v1,v15,v18,v26,v40,v41,v66],
 [v0,v2,v15,v18,v24,v38,v41,v67],
 [v0,v5,v10,v15,v18,v24,v34,v75],
 [v0,v5,v15,v18,v24,v34,v41,v70],
 [v0,v5,v15,v18,v24,v39,v41,v67],
 [v0,v5,v15,v18,v24,v39,v45,v61],
 [v0,v5,v15,v18,v24,v39,v57,v75],
 [v0,v5,v15,v18,v24,v39,v58,v75],
 [v0,v5,v15,v18,v24,v40,v41,v67],
 [v0,v5,v15,v18,v24,v40,v45,v61],
 [v0,v5,v17,v18,v24,v36,v39,v74],
 [v0,v5,v18,v24,v39,v41,v66,v67],
 [v0,v5,v18,v24,v39,v41,v71,v73],
 [v0,v5,v18,v26,v28,v39,v41,v66],
 [v0,v5,v18,v26,v39,v41,v66,v73]]
def r6_23 : List (List RealTile) := []
def r6_24 : List (List RealTile) := [[v0,v1,v5,v10,v18,v24,v39,v74],
 [v0,v1,v5,v15,v18,v31,v34,v80],
 [v0,v1,v15,v18,v26,v34,v41,v78],
 [v0,v1,v15,v18,v26,v34,v80],
 [v0,v4,v5,v15,v18,v24,v34,v80],
 [v0,v5,v10,v15,v24,v34,v64,v74],
 [v0,v5,v15,v18,v24,v34,v46,v75],
 [v0,v5,v15,v18,v24,v34,v81],
 [v0,v5,v15,v18,v24,v34,v83,v91],
 [v0,v5,v15,v18,v24,v34,v85,v92],
 [v0,v5,v15,v18,v24,v52,v60,v68],
 [v0,v5,v18,v20,v24,v39,v80],
 [v0,v5,v18,v24,v26,v39,v82,v90],
 [v0,v5,v18,v24,v39,v47,v80],
 [v0,v5,v18,v24,v39,v80],
 [v0,v5,v18,v30,v31,v38,v39,v74],
 [v0,v5,v21,v30,v34,v38,v74],
 [v0,v12,v18,v26,v28,v39,v41,v60],
 [v0,v18,v26,v30,v38,v39,v74],
 [v0,v18,v26,v30,v39,v41,v59,v60]]
def r6_25 : List (List RealTile) := []
def repRaw6 : List (List (List RealTile)) := [r6_0,r6_1,r6_2,r6_3,r6_4,r6_5,r6_6,r6_7,r6_8,r6_9,r6_10,r6_11,r6_12,r6_13,r6_14,r6_15,r6_16,r6_17,r6_18,r6_19,r6_20,r6_21,r6_22,r6_23,r6_24,r6_25]
def repBook6 : Book := repRaw6.map (List.map readTiles)
def r7_0 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v74],
 [v0,v1,v5,v9,v15,v24,v34,v64,v74],
 [v0,v1,v5,v10,v15,v18,v24,v34,v74],
 [v0,v1,v5,v13,v15,v18,v24,v34,v74],
 [v0,v1,v5,v15,v18,v24,v34,v39,v74],
 [v0,v1,v15,v18,v26,v34,v41,v45,v60],
 [v0,v1,v15,v18,v26,v34,v41,v66],
 [v0,v1,v15,v18,v26,v34,v41,v68,v87],
 [v0,v1,v15,v18,v26,v34,v57,v74],
 [v0,v1,v15,v18,v26,v34,v75],
 [v0,v4,v15,v18,v26,v34,v39,v41,v60],
 [v0,v5,v11,v15,v18,v24,v34,v41,v60],
 [v0,v5,v15,v18,v24,v30,v35,v38,v74],
 [v0,v5,v15,v18,v24,v34,v41,v46,v60],
 [v0,v5,v15,v18,v24,v34,v41,v67],
 [v0,v5,v15,v18,v24,v40,v80],
 [v0,v5,v15,v18,v24,v43,v68,v87],
 [v0,v5,v15,v20,v24,v40,v41,v66],
 [v0,v5,v15,v20,v24,v40,v45,v60],
 [v0,v5,v18,v24,v39,v41,v72,v87],
 [v0,v5,v21,v30,v34,v38,v41,v60]]
def r7_1 : List (List RealTile) := []
def r7_2 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v35,v39,v74],
 [v0,v5,v12,v18,v24,v28,v39,v41,v60],
 [v0,v5,v15,v18,v24,v30,v38,v39,v74],
 [v0,v5,v15,v18,v24,v38,v39,v51,v74],
 [v0,v5,v15,v18,v24,v41,v68,v72,v89],
 [v0,v5,v15,v18,v26,v39,v41,v65,v68],
 [v0,v5,v18,v26,v30,v38,v39,v41,v60],
 [v0,v5,v18,v26,v30,v39,v41,v57,v60]]
def r7_3 : List (List RealTile) := []
def r7_4 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v39,v74],
 [v0,v1,v5,v9,v18,v26,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v66],
 [v0,v1,v5,v15,v18,v24,v34,v41,v80],
 [v0,v1,v5,v15,v18,v24,v34,v45,v74],
 [v0,v1,v5,v15,v18,v24,v34,v74,v80],
 [v0,v1,v5,v15,v18,v24,v34,v80],
 [v0,v1,v5,v15,v18,v31,v34,v39,v74],
 [v0,v1,v5,v15,v24,v34,v41,v64,v66],
 [v0,v1,v5,v15,v24,v34,v45,v60,v64],
 [v0,v1,v15,v18,v26,v38,v39,v41,v60],
 [v0,v1,v15,v18,v26,v39,v41,v57,v60],
 [v0,v4,v5,v15,v18,v24,v34,v39,v74],
 [v0,v5,v10,v15,v18,v24,v41,v60,v68],
 [v0,v5,v12,v15,v18,v24,v34,v80],
 [v0,v5,v15,v18,v24,v26,v35,v39,v74],
 [v0,v5,v15,v18,v24,v36,v39,v74],
 [v0,v5,v15,v18,v24,v39,v74,v85],
 [v0,v5,v18,v24,v39,v41,v63,v66],
 [v0,v5,v18,v24,v39,v41,v66,v71],
 [v0,v5,v18,v24,v39,v45,v66],
 [v0,v5,v18,v24,v39,v45,v80]]
def r7_5 : List (List RealTile) := []
def r7_6 : List (List RealTile) := [[v0,v5,v15,v18,v24,v26,v34,v41,v66],
 [v0,v5,v15,v18,v24,v26,v34,v41,v80],
 [v0,v5,v15,v18,v24,v26,v34,v45,v74],
 [v0,v5,v15,v18,v24,v26,v34,v74,v80],
 [v0,v5,v15,v18,v24,v26,v34,v80],
 [v0,v5,v15,v18,v24,v30,v34,v41,v67],
 [v0,v5,v15,v18,v24,v30,v34,v74,v85],
 [v0,v5,v15,v18,v24,v30,v38,v40,v74],
 [v0,v5,v15,v18,v24,v39,v41,v65,v72],
 [v0,v5,v15,v24,v31,v38,v40,v74],
 [v0,v5,v15,v24,v31,v40,v41,v66],
 [v0,v5,v15,v24,v31,v40,v45,v60]]
def r7_7 : List (List RealTile) := []
def r7_8 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v40,v74],
 [v0,v1,v5,v15,v18,v24,v38,v39,v74],
 [v0,v1,v5,v15,v18,v24,v39,v41,v66],
 [v0,v1,v5,v15,v18,v24,v39,v45,v60],
 [v0,v1,v5,v15,v18,v24,v39,v57,v74],
 [v0,v1,v5,v15,v18,v31,v34,v41,v66],
 [v0,v1,v5,v15,v18,v31,v34,v45,v60],
 [v0,v1,v5,v15,v31,v34,v40,v74],
 [v0,v1,v15,v17,v18,v26,v34,v74],
 [v0,v1,v15,v18,v22,v26,v34,v74],
 [v0,v1,v15,v18,v26,v34,v48,v74],
 [v0,v1,v15,v18,v26,v34,v74],
 [v0,v1,v15,v18,v26,v34,v74,v82],
 [v0,v2,v10,v15,v18,v24,v38,v41,v60],
 [v0,v4,v5,v15,v18,v24,v34,v41,v66],
 [v0,v4,v5,v15,v18,v24,v34,v45,v60],
 [v0,v5,v10,v15,v18,v24,v34,v41,v61],
 [v0,v5,v10,v18,v24,v39,v41,v60],
 [v0,v5,v15,v18,v24,v34,v41,v69,v88],
 [v0,v5,v15,v18,v24,v68,v75],
 [v0,v5,v15,v18,v24,v68,v80],
 [v0,v5,v21,v30,v34,v74]]
def r7_9 : List (List RealTile) := []
def r7_10 : List (List RealTile) := [[v0,v5,v12,v15,v18,v24,v28,v34,v74],
 [v0,v5,v12,v18,v24,v30,v39,v41,v60],
 [v0,v5,v15,v18,v24,v25,v38,v39,v74],
 [v0,v5,v15,v18,v24,v26,v38,v39,v74],
 [v0,v5,v15,v18,v24,v26,v39,v41,v66],
 [v0,v5,v15,v18,v24,v26,v39,v45,v60],
 [v0,v5,v15,v18,v24,v26,v39,v57,v74],
 [v0,v5,v15,v18,v24,v30,v68,v72,v74],
 [v0,v5,v15,v18,v24,v35,v39,v41,v61],
 [v0,v5,v15,v18,v24,v35,v39,v43,v60],
 [v0,v5,v15,v18,v24,v38,v39,v65,v74],
 [v0,v5,v15,v18,v24,v38,v39,v74,v77],
 [v0,v5,v15,v30,v31,v38,v40,v41,v60],
 [v0,v5,v18,v24,v30,v39,v41,v59,v60],
 [v0,v5,v18,v26,v30,v39,v41,v60,v68]]
def r7_11 : List (List RealTile) := []
def r7_12 : List (List RealTile) := [[v0,v1,v5,v9,v15,v31,v40,v41,v60],
 [v0,v1,v5,v9,v18,v24,v39,v41,v61],
 [v0,v1,v5,v9,v18,v24,v39,v41,v66],
 [v0,v1,v5,v15,v18,v24,v34,v41,v67],
 [v0,v1,v5,v15,v18,v24,v34,v41,v78],
 [v0,v1,v5,v15,v18,v24,v34,v82,v90],
 [v0,v1,v5,v15,v18,v24,v40,v41,v66],
 [v0,v1,v5,v15,v18,v24,v40,v45,v60],
 [v0,v1,v5,v15,v18,v26,v34,v39,v74],
 [v0,v1,v15,v18,v26,v36,v39,v41,v60],
 [v0,v1,v15,v18,v26,v39,v41,v60,v68],
 [v0,v4,v15,v18,v26,v34,v74],
 [v0,v5,v15,v18,v24,v34,v41,v43,v66],
 [v0,v5,v15,v18,v24,v34,v41,v61,v66],
 [v0,v5,v15,v18,v24,v34,v43,v66],
 [v0,v5,v15,v18,v24,v34,v43,v68,v87],
 [v0,v5,v15,v18,v24,v34,v47,v80],
 [v0,v5,v15,v18,v24,v34,v75,v83],
 [v0,v5,v15,v18,v24,v39,v43,v58,v60],
 [v0,v5,v16,v18,v26,v30,v34,v74],
 [v0,v5,v17,v18,v24,v38,v39,v41,v60],
 [v0,v5,v18,v20,v24,v39,v41,v66],
 [v0,v5,v18,v20,v24,v39,v45,v60],
 [v0,v5,v18,v24,v39,v41,v44,v66],
 [v0,v5,v18,v24,v39,v41,v66],
 [v0,v5,v18,v24,v39,v41,v80],
 [v0,v5,v18,v24,v39,v45,v74],
 [v0,v5,v18,v24,v39,v74,v80],
 [v0,v5,v18,v24,v39,v80]]
def r7_13 : List (List RealTile) := []
def r7_14 : List (List RealTile) := [[v0,v1,v15,v16,v18,v26,v34,v74],
 [v0,v1,v15,v18,v26,v30,v34,v74],
 [v0,v5,v10,v18,v24,v30,v39,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v78],
 [v0,v5,v15,v18,v24,v26,v34,v82,v90],
 [v0,v5,v15,v18,v24,v26,v40,v41,v66],
 [v0,v5,v15,v18,v24,v26,v40,v45,v60],
 [v0,v5,v15,v18,v24,v30,v38,v68,v74],
 [v0,v5,v15,v18,v24,v34,v41,v72,v89],
 [v0,v5,v15,v18,v24,v34,v76,v92],
 [v0,v5,v15,v18,v26,v39,v51,v57,v60],
 [v0,v5,v15,v18,v41,v65,v68,v72,v89],
 [v0,v5,v18,v24,v30,v39,v41,v60,v72],
 [v0,v18,v26,v30,v38,v39,v41,v60]]
def r7_15 : List (List RealTile) := []
def r7_16 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v68,v74],
 [v0,v1,v5,v15,v18,v24,v36,v39,v74],
 [v0,v1,v5,v15,v18,v24,v39,v68,v74],
 [v0,v1,v5,v15,v18,v24,v39,v74,v82],
 [v0,v1,v5,v15,v18,v26,v34,v41,v66],
 [v0,v1,v5,v15,v18,v26,v34,v45,v60],
 [v0,v1,v5,v15,v18,v34,v41,v65,v66],
 [v0,v1,v5,v15,v18,v34,v45,v60,v65],
 [v0,v1,v5,v15,v22,v31,v34,v74],
 [v0,v1,v9,v18,v26,v39,v41,v60],
 [v0,v1,v15,v18,v26,v34,v39,v41,v61],
 [v0,v5,v6,v18,v24,v30,v34,v39,v74],
 [v0,v5,v10,v15,v18,v24,v34,v41,v60],
 [v0,v5,v10,v15,v18,v24,v34,v41,v67],
 [v0,v5,v10,v15,v18,v24,v34,v41,v74],
 [v0,v5,v10,v15,v18,v24,v34,v74],
 [v0,v5,v10,v15,v24,v34,v41,v60,v64],
 [v0,v5,v11,v18,v24,v34,v41,v48,v60],
 [v0,v5,v12,v15,v18,v24,v39,v74],
 [v0,v5,v15,v18,v24,v38,v39,v41,v61],
 [v0,v5,v15,v18,v24,v38,v39,v43,v60],
 [v0,v5,v15,v18,v24,v39,v41,v57,v61],
 [v0,v5,v15,v18,v24,v39,v41,v61,v69],
 [v0,v5,v15,v18,v24,v39,v43,v57,v60],
 [v0,v5,v15,v18,v24,v39,v59,v74],
 [v0,v5,v17,v18,v26,v34,v39,v41,v60]]
def r7_17 : List (List RealTile) := []
def r7_18 : List (List RealTile) := [[v0,v5,v6,v18,v24,v39,v41,v66],
 [v0,v5,v6,v18,v24,v39,v45,v60],
 [v0,v5,v12,v15,v18,v24,v30,v34,v74],
 [v0,v5,v15,v18,v24,v26,v39,v68,v74],
 [v0,v5,v15,v18,v24,v26,v39,v74,v82],
 [v0,v5,v15,v18,v24,v30,v34,v59,v74],
 [v0,v5,v15,v18,v24,v39,v77,v82],
 [v0,v5,v18,v24,v30,v38,v39,v41,v74],
 [v0,v5,v18,v24,v30,v38,v39,v74],
 [v0,v5,v18,v24,v30,v39,v41,v66],
 [v0,v5,v18,v24,v30,v39,v45,v60],
 [v0,v5,v18,v24,v30,v39,v57,v74],
 [v0,v5,v18,v24,v39,v41,v51,v66],
 [v0,v5,v18,v24,v39,v41,v66,v73],
 [v0,v5,v18,v24,v39,v41,v68,v89],
 [v0,v5,v18,v26,v34,v39,v41,v54,v60]]
def r7_19 : List (List RealTile) := []
def r7_20 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v75],
 [v0,v1,v5,v9,v18,v24,v39,v41,v60],
 [v0,v1,v5,v9,v18,v24,v39,v41,v74],
 [v0,v1,v5,v9,v18,v24,v39,v74],
 [v0,v1,v5,v10,v18,v24,v39,v41,v60],
 [v0,v1,v5,v13,v18,v24,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v39,v75],
 [v0,v1,v5,v15,v18,v24,v41,v66,v68],
 [v0,v1,v5,v15,v18,v24,v45,v60,v68],
 [v0,v5,v10,v15,v18,v24,v39,v41,v60],
 [v0,v5,v15,v18,v20,v24,v34,v80],
 [v0,v5,v15,v18,v24,v34,v41,v61,v67],
 [v0,v5,v15,v18,v24,v34,v44,v80],
 [v0,v5,v15,v18,v24,v34,v75],
 [v0,v5,v15,v18,v24,v34,v75,v82],
 [v0,v5,v15,v18,v24,v39,v72,v74],
 [v0,v5,v15,v24,v34,v64,v75],
 [v0,v5,v17,v18,v24,v36,v39,v41,v60],
 [v0,v5,v18,v24,v39,v41,v78],
 [v0,v5,v18,v24,v39,v82,v90]]
def r7_21 : List (List RealTile) := []
def r7_22 : List (List RealTile) := [[v0,v5,v10,v15,v18,v24,v30,v34,v74],
 [v0,v5,v15,v18,v24,v39,v51,v59,v60],
 [v0,v5,v15,v19,v24,v30,v34,v74],
 [v0,v5,v18,v26,v30,v34,v39,v41,v74],
 [v0,v5,v18,v26,v30,v34,v39,v74],
 [v0,v5,v18,v30,v31,v38,v39,v41,v60],
 [v0,v5,v20,v22,v24,v30,v34,v74]]
def r7_23 : List (List RealTile) := []
def r7_24 : List (List RealTile) := [[v0,v1,v5,v9,v18,v31,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v43,v66],
 [v0,v1,v5,v15,v18,v24,v34,v45,v66],
 [v0,v1,v5,v15,v18,v24,v34,v45,v80],
 [v0,v1,v5,v18,v24,v39,v41,v45,v60],
 [v0,v1,v5,v18,v24,v39,v41,v66],
 [v0,v1,v5,v18,v24,v39,v41,v68,v87],
 [v0,v1,v10,v15,v18,v26,v34,v41,v60],
 [v0,v1,v13,v15,v18,v26,v34,v41,v60],
 [v0,v1,v15,v18,v26,v34,v39,v41,v60],
 [v0,v1,v15,v18,v26,v34,v39,v41,v74],
 [v0,v1,v15,v18,v26,v34,v39,v74],
 [v0,v5,v10,v15,v18,v24,v40,v41,v60],
 [v0,v5,v12,v18,v24,v39,v41,v66],
 [v0,v5,v12,v18,v24,v39,v45,v60],
 [v0,v5,v15,v18,v24,v36,v39,v41,v61],
 [v0,v5,v15,v18,v24,v36,v39,v43,v60],
 [v0,v5,v15,v18,v24,v39,v41,v61,v68],
 [v0,v5,v15,v18,v24,v39,v43,v60,v68],
 [v0,v5,v15,v18,v24,v39,v80]]
def r7_25 : List (List RealTile) := []
def r7_26 : List (List RealTile) := [[v0,v1,v15,v18,v26,v35,v39,v41,v60],
 [v0,v2,v15,v18,v24,v30,v38,v74],
 [v0,v5,v6,v15,v18,v24,v34,v80],
 [v0,v5,v15,v18,v24,v26,v34,v45,v66],
 [v0,v5,v15,v18,v24,v26,v34,v45,v80],
 [v0,v5,v15,v18,v24,v30,v34,v75],
 [v0,v5,v15,v18,v24,v34,v51,v80],
 [v0,v5,v15,v18,v24,v34,v53,v80],
 [v0,v5,v15,v20,v24,v30,v34,v40,v74],
 [v0,v5,v15,v24,v30,v34,v38,v64,v74],
 [v0,v5,v18,v24,v26,v39,v41,v45,v60],
 [v0,v5,v18,v24,v26,v39,v41,v66],
 [v0,v5,v18,v24,v26,v39,v41,v68,v87],
 [v0,v5,v18,v24,v30,v39,v68,v74],
 [v0,v5,v18,v24,v30,v39,v74,v82],
 [v0,v5,v18,v24,v39,v41,v65,v66],
 [v0,v20,v22,v24,v30,v34,v38,v41,v60]]
def r7_27 : List (List RealTile) := []
def repRaw7 : List (List (List RealTile)) := [r7_0,r7_1,r7_2,r7_3,r7_4,r7_5,r7_6,r7_7,r7_8,r7_9,r7_10,r7_11,r7_12,r7_13,r7_14,r7_15,r7_16,r7_17,r7_18,r7_19,r7_20,r7_21,r7_22,r7_23,r7_24,r7_25,r7_26,r7_27]
def repBook7 : Book := repRaw7.map (List.map readTiles)
def r8_0 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v75],
 [v0,v1,v5,v15,v18,v24,v36,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v39,v41,v57,v60],
 [v0,v1,v5,v15,v18,v31,v34,v39,v41,v60],
 [v0,v4,v5,v15,v18,v24,v34,v74],
 [v0,v5,v6,v15,v18,v24,v30,v34,v74],
 [v0,v5,v10,v15,v18,v24,v34,v41,v60],
 [v0,v5,v12,v15,v18,v24,v34,v45,v60],
 [v0,v5,v15,v18,v24,v26,v30,v34,v74],
 [v0,v5,v15,v18,v24,v34,v41,v62],
 [v0,v5,v15,v18,v24,v34,v41,v75],
 [v0,v5,v15,v18,v24,v34,v43,v75],
 [v0,v5,v15,v18,v24,v34,v74,v75],
 [v0,v5,v15,v18,v24,v39,v45,v60],
 [v0,v5,v15,v18,v24,v45,v60,v68],
 [v0,v5,v15,v20,v22,v24,v34,v74]]
def r8_1 : List (List RealTile) := []
def r8_2 : List (List RealTile) := [[v0,v1,v5,v15,v16,v18,v24,v34,v74],
 [v0,v1,v5,v15,v18,v24,v30,v34,v74],
 [v0,v2,v5,v15,v18,v24,v30,v34,v74],
 [v0,v5,v6,v15,v18,v24,v34,v39,v74],
 [v0,v5,v6,v15,v18,v24,v34,v41,v66],
 [v0,v5,v12,v15,v18,v24,v30,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v39,v74],
 [v0,v5,v15,v18,v24,v26,v34,v41,v66],
 [v0,v5,v15,v18,v24,v26,v34,v41,v68,v87],
 [v0,v5,v15,v18,v24,v26,v34,v48,v74],
 [v0,v5,v15,v18,v24,v30,v34,v38,v74],
 [v0,v5,v15,v18,v24,v30,v34,v41,v61],
 [v0,v5,v15,v18,v24,v30,v34,v41,v66],
 [v0,v5,v15,v18,v24,v30,v34,v44,v74],
 [v0,v5,v15,v18,v24,v30,v38,v40,v41,v60],
 [v0,v5,v15,v18,v24,v30,v68,v74],
 [v0,v5,v15,v18,v24,v34,v41,v51,v66],
 [v0,v5,v15,v18,v24,v34,v41,v63,v89],
 [v0,v5,v15,v24,v31,v38,v40,v41,v60]]
def r8_3 : List (List RealTile) := []
def r8_4 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v41,v60],
 [v0,v1,v5,v9,v15,v18,v24,v34,v74],
 [v0,v1,v5,v9,v15,v18,v24,v40,v41,v60],
 [v0,v1,v5,v13,v15,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v17,v18,v24,v34,v74],
 [v0,v1,v5,v15,v18,v24,v34,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v39,v74],
 [v0,v1,v5,v15,v18,v24,v34,v41,v66],
 [v0,v1,v5,v15,v18,v24,v34,v41,v68,v87],
 [v0,v1,v5,v15,v18,v24,v34,v48,v74],
 [v0,v1,v5,v15,v18,v24,v41,v68,v87],
 [v0,v1,v5,v15,v18,v24,v68,v74],
 [v0,v2,v15,v18,v24,v38,v74],
 [v0,v4,v15,v18,v26,v34,v41,v60],
 [v0,v5,v12,v15,v18,v24,v34,v41,v66],
 [v0,v5,v12,v15,v18,v24,v39,v41,v60],
 [v0,v5,v15,v18,v20,v24,v34,v45,v60],
 [v0,v5,v15,v18,v24,v26,v35,v39,v41,v60],
 [v0,v5,v15,v18,v24,v30,v35,v38,v41,v60],
 [v0,v5,v15,v18,v24,v34,v41,v44,v66],
 [v0,v5,v15,v18,v24,v34,v41,v61,v68],
 [v0,v5,v15,v18,v24,v34,v41,v61,v69],
 [v0,v5,v15,v18,v24,v34,v41,v61,v88],
 [v0,v5,v15,v18,v24,v38,v39,v60,v74],
 [v0,v5,v15,v18,v24,v38,v39,v74],
 [v0,v5,v15,v18,v24,v38,v68,v74],
 [v0,v5,v15,v18,v24,v39,v41,v66],
 [v0,v5,v15,v18,v24,v39,v68,v74],
 [v0,v5,v15,v18,v24,v41,v61,v68],
 [v0,v5,v15,v18,v24,v41,v66,v68],
 [v0,v5,v15,v19,v24,v34,v74],
 [v0,v5,v15,v20,v24,v34,v40,v74],
 [v0,v5,v15,v24,v34,v43,v60,v64],
 [v0,v5,v16,v18,v26,v30,v34,v41,v60],
 [v0,v5,v18,v24,v39,v41,v66],
 [v0,v5,v18,v24,v39,v41,v68,v87]]
def r8_5 : List (List RealTile) := []
def r8_6 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v35,v39,v41,v60],
 [v0,v1,v15,v16,v18,v26,v34,v41,v60],
 [v0,v1,v15,v18,v26,v30,v34,v41,v60],
 [v0,v5,v15,v18,v20,v24,v30,v34,v74],
 [v0,v5,v15,v18,v24,v26,v34,v57,v74],
 [v0,v5,v15,v18,v24,v30,v34,v57,v74],
 [v0,v5,v15,v18,v24,v34,v41,v65,v72],
 [v0,v5,v15,v18,v24,v39,v51,v57,v60],
 [v0,v5,v15,v24,v30,v34,v38,v41,v60,v64],
 [v0,v5,v18,v26,v30,v34,v39,v41,v60]]
def r8_7 : List (List RealTile) := []
def r8_8 : List (List RealTile) := [[v0,v1,v5,v9,v15,v24,v34,v41,v60,v64],
 [v0,v1,v5,v15,v18,v22,v24,v34,v74],
 [v0,v1,v5,v15,v18,v24,v34,v57,v74],
 [v0,v1,v5,v15,v18,v26,v34,v39,v41,v60],
 [v0,v1,v5,v15,v18,v31,v34,v74],
 [v0,v1,v15,v17,v18,v26,v34,v41,v60],
 [v0,v1,v15,v18,v26,v34,v39,v41,v60],
 [v0,v1,v15,v18,v26,v34,v41,v48,v60],
 [v0,v1,v15,v18,v26,v34,v41,v61],
 [v0,v1,v15,v18,v26,v34,v41,v74],
 [v0,v5,v15,v18,v20,v24,v34,v39,v74],
 [v0,v5,v15,v18,v20,v24,v34,v41,v66],
 [v0,v5,v15,v18,v24,v34,v75],
 [v0,v5,v15,v18,v24,v34,v76,v90],
 [v0,v5,v15,v18,v24,v36,v39,v41,v60],
 [v0,v5,v15,v18,v24,v39,v41,v60,v72],
 [v0,v5,v15,v18,v24,v39,v57,v74],
 [v0,v5,v15,v18,v24,v40,v45,v60],
 [v0,v5,v15,v18,v24,v41,v68,v72,v87],
 [v0,v5,v15,v18,v24,v68,v72,v74]]
def r8_9 : List (List RealTile) := []
def r8_10 : List (List RealTile) := [[v0,v5,v10,v15,v18,v24,v30,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v45,v60],
 [v0,v5,v15,v18,v24,v26,v34,v74,v82],
 [v0,v5,v15,v18,v24,v30,v34,v41,v59,v60],
 [v0,v5,v15,v18,v24,v30,v34,v74,v76],
 [v0,v5,v15,v18,v24,v34,v54,v74],
 [v0,v5,v15,v24,v31,v34,v40,v74],
 [v0,v5,v20,v22,v24,v30,v34,v41,v60]]
def r8_11 : List (List RealTile) := []
def r8_12 : List (List RealTile) := [[v0,v1,v5,v10,v15,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v45,v60],
 [v0,v1,v5,v15,v18,v24,v34,v74],
 [v0,v1,v5,v15,v18,v24,v34,v74,v82],
 [v0,v1,v5,v15,v22,v31,v34,v41,v60],
 [v0,v1,v15,v18,v22,v26,v34,v41,v60],
 [v0,v1,v15,v18,v26,v34,v41,v57,v60],
 [v0,v4,v5,v15,v18,v24,v34,v39,v41,v60],
 [v0,v5,v6,v18,v24,v30,v34,v39,v41,v60],
 [v0,v5,v12,v15,v18,v24,v34,v74],
 [v0,v5,v15,v18,v24,v34,v41,v61],
 [v0,v5,v15,v18,v24,v34,v41,v61,v87],
 [v0,v5,v15,v18,v24,v34,v43,v61],
 [v0,v5,v15,v18,v24,v34,v43,v74],
 [v0,v5,v15,v18,v24,v34,v74,v85],
 [v0,v5,v15,v18,v24,v38,v40,v74],
 [v0,v5,v15,v18,v24,v39,v41,v59,v60],
 [v0,v5,v15,v18,v24,v39,v74,v82],
 [v0,v5,v15,v18,v24,v40,v41,v66],
 [v0,v5,v15,v18,v24,v43,v60,v68],
 [v0,v5,v15,v18,v41,v65,v68,v72],
 [v0,v5,v18,v24,v39,v41,v45,v60],
 [v0,v5,v21,v30,v34,v41,v60]]
def r8_13 : List (List RealTile) := []
def r8_14 : List (List RealTile) := [[v0,v2,v15,v18,v24,v30,v38,v41,v60],
 [v0,v5,v12,v15,v18,v24,v28,v34,v41,v60],
 [v0,v5,v15,v18,v24,v25,v38,v39,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v39,v41,v74],
 [v0,v5,v15,v18,v24,v26,v38,v39,v41,v60],
 [v0,v5,v15,v18,v24,v26,v39,v41,v60,v68],
 [v0,v5,v15,v18,v24,v30,v34,v38,v41,v74],
 [v0,v5,v15,v18,v24,v30,v38,v39,v41,v60],
 [v0,v5,v15,v18,v24,v30,v38,v41,v60,v68],
 [v0,v5,v15,v18,v24,v35,v38,v74],
 [v0,v5,v15,v18,v24,v35,v39,v74],
 [v0,v5,v15,v18,v24,v38,v39,v41,v51,v60],
 [v0,v5,v15,v18,v24,v38,v39,v41,v60,v65],
 [v0,v5,v15,v18,v24,v39,v41,v65,v68],
 [v0,v5,v15,v18,v24,v41,v68,v89],
 [v0,v5,v15,v19,v24,v30,v34,v41,v60],
 [v0,v5,v15,v20,v24,v30,v34,v40,v41,v60],
 [v0,v5,v15,v24,v30,v34,v64,v74],
 [v0,v5,v18,v24,v30,v38,v39,v41,v60],
 [v0,v5,v18,v24,v30,v39,v41,v60,v68]]
def r8_15 : List (List RealTile) := []
def r8_16 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v41,v61],
 [v0,v1,v5,v9,v15,v18,v24,v34,v41,v74],
 [v0,v1,v5,v9,v15,v18,v24,v39,v41,v60],
 [v0,v1,v5,v9,v15,v18,v24,v41,v60,v68],
 [v0,v1,v5,v9,v18,v24,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v39,v41,v61],
 [v0,v1,v5,v15,v18,v24,v34,v39,v41,v74],
 [v0,v1,v5,v15,v18,v24,v38,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v39,v41,v60,v68],
 [v0,v1,v5,v15,v18,v26,v34,v74],
 [v0,v1,v5,v15,v18,v34,v65,v74],
 [v0,v1,v5,v15,v24,v34,v64,v74],
 [v0,v1,v5,v15,v31,v34,v40,v41,v60],
 [v0,v1,v15,v18,v26,v34,v41,v60],
 [v0,v1,v15,v18,v26,v34,v74],
 [v0,v5,v15,v18,v24,v38,v39,v41,v74],
 [v0,v5,v15,v24,v34,v41,v61,v64]]
def r8_17 : List (List RealTile) := []
def r8_18 : List (List RealTile) := [[v0,v5,v6,v15,v18,v24,v34,v45,v60],
 [v0,v5,v15,v18,v24,v26,v39,v41,v57,v60],
 [v0,v5,v15,v18,v24,v30,v41,v60,v68,v72],
 [v0,v5,v15,v18,v24,v34,v76,v77],
 [v0,v5,v15,v18,v24,v41,v65,v68,v72],
 [v0,v5,v18,v24,v30,v39,v41,v57,v60]]
def r8_19 : List (List RealTile) := []
def repRaw8 : List (List (List RealTile)) := [r8_0,r8_1,r8_2,r8_3,r8_4,r8_5,r8_6,r8_7,r8_8,r8_9,r8_10,r8_11,r8_12,r8_13,r8_14,r8_15,r8_16,r8_17,r8_18,r8_19]
def repBook8 : Book := repRaw8.map (List.map readTiles)
def r9_0 : List (List RealTile) := [[v0,v1,v5,v9,v15,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v17,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v48,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v61],
 [v0,v1,v5,v15,v18,v24,v34,v41,v74],
 [v0,v1,v5,v15,v18,v24,v34,v74],
 [v0,v1,v5,v15,v18,v24,v41,v60,v68],
 [v0,v1,v5,v15,v18,v26,v34,v41,v60],
 [v0,v1,v5,v15,v18,v31,v34,v41,v60],
 [v0,v1,v5,v15,v18,v34,v41,v60,v65],
 [v0,v1,v5,v15,v24,v34,v41,v60,v64],
 [v0,v1,v15,v18,v26,v34,v41,v60],
 [v0,v2,v5,v15,v18,v24,v34,v74],
 [v0,v2,v15,v18,v24,v38,v41,v60],
 [v0,v4,v5,v15,v18,v24,v34,v41,v60],
 [v0,v5,v6,v15,v18,v24,v30,v34,v41,v60],
 [v0,v5,v12,v15,v18,v24,v34,v41,v60],
 [v0,v5,v15,v18,v20,v24,v34,v39,v41,v60],
 [v0,v5,v15,v18,v24,v34,v41,v43,v60],
 [v0,v5,v15,v18,v24,v34,v41,v61],
 [v0,v5,v15,v18,v24,v34,v41,v63,v87],
 [v0,v5,v15,v18,v24,v34,v44,v74],
 [v0,v5,v15,v18,v24,v34,v74,v76],
 [v0,v5,v15,v18,v24,v38,v40,v41,v60],
 [v0,v5,v15,v18,v24,v41,v68,v87],
 [v0,v5,v15,v18,v24,v68,v74],
 [v0,v5,v15,v18,v41,v65,v68],
 [v0,v5,v15,v19,v24,v34,v41,v60],
 [v0,v5,v15,v20,v24,v34,v40,v41,v60],
 [v0,v5,v15,v24,v34,v64,v74]]
def r9_1 : List (List RealTile) := []
def r9_2 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v30,v34,v41,v60],
 [v0,v2,v5,v15,v18,v24,v30,v34,v41,v60],
 [v0,v5,v6,v15,v18,v24,v34,v39,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v48,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v74],
 [v0,v5,v15,v18,v24,v26,v34,v74],
 [v0,v5,v15,v18,v24,v30,v34,v41,v44,v60],
 [v0,v5,v15,v18,v24,v30,v34,v41,v74],
 [v0,v5,v15,v18,v24,v30,v34,v74],
 [v0,v5,v15,v18,v24,v30,v41,v60,v68],
 [v0,v5,v15,v18,v24,v34,v41,v54,v60],
 [v0,v5,v15,v18,v24,v34,v41,v63,v65],
 [v0,v5,v15,v18,v24,v34,v51,v74],
 [v0,v5,v15,v18,v24,v41,v65,v68],
 [v0,v5,v15,v24,v30,v34,v41,v60,v64]]
def r9_3 : List (List RealTile) := []
def r9_4 : List (List RealTile) := [[v0,v1,v5,v15,v18,v22,v24,v34,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v39,v41,v60],
 [v0,v1,v5,v15,v18,v24,v34,v41,v57,v60],
 [v0,v5,v15,v18,v20,v24,v34,v74],
 [v0,v5,v15,v18,v24,v26,v30,v34,v41,v60],
 [v0,v5,v15,v18,v24,v38,v39,v41,v60],
 [v0,v5,v15,v18,v24,v38,v41,v60,v68],
 [v0,v5,v15,v18,v24,v39,v41,v57,v60],
 [v0,v5,v15,v18,v24,v39,v41,v60,v68],
 [v0,v5,v15,v18,v24,v41,v60,v68,v72],
 [v0,v5,v15,v20,v22,v24,v34,v41,v60]]
def r9_5 : List (List RealTile) := []
def r9_6 : List (List RealTile) := [[v0,v1,v5,v15,v16,v18,v24,v34,v41,v60],
 [v0,v5,v6,v15,v18,v24,v34,v74],
 [v0,v5,v15,v18,v20,v24,v30,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v39,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v57,v60],
 [v0,v5,v15,v18,v24,v30,v34,v38,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v41,v57,v60],
 [v0,v5,v15,v18,v24,v34,v41,v65,v68],
 [v0,v5,v15,v18,v24,v35,v38,v41,v60],
 [v0,v5,v15,v18,v24,v35,v39,v41,v60],
 [v0,v5,v15,v24,v31,v34,v40,v41,v60]]
def r9_7 : List (List RealTile) := []
def repRaw9 : List (List (List RealTile)) := [r9_0,r9_1,r9_2,r9_3,r9_4,r9_5,r9_6,r9_7]
def repBook9 : Book := repRaw9.map (List.map readTiles)
def r10_0 : List (List RealTile) := [[v0,v1,v5,v15,v18,v24,v34,v41,v60],
 [v0,v2,v5,v15,v18,v24,v34,v41,v60],
 [v0,v5,v6,v15,v18,v24,v34,v41,v60],
 [v0,v5,v15,v18,v20,v24,v34,v41,v60],
 [v0,v5,v15,v18,v24,v26,v34,v41,v60],
 [v0,v5,v15,v18,v24,v30,v34,v41,v60],
 [v0,v5,v15,v18,v24,v34,v41,v44,v60],
 [v0,v5,v15,v18,v24,v34,v41,v51,v60],
 [v0,v5,v15,v18,v24,v34,v41,v74],
 [v0,v5,v15,v18,v24,v34,v74],
 [v0,v5,v15,v18,v24,v41,v60,v68],
 [v0,v5,v15,v24,v34,v41,v60,v64]]
def r10_1 : List (List RealTile) := []
def repRaw10 : List (List (List RealTile)) := [r10_0,r10_1]
def repBook10 : Book := repRaw10.map (List.map readTiles)
def r11_0 : List (List RealTile) := [[v0,v5,v15,v18,v24,v34,v41,v60]]
def repRaw11 : List (List (List RealTile)) := [r11_0]
def repBook11 : Book := repRaw11.map (List.map readTiles)

theorem full2 : bookExcluded 2 book2 := by simp [bookExcluded,book2,raw2,g2_0]
theorem extendFull (k : Nat) (reps : Book) (raw : List (List (List RealTile)))
    (covered : raw.all (fun g => g.all (fun t => orbitHit reps (readTiles t)))=true)
    (bound : bookExcluded k reps) : bookExcluded k (raw.map (List.map readTiles)) := by
  intro g hg xs hx; obtain ⟨gr,hgr,rfl⟩ := List.mem_map.mp hg
  obtain ⟨ts,ht,rfl⟩ := List.mem_map.mp hx
  exact orbitExcluded k reps (readTiles ts) (List.all_eq_true.mp (List.all_eq_true.mp covered gr hgr) ts ht) bound
set_option maxRecDepth 10000 in
theorem repRawFact3_0 : r3_0.all (auditRow 2 book2) = true := by decide +kernel
theorem audit3 : repRaw3.all (fun g => g.all (auditRow 2 book2))=true := by
  simp only [repRaw3,List.all_cons,List.all_nil,repRawFact3_0,Bool.and_self]
set_option maxRecDepth 10000 in
theorem rawFact3_0 : g3_0.all (fun ts => orbitHit repBook3 (readTiles ts)) = true := by decide +kernel
theorem orbits3 : raw3.all (fun g => g.all (fun ts => orbitHit repBook3 (readTiles ts)))=true := by
  simp only [raw3,List.all_cons,List.all_nil,rawFact3_0,Bool.and_self]
theorem full3 : bookExcluded 3 book3 := extendFull 3 repBook3 raw3 orbits3 (carryBook 2 book2 repRaw3 audit3 full2)
set_option maxRecDepth 10000 in
theorem repRawFact4_0 : r4_0.all (auditRow 3 book3) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact4_1 : r4_1.all (auditRow 3 book3) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact4_2 : r4_2.all (auditRow 3 book3) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact4_3 : r4_3.all (auditRow 3 book3) = true := by decide +kernel
theorem audit4 : repRaw4.all (fun g => g.all (auditRow 3 book3))=true := by
  simp only [repRaw4,List.all_cons,List.all_nil,repRawFact4_0,repRawFact4_1,repRawFact4_2,repRawFact4_3,Bool.and_self]
set_option maxRecDepth 10000 in
theorem rawFact4_0 : g4_0.all (fun ts => orbitHit repBook4 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact4_1 : g4_1.all (fun ts => orbitHit repBook4 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact4_2 : g4_2.all (fun ts => orbitHit repBook4 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact4_3 : g4_3.all (fun ts => orbitHit repBook4 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact4_4 : g4_4.all (fun ts => orbitHit repBook4 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact4_5 : g4_5.all (fun ts => orbitHit repBook4 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact4_6 : g4_6.all (fun ts => orbitHit repBook4 (readTiles ts)) = true := by decide +kernel
theorem orbits4 : raw4.all (fun g => g.all (fun ts => orbitHit repBook4 (readTiles ts)))=true := by
  simp only [raw4,List.all_cons,List.all_nil,rawFact4_0,rawFact4_1,rawFact4_2,rawFact4_3,rawFact4_4,rawFact4_5,rawFact4_6,Bool.and_self]
theorem full4 : bookExcluded 4 book4 := extendFull 4 repBook4 raw4 orbits4 (carryBook 3 book3 repRaw4 audit4 full3)
set_option maxRecDepth 10000 in
theorem repRawFact5_0 : r5_0.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_1 : r5_1.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_2 : r5_2.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_3 : r5_3.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_4 : r5_4.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_5 : r5_5.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_6 : r5_6.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_7 : r5_7.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_8 : r5_8.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_9 : r5_9.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_10 : r5_10.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_11 : r5_11.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_12 : r5_12.all (auditRow 4 book4) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact5_13 : r5_13.all (auditRow 4 book4) = true := by decide +kernel
theorem audit5 : repRaw5.all (fun g => g.all (auditRow 4 book4))=true := by
  simp only [repRaw5,List.all_cons,List.all_nil,repRawFact5_0,repRawFact5_1,repRawFact5_2,repRawFact5_3,repRawFact5_4,repRawFact5_5,repRawFact5_6,repRawFact5_7,repRawFact5_8,repRawFact5_9,repRawFact5_10,repRawFact5_11,repRawFact5_12,repRawFact5_13,Bool.and_self]
set_option maxRecDepth 10000 in
theorem rawFact5_0 : g5_0.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_1 : g5_1.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_2 : g5_2.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_3 : g5_3.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_4 : g5_4.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_5 : g5_5.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_6 : g5_6.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_7 : g5_7.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_8 : g5_8.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_9 : g5_9.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_10 : g5_10.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_11 : g5_11.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_12 : g5_12.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_13 : g5_13.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_14 : g5_14.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_15 : g5_15.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_16 : g5_16.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_17 : g5_17.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_18 : g5_18.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_19 : g5_19.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_20 : g5_20.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_21 : g5_21.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_22 : g5_22.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_23 : g5_23.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_24 : g5_24.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_25 : g5_25.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_26 : g5_26.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_27 : g5_27.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_28 : g5_28.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_29 : g5_29.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_30 : g5_30.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact5_31 : g5_31.all (fun ts => orbitHit repBook5 (readTiles ts)) = true := by decide +kernel
theorem orbits5 : raw5.all (fun g => g.all (fun ts => orbitHit repBook5 (readTiles ts)))=true := by
  simp only [raw5,List.all_cons,List.all_nil,rawFact5_0,rawFact5_1,rawFact5_2,rawFact5_3,rawFact5_4,rawFact5_5,rawFact5_6,rawFact5_7,rawFact5_8,rawFact5_9,rawFact5_10,rawFact5_11,rawFact5_12,rawFact5_13,rawFact5_14,rawFact5_15,rawFact5_16,rawFact5_17,rawFact5_18,rawFact5_19,rawFact5_20,rawFact5_21,rawFact5_22,rawFact5_23,rawFact5_24,rawFact5_25,rawFact5_26,rawFact5_27,rawFact5_28,rawFact5_29,rawFact5_30,rawFact5_31,Bool.and_self]
theorem full5 : bookExcluded 5 book5 := extendFull 5 repBook5 raw5 orbits5 (carryBook 4 book4 repRaw5 audit5 full4)
set_option maxRecDepth 10000 in
theorem repRawFact6_0 : r6_0.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_1 : r6_1.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_2 : r6_2.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_3 : r6_3.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_4 : r6_4.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_5 : r6_5.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_6 : r6_6.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_7 : r6_7.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_8 : r6_8.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_9 : r6_9.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_10 : r6_10.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_11 : r6_11.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_12 : r6_12.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_13 : r6_13.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_14 : r6_14.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_15 : r6_15.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_16 : r6_16.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_17 : r6_17.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_18 : r6_18.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_19 : r6_19.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_20 : r6_20.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_21 : r6_21.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_22 : r6_22.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_23 : r6_23.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_24 : r6_24.all (auditRow 5 book5) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact6_25 : r6_25.all (auditRow 5 book5) = true := by decide +kernel
theorem audit6 : repRaw6.all (fun g => g.all (auditRow 5 book5))=true := by
  simp only [repRaw6,List.all_cons,List.all_nil,repRawFact6_0,repRawFact6_1,repRawFact6_2,repRawFact6_3,repRawFact6_4,repRawFact6_5,repRawFact6_6,repRawFact6_7,repRawFact6_8,repRawFact6_9,repRawFact6_10,repRawFact6_11,repRawFact6_12,repRawFact6_13,repRawFact6_14,repRawFact6_15,repRawFact6_16,repRawFact6_17,repRawFact6_18,repRawFact6_19,repRawFact6_20,repRawFact6_21,repRawFact6_22,repRawFact6_23,repRawFact6_24,repRawFact6_25,Bool.and_self]
set_option maxRecDepth 10000 in
theorem rawFact6_0 : g6_0.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_1 : g6_1.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_2 : g6_2.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_3 : g6_3.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_4 : g6_4.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_5 : g6_5.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_6 : g6_6.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_7 : g6_7.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_8 : g6_8.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_9 : g6_9.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_10 : g6_10.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_11 : g6_11.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_12 : g6_12.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_13 : g6_13.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_14 : g6_14.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_15 : g6_15.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_16 : g6_16.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_17 : g6_17.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_18 : g6_18.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_19 : g6_19.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_20 : g6_20.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_21 : g6_21.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_22 : g6_22.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_23 : g6_23.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_24 : g6_24.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_25 : g6_25.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_26 : g6_26.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_27 : g6_27.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_28 : g6_28.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_29 : g6_29.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_30 : g6_30.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_31 : g6_31.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_32 : g6_32.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_33 : g6_33.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_34 : g6_34.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_35 : g6_35.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_36 : g6_36.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_37 : g6_37.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_38 : g6_38.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_39 : g6_39.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_40 : g6_40.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_41 : g6_41.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_42 : g6_42.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_43 : g6_43.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_44 : g6_44.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_45 : g6_45.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_46 : g6_46.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_47 : g6_47.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_48 : g6_48.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_49 : g6_49.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_50 : g6_50.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_51 : g6_51.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_52 : g6_52.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_53 : g6_53.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_54 : g6_54.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_55 : g6_55.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_56 : g6_56.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_57 : g6_57.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_58 : g6_58.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_59 : g6_59.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_60 : g6_60.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_61 : g6_61.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_62 : g6_62.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact6_63 : g6_63.all (fun ts => orbitHit repBook6 (readTiles ts)) = true := by decide +kernel
theorem orbits6 : raw6.all (fun g => g.all (fun ts => orbitHit repBook6 (readTiles ts)))=true := by
  simp only [raw6,List.all_cons,List.all_nil,rawFact6_0,rawFact6_1,rawFact6_2,rawFact6_3,rawFact6_4,rawFact6_5,rawFact6_6,rawFact6_7,rawFact6_8,rawFact6_9,rawFact6_10,rawFact6_11,rawFact6_12,rawFact6_13,rawFact6_14,rawFact6_15,rawFact6_16,rawFact6_17,rawFact6_18,rawFact6_19,rawFact6_20,rawFact6_21,rawFact6_22,rawFact6_23,rawFact6_24,rawFact6_25,rawFact6_26,rawFact6_27,rawFact6_28,rawFact6_29,rawFact6_30,rawFact6_31,rawFact6_32,rawFact6_33,rawFact6_34,rawFact6_35,rawFact6_36,rawFact6_37,rawFact6_38,rawFact6_39,rawFact6_40,rawFact6_41,rawFact6_42,rawFact6_43,rawFact6_44,rawFact6_45,rawFact6_46,rawFact6_47,rawFact6_48,rawFact6_49,rawFact6_50,rawFact6_51,rawFact6_52,rawFact6_53,rawFact6_54,rawFact6_55,rawFact6_56,rawFact6_57,rawFact6_58,rawFact6_59,rawFact6_60,rawFact6_61,rawFact6_62,rawFact6_63,Bool.and_self]
theorem full6 : bookExcluded 6 book6 := extendFull 6 repBook6 raw6 orbits6 (carryBook 5 book5 repRaw6 audit6 full5)
set_option maxRecDepth 10000 in
theorem repRawFact7_0 : r7_0.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_1 : r7_1.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_2 : r7_2.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_3 : r7_3.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_4 : r7_4.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_5 : r7_5.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_6 : r7_6.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_7 : r7_7.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_8 : r7_8.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_9 : r7_9.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_10 : r7_10.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_11 : r7_11.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_12 : r7_12.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_13 : r7_13.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_14 : r7_14.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_15 : r7_15.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_16 : r7_16.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_17 : r7_17.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_18 : r7_18.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_19 : r7_19.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_20 : r7_20.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_21 : r7_21.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_22 : r7_22.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_23 : r7_23.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_24 : r7_24.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_25 : r7_25.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_26 : r7_26.all (auditRow 6 book6) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact7_27 : r7_27.all (auditRow 6 book6) = true := by decide +kernel
theorem audit7 : repRaw7.all (fun g => g.all (auditRow 6 book6))=true := by
  simp only [repRaw7,List.all_cons,List.all_nil,repRawFact7_0,repRawFact7_1,repRawFact7_2,repRawFact7_3,repRawFact7_4,repRawFact7_5,repRawFact7_6,repRawFact7_7,repRawFact7_8,repRawFact7_9,repRawFact7_10,repRawFact7_11,repRawFact7_12,repRawFact7_13,repRawFact7_14,repRawFact7_15,repRawFact7_16,repRawFact7_17,repRawFact7_18,repRawFact7_19,repRawFact7_20,repRawFact7_21,repRawFact7_22,repRawFact7_23,repRawFact7_24,repRawFact7_25,repRawFact7_26,repRawFact7_27,Bool.and_self]
set_option maxRecDepth 10000 in
theorem rawFact7_0 : g7_0.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_1 : g7_1.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_2 : g7_2.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_3 : g7_3.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_4 : g7_4.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_5 : g7_5.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_6 : g7_6.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_7 : g7_7.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_8 : g7_8.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_9 : g7_9.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_10 : g7_10.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_11 : g7_11.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_12 : g7_12.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_13 : g7_13.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_14 : g7_14.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_15 : g7_15.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_16 : g7_16.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_17 : g7_17.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_18 : g7_18.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_19 : g7_19.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_20 : g7_20.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_21 : g7_21.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_22 : g7_22.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_23 : g7_23.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_24 : g7_24.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_25 : g7_25.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_26 : g7_26.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_27 : g7_27.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_28 : g7_28.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_29 : g7_29.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_30 : g7_30.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_31 : g7_31.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_32 : g7_32.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_33 : g7_33.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_34 : g7_34.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_35 : g7_35.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_36 : g7_36.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_37 : g7_37.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_38 : g7_38.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_39 : g7_39.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_40 : g7_40.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_41 : g7_41.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_42 : g7_42.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_43 : g7_43.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_44 : g7_44.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_45 : g7_45.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_46 : g7_46.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_47 : g7_47.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_48 : g7_48.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_49 : g7_49.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_50 : g7_50.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_51 : g7_51.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_52 : g7_52.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_53 : g7_53.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_54 : g7_54.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_55 : g7_55.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_56 : g7_56.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_57 : g7_57.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_58 : g7_58.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_59 : g7_59.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_60 : g7_60.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_61 : g7_61.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_62 : g7_62.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_63 : g7_63.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_64 : g7_64.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_65 : g7_65.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_66 : g7_66.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_67 : g7_67.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_68 : g7_68.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_69 : g7_69.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_70 : g7_70.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_71 : g7_71.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_72 : g7_72.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact7_73 : g7_73.all (fun ts => orbitHit repBook7 (readTiles ts)) = true := by decide +kernel
theorem orbits7 : raw7.all (fun g => g.all (fun ts => orbitHit repBook7 (readTiles ts)))=true := by
  simp only [raw7,List.all_cons,List.all_nil,rawFact7_0,rawFact7_1,rawFact7_2,rawFact7_3,rawFact7_4,rawFact7_5,rawFact7_6,rawFact7_7,rawFact7_8,rawFact7_9,rawFact7_10,rawFact7_11,rawFact7_12,rawFact7_13,rawFact7_14,rawFact7_15,rawFact7_16,rawFact7_17,rawFact7_18,rawFact7_19,rawFact7_20,rawFact7_21,rawFact7_22,rawFact7_23,rawFact7_24,rawFact7_25,rawFact7_26,rawFact7_27,rawFact7_28,rawFact7_29,rawFact7_30,rawFact7_31,rawFact7_32,rawFact7_33,rawFact7_34,rawFact7_35,rawFact7_36,rawFact7_37,rawFact7_38,rawFact7_39,rawFact7_40,rawFact7_41,rawFact7_42,rawFact7_43,rawFact7_44,rawFact7_45,rawFact7_46,rawFact7_47,rawFact7_48,rawFact7_49,rawFact7_50,rawFact7_51,rawFact7_52,rawFact7_53,rawFact7_54,rawFact7_55,rawFact7_56,rawFact7_57,rawFact7_58,rawFact7_59,rawFact7_60,rawFact7_61,rawFact7_62,rawFact7_63,rawFact7_64,rawFact7_65,rawFact7_66,rawFact7_67,rawFact7_68,rawFact7_69,rawFact7_70,rawFact7_71,rawFact7_72,rawFact7_73,Bool.and_self]
theorem full7 : bookExcluded 7 book7 := extendFull 7 repBook7 raw7 orbits7 (carryBook 6 book6 repRaw7 audit7 full6)
set_option maxRecDepth 10000 in
theorem repRawFact8_0 : r8_0.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_1 : r8_1.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_2 : r8_2.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_3 : r8_3.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_4 : r8_4.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_5 : r8_5.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_6 : r8_6.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_7 : r8_7.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_8 : r8_8.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_9 : r8_9.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_10 : r8_10.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_11 : r8_11.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_12 : r8_12.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_13 : r8_13.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_14 : r8_14.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_15 : r8_15.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_16 : r8_16.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_17 : r8_17.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_18 : r8_18.all (auditRow 7 book7) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact8_19 : r8_19.all (auditRow 7 book7) = true := by decide +kernel
theorem audit8 : repRaw8.all (fun g => g.all (auditRow 7 book7))=true := by
  simp only [repRaw8,List.all_cons,List.all_nil,repRawFact8_0,repRawFact8_1,repRawFact8_2,repRawFact8_3,repRawFact8_4,repRawFact8_5,repRawFact8_6,repRawFact8_7,repRawFact8_8,repRawFact8_9,repRawFact8_10,repRawFact8_11,repRawFact8_12,repRawFact8_13,repRawFact8_14,repRawFact8_15,repRawFact8_16,repRawFact8_17,repRawFact8_18,repRawFact8_19,Bool.and_self]
set_option maxRecDepth 10000 in
theorem rawFact8_0 : g8_0.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_1 : g8_1.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_2 : g8_2.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_3 : g8_3.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_4 : g8_4.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_5 : g8_5.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_6 : g8_6.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_7 : g8_7.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_8 : g8_8.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_9 : g8_9.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_10 : g8_10.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_11 : g8_11.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_12 : g8_12.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_13 : g8_13.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_14 : g8_14.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_15 : g8_15.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_16 : g8_16.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_17 : g8_17.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_18 : g8_18.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_19 : g8_19.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_20 : g8_20.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_21 : g8_21.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_22 : g8_22.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_23 : g8_23.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_24 : g8_24.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_25 : g8_25.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_26 : g8_26.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_27 : g8_27.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_28 : g8_28.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_29 : g8_29.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_30 : g8_30.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_31 : g8_31.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_32 : g8_32.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_33 : g8_33.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_34 : g8_34.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_35 : g8_35.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_36 : g8_36.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_37 : g8_37.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_38 : g8_38.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_39 : g8_39.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_40 : g8_40.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_41 : g8_41.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_42 : g8_42.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_43 : g8_43.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_44 : g8_44.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_45 : g8_45.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_46 : g8_46.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_47 : g8_47.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_48 : g8_48.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_49 : g8_49.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_50 : g8_50.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_51 : g8_51.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact8_52 : g8_52.all (fun ts => orbitHit repBook8 (readTiles ts)) = true := by decide +kernel
theorem orbits8 : raw8.all (fun g => g.all (fun ts => orbitHit repBook8 (readTiles ts)))=true := by
  simp only [raw8,List.all_cons,List.all_nil,rawFact8_0,rawFact8_1,rawFact8_2,rawFact8_3,rawFact8_4,rawFact8_5,rawFact8_6,rawFact8_7,rawFact8_8,rawFact8_9,rawFact8_10,rawFact8_11,rawFact8_12,rawFact8_13,rawFact8_14,rawFact8_15,rawFact8_16,rawFact8_17,rawFact8_18,rawFact8_19,rawFact8_20,rawFact8_21,rawFact8_22,rawFact8_23,rawFact8_24,rawFact8_25,rawFact8_26,rawFact8_27,rawFact8_28,rawFact8_29,rawFact8_30,rawFact8_31,rawFact8_32,rawFact8_33,rawFact8_34,rawFact8_35,rawFact8_36,rawFact8_37,rawFact8_38,rawFact8_39,rawFact8_40,rawFact8_41,rawFact8_42,rawFact8_43,rawFact8_44,rawFact8_45,rawFact8_46,rawFact8_47,rawFact8_48,rawFact8_49,rawFact8_50,rawFact8_51,rawFact8_52,Bool.and_self]
theorem full8 : bookExcluded 8 book8 := extendFull 8 repBook8 raw8 orbits8 (carryBook 7 book7 repRaw8 audit8 full7)
set_option maxRecDepth 10000 in
theorem repRawFact9_0 : r9_0.all (auditRow 8 book8) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact9_1 : r9_1.all (auditRow 8 book8) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact9_2 : r9_2.all (auditRow 8 book8) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact9_3 : r9_3.all (auditRow 8 book8) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact9_4 : r9_4.all (auditRow 8 book8) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact9_5 : r9_5.all (auditRow 8 book8) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact9_6 : r9_6.all (auditRow 8 book8) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact9_7 : r9_7.all (auditRow 8 book8) = true := by decide +kernel
theorem audit9 : repRaw9.all (fun g => g.all (auditRow 8 book8))=true := by
  simp only [repRaw9,List.all_cons,List.all_nil,repRawFact9_0,repRawFact9_1,repRawFact9_2,repRawFact9_3,repRawFact9_4,repRawFact9_5,repRawFact9_6,repRawFact9_7,Bool.and_self]
set_option maxRecDepth 10000 in
theorem rawFact9_0 : g9_0.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_1 : g9_1.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_2 : g9_2.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_3 : g9_3.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_4 : g9_4.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_5 : g9_5.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_6 : g9_6.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_7 : g9_7.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_8 : g9_8.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_9 : g9_9.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_10 : g9_10.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_11 : g9_11.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_12 : g9_12.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_13 : g9_13.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_14 : g9_14.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_15 : g9_15.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_16 : g9_16.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_17 : g9_17.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_18 : g9_18.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact9_19 : g9_19.all (fun ts => orbitHit repBook9 (readTiles ts)) = true := by decide +kernel
theorem orbits9 : raw9.all (fun g => g.all (fun ts => orbitHit repBook9 (readTiles ts)))=true := by
  simp only [raw9,List.all_cons,List.all_nil,rawFact9_0,rawFact9_1,rawFact9_2,rawFact9_3,rawFact9_4,rawFact9_5,rawFact9_6,rawFact9_7,rawFact9_8,rawFact9_9,rawFact9_10,rawFact9_11,rawFact9_12,rawFact9_13,rawFact9_14,rawFact9_15,rawFact9_16,rawFact9_17,rawFact9_18,rawFact9_19,Bool.and_self]
theorem full9 : bookExcluded 9 book9 := extendFull 9 repBook9 raw9 orbits9 (carryBook 8 book8 repRaw9 audit9 full8)
set_option maxRecDepth 10000 in
theorem repRawFact10_0 : r10_0.all (auditRow 9 book9) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem repRawFact10_1 : r10_1.all (auditRow 9 book9) = true := by decide +kernel
theorem audit10 : repRaw10.all (fun g => g.all (auditRow 9 book9))=true := by
  simp only [repRaw10,List.all_cons,List.all_nil,repRawFact10_0,repRawFact10_1,Bool.and_self]
set_option maxRecDepth 10000 in
theorem rawFact10_0 : g10_0.all (fun ts => orbitHit repBook10 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact10_1 : g10_1.all (fun ts => orbitHit repBook10 (readTiles ts)) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem rawFact10_2 : g10_2.all (fun ts => orbitHit repBook10 (readTiles ts)) = true := by decide +kernel
theorem orbits10 : raw10.all (fun g => g.all (fun ts => orbitHit repBook10 (readTiles ts)))=true := by
  simp only [raw10,List.all_cons,List.all_nil,rawFact10_0,rawFact10_1,rawFact10_2,Bool.and_self]
theorem full10 : bookExcluded 10 book10 := extendFull 10 repBook10 raw10 orbits10 (carryBook 9 book9 repRaw10 audit10 full9)
set_option maxRecDepth 10000 in
theorem repRawFact11_0 : r11_0.all (auditRow 10 book10) = true := by decide +kernel
theorem audit11 : repRaw11.all (fun g => g.all (auditRow 10 book10))=true := by
  simp only [repRaw11,List.all_cons,List.all_nil,repRawFact11_0,Bool.and_self]
set_option maxRecDepth 10000 in
theorem rawFact11_0 : g11_0.all (fun ts => orbitHit repBook11 (readTiles ts)) = true := by decide +kernel
theorem orbits11 : raw11.all (fun g => g.all (fun ts => orbitHit repBook11 (readTiles ts)))=true := by
  simp only [raw11,List.all_cons,List.all_nil,rawFact11_0,Bool.and_self]
theorem full11 : bookExcluded 11 book11 := extendFull 11 repBook11 raw11 orbits11 (carryBook 10 book10 repRaw11 audit11 full10)
def startState := readTiles [v0,v5,v15,v18,v24,v34,v41,v60]
theorem startFront : frontier startState = src.toFinset := by decide +kernel
theorem noSmall (k : Nat) (hk : k ≤ 11) : ¬Plan src.toFinset k := by
  have no : excluded 11 startState := full11 (g11_0.map readTiles) (by simp [book11,raw11]) startState (by simp [g11_0,startState])
  rw [←startFront]; exact no k hk

end PEqualNP.Outside.L_clb_162_aux

theorem PEqualNP.Outside.L_clb_162 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (855 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((855 : ℕ).testBit (4 * u.val + v.val))) { C with output := j })) := by
  intro h
  obtain ⟨C,mono,small,_,j,_,hp,hn⟩ := h
  obtain ⟨S,k,plan,sub,le⟩ := PEqualNP.Outside.L_clb_162_aux.extractCircuit C mono j hp hn
  have eq := PEqualNP.Outside.L_clb_162_aux.fullSource plan sub
  exact PEqualNP.Outside.L_clb_162_aux.noSmall k (by omega) (eq ▸ plan)
