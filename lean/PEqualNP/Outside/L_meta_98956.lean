import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98956
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]
theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]
theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
abbrev Word := BitVec 64
def norm (x : Word) := if x.getLsbD 0 then ~~~x else x
def op (d : Fin 4) (x y : Word) : Word :=
  match d.val with
  | 0 => x &&& y
  | 1 => x &&& ~~~y
  | 2 => ~~~x &&& y
  | _ => x ||| y
theorem normNot (w : Word) : norm (~~~w) = norm w := by
  simp [norm,BitVec.getLsbD_not]; split <;> simp_all
theorem normZero : norm (0 : Word) = 0 := by decide
theorem normOnes : norm (BitVec.allOnes 64) = 0 := by decide
theorem normBinary (d : Bool) (x y : Word) :
    ∃ s : Fin 4, norm (if d then x ||| y else x &&& y) = op s (norm x) (norm y) := by
  cases d <;> by_cases hx : x.getLsbD 0 = true <;> by_cases hy : y.getLsbD 0 = true
  · refine ⟨3,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨2,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨1,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨0,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨0,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨1,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨2,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨3,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
@[local simp] theorem onesR (v : Word) : v &&& (18446744073709551615#64) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (v &&& BitVec.allOnes 64).getLsbD i = v.getLsbD i
  rw [BitVec.getLsbD_and,BitVec.getLsbD_allOnes]; simp [hi]
@[local simp] theorem onesL (v : Word) : (18446744073709551615#64) &&& v = v := by
  rw [BitVec.and_comm,onesR]
theorem opLeft (d : Fin 4) (x : Word) : op d 0 x = 0 ∨ op d 0 x = x := by
  fin_cases d <;> simp [op]
theorem opRight (d : Fin 4) (x : Word) : op d x 0 = 0 ∨ op d x 0 = x := by
  fin_cases d <;> simp [op]
theorem opSame (d : Fin 4) (x : Word) : op d x x = 0 ∨ op d x x = x := by
  fin_cases d <;> simp [op]
inductive Plan (goals : Finset Word) : Nat → Finset Word → Prop
  | stop : Plan goals 0 goals
  | step {k U a b d} (pa : a ≠ 0) (pb : b ≠ 0) (ab : a ≠ b)
      (fresh : op d a b ∉ insert a (insert b U))
      (tail : Plan goals k (insert (op d a b) U)) :
      Plan goals (k+1) (insert a (insert b U))
theorem planProper {k} {G S : Finset Word} (hg : ∀ v ∈ G, v ≠ 0)
    (p : Plan G k S) : ∀ v ∈ S, v ≠ 0 := by
  induction p with
  | stop => exact hg
  | step ha hb ab hf tail ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun v hv => ih v (Finset.mem_insert_of_mem hv)⟩
theorem planSize {k} {G S : Finset Word} (p : Plan G k S) : S.card ≤ k + G.card := by
  induction p with
  | stop => simp
  | @step k U a b d pa pb ab fresh tail ih =>
    have hn : op d a b ∉ U := fun h => fresh (by simp [h])
    rw [Finset.card_insert_of_notMem hn] at ih
    have := Finset.card_insert_le (a := a) (s := insert b U)
    have := Finset.card_insert_le (a := b) (s := U)
    omega
theorem getMem (bank : List Word) (j : Nat) : bank.getD j 0 = 0 ∨ bank.getD j 0 ∈ bank := by
  simp only [List.getD_eq_getElem?_getD]; cases h : bank[j]? with
  | none => simp
  | some v => exact Or.inr (List.mem_of_getElem? h)
def charge (g : Gate) : Nat := match g.op with | .not => 0 | _ => 1
def binCount (gs : List Gate) := (gs.map charge).sum
theorem binInputs (bank : List Word) (g : Gate)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : norm (hcsGateVal bank g) ≠ 0) (new : norm (hcsGateVal bank g) ∉ bank.map norm) :
    charge g = 1 ∧ ∃ a ∈ bank.map norm, ∃ b ∈ bank.map norm, ∃ d,
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ norm (hcsGateVal bank g) = op d a b := by
  have mem (i : Nat) : norm (bank.getD i 0) = 0 ∨ norm (bank.getD i 0) ∈ bank.map norm := by
    rcases getMem bank i with h|h
    · left; rw [h,normZero]
    · exact Or.inr (List.mem_map_of_mem h)
  obtain ⟨go,ins⟩ := g
  obtain ⟨hop,hn⟩ := legal
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  cases ins with
  | nil => rcases hop with rfl|rfl|rfl <;> simp [hcsGateVal,norm] at hp
  | cons i rest =>
    rcases hop with hop|hop|rfl
    case inr.inr =>
      simp only [hcsGateVal,List.map_cons,List.headD_cons,normNot] at hp new
      exact False.elim ((mem i).elim hp new)
    all_goals
      cases rest with
      | nil =>
        subst go
        simpa [hcsGateVal] using False.elim ((mem i).elim (by simpa [hcsGateVal] using hp) (by simpa [hcsGateVal] using new))
      | cons j rest =>
        cases rest with
        | cons l ls => simp at hn
        | nil =>
          let a := norm (bank.getD i 0)
          let b := norm (bank.getD j 0)
          have eq : ∃ d, norm (hcsGateVal bank ⟨go,[i,j]⟩) = op d a b := by
            first
            | simpa [hop,hcsGateVal,a,b] using normBinary false (bank.getD i 0) (bank.getD j 0)
            | simpa [hop,hcsGateVal,a,b] using normBinary true (bank.getD i 0) (bank.getD j 0)
          obtain ⟨d,hd⟩ := eq
          rw [hd] at hp new
          have pa : a ≠ 0 := by
            intro ha
            rcases opLeft d b with z|e
            · exact hp (ha ▸ z)
            · rcases mem j with hb|hb
              · exact hp (by rw [ha,e]; exact hb)
              · exact new (by rwa [ha,e])
          have pb : b ≠ 0 := by
            intro hb
            rcases opRight d a with z|e
            · exact hp (hb ▸ z)
            · exact new (by rw [hb,e]; exact (mem i).resolve_left pa)
          have ab : a ≠ b := by
            intro h; rcases opSame d b with z|e
            · exact hp (by rwa [h])
            · exact new (by rw [h,e]; exact (mem j).resolve_left pb)
          exact ⟨by simp [charge,hop],a,(mem i).resolve_left pa,b,(mem j).resolve_left pb,d,pa,pb,ab,hd⟩
theorem extract (G : Finset Word) (good : ∀ v ∈ G, v ≠ 0)
    (bank : List Word) (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (goals : ∀ v ∈ G, v ∈ (gs.foldl hcsStep bank).map norm) :
    ∃ k S, k ≤ binCount gs ∧ Plan G k S ∧ ∀ v ∈ S, v ∈ bank.map norm := by
  induction gs generalizing bank with
  | nil => exact ⟨0,G,by simp [binCount],.stop,goals⟩
  | cons g gs ih =>
    let z := norm (hcsGateVal bank g)
    obtain ⟨k,S,hk,tail,hs⟩ := ih (hcsStep bank g) (fun t h => legal t (List.mem_cons_of_mem _ h)) goals
    have count : binCount (g::gs) = charge g + binCount gs := by simp [binCount]
    have members (v) (h : v ∈ S) : v ∈ bank.map norm ∨ v = z := by simpa [hcsStep,z] using hs v h
    by_cases needed : z ∈ S
    swap
    · exact ⟨k,S,by omega,tail,fun v h => (members v h).resolve_right (fun eq => needed (eq ▸ h))⟩
    by_cases old : z ∈ bank.map norm
    · exact ⟨k,S,by omega,tail,fun v h => (members v h).elim id (fun eq => eq ▸ old)⟩
    obtain ⟨charged,a,ha,b,hb,d,pa,pb,ab,eq⟩ := binInputs bank g (legal g List.mem_cons_self)
      (planProper good tail z needed) old
    let U := S.erase z
    have sub (v) (h : v ∈ U) : v ∈ bank.map norm :=
      (members _ (Finset.mem_erase.mp h).2).resolve_right (Finset.mem_erase.mp h).1
    have undo : insert (op d a b) U = S := by rw [← eq]; exact Finset.insert_erase needed
    have bank' : ∀ v ∈ insert a (insert b U), v ∈ bank.map norm := by simpa only [Finset.forall_mem_insert] using ⟨ha,hb,sub⟩
    exact ⟨k+1,_,by omega,Plan.step pa pb ab (fun h => old (by rw [show z = op d a b from eq]; exact bank' _ h)) (undo ▸ tail),bank'⟩
def changeAt (w : Word) (i j : Nat) := w.getLsbD i ≠ w.getLsbD j
theorem changeJoin {i j} {a b : Word} {d : Fin 4} (h : changeAt (op d a b) i j)
    (hi : i < 64) (hj : j < 64) : changeAt a i j ∨ changeAt b i j := by
  contrapose! h
  obtain ⟨ha,hb⟩ := h
  simp only [changeAt,not_ne_iff] at ha hb ⊢
  fin_cases d <;> simp only [op,Fin.reduceFinMk,BitVec.getLsbD_and,BitVec.getLsbD_or,
    BitVec.getLsbD_not,hi,hj,decide_true,Bool.true_and,ha,hb]
def validChange (w : Word) (i j : Fin 64) := changeAt w i.val j.val
theorem backwardRise {k} {i j : Fin 64} {G S : Finset Word} (p : Plan G k S)
    (hit : ∃ w ∈ G, validChange w i j) : ∃ w ∈ S, validChange w i j := by
  induction p with
  | stop => exact hit
  | @step k U a b d pa pb ab fresh tail ih =>
    obtain ⟨w,hw,h⟩ := ih
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases changeJoin h i.isLt j.isLt with ha | hb
      · exact ⟨a,by simp,ha⟩
      · exact ⟨b,by simp,hb⟩
    · exact ⟨w,by simp [hw],h⟩
def uniqueAt (S : Finset Word) (x w : Word) : Prop :=
  ∃ i j : Fin 64, validChange w i j ∧ ∀ z ∈ S, validChange z i j → z = x
def routed (G S : Finset Word) (x y : Word) (i j : Fin 64) : Prop :=
  (∃ w ∈ G, validChange w i j) ∧ ∀ z ∈ S, validChange z i j → z = x ∨ z = y
def tripleAt (G S : Finset Word) (x y : Word) : Prop :=
  ∃ i j l : Fin 64, routed G S x y i j ∧ routed G S x y j l ∧ routed G S x y i l
theorem degree {g h : Word} (different : g ≠ h)
    {k : Nat} {S F : Finset (Word)} (p : Plan {g,h} k S)
    (single : ∀ x ∈ F, ∀ w ∈ ({g,h} : Finset _), uniqueAt S x w)
    (pairs : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → tripleAt {g,h} S x y) :
    F.card + S.card ≤ k + 2 := by
  induction p generalizing F with
  | stop =>
    have empty : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,_,hg,one⟩ := single x hx g (by simp)
      obtain ⟨_,_,hh,two⟩ := single x hx h (by simp)
      exact different ((one g (by simp) hg).trans (two h (by simp) hh).symm)
    simp [empty,different]
  | @step k U a b d pa pb ab fresh tail ih =>
    classical
    let P : Finset (Word) := {a,b}
    let kept := P ∩ U
    let E := F \ kept
    let z := op d a b
    let tag (x : Word) := if x ∈ P then z else x
    have fsub {x} (hx : x ∈ E) : x ∈ F := (Finset.mem_sdiff.mp hx).1
    have pass {w i j} (hw : w ∈ insert z U) (up : validChange w i j) :
        ∃ v ∈ insert a (insert b U), validChange v i j ∧ ∀ x ∈ E, v = x → w = tag x := by
      rcases Finset.mem_insert.mp hw with rfl | hu
      · rcases changeJoin up i.isLt j.isLt with ha | hb
        · exact ⟨a,by simp,ha,fun x _ eq => by subst x; simp [tag,P]⟩
        · exact ⟨b,by simp,hb,fun x _ eq => by subst x; simp [tag,P]⟩
      · refine ⟨w,by simp [hu],up,?_⟩
        intro x hx eq
        subst x
        have hP : w ∉ P := fun hp => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hp,hu⟩)
        simp [tag,hP]
    have one {x goal} (hx : x ∈ E) (req : uniqueAt (insert a (insert b U)) x goal) :
        uniqueAt (insert z U) (tag x) goal := by
      obtain ⟨i,j,hg,only⟩ := req
      refine ⟨i,j,hg,?_⟩
      intro w hw hup
      obtain ⟨v,hv,up,route⟩ := pass hw hup
      exact route x hx (only v hv up)
    have two {x y} (hx : x ∈ E) (hy : y ∈ E) (ne : x ≠ y) :
        tripleAt {g,h} (insert z U) (tag x) (tag y) := by
      obtain ⟨i,j,l,hij,hjl,hil⟩ := pairs x (fsub hx) y (fsub hy) ne
      have lift {i j} (edge : routed {g,h} (insert a (insert b U)) x y i j) :
          routed {g,h} (insert z U) (tag x) (tag y) i j := by
        refine ⟨edge.1,?_⟩
        intro w hw up
        obtain ⟨v,hv,change,route⟩ := pass hw up
        exact (edge.2 v hv change).imp (route x hx) (route y hy)
      exact ⟨i,j,l,lift hij,lift hjl,lift hil⟩
    have inj : Set.InjOn tag E := by
      intro x hx y hy eq
      by_contra ne
      obtain ⟨i,j,l,hij,hjl,hil⟩ := two hx hy ne
      have force {i j} (edge : routed {g,h} (insert z U) (tag x) (tag y) i j) :
          validChange (tag x) i j := by
        obtain ⟨v,hv,change⟩ := backwardRise tail edge.1
        have vtag : v = tag x := (edge.2 v hv change).elim id (fun h => h.trans eq.symm)
        rwa [← vtag]
      have p := force hij
      have q := force hjl
      have r := force hil
      simp only [validChange,changeAt] at p q r
      exact (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → a ≠ c → False) _ _ _ p q r
    have next := ih (F := E.image tag) (by
      intro v hv w hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact one hx (single x (fsub hx) w hw)) (by
      intro v hv w hw ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
      exact two hx hy (fun e => ne (congrArg tag e)))
    have cardTag : (E.image tag).card = E.card := Finset.card_image_of_injOn inj
    have hzu : z ∉ U := fun hz => fresh (by simp [z] at hz; simp [hz])
    rw [cardTag,Finset.card_insert_of_notMem hzu] at next
    have split := Finset.card_sdiff_add_card_inter F kept
    have small : (F ∩ kept).card ≤ kept.card := Finset.card_le_card Finset.inter_subset_right
    have both := Finset.card_union_add_card_inter P U
    have pc : P.card = 2 := by simp [P,ab]
    have eq : P ∪ U = insert a (insert b U) := by ext; simp [P,or_assoc]
    change E.card + (F ∩ kept).card = F.card at split
    change (P ∪ U).card + kept.card = P.card + U.card at both
    rw [eq,pc] at both
    omega
def kept (a b : Word) (ka kb : Bool) (xs : List (Word)) :=
  xs.filter fun x => (ka || x != a) && (kb || x != b)
theorem keptSet {a b : Word} {U : Finset (Word)} {xs : List (Word)}
    (eq : xs.toFinset = insert a (insert b U)) (ab : a ≠ b) :
    (kept a b (decide (a ∈ U)) (decide (b ∈ U)) xs).toFinset = U := by
  ext x
  simp only [kept,List.mem_toFinset,List.mem_filter,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,bne_iff_ne]
  have hx : x ∈ xs ↔ x = a ∨ x = b ∨ x ∈ U := by rw [← List.mem_toFinset,eq]; simp
  grind
def branchChoices (xs : List (Word)) (visit : Word → Word → Fin 4 → Bool → Bool → List (Word) → Bool) :=
  xs.any fun a => xs.any fun b => a.toNat < b.toNat &&
    (List.finRange 4).any fun d =>
      let z := op d a b
      !(xs.contains z) && (z != 0) &&
      [false,true].any fun ka => [false,true].any fun kb =>
        visit a b d ka kb (z :: kept a b ka kb xs)
def swapOp (d : Fin 4) : Fin 4 := match d.val with | 1 => 2 | 2 => 1 | _ => d
theorem opComm (d : Fin 4) (a b : Word) : op (swapOp d) b a = op d a b := by
  fin_cases d <;> simp [op,swapOp,BitVec.and_comm,BitVec.or_comm]
theorem stepBranches {k} {G : Finset (Word)} {xs : List (Word)}
    (p : Plan G (k+1) xs.toFinset) (good : ∀ w ∈ G, w ≠ 0) (nd : xs.Nodup)
    (visit : Word → Word → Fin 4 → Bool → Bool → List (Word) → Bool)
    (ih : ∀ a b d ka kb ys, ys.Nodup → Plan G k ys.toFinset → visit a b d ka kb ys = true) :
    branchChoices xs visit = true := by
  generalize heq : xs.toFinset = S at p
  cases p with
  | @step _ U a b d pa pb ab fresh tail =>
    have advance (d : Fin 4) (a b : Word) (ab : a.toNat < b.toNat) (eq : xs.toFinset = insert a (insert b U))
        (fresh : op d a b ∉ insert a (insert b U))
        (tail : Plan G k (insert (op d a b) U)) : branchChoices xs visit = true := by
      let z := op d a b
      have hp := planProper good tail z (Finset.mem_insert_self ..)
      have xa : a ∈ xs := by rw [← List.mem_toFinset,eq]; simp
      have xb : b ∈ xs := by rw [← List.mem_toFinset,eq]; simp
      have hz : z ∉ xs := by simpa only [← List.mem_toFinset,eq] using fresh
      simp only [branchChoices,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        Bool.not_eq_true',bne_iff_ne]
      have hzf : xs.contains (op d a b) = false := by simpa [z] using hz
      have ne : a ≠ b := fun e => (ne_of_lt ab) (congrArg BitVec.toNat e)
      refine ⟨a,xa,b,xb,ab,d,by simp,⟨hzf,hp⟩,decide (a ∈ U),by cases h : decide (a ∈ U) <;> simp,
        decide (b ∈ U),by cases h : decide (b ∈ U) <;> simp,?_⟩
      apply ih
      · apply List.nodup_cons.mpr
        exact ⟨fun h => hz (List.mem_filter.mp h).1,nd.filter _⟩
      · simpa only [List.toFinset_cons,keptSet eq ne] using tail
    have abn : a.toNat ≠ b.toNat := fun e => ab (BitVec.eq_of_toNat_eq e)
    rcases lt_or_gt_of_ne abn with h | h
    · exact advance d a b h heq fresh tail
    · apply advance (swapOp d) b a h
      · simpa [Finset.insert_comm] using heq
      · simpa only [opComm d a b,Finset.insert_comm b a] using fresh
      · rwa [opComm d a b]
theorem stopWords {g h : Word} {xs : List (Word)} (p : Plan {g,h} 0 xs.toFinset) :
    (xs.contains g && xs.contains h) = true := by
  generalize eq : xs.toFinset = S at p
  cases p
  simp only [Bool.and_eq_true,List.contains_iff_mem,← List.mem_toFinset,eq]; simp
def field (w offset width : Nat) := (w >>> offset) % (2^width)
def rowAt (w start : Nat) : Fin 64 := ⟨field w start 6, Nat.mod_lt _ (by decide)⟩
def riseB (w : Word) (i j : Fin 64) := w.getLsbD i.val != w.getLsbD j.val
theorem riseSpec {w : Word} {i j : Fin 64} : riseB w i j = true ↔ validChange w i j := by
  simp [riseB,validChange,changeAt]
def singleOK (xs : List (Word)) (x g : Word) (code : Nat) :=
  let i := rowAt code 0
  let j := rowAt code 6
  riseB g i j && xs.all (fun w => !(riseB w i j) || w == x)
theorem singleSound {xs x g c} (ok : @singleOK xs x g c = true) :
    uniqueAt xs.toFinset x g := by
  simp only [singleOK,Bool.and_eq_true,riseSpec,List.all_eq_true] at ok
  refine ⟨_,_,ok.1,?_⟩
  intro w hw up
  have test := ok.2 w (List.mem_toFinset.mp hw)
  simpa [riseSpec.mpr up] using test
def tripleOK (xs : List (Word)) (x y g h : Word) (code : Nat) :=
  let i := rowAt code 0
  let j := rowAt code 6
  let l := rowAt code 12
  let edge (i j : Fin 64) :=
    (riseB g i j || riseB h i j) && xs.all (fun w => !(riseB w i j) || (w == x || w == y))
  edge i j && edge j l && edge i l
theorem tripleSound {xs x y g h c} (ok : tripleOK xs x y g h c = true) :
    tripleAt {g,h} xs.toFinset x y := by
  have convert (i j : Fin 64) (e : ((riseB g i j || riseB h i j) && xs.all
      (fun w => !(riseB w i j) || (w == x || w == y))) = true) :
      routed {g,h} xs.toFinset x y i j := by
    obtain ⟨hit,route⟩ := Bool.and_eq_true_iff.mp e
    constructor
    · rcases Bool.or_eq_true_iff.mp hit with f|s
      · exact ⟨g,by simp,riseSpec.mp f⟩
      · exact ⟨h,by simp,riseSpec.mp s⟩
    · intro w hw up
      simpa [riseSpec.mpr up] using List.all_eq_true.mp route w (List.mem_toFinset.mp hw)
  simp only [tripleOK,Bool.and_eq_true] at ok
  exact ⟨_,_,_,convert _ _ (Bool.and_eq_true_iff.mpr ⟨ok.1.1.1,ok.1.1.2⟩),
    convert _ _ (Bool.and_eq_true_iff.mpr ⟨ok.1.2.1,ok.1.2.2⟩),
    convert _ _ (Bool.and_eq_true_iff.mpr ⟨ok.2.1,ok.2.2⟩)⟩
def pairIndex (i j : Nat) := (max i j) * ((max i j)-1) / 2 + min i j
def rejected (g h : Word) (fuel : Nat) (xs : List (Word)) (c : Nat) :=
  if xs.length > fuel + 2 then true
  else if c % 4 == 1 then
    let i := rowAt c 2
    let j := rowAt c 8
    (riseB g i j || riseB h i j) && xs.all (fun w => !(riseB w i j))
  else if c % 4 == 2 then
    let fs := xs.filter (fun w => c.testBit (2 + xs.idxOf w))
    (fs.length + xs.length > fuel+2) &&
      (fs.all fun w =>
        let i := fs.idxOf w
        singleOK xs w g (c >>> (18 + i*24)) && singleOK xs w h (c >>> (30+i*24))) &&
      (fs.all fun x => fs.all fun y =>
        x == y || tripleOK xs x y g h (c >>> (18+24*fs.length+18*pairIndex (fs.idxOf x) (fs.idxOf y))))
  else false
theorem rejectSound {g h : Word} {xs : List (Word)} {k cap c : Nat}
    (ne : g ≠ h) (nd : xs.Nodup) (hk : k ≤ cap) (p : Plan {g,h} k xs.toFinset) :
    rejected g h cap xs c = false := by
  have size := planSize p
  have gc : ({g,h} : Finset _).card ≤ 2 := Finset.card_le_two
  rw [List.toFinset_card_of_nodup nd] at size
  unfold rejected
  split
  · omega
  split
  · apply Bool.eq_false_iff.mpr
    intro check
    simp only [Bool.and_eq_true,Bool.or_eq_true,riseSpec,List.all_eq_true,Bool.not_eq_true'] at check
    obtain ⟨hit,absent⟩ := check
    have reach := backwardRise p (hit.elim (fun hg => ⟨g,by simp,hg⟩) (fun hh => ⟨h,by simp,hh⟩))
    obtain ⟨w,hw,up⟩ := reach
    simpa [absent w (List.mem_toFinset.mp hw)] using riseSpec.mpr up
  split
  · apply Bool.eq_false_iff.mpr
    intro check
    let fs := xs.filter fun w => c.testBit (2 + xs.idxOf w)
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at check
    obtain ⟨⟨excess,each⟩,two⟩ := check
    have proof := degree (F := fs.toFinset) ne p (by
      intro x hx w hw
      have checks := each x (List.mem_toFinset.mp hx)
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact singleSound checks.1
      · obtain rfl := Finset.mem_singleton.mp hw
        exact singleSound checks.2) (by
      intro x hx y hy hxy
      exact tripleSound ((two x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)).resolve_left hxy))
    rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup (nd.filter _)] at proof
    change fs.length + xs.length > cap+2 at excess
    change fs.length + xs.length ≤ k+2 at proof
    omega
  · rfl
def Excluded (g h : Word) (fuel : Nat) (xs : List (Word)) :=
  ∀ k, k ≤ fuel → Plan {g,h} k xs.toFinset → False
def branchKey (xs : List (Word)) (a b : Word) (d : Fin 4) (ka kb : Bool) :=
  (((xs.idxOf a * xs.length + xs.idxOf b)*4 + d.val)*2 + ka.toNat)*2 + kb.toNat
def scan (g h : Word) (cap : Nat) (xs : List (Word)) (data : Array Nat)
    (known : List (List (Word))) :=
  branchChoices xs (fun a b d ka kb ys =>
    !(rejected g h cap ys (data[branchKey xs a b d ka kb]?.getD 0)) && !(known.contains ys))
theorem nodeExcluded {g h : Word} {cap : Nat} {xs : List (Word)} {data known}
    (ne : g ≠ h) (good : ∀ v ∈ ({g,h} : Finset _), v ≠ 0) (nd : xs.Nodup)
    (stop : (xs.contains g && xs.contains h) = false)
    (next : ∀ ys ∈ known, Excluded g h cap ys)
    (checked : scan g h cap xs data known = false) : Excluded g h (cap+1) xs := by
  intro k hk run
  cases k with
  | zero => have := stopWords run; simp_all
  | succ k =>
    have search := stepBranches run good nd
      (fun a b d ka kb ys => !(rejected g h cap ys (data[branchKey xs a b d ka kb]?.getD 0)) && !(known.contains ys))
      (by
        intro a b d ka kb ys hnd hp
        have no := rejectSound (c := (data[branchKey xs a b d ka kb]?.getD 0)) ne hnd (by omega : k ≤ cap) hp
        have absent : ys ∉ known := fun mem => next _ mem k (by omega) hp
        simp [no,absent])
    change scan g h cap xs data known = true at search
    simp_all
def nondecreasing (w : Word) : Prop := w.getLsbD 0 = true → w.getLsbD 63 = true
theorem binaryOrder (bank : List Word) (g : Gate)
    (ok : ∀ v ∈ bank, nondecreasing v) (hop : g.op = .and ∨ g.op = .or) :
    nondecreasing (hcsGateVal bank g) := by
  have combine {a b : Word} (x : nondecreasing a) (y : nondecreasing b) :
      nondecreasing (a &&& b) ∧ nondecreasing (a ||| b) := by
    simp only [nondecreasing,BitVec.getLsbD_and,BitVec.getLsbD_or,Bool.and_eq_true,Bool.or_eq_true] at *
    exact ⟨fun h => ⟨x h.1,y h.2⟩,fun h => h.imp x y⟩
  have args : ∀ v ∈ g.inputs.map (fun j => bank.getD j 0), nondecreasing v := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    rcases getMem bank j with h|h
    · rw [h]; unfold nondecreasing; decide
    · exact ok _ h
  have folds (xs : List Word) (h : ∀ v ∈ xs, nondecreasing v) :
      nondecreasing (xs.foldr (· &&& ·) (BitVec.allOnes 64)) ∧ nondecreasing (xs.foldr (· ||| ·) 0) := by
    induction xs with
    | nil => unfold nondecreasing; decide
    | cons v xs ih =>
      have prev := ih (fun w hw => h w (by simp [hw]))
      have head := h v (by simp)
      exact ⟨(combine head prev.1).1,(combine head prev.2).2⟩
  rcases hop with h|h <;> simp only [hcsGateVal,h] <;> first | exact (folds _ args).1 | exact (folds _ args).2
theorem countLe (gs : List Gate) : binCount gs ≤ gs.length := by
  induction gs with
  | nil => simp [binCount]
  | cons g gs ih =>
    have hc : charge g ≤ 1 := by cases g with | mk o l => cases o <;> simp [charge]
    have eq : binCount (g::gs) = charge g + binCount gs := by simp [binCount]
    rw [eq,List.length_cons]; omega
theorem countStrictOrOrdered (gs : List Gate) (bank : List Word)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (start : ∀ v ∈ bank, nondecreasing v) :
    binCount gs < gs.length ∨ ∀ v ∈ gs.foldl hcsStep bank, nondecreasing v := by
  induction gs generalizing bank with
  | nil => exact Or.inr start
  | cons g gs ih =>
    have allowed := legal g (by simp)
    have eq : binCount (g::gs) = charge g + binCount gs := by simp [binCount]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at allowed
    by_cases hn : g.op = .not
    · left; have hz : charge g = 0 := by simp [charge,hn]
      have := countLe gs
      simp only [eq,List.length_cons,hz,zero_add]; omega
    · have hop : g.op = .and ∨ g.op = .or := by grind
      have hx : ∀ v ∈ hcsStep bank g, nondecreasing v := by
        simpa only [hcsStep,List.forall_mem_append,List.forall_mem_singleton] using
          And.intro start (binaryOrder bank g start hop)
      rcases ih (hcsStep bank g) (fun q h => legal q (by simp [h])) hx with lt|ord
      · left; rcases hop with e|e <;> simp only [eq,charge,e,List.length_cons] <;> omega
      · exact Or.inr ord
inductive Supply (G : Finset Word) : Nat → Finset Word → Prop
  | stop {S} (sub : G ⊆ S) : Supply G 0 S
  | step {k S a b d} (ha : a ∈ S) (hb : b ∈ S)
      (tail : Supply G k (insert (op d a b) S)) : Supply G (k+1) S
theorem supplyLarger {G S R : Finset Word} {k} (sub : S ⊆ R) (p : Supply G k S) : Supply G k R := by
  induction p generalizing R with
  | stop h => exact .stop (h.trans sub)
  | step ha hb rest ih =>
    exact .step (sub ha) (sub hb) (ih (Finset.insert_subset_insert _ sub))
theorem supplyPlan {G S : Finset Word} {k} (good : ∀ w ∈ G, w ≠ 0) (p : Supply G k S) :
    ∃ j U, j ≤ k ∧ Plan G j U ∧ U ⊆ S := by
  induction p with
  | stop sub => exact ⟨0,G,by omega,.stop,sub⟩
  | @step k S a b d ha hb tail ih =>
    obtain ⟨j,T,cap,plan,sub⟩ := ih
    let z := op d a b
    have member {w} (hw : w ∈ T) : w = z ∨ w ∈ S := Finset.mem_insert.mp (sub hw)
    by_cases need : z ∈ T
    swap
    · exact ⟨j,T,by omega,plan,fun _ h => (member h).resolve_left (fun eq => need (eq ▸ h))⟩
    by_cases old : z ∈ S
    · exact ⟨j,T,by omega,plan,fun _ h => (member h).elim (fun e => e ▸ old) id⟩
    have nz := planProper good plan z need
    have pa : a ≠ 0 := by
      rintro rfl
      exact (opLeft d b).elim nz (fun eq => old (by change op _ _ _ ∈ S; rw [eq]; exact hb))
    have pb : b ≠ 0 := by
      rintro rfl
      exact (opRight d a).elim nz (fun eq => old (by change op _ _ _ ∈ S; rw [eq]; exact ha))
    have ab : a ≠ b := by
      rintro rfl
      exact (opSame d a).elim nz (fun eq => old (by change op _ _ _ ∈ S; rw [eq]; exact ha))
    let U := T.erase z
    have small : U ⊆ S := by
      intro w hw
      exact (member (Finset.mem_erase.mp hw).2).resolve_left (Finset.mem_erase.mp hw).1
    have bank : insert a (insert b U) ⊆ S := Finset.insert_subset ha (Finset.insert_subset hb small)
    have eq : insert z U = T := Finset.insert_erase need
    exact ⟨j+1,_,by omega,.step pa pb ab (fun h => old (bank h)) (eq ▸ plan),bank⟩
def proj (m : Word) (r : Fin 64) (v : Word) :=
  (if v.getLsbD r.val then ~~~v else v) &&& m
theorem projOp (m : Word) (r : Fin 64) (d : Fin 4) (a b : Word) :
    ∃ t : Fin 4, proj m r (op d a b) = op t (proj m r a) (proj m r b) := by
  fin_cases d <;> cases ha : a.getLsbD r.val <;> cases hb : b.getLsbD r.val <;>
    first
    | refine ⟨0,?_⟩; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [op,Fin.reduceFinMk,proj,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,ha,hb,
        hi,r.isLt,decide_true,Bool.true_and,Bool.not_true,Bool.not_false,Bool.false_and,Bool.and_true,
        Bool.and_false,Bool.or_true,Bool.or_false,Bool.true_or,Bool.false_or,ite_true,ite_false,
        Bool.false_eq_true] <;> grind
    | refine ⟨1,?_⟩; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [op,proj,hi,r.isLt,ha,hb] <;> grind
    | refine ⟨2,?_⟩; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [op,proj,hi,r.isLt,ha,hb] <;> grind
    | refine ⟨3,?_⟩; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [op,proj,hi,r.isLt,ha,hb] <;> grind
def flats (P : Word → Word) (S : Finset Word) := S.filter fun w => P w = 0
def projected (P : Word → Word) (S : Finset Word) := insert 0 (S.image P)
theorem flatInsert {P : Word → Word} {a : Word} {U : Finset Word} (h : a ∉ U) :
    (flats P (insert a U)).card = (flats P U).card + (if P a = 0 then 1 else 0) := by
  unfold flats
  rw [Finset.filter_insert]
  split <;> rename_i ha
  · rw [Finset.card_insert_of_notMem (fun hmem => h (Finset.mem_filter.mp hmem).1)]
  · omega
theorem flatLe (P : Word → Word) (a : Word) (U : Finset Word) :
    (flats P (insert a U)).card ≤ (flats P U).card + (if P a = 0 then 1 else 0) := by
  by_cases h : a ∈ U
  · rw [Finset.insert_eq_of_mem h]; omega
  · rw [flatInsert h]
theorem projectPlan {G S : Finset Word} {k} (run : Plan G k S) (P : Word → Word)
    (hom : ∀ (d : Fin 4) a b, ∃ t, P (op d a b) = op t (P a) (P b)) :
    ∃ cost, cost + (flats P S).card ≤ k + (flats P G).card ∧
      Supply (G.image P) cost (projected P S) := by
  induction run with
  | stop => exact ⟨0,by omega,.stop (Finset.subset_insert ..)⟩
  | @step k U a b d pa pb ab fresh tail ih =>
    let z := op d a b
    obtain ⟨cost,cap,built⟩ := ih
    obtain ⟨t,eq⟩ := hom d a b
    have hn : z ∉ U := fun h => fresh (by simp [z] at h ⊢; tauto)
    change cost + (flats P (insert z U)).card ≤ _ at cap
    change Supply _ cost (projected P (insert z U)) at built
    rw [flatInsert hn] at cap
    have ca := flatLe P a (insert b U)
    have cb := flatLe P b U
    let src := projected P (insert a (insert b U))
    have za : P a ∈ src := by simp [src,projected]
    have zb : P b ∈ src := by simp [src,projected]
    have z0 : (0 : Word) ∈ src := by simp [src,projected]
    have base : projected P U ⊆ src := by
      apply Finset.insert_subset_insert
      apply Finset.image_subset_image
      exact (Finset.subset_insert b U).trans (Finset.subset_insert a _)
    have pass {R : Finset Word} (sub : src ⊆ R) (mem : P z ∈ R) :
        projected P (insert z U) ⊆ R := by
      intro w hw
      simp only [projected,Finset.image_insert,Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hw
      · exact sub z0
      · exact mem
      · exact sub (base (Finset.mem_insert_of_mem hw))
    by_cases simple : P a = 0 ∨ P b = 0
    · have usable : P z ∈ src := by
        change P (op d a b) ∈ src
        rw [eq]
        rcases simple with ha|hb
        · rw [ha]; exact (opLeft t (P b)).elim (fun e => by rw [e]; exact z0) (fun e => by rw [e]; exact zb)
        · rw [hb]; exact (opRight t (P a)).elim (fun e => by rw [e]; exact z0) (fun e => by rw [e]; exact za)
      refine ⟨cost,?_,supplyLarger (pass (fun _ h => h) usable) built⟩
      by_cases ha : P a = 0 <;> by_cases hb : P b = 0 <;>
        simp only [ha,hb,ite_true,ite_false] at ca cb simple
      all_goals first
        | have hz : P z = 0 := by simpa [z,eq,ha,hb] using opSame t (0 : Word)
          simp [hz] at cap; omega
        | omega
        | tauto
    · obtain ⟨ha,hb⟩ := not_or.mp simple
      simp only [ha,hb,ite_false] at ca cb
      refine ⟨cost+1,by omega,(Supply.step (d := t) za zb (supplyLarger (pass (Finset.subset_insert ..) ?_) built))⟩
      exact Finset.mem_insert.mpr (Or.inl eq)
def Lower (g h : Word) (lb : Nat) (base : List Word) :=
  ∀ t, t < lb → ¬ Supply {g,h} t (0::base).toFinset
theorem planSupply {G S : Finset Word} {k} (p : Plan G k S) : Supply G k S := by
  induction p with
  | stop => exact .stop (fun _ h => h)
  | @step k U a b d ha hb ab fresh tail ih =>
    refine .step (d := d) (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) (supplyLarger ?_ ih)
    apply Finset.insert_subset_insert
    exact (Finset.subset_insert b U).trans (Finset.subset_insert a _)
def lanePattern : Nat := 0x1000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
def laneHigh : Nat := 0x8000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000
def laneLow : Nat := 0x7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff7fffffffffffffff
def full64 : Nat := 0xffffffffffffffff
def spreadM32 : Nat := 0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
def spreadM16 : Nat := 0xffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff
def spreadM8 : Nat := 0xff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff
def spreadM4 : Nat := 0xf000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f
def spreadM2 : Nat := 0x300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003
def spreadM1 : Nat := lanePattern
def rowSpread (x : Nat) : Nat :=
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 2016)) spreadM32
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 1008)) spreadM16
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 504)) spreadM8
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 252)) spreadM4
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 126)) spreadM2
  Nat.land (Nat.lor x (Nat.shiftLeft x 63)) spreadM1
def diffPairs (w : Nat) : Nat :=
  let rs := rowSpread w
  Nat.xor (Nat.sub (Nat.shiftLeft rs 64) rs) (Nat.mul lanePattern w)
inductive BTree (α : Type) where
  | empty
  | node (v : α) (l r : BTree α)
def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .empty, _ => none
  | .node v l r, idx =>
    match Nat.beq idx 0 with
    | true => some v
    | false =>
      let idx' := Nat.sub idx 1
      match Nat.beq (Nat.land idx' 1) 0 with
      | true => l.get? (Nat.shiftRight idx' 1)
      | false => r.get? (Nat.shiftRight idx' 1)
def BTree.set {α : Type} (val : α) : BTree α → Nat → BTree α
  | .empty, _ => .node val .empty .empty
  | .node v l r, idx =>
    match Nat.beq idx 0 with
    | true => .node val l r
    | false =>
      let idx' := Nat.sub idx 1
      match Nat.beq (Nat.land idx' 1) 0 with
      | true => .node v (l.set val (Nat.shiftRight idx' 1)) r
      | false => .node v l (r.set val (Nat.shiftRight idx' 1))
def BTree.ofListGo {α : Type} (t : BTree α) (idx : Nat) : List α → BTree α
  | [] => t
  | x :: xs => BTree.ofListGo (t.set x idx) (Nat.add idx 1) xs
def BTree.ofList {α : Type} (xs : List α) : BTree α :=
  BTree.ofListGo .empty 0 xs
structure RestN where
  mask : Nat
  anchorBit : Nat
  g : Nat
  h : Nat
  base : List Nat
  lb : Nat
structure Ctx where
  cuts : BTree RestN
  mm : Nat
  want : Nat
  needA : Nat
  needB : Nat
  mc0 : Nat
  mc1 : Nat
  mc2 : Nat
  mc3 : Nat
  g : Nat
  h : Nat
def matrixTriple (ctx : Ctx) (eq : Nat) : Bool :=
  let h0 := Nat.land (Nat.add laneLow (Nat.land eq ctx.mc0)) laneHigh
  let h1 := Nat.land (Nat.add laneLow (Nat.land eq ctx.mc1)) laneHigh
  let o01 := Nat.lor h0 h1
  match Nat.beq o01 0 with
  | true => false
  | false =>
    let h2 := Nat.land (Nat.add laneLow (Nat.land eq ctx.mc2)) laneHigh
    let t01 := Nat.land h0 h1
    match Nat.beq (Nat.land t01 h2) 0 with
    | false => true
    | true =>
      let two012 := Nat.lor t01 (Nat.land o01 h2)
      match Nat.beq two012 0 with
      | true => false
      | false =>
        let b3 := Nat.land eq ctx.mc3
        let h3 := Nat.land (Nat.lor (Nat.add laneLow (Nat.land b3 laneLow)) b3) laneHigh
        match Nat.beq (Nat.land two012 h3) 0 with
        | true => false
        | false => true
def projN (m anchorBit v : Nat) : Nat :=
  let vm := Nat.land v m
  match Nat.beq (Nat.land v anchorBit) 0 with
  | true => vm
  | false => Nat.sub m vm
def opN (d a b : Nat) : Nat :=
  match d with
  | 0 => Nat.land a b
  | 1 => Nat.sub a (Nat.land a b)
  | 2 => Nat.sub b (Nat.land a b)
  | _ => Nat.lor a b
def getDNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, i => match Nat.beq i 0 with | true => x | false => getDNat xs (Nat.sub i 1)
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | w :: ws => match Nat.beq x w with | true => true | false => memNat x ws
def packWs (pack ones low high : Nat) : List (Nat × Nat) → Nat × Nat × Nat × Nat
  | [] => (pack, ones, low, high)
  | (w, _) :: ws =>
    packWs
      (Nat.lor (Nat.shiftLeft pack 65) w)
      (Nat.lor (Nat.shiftLeft ones 65) 1)
      (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000)
      ws
def memWSwar (pack ones low high z : Nat) : Bool :=
  let diff := Nat.xor pack (Nat.mul ones z)
  match Nat.beq (Nat.land (Nat.add low diff) high) high with
  | true => false
  | false => true
def memW (x : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (w, _) :: ws => match Nat.beq x w with | true => true | false => memW x ws
def runOps (bank : List Nat) : Nat → Nat → List Nat
  | 0, _ => bank
  | r + 1, bits =>
    let x := getDNat bank (Nat.land bits 15)
    let y := getDNat bank (Nat.land (Nat.shiftRight bits 4) 15)
    let d := Nat.land (Nat.shiftRight bits 8) 3
    runOps (opN d x y :: bank) r (Nat.shiftRight bits 10)
def checkProjCovers (m anchorBit : Nat) (bank : List Nat) (flat : Nat) : List (Nat × Nat) → Option Nat
  | [] => some flat
  | (w, _) :: ws =>
    let pw := projN m anchorBit w
    match Nat.beq pw 0 with
    | true => checkProjCovers m anchorBit bank (Nat.add flat 1) ws
    | false =>
      match memNat pw bank with
      | true => checkProjCovers m anchorBit bank flat ws
      | false => none
def cutOKN (ctx : Ctx) (fuel : Nat) (ws : List (Nat × Nat)) (hint : Nat) : Bool :=
  match ctx.cuts.get? (Nat.land (Nat.shiftRight hint 1) 1023) with
  | none => false
  | some c =>
    match Nat.beq (projN c.mask c.anchorBit ctx.g) c.g with
    | false => false
    | true =>
      match Nat.beq (projN c.mask c.anchorBit ctx.h) c.h with
      | false => false
      | true =>
        let rlen := Nat.land (Nat.shiftRight hint 11) 3
        let bank := runOps (0 :: c.base) rlen (Nat.shiftRight hint 13)
        match checkProjCovers c.mask c.anchorBit bank 0 ws with
        | none => false
        | some flat => Nat.ble (Nat.add (Nat.add rlen fuel) 1) (Nat.add c.lb flat)
def insertSortNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => match Nat.ble x y with | true => x :: y :: ys | false => y :: insertSortNat x ys
def sortW : List (Nat × Nat) → List Nat
  | [] => []
  | (w, _) :: ws => insertSortNat w (sortW ws)
def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => match Nat.beq x y with | true => eqListNat xs ys | false => false
  | _, _ => false
def onceMore3All (o m t : Nat) : List (Nat × Nat) → Nat × Nat × Nat
  | [] => (o, m, t)
  | (_, dw) :: ws =>
    let o' := Nat.lor o dw
    let m' := Nat.lor m (Nat.land o dw)
    let t' := Nat.lor t (Nat.land m dw)
    onceMore3All o' m' t' ws
def dropOneW (x : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ws => match Nat.beq x p.1 with | true => ws | false => p :: dropOneW x ws
def anySingle (uA uB : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dw) :: ws =>
    match Nat.beq (Nat.land uA dw) 0 with
    | true => anySingle uA uB ws
    | false =>
      match Nat.beq (Nat.land uB dw) 0 with
      | true => anySingle uA uB ws
      | false => true
def collectSings (uA uB : Nat) : List (Nat × Nat) → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | [], acc, cnt => (acc, cnt)
  | p :: ws, acc, cnt =>
    let dw := p.2
    match Nat.beq (Nat.land uA dw) 0 with
    | true => collectSings uA uB ws acc cnt
    | false =>
      match Nat.beq (Nat.land uB dw) 0 with
      | true => collectSings uA uB ws acc cnt
      | false => collectSings uA uB ws (p :: acc) (Nat.add cnt 1)
def anyPairWithC (ctx : Ctx) (eqX maskX : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dy) :: ys =>
    match matrixTriple ctx (Nat.lor eqX (Nat.land maskX dy)) with
    | true => true
    | false => anyPairWithC ctx eqX maskX ys
def anyPairEdgeC (ctx : Ctx) (baseEq u1 u2 : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dx) :: rest =>
    let eqX := Nat.lor baseEq (Nat.land u1 dx)
    let maskX := Nat.lor u1 (Nat.land u2 dx)
    match anyPairWithC ctx eqX maskX rest with
    | true => true
    | false => anyPairEdgeC ctx baseEq u1 u2 rest
def sp2ThirdC (ctx : Ctx) (eqX maskX eqY maskY : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dz) :: zs =>
    match matrixTriple ctx (Nat.lor eqX (Nat.land maskX dz)) with
    | false => sp2ThirdC ctx eqX maskX eqY maskY zs
    | true =>
      match matrixTriple ctx (Nat.lor eqY (Nat.land maskY dz)) with
      | true => true
      | false => sp2ThirdC ctx eqX maskX eqY maskY zs
def sp2SecondC (ctx : Ctx) (baseEq u1 u2 eqX maskX : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dy) :: ys =>
    match matrixTriple ctx (Nat.lor eqX (Nat.land maskX dy)) with
    | false => sp2SecondC ctx baseEq u1 u2 eqX maskX ys
    | true =>
      let eqY := Nat.lor baseEq (Nat.land u1 dy)
      let maskY := Nat.lor u1 (Nat.land u2 dy)
      match sp2ThirdC ctx eqX maskX eqY maskY ys with
      | true => true
      | false => sp2SecondC ctx baseEq u1 u2 eqX maskX ys
def sp2FirstC (ctx : Ctx) (baseEq u1 u2 : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dx) :: rest =>
    let eqX := Nat.lor baseEq (Nat.land u1 dx)
    let maskX := Nat.lor u1 (Nat.land u2 dx)
    match sp2SecondC ctx baseEq u1 u2 eqX maskX rest with
    | true => true
    | false => sp2FirstC ctx baseEq u1 u2 rest
def filterFFC (ctx : Ctx) (eqX maskX : Nat) :
    Nat → List (Nat × Nat) → List (Nat × Nat) → Nat → Option (List (Nat × Nat) × Nat)
  | _, [], acc, acnt => some (acc, acnt)
  | miss, p :: ys, acc, acnt =>
    match matrixTriple ctx (Nat.lor eqX (Nat.land maskX p.2)) with
    | true => filterFFC ctx eqX maskX miss ys (p :: acc) (Nat.add acnt 1)
    | false =>
      match miss with
      | 0 => none
      | m' + 1 => filterFFC ctx eqX maskX m' ys acc acnt
def allPairsWithC (ctx : Ctx) (eqX maskX : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (_, dy) :: ys =>
    match matrixTriple ctx (Nat.lor eqX (Nat.land maskX dy)) with
    | false => false
    | true => allPairsWithC ctx eqX maskX ys
def isFullCliqueC (ctx : Ctx) (baseEq u1 u2 : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (_, dx) :: rest =>
    let eqX := Nat.lor baseEq (Nat.land u1 dx)
    let maskX := Nat.lor u1 (Nat.land u2 dx)
    match allPairsWithC ctx eqX maskX rest with
    | false => false
    | true => isFullCliqueC ctx baseEq u1 u2 rest
def cliqueLoopFFC (ctx : Ctx) (baseEq u1 u2 k : Nat)
    (sub : Nat → List (Nat × Nat) → Bool) : Nat → List (Nat × Nat) → Bool
  | _, [] => false
  | miss, p :: rest =>
    match miss with
    | 0 => isFullCliqueC ctx baseEq u1 u2 (p :: rest)
    | m' + 1 =>
      let eqX := Nat.lor baseEq (Nat.land u1 p.2)
      let maskX := Nat.lor u1 (Nat.land u2 p.2)
      match filterFFC ctx eqX maskX miss rest [] 0 with
      | some (nbrs, ncnt) =>
        match sub ncnt nbrs with
        | true => true
        | false => cliqueLoopFFC ctx baseEq u1 u2 k sub m' rest
      | none => cliqueLoopFFC ctx baseEq u1 u2 k sub m' rest
def hasCliqueFFC (ctx : Ctx) (baseEq u1 u2 : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _ => true
  | 1, cnt, _ => match Nat.beq cnt 0 with | true => false | false => true
  | 2, _, cands => anyPairEdgeC ctx baseEq u1 u2 cands
  | 3, _, cands => sp2FirstC ctx baseEq u1 u2 cands
  | k + 1, cnt, cands =>
    match Nat.ble (Nat.add k 1) cnt with
    | false => false
    | true => cliqueLoopFFC ctx baseEq u1 u2 k (hasCliqueFFC ctx baseEq u1 u2 k) (Nat.sub cnt (Nat.add k 1)) cands
def pruneDegC (ctx : Ctx) (fuel len c1 c2 c3 : Nat) (ws : List (Nat × Nat)) : Bool :=
  let u1 := Nat.sub c1 c2
  let uA := Nat.land u1 ctx.needA
  match Nat.beq uA 0 with
  | true => false
  | false =>
    let uB := Nat.land u1 ctx.needB
    match Nat.beq uB 0 with
    | true => false
    | false =>
      let sp := Nat.sub (Nat.add fuel 2) len
      match Nat.beq sp 0 with
      | true => anySingle uA uB ws
      | false =>
        match collectSings uA uB ws [] 0 with
        | (sings, scnt) =>
          match Nat.ble scnt sp with
          | true => false
          | false =>
            let baseEq := Nat.sub ctx.mm c1
            let u2 := Nat.sub c2 c3
            match Nat.beq sp 1 with
            | true => anyPairEdgeC ctx baseEq u1 u2 sings
            | false =>
              match Nat.beq sp 2 with
              | true => sp2FirstC ctx baseEq u1 u2 sings
              | false => hasCliqueFFC ctx baseEq u1 u2 (Nat.add sp 1) scnt sings
abbrev DState := BTree (Nat × List Nat) × Nat × List Nat
def checkSurvC (ctx : Ctx) (n len c1Base c2Base c3Base z dz : Nat) (base : List (Nat × Nat))
    (cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState) (st : DState) : Option DState :=
  let c1 := Nat.lor c1Base dz
  let c2 := Nat.lor c2Base (Nat.land c1Base dz)
  let c3 := Nat.lor c3Base (Nat.land c2Base dz)
  let ys := (z, dz) :: base
  match pruneDegC ctx n len c1 c2 c3 ys with
  | true => some st
  | false => cont len c1 c2 c3 ys st
def checkSurv00 (ctx : Ctx) (n len y z dz : Nat) (wsNoX : List (Nat × Nat))
    (cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState) (st : DState) : Option DState :=
  let wsNoXY := dropOneW y wsNoX
  let p := onceMore3All 0 0 0 wsNoXY
  checkSurvC ctx n len p.1 p.2.1 p.2.2 z dz wsNoXY cont st
structure PairCtx where
  wpack : Nat
  wones : Nat
  wlow : Nat
  whigh : Nat
  n : Nat
  len : Nat
  fit01 : Bool
  fit11 : Bool
  c1W : Nat
  c2W : Nat
  c3W : Nat
  ox : Nat
  mx : Nat
  tx : Nat
  missX : Nat
  oy : Nat
  my : Nat
  ty : Nat
  missY : Nat
  y : Nat
  missXY : Nat
  ws : List (Nat × Nat)
  wsNoX : List (Nat × Nat)
  wsNoY : List (Nat × Nat)
  kill00 : Bool
def checkZ (ctx : Ctx) (pc : PairCtx) (z : Nat)
    (cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState) (st : DState) : Option DState :=
  match Nat.beq z 0 with
  | true => some st
  | false =>
    match memWSwar pc.wpack pc.wones pc.wlow pc.whigh z with
    | true => some st
    | false =>
      let dz := Nat.land (diffPairs z) ctx.mm
      let s1 :=
        match pc.kill00 with
        | true => some st
        | false =>
          match Nat.beq (Nat.land dz pc.missXY) pc.missXY with
          | false => some st
          | true => checkSurv00 ctx pc.n (Nat.sub pc.len 1) pc.y z dz pc.wsNoX cont st
      match s1 with
      | none => none
      | some st1 =>
        match pc.fit01 with
        | false => some st1
        | true =>
          let s2 :=
            match Nat.beq (Nat.land dz pc.missY) pc.missY with
            | false => some st1
            | true => checkSurvC ctx pc.n pc.len pc.oy pc.my pc.ty z dz pc.wsNoY cont st1
          match s2 with
          | none => none
          | some st2 =>
            let s3 :=
              match Nat.beq (Nat.land dz pc.missX) pc.missX with
              | false => some st2
              | true => checkSurvC ctx pc.n pc.len pc.ox pc.mx pc.tx z dz pc.wsNoX cont st2
            match s3 with
            | none => none
            | some st3 =>
              match pc.fit11 with
              | false => some st3
              | true => checkSurvC ctx pc.n (Nat.add pc.len 1) pc.c1W pc.c2W pc.c3W z dz pc.ws cont st3
def branchJD (ctx : Ctx) (wpack wones wlow whigh n len : Nat) (fit00 fit01 fit11 : Bool)
    (c1W c2W c3W x eqX maskX ox mx tx missX : Nat)
    (ws wsNoX : List (Nat × Nat)) (cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat)) → DState → Option DState
  | [], st => some st
  | (y, dy, oy, my, ty, missY, wsNoY) :: restJ, st =>
    let eqXY := match fit00 with | false => 0 | true => Nat.lor eqX (Nat.land maskX dy)
    let kill00 :=
      match fit00 with
      | false => true
      | true => matrixTriple ctx eqXY
    let anyFit := match kill00 with | false => true | true => fit01
    match anyFit with
    | false => branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x eqX maskX ox mx tx missX ws wsNoX cont restJ st
    | true =>
      let missXY := match kill00 with | true => 0 | false => Nat.land eqXY ctx.want
      let pc : PairCtx := ⟨wpack, wones, wlow, whigh, n, len, fit01, fit11, c1W, c2W, c3W, ox, mx, tx, missX, oy, my, ty, missY, y, missXY, ws, wsNoX, wsNoY, kill00⟩
      let ab := Nat.land x y
      match checkZ ctx pc ab cont st with
      | none => none
      | some st1 =>
        match checkZ ctx pc (Nat.sub x ab) cont st1 with
        | none => none
        | some st2 =>
          match checkZ ctx pc (Nat.sub y ab) cont st2 with
          | none => none
          | some st3 =>
            match checkZ ctx pc (Nat.lor x y) cont st3 with
            | none => none
            | some st4 => branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x eqX maskX ox mx tx missX ws wsNoX cont restJ st4
def branchID (ctx : Ctx) (wpack wones wlow whigh n len : Nat) (fit00 fit01 fit11 : Bool)
    (baseEq u1 u2 c1W c2W c3W : Nat) (ws : List (Nat × Nat))
    (cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat)) → DState → Option DState
  | [], st => some st
  | (x, dx, ox, mx, tx, missX, wsNoX) :: restI, st =>
    let eqX := Nat.lor baseEq (Nat.land u1 dx)
    let maskX := Nat.lor u1 (Nat.land u2 dx)
    match branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x eqX maskX ox mx tx missX ws wsNoX cont restI st with
    | none => none
    | some st1 => branchID ctx wpack wones wlow whigh n len fit00 fit01 fit11 baseEq u1 u2 c1W c2W c3W ws cont restI st1
def prepLeaveOne (uWant : Nat) (needOM : Bool) (ws : List (Nat × Nat)) :
    List (Nat × Nat) → List (Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat))
  | [] => []
  | (x, dx) :: rest =>
    let noX := dropOneW x ws
    let pm := match needOM with | true => onceMore3All 0 0 0 noX | false => (0, 0, 0)
    (x, dx, pm.1, pm.2.1, pm.2.2, Nat.land uWant dx, noX) :: prepLeaveOne uWant needOM ws rest
def checkNode (ctx : Ctx) : Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState
  | fuel, len, c1W, c2W, c3W, ws, (tree, nextId, stream) =>
    match stream with
    | [] => none
    | hint :: rest =>
      match Nat.beq hint 0 with
      | true =>
        let reached := match memW ctx.g ws with | true => memW ctx.h ws | false => false
        match reached with
        | true => none
        | false =>
          match fuel with
          | 0 => some (tree.set (0, sortW ws) nextId, Nat.add nextId 1, rest)
          | n + 1 =>
            let u1 := Nat.sub c1W c2W
            let u2 := Nat.sub c2W c3W
            let baseEq := Nat.sub ctx.mm c1W
            let uWant := Nat.land u1 ctx.want
            let fit00 := Nat.ble (Nat.sub len 1) (Nat.add n 2)
            let fit01 := Nat.ble len (Nat.add n 2)
            let fit11 := Nat.ble (Nat.add len 1) (Nat.add n 2)
            let pk := packWs 0 0 0 0 ws
            let lo := prepLeaveOne uWant fit01 ws ws
            match branchID ctx pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 n len fit00 fit01 fit11 baseEq u1 u2 c1W c2W c3W ws (checkNode ctx n) lo (tree, nextId, rest) with
            | none => none
            | some (t', nid', rest') =>
              some (t'.set (Nat.add n 1, sortW ws) nid', Nat.add nid' 1, rest')
      | false =>
        match Nat.beq (Nat.land hint 1) 1 with
        | true =>
          match cutOKN ctx fuel ws hint with
          | true => some (tree, nextId, rest)
          | false => none
        | false =>
          let idx := Nat.sub (Nat.shiftRight hint 1) 1
          match tree.get? idx with
          | none => none
          | some (f', ws') =>
            match Nat.ble fuel f' with
            | false => none
            | true =>
              match eqListNat (sortW ws) ws' with
              | true => some (tree, nextId, rest)
              | false => none
def checkSubsetsD (ctx : Ctx) (fuel : Nat)
    (acc : List (Nat × Nat)) (len c1 c2 c3 : Nat) : List (Nat × Nat) → DState → Option DState
  | [], st =>
    match Nat.ble len (Nat.add fuel 2) with
    | false => some st
    | true =>
      match Nat.beq (Nat.land c1 ctx.want) ctx.want with
      | false => some st
      | true =>
        match pruneDegC ctx fuel len c1 c2 c3 acc with
        | true => some st
        | false => checkNode ctx fuel len c1 c2 c3 acc st
  | (w, dw) :: rest, st =>
    match checkSubsetsD ctx fuel acc len c1 c2 c3 rest st with
    | none => none
    | some st1 =>
      checkSubsetsD ctx fuel ((w, dw) :: acc)
        (Nat.add len 1) (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw)) rest st1
def makeCtx (r : RestN) (ds : List RestN) : Ctx :=
  let mm := Nat.land (Nat.mul full64 (rowSpread r.mask)) (Nat.mul lanePattern r.mask)
  let needA := Nat.land (diffPairs r.g) mm
  let needB := Nat.land (diffPairs r.h) mm
  let want := Nat.lor needA needB
  let c0 := Nat.land r.g r.h
  let c1 := Nat.sub r.g c0
  let c2 := Nat.sub r.h c0
  let c3 := Nat.sub r.mask (Nat.lor r.g r.h)
  let b63 := Nat.shiftLeft 1 63
  let cols :=
    match Nat.beq (Nat.land c0 b63) 0 with
    | false => (c1, c2, c3, c0)
    | true =>
      match Nat.beq (Nat.land c1 b63) 0 with
      | false => (c0, c2, c3, c1)
      | true =>
        match Nat.beq (Nat.land c2 b63) 0 with
        | false => (c0, c1, c3, c2)
        | true => (c0, c1, c2, c3)
  let mc0 := Nat.mul lanePattern cols.1
  let mc1 := Nat.mul lanePattern cols.2.1
  let mc2 := Nat.mul lanePattern cols.2.2.1
  let mc3 := Nat.mul lanePattern cols.2.2.2
  ⟨BTree.ofList ds, mm, want, needA, needB, mc0, mc1, mc2, mc3, r.g, r.h⟩
def checkMaskD (r : RestN) (ds : List RestN) (stream : List Nat) : Bool :=
  let ctx := makeCtx r ds
  let baseP := r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))
  match checkSubsetsD ctx (Nat.sub r.lb 1) [] 0 0 0 0 baseP (.empty, 0, stream) with
  | some _ => true
  | none => false
def isStrictSorted64 : List Nat → Bool
  | [] => true
  | [x] => Nat.ble x full64
  | x :: y :: rest => match Nat.blt x y with | true => isStrictSorted64 (y :: rest) | false => false
def checkLeafHint (ctx : Ctx) (fuel : Nat) (ws : List (Nat × Nat)) (st : DState) : Option DState :=
  match st with
  | (_, _, []) => none
  | (tree, nid, hint :: rest) =>
    match Nat.beq (Nat.land hint 1) 1 with
    | true =>
      match cutOKN ctx fuel ws hint with
      | true => some (tree, nid, rest)
      | false => none
    | false =>
      let idx := Nat.sub (Nat.shiftRight hint 1) 1
      match tree.get? idx with
      | none => none
      | some (f', ws') =>
        match Nat.ble fuel f' with
        | false => none
        | true =>
          match eqListNat (sortW ws) ws' with
          | true => some (tree, nid, rest)
          | false => none
def checkOneTopoNode (ctx : Ctx) (tree : BTree (Nat × List Nat)) (fuel : Nat) (wsRaw hints : List Nat) : Bool :=
  match isStrictSorted64 wsRaw with
  | false => false
  | true =>
    let ws := wsRaw.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))
    let reached := match memW ctx.g ws with | true => memW ctx.h ws | false => false
    match reached with
    | true => false
    | false =>
      match fuel with
      | 0 => true
      | n + 1 =>
        let pm := onceMore3All 0 0 0 ws
        let c1W := pm.1
        let c2W := pm.2.1
        let c3W := pm.2.2
        let u1 := Nat.sub c1W c2W
        let u2 := Nat.sub c2W c3W
        let baseEq := Nat.sub ctx.mm c1W
        let len := ws.length
        let uWant := Nat.land u1 ctx.want
        let fit00 := Nat.ble (Nat.sub len 1) (Nat.add n 2)
        let fit01 := Nat.ble len (Nat.add n 2)
        let fit11 := Nat.ble (Nat.add len 1) (Nat.add n 2)
        let pk := packWs 0 0 0 0 ws
        let lo := prepLeaveOne uWant fit01 ws ws
        match branchID ctx pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 n len fit00 fit01 fit11 baseEq u1 u2 c1W c2W c3W ws (fun _ _ _ _ ys s => checkLeafHint ctx n ys s) lo (tree, 0, hints) with
        | some _ => true
        | none => false
def insertBatch (idx : Nat) (t : BTree (Nat × List Nat)) : List (Nat × List Nat × List Nat) → BTree (Nat × List Nat)
  | [] => t
  | (f, ws, _) :: rest => insertBatch (Nat.add idx 1) (t.set (f, ws) idx) rest
def checkBatch (ctx : Ctx) (idx : Nat) (t : BTree (Nat × List Nat)) : List (Nat × List Nat × List Nat) → Bool
  | [] => true
  | (fuel, wsRaw, hints) :: rest =>
    match checkOneTopoNode ctx t fuel wsRaw hints with
    | false => false
    | true => checkBatch ctx (Nat.add idx 1) (t.set (fuel, wsRaw) idx) rest
def checkSubsetsTopo (ctx : Ctx) (fuel : Nat) (acc : List (Nat × Nat)) (len c1 c2 c3 : Nat) :
    List (Nat × Nat) → DState → Option DState
  | [], st =>
    match Nat.ble len (Nat.add fuel 2) with
    | false => some st
    | true =>
      match Nat.beq (Nat.land c1 ctx.want) ctx.want with
      | false => some st
      | true =>
        match pruneDegC ctx fuel len c1 c2 c3 acc with
        | true => some st
        | false => checkLeafHint ctx fuel acc st
  | (w, dw) :: rest, st =>
    match checkSubsetsTopo ctx fuel acc len c1 c2 c3 rest st with
    | none => none
    | some st1 =>
      checkSubsetsTopo ctx fuel ((w, dw) :: acc) (Nat.add len 1) (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw)) rest st1
def checkTopoRoot (r : RestN) (ctx : Ctx) (t : BTree (Nat × List Nat)) (rootHints : List Nat) : Bool :=
  let baseP := r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))
  match checkSubsetsTopo ctx (Nat.sub r.lb 1) [] 0 0 0 0 baseP (t, 0, rootHints) with
  | some _ => true
  | none => false
def toW (x : Nat) : Word := BitVec.ofNat 64 x
theorem nland_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem nlor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem nxor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem nshl_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
theorem nshr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
theorem nbeq_false {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]
theorem toW_toNat {x : Nat} (hx : x < 2 ^ 64) : (toW x).toNat = x := by
  rw [toW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
theorem toW_getLsbD {x i : Nat} (hi : i < 64) : (toW x).getLsbD i = x.testBit i := by
  rw [toW, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
theorem toW_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : toW x = toW y) : x = y := by
  have := congrArg BitVec.toNat h
  rwa [toW_toNat hx, toW_toNat hy] at this
theorem nat_add_eq_xor_of_and_zero : ∀ a b : Nat, Nat.land a b = 0 → a + b = Nat.xor a b := by
  intro a b
  induction hsum : a + b using Nat.strongRecOn generalizing a b with
  | _ n ih =>
    intro h
    by_cases ha : a = 0
    · subst ha; rw [← hsum]; simp
    · by_cases hb : b = 0
      · subst hb; rw [← hsum]; simp
      · have h0 : (a &&& b).testBit 0 = false := by
          have : a &&& b = 0 := h
          rw [this]; rfl
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
        have hmod : a % 2 + b % 2 < 2 := by
          have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
          have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
          by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1 <;> simp_all
        have hdiv_and : Nat.land (a / 2) (b / 2) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [nland_eq, Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two,
            ← Nat.testBit_and, show a &&& b = 0 from h, Nat.zero_testBit, Nat.zero_testBit]
        have hlt : a / 2 + b / 2 < n := by omega
        have hrec := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl hdiv_and
        have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hmod_sum : (a + b) % 2 = a % 2 + b % 2 := by omega
        rw [← hsum]
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero =>
          rw [nxor_eq, Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hmod_sum]
          have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
          have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
          by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1 <;> simp_all
        | succ j =>
          rw [← Nat.testBit_div_two, hdiv, hrec, nxor_eq, Nat.testBit_xor,
            Nat.testBit_div_two, Nat.testBit_div_two, nxor_eq, Nat.testBit_xor]
theorem nat_sub_eq_xor_of_sub {a b : Nat} (h : ∀ k, b.testBit k = true → a.testBit k = true) :
    Nat.sub a b = Nat.xor a b := by
  have hdisj : Nat.land (Nat.xor a b) b = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [nland_eq, nxor_eq, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases hb : b.testBit k with
    | false => simp
    | true => simp [h k hb]
  have hadd : Nat.xor a b + b = a := by
    rw [nat_add_eq_xor_of_and_zero _ _ hdisj]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [nxor_eq, Nat.testBit_xor]
    cases a.testBit k <;> cases b.testBit k <;> rfl
  have : a - b = Nat.xor a b := Nat.sub_eq_of_eq_add hadd.symm
  exact this
theorem testBit_sub_of_sub {a b k : Nat} (h : ∀ j, b.testBit j = true → a.testBit j = true) :
    (Nat.sub a b).testBit k = (a.testBit k && !b.testBit k) := by
  rw [nat_sub_eq_xor_of_sub h]
  simp only [nxor_eq, Nat.testBit_xor]
  cases hb : b.testBit k with
  | false => simp
  | true => simp [h k hb]
theorem land_lt_pow {a b n : Nat} (ha : a < 2 ^ n) : Nat.land a b < 2 ^ n := by
  have : Nat.land a b ≤ a := by simpa [nland_eq] using Nat.and_le_left
  omega
theorem lor_lt_pow {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : Nat.lor a b < 2 ^ n := by
  simpa [nlor_eq] using Nat.or_lt_two_pow ha hb
theorem sub_lt_pow {a b n : Nat} (ha : a < 2 ^ n) : Nat.sub a b < 2 ^ n := by
  have : Nat.sub a b ≤ a := Nat.sub_le a b
  omega
theorem opN_lt {d a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : opN d a b < 2 ^ 64 := by
  unfold opN
  split
  · exact land_lt_pow ha
  · exact sub_lt_pow ha
  · exact sub_lt_pow hb
  · exact lor_lt_pow ha hb
theorem opN_toW (d : Fin 4) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    toW (opN d.val a b) = op d (toW a) (toW b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [toW_getLsbD hi]
  fin_cases d
  · simp only [opN, op, BitVec.getLsbD_and, toW_getLsbD hi, nland_eq, Nat.testBit_and]
  · have hsub : ∀ k, (Nat.land a b).testBit k = true → a.testBit k = true := by
      intro k hk; simp only [nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.1
    simp only [opN, op, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
      toW_getLsbD hi]
    rw [testBit_sub_of_sub hsub, nland_eq, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  · have hsub : ∀ k, (Nat.land a b).testBit k = true → b.testBit k = true := by
      intro k hk; simp only [nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
    simp only [opN, op, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
      toW_getLsbD hi]
    rw [testBit_sub_of_sub hsub, nland_eq, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  · simp only [opN, op, BitVec.getLsbD_or, toW_getLsbD hi, nlor_eq, Nat.testBit_or]
theorem projN_lt {m anc v : Nat} (hm : m < 2 ^ 64) : projN m anc v < 2 ^ 64 := by
  unfold projN
  dsimp only
  split
  · have : Nat.land v m ≤ m := by simpa [nland_eq] using Nat.and_le_right
    omega
  · exact sub_lt_pow hm
theorem testBit_eq_land_shiftLeft (v a : Nat) :
    v.testBit a = !(Nat.beq (Nat.land v (Nat.shiftLeft 1 a)) 0) := by
  have h1 : ∀ k, (Nat.land v (Nat.shiftLeft 1 a)).testBit k = (decide (k = a) && v.testBit a) := by
    intro k
    rw [nland_eq, nshl_eq, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    by_cases hka : a = k
    · subst hka; simp
    · have hne : k ≠ a := fun e => hka e.symm
      simp [hka, hne]
  cases hv : v.testBit a with
  | false =>
    have hz : Nat.land v (Nat.shiftLeft 1 a) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k; rw [h1 k, hv]; simp
    rw [hz]; rfl
  | true =>
    have hnz : Nat.land v (Nat.shiftLeft 1 a) ≠ 0 := by
      intro hz
      have := congrArg (fun n => n.testBit a) hz
      rw [h1 a, hv] at this
      simp at this
    have hbf : Nat.beq (Nat.land v (Nat.shiftLeft 1 a)) 0 = false := nbeq_false.mpr hnz
    rw [hbf]; rfl
theorem projN_toW {m v : Nat} {anc : Fin 64} (hm : m < 2 ^ 64) (hv : v < 2 ^ 64) :
    toW (projN m (Nat.shiftLeft 1 anc.val) v) = proj (toW m) anc (toW v) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [toW_getLsbD hi]
  unfold projN proj
  dsimp only
  have hanc : (toW v).getLsbD anc.val = !(Nat.beq (Nat.land v (Nat.shiftLeft 1 anc.val)) 0) := by
    rw [toW_getLsbD anc.isLt, testBit_eq_land_shiftLeft]
  rw [hanc]
  have hsub : ∀ k, (Nat.land v m).testBit k = true → m.testBit k = true := by
    intro k hk; simp only [nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
  cases Nat.beq (Nat.land v (Nat.shiftLeft 1 anc.val)) 0 with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, BitVec.getLsbD_and, toW_getLsbD hi, nland_eq, Nat.testBit_and]
  | false =>
    simp only [Bool.not_false, ite_true, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and, toW_getLsbD hi]
    rw [testBit_sub_of_sub hsub, nland_eq, Nat.testBit_and]
    cases v.testBit i <;> cases m.testBit i <;> rfl
def blockSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => blockSum f n + f n * 2 ^ (64 * n)
theorem blockSum_lt (f : Nat → Nat) (hf : ∀ i, f i < 2 ^ 64) : ∀ n, blockSum f n < 2 ^ (64 * n)
  | 0 => by simp [blockSum]
  | n + 1 => by
    have ih := blockSum_lt f hf n
    have hfn := hf n
    have hpow : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    unfold blockSum
    rw [hpow]
    have hmul : (f n + 1) * 2 ^ (64 * n) ≤ 2 ^ 64 * 2 ^ (64 * n) := Nat.mul_le_mul_right _ hfn
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
theorem testBit_add_mul_two_pow {a b s k : Nat} (ha : a < 2 ^ s) :
    (a + b * 2 ^ s).testBit k = if k < s then a.testBit k else b.testBit (k - s) := by
  have h1 : (a + b * 2 ^ s) / 2 ^ s = b := by
    rw [Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (by positivity)), Nat.div_eq_of_lt ha, Nat.zero_add]
  have h2 : (a + b * 2 ^ s) % 2 ^ s = a := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  by_cases hk : k < s
  · rw [if_pos hk]
    have := Nat.testBit_mod_two_pow (a + b * 2 ^ s) s k
    rw [h2, decide_eq_true hk, Bool.true_and] at this
    exact this.symm
  · rw [if_neg hk]
    have hge : s ≤ k := Nat.le_of_not_lt hk
    have hdiv : (a + b * 2 ^ s).testBit k = ((a + b * 2 ^ s) / 2 ^ s).testBit (k - s) := by
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hge]
    rw [hdiv, h1]
theorem blockSum_testBit (f : Nat → Nat) (hf : ∀ i, f i < 2 ^ 64) :
    ∀ n r c, c < 64 → (blockSum f n).testBit (64 * r + c) = if r < n then (f r).testBit c else false
  | 0, r, c, _ => by simp [blockSum]
  | n + 1, r, c, hc => by
    unfold blockSum
    rw [testBit_add_mul_two_pow (blockSum_lt f hf n)]
    by_cases hr : r < n
    · have hlt : 64 * r + c < 64 * n := by omega
      rw [if_pos hlt, blockSum_testBit f hf n r c hc, if_pos hr, if_pos (by omega)]
    · have hge : ¬ (64 * r + c < 64 * n) := by omega
      rw [if_neg hge]
      by_cases heq : r = n
      · subst heq
        have hsub : 64 * r + c - 64 * r = c := by omega
        rw [hsub, if_pos (by omega)]
      · have hgt : n < r := by omega
        have hsub : 64 * r + c - 64 * n ≥ 64 := by omega
        rw [if_neg (by omega)]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hf n) (Nat.pow_le_pow_right (by omega) hsub))
theorem blockSum_mul (a : Nat) (f : Nat → Nat) : ∀ n, blockSum (fun i => a * f i) n = a * blockSum f n
  | 0 => by simp [blockSum]
  | n + 1 => by simp [blockSum, blockSum_mul a f n, Nat.mul_add, Nat.mul_assoc]
theorem blockSum_add (f g : Nat → Nat) : ∀ n, blockSum (fun i => f i + g i) n = blockSum f n + blockSum g n
  | 0 => by simp [blockSum]
  | n + 1 => by
    simp only [blockSum, blockSum_add f g n, Nat.add_mul]
    omega
theorem eq_blockSum_of_lt {x : Nat} (hx : x < 2 ^ 4096) :
    x = blockSum (fun r => (x / 2 ^ (64 * r)) % 2 ^ 64) 64 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hf : ∀ r, (x / 2 ^ (64 * r)) % 2 ^ 64 < 2 ^ 64 := fun r => Nat.mod_lt _ (by decide)
  by_cases hk : k < 4096
  · have hrc : k = 64 * (k / 64) + k % 64 := by omega
    have hr : k / 64 < 64 := by omega
    have hc : k % 64 < 64 := Nat.mod_lt k (by decide)
    conv_rhs => rw [hrc]
    rw [blockSum_testBit _ hf 64 (k / 64) (k % 64) hc, if_pos hr]
    rw [Nat.testBit_mod_two_pow, decide_eq_true hc, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm, ← hrc]
  · have h1 : x.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : (blockSum (fun r => (x / 2 ^ (64 * r)) % 2 ^ 64) 64).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (blockSum_lt _ hf 64) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2]
theorem lanePattern_eq : lanePattern = blockSum (fun _ => 1) 64 := by decide +kernel
theorem laneLow_eq : laneLow = blockSum (fun _ => 2 ^ 63 - 1) 64 := by decide +kernel
theorem laneHigh_eq : laneHigh = blockSum (fun _ => 2 ^ 63) 64 := by decide +kernel
theorem mul_lanePattern_lt {w : Nat} (hw : w < 2 ^ 64) : Nat.mul lanePattern w < 2 ^ 4096 := by
  change lanePattern * w < 2 ^ 4096
  rw [Nat.mul_comm, lanePattern_eq, ← blockSum_mul]
  have hf : ∀ _ : Nat, w * 1 < 2 ^ 64 := fun _ => by omega
  simpa using blockSum_lt (fun _ => w * 1) hf 64
theorem mul_lanePattern_testBit {w r c : Nat} (hw : w < 2 ^ 64) (hr : r < 64) (hc : c < 64) :
    (Nat.mul lanePattern w).testBit (64 * r + c) = w.testBit c := by
  change (lanePattern * w).testBit (64 * r + c) = w.testBit c
  rw [Nat.mul_comm, lanePattern_eq, ← blockSum_mul]
  have hf : ∀ _ : Nat, w * 1 < 2 ^ 64 := fun _ => by omega
  rw [blockSum_testBit _ hf 64 r c hc, if_pos hr, Nat.mul_one]
theorem spreadStep_testBit {x mask w k : Nat} (hk : k > 0) (hdvd : 2 * k ∣ 64)
    (hx : ∀ r c, r < 64 → c < 64 → x.testBit (64 * r + c) = (decide (r % (2 * k) = 0 ∧ c < 2 * k) && w.testBit (r + c)))
    (hm : ∀ r c, r < 64 → c < 64 → mask.testBit (64 * r + c) = decide (r % k = 0 ∧ c < k))
    (r c : Nat) (hr : r < 64) (hc : c < 64) :
    (Nat.land (Nat.lor x (Nat.shiftLeft x (63 * k))) mask).testBit (64 * r + c) =
      (decide (r % k = 0 ∧ c < k) && w.testBit (r + c)) := by
  simp only [nland_eq, nlor_eq, nshl_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, hm r c hr hc]
  have h2k64 : 2 * k ≤ 64 := Nat.le_of_dvd (by decide) hdvd
  by_cases hcond : r % k = 0 ∧ c < k
  · rw [decide_eq_true hcond, Bool.and_true, Bool.true_and]
    obtain ⟨q, hq⟩ : ∃ q, r = q * k := ⟨r / k, by have := Nat.div_add_mod r k; rw [hcond.1, Nat.add_zero, Nat.mul_comm] at this; exact this.symm⟩
    have hlt2 : c + k < 64 := by omega
    by_cases h2 : r % (2 * k) = 0
    · have h1 := hx r c hr hc
      rw [decide_eq_true ⟨h2, by omega⟩, Bool.true_and] at h1
      by_cases hge : 63 * k ≤ 64 * r + c
      · have hqpos : q ≥ 1 := by
          by_contra hq0; have : q = 0 := by omega
          subst this; rw [Nat.zero_mul] at hq; omega
        have hpos : r ≥ k := by rw [hq]; exact Nat.le_mul_of_pos_left k hqpos
        have hsub : 64 * r + c - 63 * k = 64 * (r - k) + (c + k) := by omega
        rw [decide_eq_true hge, Bool.true_and, hsub, hx (r - k) (c + k) (by omega) hlt2]
        have hmod : (r - k) % (2 * k) ≠ 0 := by
          obtain ⟨m, hm2⟩ : ∃ m, r = m * (2 * k) := ⟨r / (2 * k), by have := Nat.div_add_mod r (2 * k); rw [h2, Nat.add_zero, Nat.mul_comm] at this; exact this.symm⟩
          have hmpos : m ≥ 1 := by
            by_contra hm0; have : m = 0 := by omega
            subst this; rw [Nat.zero_mul] at hm2; omega
          have heq : r - k = (m - 1) * (2 * k) + k := by
            rw [hm2]; have : m * (2 * k) = (m - 1) * (2 * k) + 2 * k := by
              conv_lhs => rw [show m = m - 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega
          rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        simp [h1, hmod]
      · simp [h1, hge]
    · have h1 := hx r c hr hc
      rw [decide_eq_false (by omega), Bool.false_and] at h1
      have hqodd : q % 2 = 1 := by
        by_contra hev
        have hq2 : q % 2 = 0 := by omega
        have hr2 : r = (q / 2) * (2 * k) := by
          have hqeq : q = (q / 2) * 2 := by omega
          calc r = q * k := hq
            _ = (q / 2) * 2 * k := congrArg (· * k) hqeq
            _ = (q / 2) * (2 * k) := Nat.mul_assoc ..
        exact h2 (by rw [hr2, Nat.mul_mod_left])
      have hqpos : q ≥ 1 := by omega
      have hrk : r ≥ k := by rw [hq]; exact Nat.le_mul_of_pos_left k hqpos
      have hge : 63 * k ≤ 64 * r + c := by omega
      have hsub : 64 * r + c - 63 * k = 64 * (r - k) + (c + k) := by omega
      have hmod : (r - k) % (2 * k) = 0 := by
        have hrk2 : r - k = (q / 2) * (2 * k) := by
          have hqeq : q = (q / 2) * 2 + 1 := by omega
          have hr1 : r = (q / 2) * (2 * k) + k := by
            calc r = q * k := hq
              _ = ((q / 2) * 2 + 1) * k := congrArg (· * k) hqeq
              _ = (q / 2) * 2 * k + 1 * k := Nat.add_mul ..
              _ = (q / 2) * (2 * k) + k := by rw [Nat.mul_assoc, Nat.one_mul]
          omega
        rw [hrk2, Nat.mul_mod_left]
      have hck : c + k < 2 * k := by omega
      have hsum : r - k + (c + k) = r + c := by omega
      rw [h1, Bool.false_or, decide_eq_true hge, Bool.true_and, hsub, hx (r - k) (c + k) (by omega) hlt2,
        decide_eq_true ⟨hmod, hck⟩, Bool.true_and, hsum]
  · simp [hcond]
theorem spreadM_of_blockSum {mask k : Nat} (hk : k ≤ 64)
    (heq : mask = blockSum (fun r => if r % k = 0 then 2 ^ k - 1 else 0) 64) :
    ∀ r c : Fin 64, mask.testBit (64 * r.val + c.val) = decide (r.val % k = 0 ∧ c.val < k) := by
  intro r c
  have hf : ∀ i, (if i % k = 0 then 2 ^ k - 1 else 0) < 2 ^ 64 := fun i => by
    split
    · exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) (by omega)) (Nat.pow_le_pow_right (by omega) hk)
    · decide
  rw [heq, blockSum_testBit _ hf 64 r.val c.val c.isLt, if_pos r.isLt]
  by_cases hmod : r.val % k = 0
  · rw [if_pos hmod, Nat.testBit_two_pow_sub_one]; simp [hmod]
  · rw [if_neg hmod, Nat.zero_testBit]; simp [hmod]
theorem spreadM32_eq : spreadM32 = blockSum (fun r => if r % 32 = 0 then 2 ^ 32 - 1 else 0) 64 := by decide +kernel
theorem spreadM16_eq : spreadM16 = blockSum (fun r => if r % 16 = 0 then 2 ^ 16 - 1 else 0) 64 := by decide +kernel
theorem spreadM8_eq  : spreadM8  = blockSum (fun r => if r % 8 = 0  then 2 ^ 8 - 1  else 0) 64 := by decide +kernel
theorem spreadM4_eq  : spreadM4  = blockSum (fun r => if r % 4 = 0  then 2 ^ 4 - 1  else 0) 64 := by decide +kernel
theorem spreadM2_eq  : spreadM2  = blockSum (fun r => if r % 2 = 0  then 2 ^ 2 - 1  else 0) 64 := by decide +kernel
theorem spreadM1_eq  : spreadM1  = blockSum (fun r => if r % 1 = 0  then 2 ^ 1 - 1  else 0) 64 := by decide +kernel
theorem spreadM32_spec : ∀ r c : Fin 64, spreadM32.testBit (64 * r.val + c.val) = decide (r.val % 32 = 0 ∧ c.val < 32) :=
  spreadM_of_blockSum (k := 32) (by omega) spreadM32_eq
theorem spreadM16_spec : ∀ r c : Fin 64, spreadM16.testBit (64 * r.val + c.val) = decide (r.val % 16 = 0 ∧ c.val < 16) :=
  spreadM_of_blockSum (k := 16) (by omega) spreadM16_eq
theorem spreadM8_spec  : ∀ r c : Fin 64, spreadM8.testBit  (64 * r.val + c.val) = decide (r.val % 8  = 0 ∧ c.val < 8)  :=
  spreadM_of_blockSum (k := 8)  (by omega) spreadM8_eq
theorem spreadM4_spec  : ∀ r c : Fin 64, spreadM4.testBit  (64 * r.val + c.val) = decide (r.val % 4  = 0 ∧ c.val < 4)  :=
  spreadM_of_blockSum (k := 4)  (by omega) spreadM4_eq
theorem spreadM2_spec  : ∀ r c : Fin 64, spreadM2.testBit  (64 * r.val + c.val) = decide (r.val % 2  = 0 ∧ c.val < 2)  :=
  spreadM_of_blockSum (k := 2)  (by omega) spreadM2_eq
theorem spreadM1_spec  : ∀ r c : Fin 64, spreadM1.testBit  (64 * r.val + c.val) = decide (r.val % 1  = 0 ∧ c.val < 1)  :=
  spreadM_of_blockSum (k := 1)  (by omega) spreadM1_eq
theorem spreadM1_lt : spreadM1 < 2 ^ 4096 := by decide +kernel
theorem rowSpread_lt (w : Nat) : rowSpread w < 2 ^ 4096 := by
  unfold rowSpread
  dsimp only
  exact Nat.lt_of_le_of_lt Nat.and_le_right spreadM1_lt
theorem rowSpread_testBit {w : Nat} (hw : w < 2 ^ 64) (r c : Nat) (hr : r < 64) (hc : c < 64) :
    (rowSpread w).testBit (64 * r + c) = (decide (c = 0) && w.testBit r) := by
  have h0 : ∀ r c, r < 64 → c < 64 → w.testBit (64 * r + c) = (decide (r % 64 = 0 ∧ c < 64) && w.testBit (r + c)) := by
    intro r c hr hc
    by_cases hr0 : r = 0
    · subst hr0; simp [hc]
    · have hmod : r % 64 ≠ 0 := by omega
      have hge : 64 * r + c ≥ 64 := by omega
      rw [decide_eq_false (by omega), Bool.false_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hge))
  unfold rowSpread
  dsimp only
  generalize hx32 : Nat.land (Nat.lor w (Nat.shiftLeft w 2016)) spreadM32 = x32
  generalize hx16 : Nat.land (Nat.lor x32 (Nat.shiftLeft x32 1008)) spreadM16 = x16
  generalize hx8  : Nat.land (Nat.lor x16 (Nat.shiftLeft x16 504)) spreadM8 = x8
  generalize hx4  : Nat.land (Nat.lor x8 (Nat.shiftLeft x8 252)) spreadM4 = x4
  generalize hx2  : Nat.land (Nat.lor x4 (Nat.shiftLeft x4 126)) spreadM2 = x2
  have h32 : ∀ r c, r < 64 → c < 64 → x32.testBit (64 * r + c) = (decide (r % 32 = 0 ∧ c < 32) && w.testBit (r + c)) := by
    rw [← hx32]; exact spreadStep_testBit (k := 32) (by omega) (by decide) h0 (fun r c hr hc => spreadM32_spec ⟨r,hr⟩ ⟨c,hc⟩)
  have h16 : ∀ r c, r < 64 → c < 64 → x16.testBit (64 * r + c) = (decide (r % 16 = 0 ∧ c < 16) && w.testBit (r + c)) := by
    rw [← hx16]; exact spreadStep_testBit (k := 16) (by omega) (by decide) h32 (fun r c hr hc => spreadM16_spec ⟨r,hr⟩ ⟨c,hc⟩)
  have h8 : ∀ r c, r < 64 → c < 64 → x8.testBit (64 * r + c) = (decide (r % 8 = 0 ∧ c < 8) && w.testBit (r + c)) := by
    rw [← hx8]; exact spreadStep_testBit (k := 8) (by omega) (by decide) h16 (fun r c hr hc => spreadM8_spec ⟨r,hr⟩ ⟨c,hc⟩)
  have h4 : ∀ r c, r < 64 → c < 64 → x4.testBit (64 * r + c) = (decide (r % 4 = 0 ∧ c < 4) && w.testBit (r + c)) := by
    rw [← hx4]; exact spreadStep_testBit (k := 4) (by omega) (by decide) h8 (fun r c hr hc => spreadM4_spec ⟨r,hr⟩ ⟨c,hc⟩)
  have h2 : ∀ r c, r < 64 → c < 64 → x2.testBit (64 * r + c) = (decide (r % 2 = 0 ∧ c < 2) && w.testBit (r + c)) := by
    rw [← hx2]; exact spreadStep_testBit (k := 2) (by omega) (by decide) h4 (fun r c hr hc => spreadM2_spec ⟨r,hr⟩ ⟨c,hc⟩)
  have h1 := spreadStep_testBit (k := 1) (by omega) (by decide) h2 (fun r c hr hc => spreadM1_spec ⟨r,hr⟩ ⟨c,hc⟩) r c hr hc
  exact h1.trans (by by_cases hc0 : c = 0 <;> simp [hc0, Nat.mod_one])
theorem rowSpread_eq_blockSum {w : Nat} (hw : w < 2 ^ 64) :
    rowSpread w = blockSum (fun r => if w.testBit r then 1 else 0) 64 := by
  have hf : ∀ r, (if w.testBit r then 1 else 0) < 2 ^ 64 := fun r => by split <;> decide
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 4096
  · have hrc : k = 64 * (k / 64) + k % 64 := by omega
    have hr : k / 64 < 64 := by omega
    have hc : k % 64 < 64 := Nat.mod_lt k (by decide)
    rw [hrc, rowSpread_testBit hw _ _ hr hc, blockSum_testBit _ hf 64 _ _ hc, if_pos hr]
    cases w.testBit (k / 64) <;> by_cases hc0 : k % 64 = 0 <;> simp [hc0]
    have hpow : 2 ^ 1 ≤ 2 ^ (k % 64) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.testBit_lt_two_pow (by omega : 1 < 2 ^ (k % 64))
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rowSpread_lt w) (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (blockSum_lt _ hf 64) (Nat.pow_le_pow_right (by omega) (by omega)))]
theorem mul_full64_lt {w : Nat} (hw : w < 2 ^ 64) : Nat.mul full64 (rowSpread w) < 2 ^ 4096 := by
  change full64 * rowSpread w < 2 ^ 4096
  rw [rowSpread_eq_blockSum hw, ← blockSum_mul]
  have hf : ∀ r, full64 * (if w.testBit r then 1 else 0) < 2 ^ 64 := fun r => by split <;> decide
  simpa using blockSum_lt _ hf 64
theorem mul_full64_testBit {w r c : Nat} (hw : w < 2 ^ 64) (hr : r < 64) (hc : c < 64) :
    (Nat.mul full64 (rowSpread w)).testBit (64 * r + c) = w.testBit r := by
  change (full64 * rowSpread w).testBit (64 * r + c) = w.testBit r
  rw [rowSpread_eq_blockSum hw, ← blockSum_mul]
  have hf : ∀ i, full64 * (if w.testBit i then 1 else 0) < 2 ^ 64 := fun i => by split <;> decide
  rw [blockSum_testBit _ hf 64 r c hc, if_pos hr]
  cases w.testBit r with
  | false => simp
  | true =>
    simp only [ite_true, Nat.mul_one]
    have hfull : full64 = 2 ^ 64 - 1 := by decide
    rw [hfull, Nat.testBit_two_pow_sub_one, decide_eq_true hc]
theorem sub_shift64_eq_mul_full64 (rs : Nat) :
    Nat.sub (Nat.shiftLeft rs 64) rs = Nat.mul full64 rs := by
  have hfull : full64 + 1 = 2 ^ 64 := by decide
  change (rs <<< 64) - rs = full64 * rs
  rw [Nat.shiftLeft_eq]
  have hadd : full64 * rs + rs = rs * 2 ^ 64 := by
    calc full64 * rs + rs = (full64 + 1) * rs := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 ^ 64 * rs := by rw [hfull]
      _ = rs * 2 ^ 64 := Nat.mul_comm _ _
  rw [← hadd, Nat.add_sub_cancel]
theorem diffPairs_lt {w : Nat} (hw : w < 2 ^ 64) : diffPairs w < 2 ^ 4096 := by
  unfold diffPairs
  dsimp only
  rw [sub_shift64_eq_mul_full64]
  simpa [nxor_eq] using Nat.xor_lt_two_pow (mul_full64_lt hw) (mul_lanePattern_lt hw)
theorem diffPairs_testBit {w r c : Nat} (hw : w < 2 ^ 64) (hr : r < 64) (hc : c < 64) :
    (diffPairs w).testBit (64 * r + c) = (w.testBit r != w.testBit c) := by
  unfold diffPairs
  dsimp only
  rw [sub_shift64_eq_mul_full64, nxor_eq, Nat.testBit_xor, mul_full64_testBit hw hr hc, mul_lanePattern_testBit hw hr hc]
theorem mm_lt {m : Nat} (hm : m < 2 ^ 64) :
    Nat.land (Nat.mul full64 (rowSpread m)) (Nat.mul lanePattern m) < 2 ^ 4096 :=
  land_lt_pow (mul_full64_lt hm)
theorem mm_testBit {m r c : Nat} (hm : m < 2 ^ 64) (hr : r < 64) (hc : c < 64) :
    (Nat.land (Nat.mul full64 (rowSpread m)) (Nat.mul lanePattern m)).testBit (64 * r + c) =
      (m.testBit r && m.testBit c) := by
  rw [nland_eq, Nat.testBit_and, mul_full64_testBit hm hr hc, mul_lanePattern_testBit hm hr hc]
theorem lane_hasHit_fast_bit63 {x : Nat} (hx : x < 2 ^ 63) :
    (x + (2 ^ 63 - 1)).testBit 63 = decide (x ≠ 0) := by
  by_cases h0 : x = 0
  · subst h0; decide
  · rw [decide_eq_true h0]
    have hge : 2 ^ 63 ≤ x + (2 ^ 63 - 1) := by omega
    have hlt : x + (2 ^ 63 - 1) < 2 * 2 ^ 63 := by omega
    have hdiv : (x + (2 ^ 63 - 1)) / 2 ^ 63 = 1 := by omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
theorem hasHitFast_spec {eq mc : Nat} (heq : eq < 2 ^ 4096)
    (hno63 : ∀ r, r < 64 → (Nat.land eq mc).testBit (64 * r + 63) = false) :
    let h := Nat.land (Nat.add laneLow (Nat.land eq mc)) laneHigh
    h < 2 ^ 4096 ∧
    (∀ r c, r < 64 → c < 63 → h.testBit (64 * r + c) = false) ∧
    (∀ r, r < 64 → (h.testBit (64 * r + 63) = true ↔ ∃ c, c < 64 ∧ (Nat.land eq mc).testBit (64 * r + c) = true)) := by
  intro h
  have hbits_lt : Nat.land eq mc < 2 ^ 4096 := land_lt_pow heq
  let lane := fun r => (Nat.land eq mc / 2 ^ (64 * r)) % 2 ^ 64
  have hlane_lt63 : ∀ r, r < 64 → lane r < 2 ^ 63 := by
    intro r hr
    have hlt64 : lane r < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have hb63 : (lane r).testBit 63 = false := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
      exact hno63 r hr
    by_contra hge
    have hge' : 2 ^ 63 ≤ lane r := Nat.le_of_not_lt hge
    have hdiv : lane r / 2 ^ 63 = 1 := by omega
    have ht : (lane r).testBit 63 = true := by rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
    rw [ht] at hb63; exact Bool.noConfusion hb63
  have hsum_eq : Nat.add laneLow (Nat.land eq mc) = blockSum (fun r => lane r + (2 ^ 63 - 1)) 64 := by
    change laneLow + Nat.land eq mc = _
    rw [Nat.add_comm, eq_blockSum_of_lt hbits_lt, laneLow_eq, ← blockSum_add]
  have hfb : ∀ r, (if r < 64 then lane r + (2 ^ 63 - 1) else 0) < 2 ^ 64 := by
    intro r; split
    · rename_i hr; have := hlane_lt63 r hr; omega
    · decide
  have hsum_eq' : blockSum (fun r => lane r + (2 ^ 63 - 1)) 64 = blockSum (fun r => if r < 64 then lane r + (2 ^ 63 - 1) else 0) 64 := by
    have gen : ∀ n, n ≤ 64 → blockSum (fun r => lane r + (2 ^ 63 - 1)) n = blockSum (fun r => if r < 64 then lane r + (2 ^ 63 - 1) else 0) n := by
      intro n hn; induction n with
      | zero => rfl
      | succ n ih =>
        unfold blockSum
        rw [ih (by omega), if_pos (by omega)]
    exact gen 64 (Nat.le_refl _)
  have hhigh_lt : laneHigh < 2 ^ 4096 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · have : h ≤ laneHigh := by simpa [h, nland_eq] using Nat.and_le_right
    exact Nat.lt_of_le_of_lt this hhigh_lt
  · intro r c hr hc
    simp only [h, nland_eq, Nat.testBit_and]
    have hlh : laneHigh.testBit (64 * r + c) = false := by
      rw [laneHigh_eq, blockSum_testBit (fun _ => 2 ^ 63) (fun _ => by decide) 64 r c (by omega), if_pos hr,
        Nat.testBit_two_pow, decide_eq_false (by omega)]
    simp [hlh]
  · intro r hr
    have hlh : laneHigh.testBit (64 * r + 63) = true := by
      rw [laneHigh_eq, blockSum_testBit (fun _ => 2 ^ 63) (fun _ => by decide) 64 r 63 (by omega), if_pos hr,
        Nat.testBit_two_pow, decide_eq_true rfl]
    have hbit : h.testBit (64 * r + 63) = (Nat.add laneLow (Nat.land eq mc)).testBit (64 * r + 63) := by
      change (Nat.add laneLow (Nat.land eq mc) &&& laneHigh).testBit (64 * r + 63) = _
      rw [Nat.testBit_and, hlh, Bool.and_true]
    rw [hbit, hsum_eq, hsum_eq', blockSum_testBit _ hfb 64 r 63 (by omega), if_pos hr, if_pos hr,
      lane_hasHit_fast_bit63 (hlane_lt63 r hr), decide_eq_true_eq]
    constructor
    · intro hne
      have htb : ∃ c, (lane r).testBit c = true := by
        by_contra hall
        push_neg at hall
        apply hne
        apply Nat.eq_of_testBit_eq
        intro c
        simpa [Nat.zero_testBit] using hall c
      obtain ⟨c, hc⟩ := htb
      have hclt : c < 64 := by
        by_contra hge
        have hlt : lane r < 2 ^ c := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge))
        rw [Nat.testBit_lt_two_pow hlt] at hc; exact Bool.noConfusion hc
      rw [Nat.testBit_mod_two_pow, decide_eq_true hclt, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm] at hc
      exact ⟨c, hclt, hc⟩
    · rintro ⟨c, hclt, hc⟩ h0
      have hcf : (lane r).testBit c = false := by rw [h0]; exact Nat.zero_testBit c
      rw [Nat.testBit_mod_two_pow, decide_eq_true hclt, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm] at hcf
      rw [hc] at hcf; exact Bool.noConfusion hcf
theorem hasHitGen_spec {eq mc : Nat} (heq : eq < 2 ^ 4096) :
    let b := Nat.land eq mc
    let h := Nat.land (Nat.lor (Nat.add laneLow (Nat.land b laneLow)) b) laneHigh
    h < 2 ^ 4096 ∧
    (∀ r, r < 64 → (h.testBit (64 * r + 63) = true ↔ ∃ c, c < 64 ∧ b.testBit (64 * r + c) = true)) := by
  intro b h
  have hb_lt : b < 2 ^ 4096 := land_lt_pow heq
  have hno63 : ∀ r, r < 64 → (Nat.land b laneLow).testBit (64 * r + 63) = false := by
    intro r hr
    rw [nland_eq, Nat.testBit_and, laneLow_eq,
      blockSum_testBit (fun _ => 2 ^ 63 - 1) (fun _ => by decide) 64 r 63 (by omega), if_pos hr]
    have ht : (2 ^ 63 - 1 : Nat).testBit 63 = false := by decide
    rw [ht, Bool.and_false]
  have hfast := hasHitFast_spec hb_lt hno63
  have hhigh_lt : laneHigh < 2 ^ 4096 := by decide +kernel
  refine ⟨?_, ?_⟩
  · have : h ≤ laneHigh := by simpa [h, nland_eq] using Nat.and_le_right
    exact Nat.lt_of_le_of_lt this hhigh_lt
  · intro r hr
    have hlh : laneHigh.testBit (64 * r + 63) = true := by
      rw [laneHigh_eq, blockSum_testBit (fun _ => 2 ^ 63) (fun _ => by decide) 64 r 63 (by omega), if_pos hr,
        Nat.testBit_two_pow, decide_eq_true rfl]
    have h1 : h.testBit (64 * r + 63) =
        ((Nat.land (Nat.add laneLow (Nat.land b laneLow)) laneHigh).testBit (64 * r + 63) || b.testBit (64 * r + 63)) := by
      simp [h, nland_eq, nlor_eq, Nat.testBit_and, Nat.testBit_or, hlh]
    rw [h1, Bool.or_eq_true, hfast.2.2 r hr]
    constructor
    · rintro (⟨c, hc, hcb⟩ | hb63)
      · rw [nland_eq, Nat.testBit_and, Bool.and_eq_true] at hcb
        exact ⟨c, hc, hcb.1⟩
      · exact ⟨63, by omega, hb63⟩
    · rintro ⟨c, hc, hcb⟩
      by_cases hc63 : c = 63
      · subst hc63; exact Or.inr hcb
      · left
        refine ⟨c, hc, ?_⟩
        rw [nland_eq, Nat.testBit_and, hcb, Bool.true_and, laneLow_eq,
          blockSum_testBit (fun _ => 2 ^ 63 - 1) (fun _ => by decide) 64 r c hc, if_pos hr,
          Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
structure CtxSpec (r : RestN) (ctx : Ctx) : Prop where
  hm : r.mask < 2 ^ 64
  hg : r.g < 2 ^ 64
  hh : r.h < 2 ^ 64
  hg_sub : ∀ i, r.g.testBit i = true → r.mask.testBit i = true
  hh_sub : ∀ i, r.h.testBit i = true → r.mask.testBit i = true
  g_eq : ctx.g = r.g
  h_eq : ctx.h = r.h
  mm_eq : ctx.mm = Nat.land (Nat.mul full64 (rowSpread r.mask)) (Nat.mul lanePattern r.mask)
  needA_eq : ctx.needA = Nat.land (diffPairs r.g) ctx.mm
  needB_eq : ctx.needB = Nat.land (diffPairs r.h) ctx.mm
  want_eq : ctx.want = Nat.lor ctx.needA ctx.needB
  cols_ok : ∃ c0 c1 c2 c3 : Nat,
    c0 < 2 ^ 64 ∧ c1 < 2 ^ 64 ∧ c2 < 2 ^ 64 ∧ c3 < 2 ^ 64 ∧
    c0.testBit 63 = false ∧ c1.testBit 63 = false ∧ c2.testBit 63 = false ∧
    ctx.mc0 = Nat.mul lanePattern c0 ∧ ctx.mc1 = Nat.mul lanePattern c1 ∧
    ctx.mc2 = Nat.mul lanePattern c2 ∧ ctx.mc3 = Nat.mul lanePattern c3 ∧
    (∀ i, c0.testBit i = true → c1.testBit i = false ∧ c2.testBit i = false ∧ c3.testBit i = false) ∧
    (∀ i, c1.testBit i = true → c2.testBit i = false ∧ c3.testBit i = false) ∧
    (∀ i, c2.testBit i = true → c3.testBit i = false) ∧
    (∀ p q : Nat, ∀ a b : Nat, a ∈ [c0, c1, c2, c3] → b ∈ [c0, c1, c2, c3] →
      a ≠ b → a.testBit p = true → b.testBit q = true →
      (r.g.testBit p ≠ r.g.testBit q ∨ r.h.testBit p ≠ r.h.testBit q))
theorem makeCtx_spec (r : RestN) (ds : List RestN)
    (hm : r.mask < 2 ^ 64)
    (hg_sub : ∀ i, r.g.testBit i = true → r.mask.testBit i = true)
    (hh_sub : ∀ i, r.h.testBit i = true → r.mask.testBit i = true) :
    CtxSpec r (makeCtx r ds) := by
  have hg : r.g < 2 ^ 64 := by
    have hle : r.g ≤ r.mask := by
      have : Nat.land r.g r.mask = r.g := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [nland_eq, Nat.testBit_and]
        cases h : r.g.testBit k with | false => simp | true => simp [hg_sub k h]
      rw [← this]; simpa [nland_eq] using Nat.and_le_right
    omega
  have hh : r.h < 2 ^ 64 := by
    have hle : r.h ≤ r.mask := by
      have : Nat.land r.h r.mask = r.h := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [nland_eq, Nat.testBit_and]
        cases h : r.h.testBit k with | false => simp | true => simp [hh_sub k h]
      rw [← this]; simpa [nland_eq] using Nat.and_le_right
    omega
  let d0 := Nat.land r.g r.h
  let d1 := Nat.sub r.g d0
  let d2 := Nat.sub r.h d0
  let d3 := Nat.sub r.mask (Nat.lor r.g r.h)
  have hd0 : ∀ i, d0.testBit i = (r.g.testBit i && r.h.testBit i) := fun i => by
    simp [d0, nland_eq, Nat.testBit_and]
  have hd1 : ∀ i, d1.testBit i = (r.g.testBit i && !r.h.testBit i) := fun i => by
    have hsub : ∀ k, d0.testBit k = true → r.g.testBit k = true := by
      intro k hk; rw [hd0] at hk; exact (Bool.and_eq_true_iff.mp hk).1
    rw [show d1 = Nat.sub r.g d0 from rfl, testBit_sub_of_sub hsub, hd0]
    cases r.g.testBit i <;> cases r.h.testBit i <;> rfl
  have hd2 : ∀ i, d2.testBit i = (!r.g.testBit i && r.h.testBit i) := fun i => by
    have hsub : ∀ k, d0.testBit k = true → r.h.testBit k = true := by
      intro k hk; rw [hd0] at hk; exact (Bool.and_eq_true_iff.mp hk).2
    rw [show d2 = Nat.sub r.h d0 from rfl, testBit_sub_of_sub hsub, hd0]
    cases r.g.testBit i <;> cases r.h.testBit i <;> rfl
  have hd3 : ∀ i, d3.testBit i = (r.mask.testBit i && !r.g.testBit i && !r.h.testBit i) := fun i => by
    have hsub : ∀ k, (Nat.lor r.g r.h).testBit k = true → r.mask.testBit k = true := by
      intro k hk; rw [nlor_eq, Nat.testBit_or, Bool.or_eq_true] at hk
      exact hk.elim (hg_sub k) (hh_sub k)
    rw [show d3 = Nat.sub r.mask (Nat.lor r.g r.h) from rfl, testBit_sub_of_sub hsub, nlor_eq, Nat.testBit_or]
    cases r.mask.testBit i <;> cases r.g.testBit i <;> cases r.h.testBit i <;> rfl
  have hlt0 : d0 < 2 ^ 64 := land_lt_pow hg
  have hlt1 : d1 < 2 ^ 64 := sub_lt_pow hg
  have hlt2 : d2 < 2 ^ 64 := sub_lt_pow hh
  have hlt3 : d3 < 2 ^ 64 := sub_lt_pow hm
  have hg0 : ∀ p, d0.testBit p = true → r.g.testBit p = true ∧ r.h.testBit p = true := fun p h => by
    rw [hd0, Bool.and_eq_true] at h; exact h
  have hg1 : ∀ p, d1.testBit p = true → r.g.testBit p = true ∧ r.h.testBit p = false := fun p h => by
    rw [hd1, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h
  have hg2 : ∀ p, d2.testBit p = true → r.g.testBit p = false ∧ r.h.testBit p = true := fun p h => by
    rw [hd2, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h
  have hg3 : ∀ p, d3.testBit p = true → r.g.testBit p = false ∧ r.h.testBit p = false := fun p h => by
    rw [hd3, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h; exact ⟨h.1.2, h.2⟩
  have hdisj : ∀ a b : Nat, a ∈ [d0, d1, d2, d3] → b ∈ [d0, d1, d2, d3] → a ≠ b →
      ∀ p q, a.testBit p = true → b.testBit q = true →
        (r.g.testBit p ≠ r.g.testBit q ∨ r.h.testBit p ≠ r.h.testBit q) := by
    intro a b ha hb hne p q hap hbq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (try have hp := hg0 p hap); (try have hp := hg1 p hap); (try have hp := hg2 p hap); (try have hp := hg3 p hap);
        (try have hq := hg0 q hbq); (try have hq := hg1 q hbq); (try have hq := hg2 q hbq); (try have hq := hg3 q hbq);
        rw [hp.1, hp.2, hq.1, hq.2]; decide
  have hsep_pair : ∀ a b : Nat, a ∈ [d0, d1, d2, d3] → b ∈ [d0, d1, d2, d3] → a ≠ b →
      ∀ i, a.testBit i = true → b.testBit i = false := by
    intro a b ha hb hne i hai
    cases hbi : b.testBit i with
    | false => rfl
    | true => exact False.elim ((hdisj a b ha hb hne i i hai hbi).elim (fun h => h rfl) (fun h => h rfl))
  have h01 : ∀ i, d0.testBit i = true → d1.testBit i = false := fun i h => by
    rw [hd0] at h; rw [hd1]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h02 : ∀ i, d0.testBit i = true → d2.testBit i = false := fun i h => by
    rw [hd0] at h; rw [hd2]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h03 : ∀ i, d0.testBit i = true → d3.testBit i = false := fun i h => by
    rw [hd0] at h; rw [hd3]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  have h10 : ∀ i, d1.testBit i = true → d0.testBit i = false := fun i h => by
    rw [hd1] at h; rw [hd0]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h12 : ∀ i, d1.testBit i = true → d2.testBit i = false := fun i h => by
    rw [hd1] at h; rw [hd2]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h13 : ∀ i, d1.testBit i = true → d3.testBit i = false := fun i h => by
    rw [hd1] at h; rw [hd3]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  have h20 : ∀ i, d2.testBit i = true → d0.testBit i = false := fun i h => by
    rw [hd2] at h; rw [hd0]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h21 : ∀ i, d2.testBit i = true → d1.testBit i = false := fun i h => by
    rw [hd2] at h; rw [hd1]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h23 : ∀ i, d2.testBit i = true → d3.testBit i = false := fun i h => by
    rw [hd2] at h; rw [hd3]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  have h30 : ∀ i, d3.testBit i = true → d0.testBit i = false := fun i h => by
    rw [hd3] at h; rw [hd0]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  have h31 : ∀ i, d3.testBit i = true → d1.testBit i = false := fun i h => by
    rw [hd3] at h; rw [hd1]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  have h32 : ∀ i, d3.testBit i = true → d2.testBit i = false := fun i h => by
    rw [hd3] at h; rw [hd2]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  refine ⟨hm, hg, hh, hg_sub, hh_sub, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have h63 (x : Nat) : (Nat.beq (Nat.land x (Nat.shiftLeft 1 63)) 0 = true ↔ x.testBit 63 = false) := by
    rw [testBit_eq_land_shiftLeft]
    cases Nat.beq (Nat.land x (Nat.shiftLeft 1 63)) 0 <;> simp
  unfold makeCtx
  dsimp only
  change ∃ c0 c1 c2 c3, _
  cases hb0 : Nat.beq (Nat.land d0 (Nat.shiftLeft 1 63)) 0 with
  | false =>
    have hd0_63 : d0.testBit 63 = true := by
      have hne := (h63 d0).not.mp (by rw [hb0]; decide)
      cases h : d0.testBit 63 with | true => rfl | false => exact False.elim (hne h)
    refine ⟨d1, d2, d3, d0, hlt1, hlt2, hlt3, hlt0, h01 63 hd0_63, h02 63 hd0_63, h03 63 hd0_63, rfl, rfl, rfl, rfl,
      fun i hi => ⟨h12 i hi, h13 i hi, h10 i hi⟩,
      fun i hi => ⟨h23 i hi, h20 i hi⟩,
      fun i hi => h30 i hi, ?_⟩
    intro p q a b ha hb hne hap hbq
    have ha' : a ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto
    have hb' : b ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto
    exact hdisj a b ha' hb' hne p q hap hbq
  | true =>
    have hd0_63 : d0.testBit 63 = false := (h63 d0).mp hb0
    cases hb1 : Nat.beq (Nat.land d1 (Nat.shiftLeft 1 63)) 0 with
    | false =>
      have hd1_63 : d1.testBit 63 = true := by
        have hne := (h63 d1).not.mp (by rw [hb1]; decide)
        cases h : d1.testBit 63 with | true => rfl | false => exact False.elim (hne h)
      refine ⟨d0, d2, d3, d1, hlt0, hlt2, hlt3, hlt1, hd0_63, h12 63 hd1_63, h13 63 hd1_63, rfl, rfl, rfl, rfl,
        fun i hi => ⟨h02 i hi, h03 i hi, h01 i hi⟩,
        fun i hi => ⟨h23 i hi, h21 i hi⟩,
        fun i hi => h31 i hi, ?_⟩
      intro p q a b ha hb hne hap hbq
      have ha' : a ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto
      have hb' : b ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto
      exact hdisj a b ha' hb' hne p q hap hbq
    | true =>
      have hd1_63 : d1.testBit 63 = false := (h63 d1).mp hb1
      cases hb2 : Nat.beq (Nat.land d2 (Nat.shiftLeft 1 63)) 0 with
      | false =>
        have hd2_63 : d2.testBit 63 = true := by
          have hne := (h63 d2).not.mp (by rw [hb2]; decide)
          cases h : d2.testBit 63 with | true => rfl | false => exact False.elim (hne h)
        refine ⟨d0, d1, d3, d2, hlt0, hlt1, hlt3, hlt2, hd0_63, hd1_63, h23 63 hd2_63, rfl, rfl, rfl, rfl,
          fun i hi => ⟨h01 i hi, h03 i hi, h02 i hi⟩,
          fun i hi => ⟨h13 i hi, h12 i hi⟩,
          fun i hi => h32 i hi, ?_⟩
        intro p q a b ha hb hne hap hbq
        have ha' : a ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto
        have hb' : b ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto
        exact hdisj a b ha' hb' hne p q hap hbq
      | true =>
        have hd2_63 : d2.testBit 63 = false := (h63 d2).mp hb2
        refine ⟨d0, d1, d2, d3, hlt0, hlt1, hlt2, hlt3, hd0_63, hd1_63, hd2_63, rfl, rfl, rfl, rfl,
          fun i hi => ⟨h01 i hi, h02 i hi, h03 i hi⟩,
          fun i hi => ⟨h12 i hi, h13 i hi⟩,
          fun i hi => h23 i hi, ?_⟩
        intro p q a b ha hb hne hap hbq
        exact hdisj a b ha hb hne p q hap hbq
theorem exists_bit_of_ne_zero {x n : Nat} (hx : x < 2 ^ n) (hne : x ≠ 0) :
    ∃ k, k < n ∧ x.testBit k = true := by
  by_contra hall
  push_neg at hall
  apply hne
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · simpa [Nat.zero_testBit] using hall k hk
  · rw [Nat.zero_testBit, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))]
def matrixTripleAux (h0 h1 h2 h3 : Nat) : Bool :=
  let o01 := Nat.lor h0 h1
  match Nat.beq o01 0 with
  | true => false
  | false =>
    let t01 := Nat.land h0 h1
    match Nat.beq (Nat.land t01 h2) 0 with
    | false => true
    | true =>
      let two012 := Nat.lor t01 (Nat.land o01 h2)
      match Nat.beq two012 0 with
      | true => false
      | false =>
        match Nat.beq (Nat.land two012 h3) 0 with
        | true => false
        | false => true
theorem matrixTriple_eq_aux (ctx : Ctx) (eq : Nat) :
    matrixTriple ctx eq =
      matrixTripleAux
        (Nat.land (Nat.add laneLow (Nat.land eq ctx.mc0)) laneHigh)
        (Nat.land (Nat.add laneLow (Nat.land eq ctx.mc1)) laneHigh)
        (Nat.land (Nat.add laneLow (Nat.land eq ctx.mc2)) laneHigh)
        (let b3 := Nat.land eq ctx.mc3; Nat.land (Nat.lor (Nat.add laneLow (Nat.land b3 laneLow)) b3) laneHigh) := by
  rfl
theorem matrixTriple_bits {h0 h1 h2 h3 : Nat}
    (hh0 : h0 < 2 ^ 4096) (hh1 : h1 < 2 ^ 4096)
    (h0c : ∀ r c, r < 64 → c < 63 → h0.testBit (64 * r + c) = false)
    (h1c : ∀ r c, r < 64 → c < 63 → h1.testBit (64 * r + c) = false)
    (hok : matrixTripleAux h0 h1 h2 h3 = true) :
    ∃ row : Fin 64,
      (h0.testBit (64 * row.val + 63) = true ∧ h1.testBit (64 * row.val + 63) = true ∧ h2.testBit (64 * row.val + 63) = true) ∨
      (h0.testBit (64 * row.val + 63) = true ∧ h1.testBit (64 * row.val + 63) = true ∧ h3.testBit (64 * row.val + 63) = true) ∨
      (h0.testBit (64 * row.val + 63) = true ∧ h2.testBit (64 * row.val + 63) = true ∧ h3.testBit (64 * row.val + 63) = true) ∨
      (h1.testBit (64 * row.val + 63) = true ∧ h2.testBit (64 * row.val + 63) = true ∧ h3.testBit (64 * row.val + 63) = true) := by
  unfold matrixTripleAux at hok
  dsimp only at hok
  cases hq1 : Nat.beq (Nat.lor h0 h1) 0 with
  | true => rw [hq1] at hok; exact Bool.noConfusion hok
  | false =>
    rw [hq1] at hok
    cases hq2 : Nat.beq (Nat.land (Nat.land h0 h1) h2) 0 with
    | false =>
      have hne : Nat.land (Nat.land h0 h1) h2 ≠ 0 := nbeq_false.mp hq2
      have hlt : Nat.land (Nat.land h0 h1) h2 < 2 ^ 4096 := land_lt_pow (land_lt_pow hh0)
      obtain ⟨k, hk, hkb⟩ := exists_bit_of_ne_zero hlt hne
      have hr : k / 64 < 64 := by omega
      have hc : k % 64 < 64 := Nat.mod_lt k (by decide)
      have hrc : k = 64 * (k / 64) + k % 64 := by omega
      rw [hrc, nland_eq, nland_eq, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hkb
      have hc63 : k % 64 = 63 := by
        by_contra hne63
        have := h0c (k / 64) (k % 64) hr (by omega)
        rw [this] at hkb; exact Bool.noConfusion hkb.1.1
      rw [hc63] at hkb
      exact ⟨⟨k / 64, hr⟩, Or.inl ⟨hkb.1.1, hkb.1.2, hkb.2⟩⟩
    | true =>
      rw [hq2] at hok
      cases hq3 : Nat.beq (Nat.lor (Nat.land h0 h1) (Nat.land (Nat.lor h0 h1) h2)) 0 with
      | true => rw [hq3] at hok; exact Bool.noConfusion hok
      | false =>
        rw [hq3] at hok
        cases hq4 : Nat.beq (Nat.land (Nat.lor (Nat.land h0 h1) (Nat.land (Nat.lor h0 h1) h2)) h3) 0 with
        | true => rw [hq4] at hok; exact Bool.noConfusion hok
        | false =>
          have hne : Nat.land (Nat.lor (Nat.land h0 h1) (Nat.land (Nat.lor h0 h1) h2)) h3 ≠ 0 := nbeq_false.mp hq4
          have hlt : Nat.land (Nat.lor (Nat.land h0 h1) (Nat.land (Nat.lor h0 h1) h2)) h3 < 2 ^ 4096 :=
            land_lt_pow (lor_lt_pow (land_lt_pow hh0) (land_lt_pow (lor_lt_pow hh0 hh1)))
          obtain ⟨k, hk, hkb⟩ := exists_bit_of_ne_zero hlt hne
          have hr : k / 64 < 64 := by omega
          have hc : k % 64 < 64 := Nat.mod_lt k (by decide)
          have hrc : k = 64 * (k / 64) + k % 64 := by omega
          rw [hrc, nland_eq, nlor_eq, nland_eq, nland_eq, nlor_eq,
            Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_or,
            Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hkb
          have hc63 : k % 64 = 63 := by
            by_contra hne63
            rcases hkb.1 with ⟨hb0, _⟩ | ⟨hb0 | hb1, _⟩
            · rw [h0c (k / 64) (k % 64) hr (by omega)] at hb0; exact Bool.noConfusion hb0
            · rw [h0c (k / 64) (k % 64) hr (by omega)] at hb0; exact Bool.noConfusion hb0
            · rw [h1c (k / 64) (k % 64) hr (by omega)] at hb1; exact Bool.noConfusion hb1
          rw [hc63] at hkb
          refine ⟨⟨k / 64, hr⟩, ?_⟩
          rcases hkb.1 with ⟨hb0, hb1⟩ | ⟨hb0 | hb1, hb2⟩
          · exact Or.inr (Or.inl ⟨hb0, hb1, hkb.2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hb0, hb2, hkb.2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hb1, hb2, hkb.2⟩))
theorem matrixTriple_witness {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx) {eq : Nat}
    (heq : eq < 2 ^ 4096) (hok : matrixTriple ctx eq = true) :
    ∃ row i j l : Fin 64,
      eq.testBit (64 * row.val + i.val) = true ∧
      eq.testBit (64 * row.val + j.val) = true ∧
      eq.testBit (64 * row.val + l.val) = true ∧
      (r.g.testBit i.val ≠ r.g.testBit j.val ∨ r.h.testBit i.val ≠ r.h.testBit j.val) ∧
      (r.g.testBit j.val ≠ r.g.testBit l.val ∨ r.h.testBit j.val ≠ r.h.testBit l.val) ∧
      (r.g.testBit i.val ≠ r.g.testBit l.val ∨ r.h.testBit i.val ≠ r.h.testBit l.val) := by
  obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, h63_0, h63_1, h63_2, hmc0, hmc1, hmc2, hmc3, h0123, h123, h23, hcol⟩ := hs.cols_ok
  have hno63 (c : Nat) (hlt : c < 2 ^ 64) (hb63 : c.testBit 63 = false) :
      ∀ row, row < 64 → (Nat.land eq (Nat.mul lanePattern c)).testBit (64 * row + 63) = false := by
    intro row hr
    rw [nland_eq, Nat.testBit_and, mul_lanePattern_testBit hlt hr (by omega), hb63, Bool.and_false]
  have hf0 := hasHitFast_spec heq (hmc0 ▸ hno63 c0 hc0 h63_0)
  have hf1 := hasHitFast_spec heq (hmc1 ▸ hno63 c1 hc1 h63_1)
  have hf2 := hasHitFast_spec heq (hmc2 ▸ hno63 c2 hc2 h63_2)
  have hf3 := hasHitGen_spec (mc := ctx.mc3) heq
  have extract (row : Fin 64) (a b d : Nat)
      (ha : a ∈ [c0, c1, c2, c3]) (hb : b ∈ [c0, c1, c2, c3]) (hd : d ∈ [c0, c1, c2, c3])
      (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
      (pa : ∃ i, i < 64 ∧ (Nat.land eq (Nat.mul lanePattern a)).testBit (64 * row.val + i) = true)
      (pb : ∃ j, j < 64 ∧ (Nat.land eq (Nat.mul lanePattern b)).testBit (64 * row.val + j) = true)
      (pd : ∃ l, l < 64 ∧ (Nat.land eq (Nat.mul lanePattern d)).testBit (64 * row.val + l) = true)
      (alt : a < 2 ^ 64) (blt : b < 2 ^ 64) (dlt : d < 2 ^ 64) :
      ∃ row i j l : Fin 64,
        eq.testBit (64 * row.val + i.val) = true ∧
        eq.testBit (64 * row.val + j.val) = true ∧
        eq.testBit (64 * row.val + l.val) = true ∧
        (r.g.testBit i.val ≠ r.g.testBit j.val ∨ r.h.testBit i.val ≠ r.h.testBit j.val) ∧
        (r.g.testBit j.val ≠ r.g.testBit l.val ∨ r.h.testBit j.val ≠ r.h.testBit l.val) ∧
        (r.g.testBit i.val ≠ r.g.testBit l.val ∨ r.h.testBit i.val ≠ r.h.testBit l.val) := by
    obtain ⟨i, hi, hai⟩ := pa
    obtain ⟨j, hj, hbj⟩ := pb
    obtain ⟨l, hl, hdl⟩ := pd
    rw [nland_eq, Nat.testBit_and, mul_lanePattern_testBit alt row.isLt hi, Bool.and_eq_true] at hai
    rw [nland_eq, Nat.testBit_and, mul_lanePattern_testBit blt row.isLt hj, Bool.and_eq_true] at hbj
    rw [nland_eq, Nat.testBit_and, mul_lanePattern_testBit dlt row.isLt hl, Bool.and_eq_true] at hdl
    exact ⟨row, ⟨i, hi⟩, ⟨j, hj⟩, ⟨l, hl⟩, hai.1, hbj.1, hdl.1,
      hcol i j a b ha hb hab hai.2 hbj.2,
      hcol j l b d hb hd hbd hbj.2 hdl.2,
      hcol i l a d ha hd had hai.2 hdl.2⟩
  rw [matrixTriple_eq_aux] at hok
  have htriple := matrixTriple_bits hf0.1 hf1.1 hf0.2.1 hf1.2.1 hok
  obtain ⟨row, hcases⟩ := htriple
  have ne_of_bit {a b : Nat} (h1 : ∃ i, a.testBit i = true) (h2 : ∀ i, a.testBit i = true → b.testBit i = false) : a ≠ b := by
    rintro rfl; obtain ⟨i, hi⟩ := h1; rw [h2 i hi] at hi; exact Bool.noConfusion hi
  have ex_bit {a : Nat} (alt : a < 2 ^ 64) (p : ∃ i, i < 64 ∧ (Nat.land eq (Nat.mul lanePattern a)).testBit (64 * row.val + i) = true) :
      ∃ i, a.testBit i = true := by
    obtain ⟨i, hi, hbi⟩ := p
    rw [nland_eq, Nat.testBit_and, mul_lanePattern_testBit alt row.isLt hi, Bool.and_eq_true] at hbi
    exact ⟨i, hbi.2⟩
  rcases hcases with ⟨p0, p1, p2⟩ | ⟨p0, p1, p3⟩ | ⟨p0, p2, p3⟩ | ⟨p1, p2, p3⟩
  · have q0 := hmc0 ▸ (hf0.2.2 row.val row.isLt).mp p0
    have q1 := hmc1 ▸ (hf1.2.2 row.val row.isLt).mp p1
    have q2 := hmc2 ▸ (hf2.2.2 row.val row.isLt).mp p2
    exact extract row c0 c1 c2 (by simp) (by simp) (by simp)
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).1))
      (ne_of_bit (ex_bit hc1 q1) (fun i hi => (h123 i hi).1))
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).2.1))
      q0 q1 q2 hc0 hc1 hc2
  · have q0 := hmc0 ▸ (hf0.2.2 row.val row.isLt).mp p0
    have q1 := hmc1 ▸ (hf1.2.2 row.val row.isLt).mp p1
    have q3 := hmc3 ▸ (hf3.2 row.val row.isLt).mp p3
    exact extract row c0 c1 c3 (by simp) (by simp) (by simp)
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).1))
      (ne_of_bit (ex_bit hc1 q1) (fun i hi => (h123 i hi).2))
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).2.2))
      q0 q1 q3 hc0 hc1 hc3
  · have q0 := hmc0 ▸ (hf0.2.2 row.val row.isLt).mp p0
    have q2 := hmc2 ▸ (hf2.2.2 row.val row.isLt).mp p2
    have q3 := hmc3 ▸ (hf3.2 row.val row.isLt).mp p3
    exact extract row c0 c2 c3 (by simp) (by simp) (by simp)
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).2.1))
      (ne_of_bit (ex_bit hc2 q2) (fun i hi => h23 i hi))
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).2.2))
      q0 q2 q3 hc0 hc2 hc3
  · have q1 := hmc1 ▸ (hf1.2.2 row.val row.isLt).mp p1
    have q2 := hmc2 ▸ (hf2.2.2 row.val row.isLt).mp p2
    have q3 := hmc3 ▸ (hf3.2 row.val row.isLt).mp p3
    exact extract row c1 c2 c3 (by simp) (by simp) (by simp)
      (ne_of_bit (ex_bit hc1 q1) (fun i hi => (h123 i hi).1))
      (ne_of_bit (ex_bit hc2 q2) (fun i hi => h23 i hi))
      (ne_of_bit (ex_bit hc1 q1) (fun i hi => (h123 i hi).2))
      q1 q2 q3 hc1 hc2 hc3
def WsInv (ctx : Ctx) (ws : List (Nat × Nat)) : Prop :=
  (∀ p ∈ ws, p.1 < 2 ^ 64 ∧ p.2 = Nat.land (diffPairs p.1) ctx.mm) ∧
  (ws.map Prod.fst).Nodup
def toWSet (ws : List (Nat × Nat)) : Finset Word :=
  (ws.map (fun p => toW p.1)).toFinset
def toWList (ws : List Nat) : List Word :=
  ws.map toW
theorem toWList_nodup {ws : List Nat} (hlt : ∀ w ∈ ws, w < 2 ^ 64) (hnd : ws.Nodup) :
    (toWList ws).Nodup := by
  induction ws with
  | nil => simp [toWList]
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [toWList, List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih (fun w hw => hlt w (List.mem_cons_of_mem _ hw)) hnd.2⟩
    rintro ⟨y, hy, heq⟩
    have hxy := toW_inj (hlt y (List.mem_cons_of_mem _ hy)) (hlt x List.mem_cons_self) heq
    exact hnd.1 (hxy ▸ hy)
theorem toWSet_eq_toFinset (ws : List (Nat × Nat)) :
    toWSet ws = (toWList (ws.map Prod.fst)).toFinset := by
  simp [toWSet, toWList, List.map_map, Function.comp_def]
theorem mem_toWSet_iff {ctx : Ctx} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {w : Word} :
    w ∈ toWSet ws ↔ ∃ p ∈ ws, toW p.1 = w := by
  simp [toWSet]
theorem toWSet_card {ctx : Ctx} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) :
    (toWSet ws).card = ws.length := by
  rw [toWSet_eq_toFinset, List.toFinset_card_of_nodup]
  · simp [toWList]
  · exact toWList_nodup (by intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hinv.1 p hp).1) hinv.2
theorem memW_iff {x : Nat} : ∀ ws : List (Nat × Nat), memW x ws = true ↔ ∃ p ∈ ws, p.1 = x
  | [] => by simp [memW]
  | (w, dw) :: ws => by
    unfold memW
    cases h : Nat.beq x w with
    | true =>
      have hxw : x = w := Nat.eq_of_beq_eq_true h
      subst hxw; simp
    | false =>
      have hxw : x ≠ w := nbeq_false.mp h
      simp [memW_iff ws, Ne.symm hxw]
theorem memNat_iff {x : Nat} : ∀ ws : List Nat, memNat x ws = true ↔ x ∈ ws
  | [] => by simp [memNat]
  | w :: ws => by
    unfold memNat
    cases h : Nat.beq x w with
    | true =>
      have hxw : x = w := Nat.eq_of_beq_eq_true h
      subst hxw; simp
    | false =>
      have hxw : x ≠ w := nbeq_false.mp h
      simp [memNat_iff ws, hxw]
theorem dropOneW_sub {x : Nat} : ∀ ws : List (Nat × Nat), ∀ p ∈ dropOneW x ws, p ∈ ws
  | [], _, hp => by simp [dropOneW] at hp
  | q :: ws, p, hp => by
    unfold dropOneW at hp
    cases h : Nat.beq x q.1 with
    | true => simp [h] at hp; exact List.mem_cons_of_mem _ hp
    | false =>
      simp only [h, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dropOneW_sub ws p hp)
theorem dropOneW_nodup {x : Nat} : ∀ ws : List (Nat × Nat), (ws.map Prod.fst).Nodup →
    ((dropOneW x ws).map Prod.fst).Nodup ∧
    (∀ p, p ∈ dropOneW x ws ↔ p ∈ ws ∧ p.1 ≠ x)
  | [], _ => by simp [dropOneW]
  | q :: ws, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := dropOneW_nodup (x := x) ws hnd.2
    unfold dropOneW
    cases h : Nat.beq x q.1 with
    | true =>
      have hxq : x = q.1 := Nat.eq_of_beq_eq_true h
      subst hxq
      refine ⟨hnd.2, fun p => ?_⟩
      constructor
      · intro hp
        refine ⟨List.mem_cons_of_mem _ hp, fun heq => hnd.1 ?_⟩
        exact List.mem_map.mpr ⟨p, hp, heq⟩
      · rintro ⟨hp, hne⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact absurd rfl hne
        · exact hp
    | false =>
      have hxq : x ≠ q.1 := nbeq_false.mp h
      refine ⟨?_, fun p => ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => hnd.1 ?_, ih.1⟩
        obtain ⟨p, hp, hpq⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨p, dropOneW_sub ws p hp, hpq⟩
      · simp only [List.mem_cons, ih.2]
        constructor
        · rintro (rfl | ⟨hp, hne⟩)
          · exact ⟨Or.inl rfl, Ne.symm hxq⟩
          · exact ⟨Or.inr hp, hne⟩
        · rintro ⟨rfl | hp, hne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hp, hne⟩
theorem dropOneW_inv {ctx : Ctx} {x : Nat} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) :
    WsInv ctx (dropOneW x ws) := by
  have hd := dropOneW_nodup (x := x) ws hinv.2
  exact ⟨fun p hp => hinv.1 p ((hd.2 p).mp hp).1, hd.1⟩
theorem dropOneW_length {x : Nat} {ws : List (Nat × Nat)} (hnd : (ws.map Prod.fst).Nodup)
    (hx : ∃ p ∈ ws, p.1 = x) : (dropOneW x ws).length + 1 = ws.length := by
  induction ws with
  | nil => obtain ⟨_, hp, _⟩ := hx; cases hp
  | cons q ws ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold dropOneW
    cases h : Nat.beq x q.1 with
    | true => simp
    | false =>
      have hne : x ≠ q.1 := nbeq_false.mp h
      have hx' : ∃ p ∈ ws, p.1 = x := by
        obtain ⟨p, hp, hpx⟩ := hx
        rcases List.mem_cons.mp hp with rfl | hp
        · exact absurd hpx.symm hne
        · exact ⟨p, hp, hpx⟩
      simp only [List.length_cons]
      have := ih hnd.2 hx'
      omega
def OnceMoreInv (o m : Nat) (ws : List (Nat × Nat)) (mm : Nat) : Prop :=
  (∀ k, m.testBit k = true → o.testBit k = true) ∧
  (∀ k, o.testBit k = true → mm.testBit k = true) ∧
  (∀ k, o.testBit k = true ↔ ∃ p ∈ ws, p.2.testBit k = true) ∧
  (∀ k, (o.testBit k = true ∧ m.testBit k = false) ↔
    ∃ p ∈ ws, p.2.testBit k = true ∧ ∀ q ∈ ws, q.2.testBit k = true → q.1 = p.1)
def OnceMore3Inv (c1 c2 c3 : Nat) (ws : List (Nat × Nat)) (mm : Nat) : Prop :=
  (∀ k, c3.testBit k = true → c2.testBit k = true) ∧
  (∀ k, c2.testBit k = true → c1.testBit k = true) ∧
  (∀ k, c1.testBit k = true → mm.testBit k = true) ∧
  (∀ k, c1.testBit k = true ↔ ∃ p ∈ ws, p.2.testBit k = true) ∧
  (∀ k, c2.testBit k = true ↔ ∃ p ∈ ws, ∃ q ∈ ws, p.1 ≠ q.1 ∧ p.2.testBit k = true ∧ q.2.testBit k = true) ∧
  (∀ k, c3.testBit k = true ↔ ∃ p ∈ ws, ∃ q ∈ ws, ∃ u ∈ ws,
    p.1 ≠ q.1 ∧ p.1 ≠ u.1 ∧ q.1 ≠ u.1 ∧ p.2.testBit k = true ∧ q.2.testBit k = true ∧ u.2.testBit k = true)
theorem OnceMore3Inv.toOnceMore {c1 c2 c3 : Nat} {ws : List (Nat × Nat)} {mm : Nat}
    (h : OnceMore3Inv c1 c2 c3 ws mm) : OnceMoreInv c1 c2 ws mm := by
  obtain ⟨_, h21, h1m, h1, h2, _⟩ := h
  refine ⟨h21, h1m, h1, fun k => ?_⟩
  constructor
  · rintro ⟨hc1, hc2⟩
    obtain ⟨p, hp, hpk⟩ := (h1 k).mp hc1
    refine ⟨p, hp, hpk, fun q hq hqk => ?_⟩
    by_contra hne
    have := (h2 k).mpr ⟨p, hp, q, hq, Ne.symm hne, hpk, hqk⟩
    rw [hc2] at this; exact Bool.noConfusion this
  · rintro ⟨p, hp, hpk, huniq⟩
    refine ⟨(h1 k).mpr ⟨p, hp, hpk⟩, ?_⟩
    cases hc2 : c2.testBit k with
    | false => rfl
    | true =>
      obtain ⟨a, ha, b, hb, hab, hak, hbk⟩ := (h2 k).mp hc2
      exact False.elim (hab ((huniq a ha hak).trans (huniq b hb hbk).symm))
theorem onceMore3_nil (mm : Nat) : OnceMore3Inv 0 0 0 [] mm := by
  refine ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
    fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
theorem onceMore3_step {c1 c2 c3 w dw mm : Nat} {ws : List (Nat × Nat)}
    (hinv : OnceMore3Inv c1 c2 c3 ws mm)
    (hdw : ∀ k, dw.testBit k = true → mm.testBit k = true)
    (hfresh : ∀ q ∈ ws, q.1 ≠ w) :
    OnceMore3Inv (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw)) ((w, dw) :: ws) mm := by
  obtain ⟨h32, h21, h1m, h1, h2, h3⟩ := hinv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hk ⊢
    rcases hk with h3k | ⟨h2k, hdwk⟩
    · exact Or.inl (h32 k h3k)
    · exact Or.inr ⟨h21 k h2k, hdwk⟩
  · intro k hk
    simp only [nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hk ⊢
    rcases hk with h2k | ⟨h1k, _⟩
    · exact Or.inl (h21 k h2k)
    · exact Or.inl h1k
  · intro k hk
    simp only [nlor_eq, Nat.testBit_or, Bool.or_eq_true] at hk
    exact hk.elim (h1m k) (hdw k)
  · intro k
    simp only [nlor_eq, Nat.testBit_or, Bool.or_eq_true, h1 k, List.mem_cons, exists_eq_or_imp]
    exact or_comm
  · intro k
    simp only [nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (h2k | ⟨h1k, hdwk⟩)
      · obtain ⟨p, hp, q, hq, hne, hpk, hqk⟩ := (h2 k).mp h2k
        exact ⟨p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq, hne, hpk, hqk⟩
      · obtain ⟨p, hp, hpk⟩ := (h1 k).mp h1k
        exact ⟨(w, dw), List.mem_cons_self, p, List.mem_cons_of_mem _ hp, Ne.symm (hfresh p hp), hdwk, hpk⟩
    · rintro ⟨p, hp, q, hq, hne, hpk, hqk⟩
      rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd rfl hne
      · exact Or.inr ⟨(h1 k).mpr ⟨q, hq, hqk⟩, hpk⟩
      · exact Or.inr ⟨(h1 k).mpr ⟨p, hp, hpk⟩, hqk⟩
      · exact Or.inl ((h2 k).mpr ⟨p, hp, q, hq, hne, hpk, hqk⟩)
  · intro k
    simp only [nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (h3k | ⟨h2k, hdwk⟩)
      · obtain ⟨p, hp, q, hq, u, hu, h12, h13, h23, hpk, hqk, huk⟩ := (h3 k).mp h3k
        exact ⟨p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq, u, List.mem_cons_of_mem _ hu, h12, h13, h23, hpk, hqk, huk⟩
      · obtain ⟨p, hp, q, hq, hne, hpk, hqk⟩ := (h2 k).mp h2k
        exact ⟨(w, dw), List.mem_cons_self, p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq,
          Ne.symm (hfresh p hp), Ne.symm (hfresh q hq), hne, hdwk, hpk, hqk⟩
    · rintro ⟨p, hp, q, hq, u, hu, h12, h13, h23, hpk, hqk, huk⟩
      rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq <;> rcases List.mem_cons.mp hu with rfl | hu
      · exact absurd rfl h12
      · exact absurd rfl h12
      · exact absurd rfl h13
      · exact Or.inr ⟨(h2 k).mpr ⟨q, hq, u, hu, h23, hqk, huk⟩, hpk⟩
      · exact absurd rfl h23
      · exact Or.inr ⟨(h2 k).mpr ⟨p, hp, u, hu, h13, hpk, huk⟩, hqk⟩
      · exact Or.inr ⟨(h2 k).mpr ⟨p, hp, q, hq, h12, hpk, hqk⟩, huk⟩
      · exact Or.inl ((h3 k).mpr ⟨p, hp, q, hq, u, hu, h12, h13, h23, hpk, hqk, huk⟩)
theorem onceMore3All_go {ctx : Ctx} (c1 c2 c3 : Nat) (acc : List (Nat × Nat))
    (hacc : OnceMore3Inv c1 c2 c3 acc ctx.mm) :
    ∀ ws : List (Nat × Nat),
      (∀ p ∈ ws, p.2 = Nat.land (diffPairs p.1) ctx.mm) →
      (ws.map Prod.fst).Nodup →
      (∀ p ∈ ws, ∀ q ∈ acc, q.1 ≠ p.1) →
      let res := onceMore3All c1 c2 c3 ws
      OnceMore3Inv res.1 res.2.1 res.2.2 (ws ++ acc) ctx.mm
  | [], _, _, _ => by simpa [onceMore3All] using hacc
  | (w, dw) :: ws, hdw, hnd, hdisj => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hdw_sub : ∀ k, dw.testBit k = true → ctx.mm.testBit k = true := by
      intro k hk
      have heq : dw = Nat.land (diffPairs w) ctx.mm := hdw (w, dw) List.mem_cons_self
      rw [heq, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk
      exact hk.2
    have hstep := onceMore3_step hacc hdw_sub (fun q hq => hdisj (w, dw) List.mem_cons_self q hq)
    have hdisj' : ∀ p ∈ ws, ∀ q ∈ ((w, dw) :: acc), q.1 ≠ p.1 := by
      intro p hp q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · intro heq; exact hnd.1 (List.mem_map.mpr ⟨p, hp, heq.symm⟩)
      · exact hdisj p (List.mem_cons_of_mem _ hp) q hq
    have ih := onceMore3All_go (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw))
      ((w, dw) :: acc) hstep ws (fun p hp => hdw p (List.mem_cons_of_mem _ hp)) hnd.2 hdisj'
    dsimp only at ih ⊢
    unfold onceMore3All; dsimp only
    obtain ⟨h32, h21, h1m, h1, h2, h3⟩ := ih
    have hmem (q : Nat × Nat) : q ∈ ws ++ (w, dw) :: acc ↔ q ∈ (w, dw) :: ws ++ acc := by
      simp only [List.mem_append, List.mem_cons]; tauto
    refine ⟨h32, h21, h1m, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · rw [h1 k]; exact ⟨fun ⟨p, hp, h⟩ => ⟨p, (hmem p).mp hp, h⟩, fun ⟨p, hp, h⟩ => ⟨p, (hmem p).mpr hp, h⟩⟩
    · rw [h2 k]
      exact ⟨fun ⟨p, hp, q, hq, hne, hpk, hqk⟩ => ⟨p, (hmem p).mp hp, q, (hmem q).mp hq, hne, hpk, hqk⟩,
             fun ⟨p, hp, q, hq, hne, hpk, hqk⟩ => ⟨p, (hmem p).mpr hp, q, (hmem q).mpr hq, hne, hpk, hqk⟩⟩
    · rw [h3 k]
      exact ⟨fun ⟨p, hp, q, hq, u, hu, h12, h13, h23, hpk, hqk, huk⟩ =>
               ⟨p, (hmem p).mp hp, q, (hmem q).mp hq, u, (hmem u).mp hu, h12, h13, h23, hpk, hqk, huk⟩,
             fun ⟨p, hp, q, hq, u, hu, h12, h13, h23, hpk, hqk, huk⟩ =>
               ⟨p, (hmem p).mpr hp, q, (hmem q).mpr hq, u, (hmem u).mpr hu, h12, h13, h23, hpk, hqk, huk⟩⟩
theorem onceMore3All_spec {ctx : Ctx} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) :
    let res := onceMore3All 0 0 0 ws
    OnceMore3Inv res.1 res.2.1 res.2.2 ws ctx.mm := by
  simpa using onceMore3All_go 0 0 0 [] (onceMore3_nil ctx.mm) ws (fun p hp => (hinv.1 p hp).2) hinv.2 (by simp)
theorem r1_excluded {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {o m : Nat} (hom : OnceMoreInv o m ws ctx.mm)
    (hfail : Nat.beq (Nat.land o ctx.want) ctx.want = false) :
    ∀ k, Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
  intro k plan
  have hne : Nat.land o ctx.want ≠ ctx.want := nbeq_false.mp hfail
  have hwant_lt : ctx.want < 2 ^ 4096 := by
    rw [hs.want_eq, hs.needA_eq, hs.needB_eq]
    exact lor_lt_pow (land_lt_pow (diffPairs_lt hs.hg)) (land_lt_pow (diffPairs_lt hs.hh))
  have hex : ∃ b, b < 4096 ∧ ctx.want.testBit b = true ∧ o.testBit b = false := by
    by_contra hall; push_neg at hall
    apply hne; apply Nat.eq_of_testBit_eq; intro b
    rw [nland_eq, Nat.testBit_and]
    cases hw : ctx.want.testBit b with
    | false => simp
    | true =>
      have hblt : b < 4096 := by
        by_contra hge
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hwant_lt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))] at hw
        exact Bool.noConfusion hw
      have := hall b hblt hw
      cases ho : o.testBit b <;> simp_all
  obtain ⟨b, hb, hwb, hob⟩ := hex
  have hr : b / 64 < 64 := by omega
  have hc : b % 64 < 64 := Nat.mod_lt b (by decide)
  have hrc : b = 64 * (b / 64) + b % 64 := by omega
  have hhit : ∃ w ∈ ({toW r.g, toW r.h} : Finset Word), validChange w ⟨b / 64, hr⟩ ⟨b % 64, hc⟩ := by
    rw [hs.want_eq, hs.needA_eq, hs.needB_eq, hrc, nlor_eq, nland_eq, nland_eq,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, diffPairs_testBit hs.hg hr hc, diffPairs_testBit hs.hh hr hc,
      Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hwb
    rcases hwb with ⟨hgdiff, _⟩ | ⟨hhdiff, _⟩
    · refine ⟨toW r.g, by simp, ?_⟩
      simp only [validChange, changeAt, toW_getLsbD hr, toW_getLsbD hc]
      exact bne_iff_ne.mp hgdiff
    · refine ⟨toW r.h, by simp, ?_⟩
      simp only [validChange, changeAt, toW_getLsbD hr, toW_getLsbD hc]
      exact bne_iff_ne.mp hhdiff
  obtain ⟨w, hw, hchg⟩ := backwardRise plan hhit
  obtain ⟨p, hp, rfl⟩ := (mem_toWSet_iff hinv).mp hw
  have hmb : ctx.mm.testBit b = true := by
    rw [hs.want_eq, hs.needA_eq, hs.needB_eq, nlor_eq, nland_eq, nland_eq,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hwb
    exact hwb.elim And.right And.right
  have hp2 : p.2.testBit b = true := by
    rw [(hinv.1 p hp).2, hrc, nland_eq, Nat.testBit_and, diffPairs_testBit (hinv.1 p hp).1 hr hc,
      ← hrc, hmb, Bool.and_true]
    simp only [validChange, changeAt, toW_getLsbD hr, toW_getLsbD hc] at hchg
    exact bne_iff_ne.mpr hchg
  have ho1 := (hom.2.2.1 b).mpr ⟨p, hp, hp2⟩
  rw [hob] at ho1; exact Bool.noConfusion ho1
theorem single_uniqueAt {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {o m : Nat} (hom : OnceMoreInv o m ws ctx.mm)
    {p : Nat × Nat} (hp : p ∈ ws)
    (hA : Nat.beq (Nat.land (Nat.land (Nat.sub o m) ctx.needA) p.2) 0 = false)
    (hB : Nat.beq (Nat.land (Nat.land (Nat.sub o m) ctx.needB) p.2) 0 = false) :
    uniqueAt (toWSet ws) (toW p.1) (toW r.g) ∧ uniqueAt (toWSet ws) (toW p.1) (toW r.h) := by
  have hsub : ∀ k, m.testBit k = true → o.testBit k = true := hom.1
  have mk (tgt need : Nat) (htgt : tgt < 2 ^ 64) (hneed : need = Nat.land (diffPairs tgt) ctx.mm)
      (hnz : Nat.beq (Nat.land (Nat.land (Nat.sub o m) need) p.2) 0 = false) :
      uniqueAt (toWSet ws) (toW p.1) (toW tgt) := by
    have hne : Nat.land (Nat.land (Nat.sub o m) need) p.2 ≠ 0 := nbeq_false.mp hnz
    have hlt : Nat.land (Nat.land (Nat.sub o m) need) p.2 < 2 ^ 4096 := by
      have hp2lt : p.2 < 2 ^ 4096 := by rw [(hinv.1 p hp).2]; exact land_lt_pow (diffPairs_lt (hinv.1 p hp).1)
      have hle : Nat.land (Nat.land (Nat.sub o m) need) p.2 ≤ p.2 := by simpa [nland_eq] using Nat.and_le_right
      omega
    obtain ⟨b, hb, hbit⟩ := exists_bit_of_ne_zero hlt hne
    have hr : b / 64 < 64 := by omega
    have hc : b % 64 < 64 := Nat.mod_lt b (by decide)
    have hrc : b = 64 * (b / 64) + b % 64 := by omega
    rw [nland_eq, nland_eq, Nat.testBit_and, Nat.testBit_and, testBit_sub_of_sub hsub,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbit
    obtain ⟨⟨⟨hob, hmb⟩, hnb⟩, hp2b⟩ := hbit
    obtain ⟨q, hq, hqb, huniq⟩ := (hom.2.2.2 b).mp ⟨hob, hmb⟩
    have hqp : p.1 = q.1 := huniq p hp hp2b
    rw [hneed, hrc, nland_eq, Nat.testBit_and, diffPairs_testBit htgt hr hc, Bool.and_eq_true] at hnb
    refine ⟨⟨b / 64, hr⟩, ⟨b % 64, hc⟩, ?_, ?_⟩
    · simp only [validChange, changeAt, toW_getLsbD hr, toW_getLsbD hc]
      exact bne_iff_ne.mp hnb.1
    · intro z hz hchg
      obtain ⟨s, hs_mem, rfl⟩ := (mem_toWSet_iff hinv).mp hz
      have hs2 : s.2.testBit b = true := by
        rw [(hinv.1 s hs_mem).2, hrc, nland_eq, Nat.testBit_and,
          diffPairs_testBit (hinv.1 s hs_mem).1 hr hc, hnb.2, Bool.and_true]
        simp only [validChange, changeAt, toW_getLsbD hr, toW_getLsbD hc] at hchg
        exact bne_iff_ne.mpr hchg
      have hsq : s.1 = q.1 := huniq s hs_mem hs2
      rw [hsq, ← hqp]
  exact ⟨mk r.g ctx.needA hs.hg hs.needA_eq hA, mk r.h ctx.needB hs.hh hs.needB_eq hB⟩
theorem anySingle_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {o m : Nat} (hom : OnceMoreInv o m ws ctx.mm) :
    ∀ sub : List (Nat × Nat), (∀ p ∈ sub, p ∈ ws) →
      anySingle (Nat.land (Nat.sub o m) ctx.needA) (Nat.land (Nat.sub o m) ctx.needB) sub = true →
      ∃ p ∈ ws, uniqueAt (toWSet ws) (toW p.1) (toW r.g) ∧ uniqueAt (toWSet ws) (toW p.1) (toW r.h)
  | [], _, h => by simp [anySingle] at h
  | (w, dw) :: rest, hsub, h => by
    unfold anySingle at h
    cases hA : Nat.beq (Nat.land (Nat.land (Nat.sub o m) ctx.needA) dw) 0 with
    | true =>
      simp only [hA] at h
      exact anySingle_sound hs hinv hom rest (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) h
    | false =>
      simp only [hA] at h
      cases hB : Nat.beq (Nat.land (Nat.land (Nat.sub o m) ctx.needB) dw) 0 with
      | true =>
        simp only [hB] at h
        exact anySingle_sound hs hinv hom rest (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) h
      | false =>
        have hmem := hsub (w, dw) List.mem_cons_self
        exact ⟨(w, dw), hmem, single_uniqueAt hs hinv hom hmem hA hB⟩
def eqPairVal (baseEq u1 u2 dx dy : Nat) : Nat :=
  Nat.lor (Nat.lor baseEq (Nat.land u1 dx)) (Nat.land (Nat.lor u1 (Nat.land u2 dx)) dy)
theorem eqPairVal_symm (baseEq u1 u2 dx dy : Nat) :
    eqPairVal baseEq u1 u2 dx dy = eqPairVal baseEq u1 u2 dy dx := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [eqPairVal, nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and]
  cases baseEq.testBit k <;> cases u1.testBit k <;> cases u2.testBit k <;> cases dx.testBit k <;> cases dy.testBit k <;> rfl
theorem nodup_fst_eq {ws : List (Nat × Nat)} (hnd : (ws.map Prod.fst).Nodup)
    {p q : Nat × Nat} (hp : p ∈ ws) (hq : q ∈ ws) (heq : p.1 = q.1) : p = q := by
  induction ws with
  | nil => cases hp
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hpr
    · rcases List.mem_cons.mp hq with rfl | hqr
      · rfl
      · exact absurd (List.mem_map.mpr ⟨q, hqr, heq.symm⟩) hnd.1
    · rcases List.mem_cons.mp hq with rfl | hqr
      · exact absurd (List.mem_map.mpr ⟨p, hpr, heq⟩) hnd.1
      · exact ih hnd.2 hpr hqr
theorem eqPairVal_bit {c1 c2 c3 : Nat} {ws : List (Nat × Nat)} {mm : Nat}
    (hnd : (ws.map Prod.fst).Nodup) (h3 : OnceMore3Inv c1 c2 c3 ws mm)
    {px py : Nat × Nat} (hpx : px ∈ ws) (hpy : py ∈ ws) (hne : px.1 ≠ py.1) (k : Nat) :
    (eqPairVal (Nat.sub mm c1) (Nat.sub c1 c2) (Nat.sub c2 c3) px.2 py.2).testBit k = true ↔
      mm.testBit k = true ∧ ∀ u ∈ ws, u.1 ≠ px.1 → u.1 ≠ py.1 → u.2.testBit k = false := by
  obtain ⟨h32, h21, h1m, h1, h2, h3c⟩ := h3
  simp only [eqPairVal, nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and,
    testBit_sub_of_sub h1m, testBit_sub_of_sub h21, testBit_sub_of_sub h32,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ((⟨hmk, hc1⟩ | ⟨⟨hc1, hc2⟩, hdx⟩) | ⟨⟨hc1, hc2⟩ | ⟨⟨hc2, hc3⟩, hdx⟩, hdy⟩)
    · refine ⟨hmk, fun u hu _ _ => ?_⟩
      cases huk : u.2.testBit k with
      | false => rfl
      | true => have := (h1 k).mpr ⟨u, hu, huk⟩; rw [hc1] at this; exact Bool.noConfusion this
    · refine ⟨h1m k hc1, fun u hu hux _ => ?_⟩
      cases huk : u.2.testBit k with
      | false => rfl
      | true => have := (h2 k).mpr ⟨px, hpx, u, hu, Ne.symm hux, hdx, huk⟩; rw [hc2] at this; exact Bool.noConfusion this
    · refine ⟨h1m k hc1, fun u hu _ huy => ?_⟩
      cases huk : u.2.testBit k with
      | false => rfl
      | true => have := (h2 k).mpr ⟨py, hpy, u, hu, Ne.symm huy, hdy, huk⟩; rw [hc2] at this; exact Bool.noConfusion this
    · refine ⟨h1m k (h21 k hc2), fun u hu hux huy => ?_⟩
      cases huk : u.2.testBit k with
      | false => rfl
      | true =>
        have := (h3c k).mpr ⟨px, hpx, py, hpy, u, hu, hne, Ne.symm hux, Ne.symm huy, hdx, hdy, huk⟩
        rw [hc3] at this; exact Bool.noConfusion this
  · rintro ⟨hmk, hzero⟩
    cases hc1 : c1.testBit k with
    | false => exact Or.inl (Or.inl ⟨hmk, rfl⟩)
    | true =>
      cases hc2 : c2.testBit k with
      | false =>
        obtain ⟨p, hp, hpk⟩ := (h1 k).mp hc1
        by_cases hpx1 : p.1 = px.1
        · have heq := nodup_fst_eq hnd hp hpx hpx1; subst heq
          exact Or.inl (Or.inr ⟨⟨rfl, rfl⟩, hpk⟩)
        · by_cases hpy1 : p.1 = py.1
          · have heq := nodup_fst_eq hnd hp hpy hpy1; subst heq
            exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hpk⟩
          · rw [hzero p hp hpx1 hpy1] at hpk; exact Bool.noConfusion hpk
      | true =>
        obtain ⟨p, hp, q, hq, hpq, hpk, hqk⟩ := (h2 k).mp hc2
        have hpx_or_py (u : Nat × Nat) (hu : u ∈ ws) (huk : u.2.testBit k = true) : u = px ∨ u = py := by
          by_cases h1x : u.1 = px.1
          · exact Or.inl (nodup_fst_eq hnd hu hpx h1x)
          · by_cases h1y : u.1 = py.1
            · exact Or.inr (nodup_fst_eq hnd hu hpy h1y)
            · rw [hzero u hu h1x h1y] at huk; exact Bool.noConfusion huk
        have hdx : px.2.testBit k = true := by
          rcases hpx_or_py p hp hpk with rfl | rfl
          · exact hpk
          · rcases hpx_or_py q hq hqk with rfl | rfl
            · exact hqk
            · exact absurd rfl hpq
        have hdy : py.2.testBit k = true := by
          rcases hpx_or_py p hp hpk with rfl | rfl
          · rcases hpx_or_py q hq hqk with rfl | rfl
            · exact absurd rfl hpq
            · exact hqk
          · exact hpk
        have hc3 : c3.testBit k = false := by
          cases hc3' : c3.testBit k with
          | false => rfl
          | true =>
            obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hak, hbk, hck⟩ := (h3c k).mp hc3'
            rcases hpx_or_py a ha hak with rfl | rfl <;>
            rcases hpx_or_py b hb hbk with rfl | rfl <;>
            rcases hpx_or_py c hc hck with rfl | rfl <;>
            first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
        exact Or.inr ⟨Or.inr ⟨⟨rfl, hc3⟩, hdx⟩, hdy⟩
theorem lt_pow_of_testBit_sub {a m n : Nat} (hm : m < 2 ^ n) (hsub : ∀ k, a.testBit k = true → m.testBit k = true) :
    a < 2 ^ n := by
  have heq : Nat.land a m = a := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [nland_eq, Nat.testBit_and]
    cases ha : a.testBit k with
    | false => simp
    | true => rw [hsub k ha]; simp
  have hle : a ≤ m := by rw [← heq]; simpa [nland_eq] using Nat.and_le_right
  omega
theorem eqPair_tripleAt {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws)
    {c1 c2 c3 : Nat} (h3 : OnceMore3Inv c1 c2 c3 ws ctx.mm)
    {px py : Nat × Nat} (hpx : px ∈ ws) (hpy : py ∈ ws) (hne : px.1 ≠ py.1)
    (hok : matrixTriple ctx (eqPairVal (Nat.sub ctx.mm c1) (Nat.sub c1 c2) (Nat.sub c2 c3) px.2 py.2) = true) :
    tripleAt {toW r.g, toW r.h} (toWSet ws) (toW px.1) (toW py.1) := by
  let eq := eqPairVal (Nat.sub ctx.mm c1) (Nat.sub c1 c2) (Nat.sub c2 c3) px.2 py.2
  have hmm_lt : ctx.mm < 2 ^ 4096 := hs.mm_eq ▸ mm_lt hs.hm
  have heq_lt : eq < 2 ^ 4096 := lt_pow_of_testBit_sub hmm_lt (fun k hk => ((eqPairVal_bit hinv.2 h3 hpx hpy hne k).mp hk).1)
  obtain ⟨row, i, j, l, hi, hj, hl, hij, hjl, hil⟩ := matrixTriple_witness hs heq_lt hok
  have hconst (u : Fin 64) (hu : eq.testBit (64 * row.val + u.val) = true) :
      ∀ p ∈ ws, p.1 ≠ px.1 → p.1 ≠ py.1 → p.1.testBit row.val = p.1.testBit u.val := by
    obtain ⟨hmk, hzero⟩ := (eqPairVal_bit hinv.2 h3 hpx hpy hne (64 * row.val + u.val)).mp hu
    intro p hp hpx' hpy'
    have hfalse := hzero p hp hpx' hpy'
    rw [(hinv.1 p hp).2, nland_eq, Nat.testBit_and, diffPairs_testBit (hinv.1 p hp).1 row.isLt u.isLt,
      hmk, Bool.and_true] at hfalse
    simpa using hfalse
  have mkRoute (u v : Fin 64)
      (hu : eq.testBit (64 * row.val + u.val) = true)
      (hv : eq.testBit (64 * row.val + v.val) = true)
      (hdiff : r.g.testBit u.val ≠ r.g.testBit v.val ∨ r.h.testBit u.val ≠ r.h.testBit v.val) :
      routed {toW r.g, toW r.h} (toWSet ws) (toW px.1) (toW py.1) u v := by
    constructor
    · rcases hdiff with hdg | hdh
      · refine ⟨toW r.g, by simp, ?_⟩
        simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt]; exact hdg
      · refine ⟨toW r.h, by simp, ?_⟩
        simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt]; exact hdh
    · intro z hz hchg
      obtain ⟨p, hp, rfl⟩ := (mem_toWSet_iff hinv).mp hz
      by_cases hpx' : p.1 = px.1
      · left; rw [hpx']
      · by_cases hpy' : p.1 = py.1
        · right; rw [hpy']
        · exfalso
          simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt] at hchg
          exact hchg ((hconst u hu p hp hpx' hpy').symm.trans (hconst v hv p hp hpx' hpy'))
  exact ⟨i, j, l, mkRoute i j hi hj hij, mkRoute j l hj hl hjl, mkRoute i l hi hl hil⟩
theorem collectSings_spec {uA uB : Nat} :
    ∀ (ws acc : List (Nat × Nat)) (cnt : Nat),
      (∀ p ∈ acc, Nat.beq (Nat.land uA p.2) 0 = false ∧ Nat.beq (Nat.land uB p.2) 0 = false) →
      acc.length = cnt →
      let res := collectSings uA uB ws acc cnt
      res.1.length = res.2 ∧
      (∀ p ∈ res.1, p ∈ ws ∨ p ∈ acc) ∧
      (∀ p ∈ res.1, Nat.beq (Nat.land uA p.2) 0 = false ∧ Nat.beq (Nat.land uB p.2) 0 = false) ∧
      (((ws ++ acc).map Prod.fst).Nodup → (res.1.map Prod.fst).Nodup)
  | [], acc, cnt, hok, hlen => by
    unfold collectSings
    exact ⟨hlen, fun _ h => Or.inr h, hok, fun h => by simpa using h⟩
  | p :: ws, acc, cnt, hok, hlen => by
    unfold collectSings; dsimp only
    cases hA : Nat.beq (Nat.land uA p.2) 0 with
    | true =>
      obtain ⟨h1, h2, h3, h4⟩ := collectSings_spec ws acc cnt hok hlen
      refine ⟨h1, fun q hq => (h2 q hq).elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr, h3, fun hnd => h4 ?_⟩
      simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd; exact hnd.2
    | false =>
      cases hB : Nat.beq (Nat.land uB p.2) 0 with
      | true =>
        obtain ⟨h1, h2, h3, h4⟩ := collectSings_spec ws acc cnt hok hlen
        refine ⟨h1, fun q hq => (h2 q hq).elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr, h3, fun hnd => h4 ?_⟩
        simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd; exact hnd.2
      | false =>
        have hok' : ∀ q ∈ p :: acc, Nat.beq (Nat.land uA q.2) 0 = false ∧ Nat.beq (Nat.land uB q.2) 0 = false := by
          intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact ⟨hA, hB⟩; exact hok q hq
        obtain ⟨h1, h2, h3, h4⟩ := collectSings_spec ws (p :: acc) (Nat.add cnt 1) hok' (by simp [hlen])
        refine ⟨h1, fun q hq => ?_, h3, fun hnd => h4 ?_⟩
        · rcases h2 q hq with hq | hq
          · exact Or.inl (List.mem_cons_of_mem _ hq)
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact Or.inl List.mem_cons_self
            · exact Or.inr hq
        · have hp : ((ws ++ p :: acc).map Prod.fst).Perm ((p :: ws ++ acc).map Prod.fst) := by
            simp only [List.map_append, List.map_cons]; exact List.perm_middle
          exact hp.nodup_iff.mpr hnd
theorem anyPairWithC_sound {ctx : Ctx} {eqX maskX : Nat} :
    ∀ ys : List (Nat × Nat), anyPairWithC ctx eqX maskX ys = true →
      ∃ py ∈ ys, matrixTriple ctx (Nat.lor eqX (Nat.land maskX py.2)) = true
  | [], h => by simp [anyPairWithC] at h
  | (y, dy) :: ys, h => by
    unfold anyPairWithC at h
    cases hm : matrixTriple ctx (Nat.lor eqX (Nat.land maskX dy)) with
    | true => exact ⟨(y, dy), List.mem_cons_self, hm⟩
    | false =>
      simp only [hm] at h
      obtain ⟨q, hq, hok⟩ := anyPairWithC_sound ys h
      exact ⟨q, List.mem_cons_of_mem _ hq, hok⟩
theorem anyPairEdgeC_sound {ctx : Ctx} {baseEq u1 u2 : Nat} :
    ∀ cands : List (Nat × Nat), (cands.map Prod.fst).Nodup →
      anyPairEdgeC ctx baseEq u1 u2 cands = true →
      ∃ px ∈ cands, ∃ py ∈ cands, px.1 ≠ py.1 ∧ matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true
  | [], _, h => by simp [anyPairEdgeC] at h
  | (x, dx) :: rest, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold anyPairEdgeC at h; dsimp only at h
    cases hm : anyPairWithC ctx (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx)) rest with
    | true =>
      obtain ⟨py, hy, hok⟩ := anyPairWithC_sound rest hm
      have hne : x ≠ py.1 := fun eq => hnd.1 (List.mem_map.mpr ⟨py, hy, eq.symm⟩)
      exact ⟨(x, dx), List.mem_cons_self, py, List.mem_cons_of_mem _ hy, hne, hok⟩
    | false =>
      rw [hm] at h; dsimp only at h
      obtain ⟨a, ha, b, hb, hne, hok⟩ := anyPairEdgeC_sound rest hnd.2 h
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hne, hok⟩
theorem sp2ThirdC_sound {ctx : Ctx} {eqX maskX eqY maskY : Nat} :
    ∀ zs : List (Nat × Nat), sp2ThirdC ctx eqX maskX eqY maskY zs = true →
      ∃ pz ∈ zs, matrixTriple ctx (Nat.lor eqX (Nat.land maskX pz.2)) = true ∧
        matrixTriple ctx (Nat.lor eqY (Nat.land maskY pz.2)) = true
  | [], h => by simp [sp2ThirdC] at h
  | (z, dz) :: zs, h => by
    unfold sp2ThirdC at h
    cases hxz : matrixTriple ctx (Nat.lor eqX (Nat.land maskX dz)) with
    | false =>
      rw [hxz] at h; dsimp only at h
      obtain ⟨q, hq, h1, h2⟩ := sp2ThirdC_sound zs h
      exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩
    | true =>
      rw [hxz] at h; dsimp only at h
      cases hyz : matrixTriple ctx (Nat.lor eqY (Nat.land maskY dz)) with
      | true => exact ⟨(z, dz), List.mem_cons_self, hxz, hyz⟩
      | false =>
        rw [hyz] at h; dsimp only at h
        obtain ⟨q, hq, h1, h2⟩ := sp2ThirdC_sound zs h
        exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩
theorem sp2SecondC_sound {ctx : Ctx} {baseEq u1 u2 dx : Nat} :
    ∀ ys : List (Nat × Nat), (ys.map Prod.fst).Nodup →
      sp2SecondC ctx baseEq u1 u2 (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx)) ys = true →
      ∃ py ∈ ys, ∃ pz ∈ ys, py.1 ≠ pz.1 ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 dx py.2) = true ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 dx pz.2) = true ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 py.2 pz.2) = true
  | [], _, h => by simp [sp2SecondC] at h
  | (y, dy) :: ys, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold sp2SecondC at h; dsimp only at h
    cases hxy : matrixTriple ctx (Nat.lor (Nat.lor baseEq (Nat.land u1 dx)) (Nat.land (Nat.lor u1 (Nat.land u2 dx)) dy)) with
    | false =>
      rw [hxy] at h; dsimp only at h
      obtain ⟨b, hb, c, hc, hbc, h1, h2, h3⟩ := sp2SecondC_sound ys hnd.2 h
      exact ⟨b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, hbc, h1, h2, h3⟩
    | true =>
      rw [hxy] at h; dsimp only at h
      cases h3rd : sp2ThirdC ctx (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx))
          (Nat.lor baseEq (Nat.land u1 dy)) (Nat.lor u1 (Nat.land u2 dy)) ys with
      | true =>
        obtain ⟨pz, hzs, hxz, hyz⟩ := sp2ThirdC_sound ys h3rd
        have hne : y ≠ pz.1 := fun eq => hnd.1 (List.mem_map.mpr ⟨pz, hzs, eq.symm⟩)
        exact ⟨(y, dy), List.mem_cons_self, pz, List.mem_cons_of_mem _ hzs, hne, hxy, hxz, hyz⟩
      | false =>
        rw [h3rd] at h; dsimp only at h
        obtain ⟨b, hb, c, hc, hbc, h1, h2, h3⟩ := sp2SecondC_sound ys hnd.2 h
        exact ⟨b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, hbc, h1, h2, h3⟩
theorem sp2FirstC_sound {ctx : Ctx} {baseEq u1 u2 : Nat} :
    ∀ cands : List (Nat × Nat), (cands.map Prod.fst).Nodup →
      sp2FirstC ctx baseEq u1 u2 cands = true →
      ∃ px ∈ cands, ∃ py ∈ cands, ∃ pz ∈ cands,
        px.1 ≠ py.1 ∧ px.1 ≠ pz.1 ∧ py.1 ≠ pz.1 ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 pz.2) = true ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 py.2 pz.2) = true
  | [], _, h => by simp [sp2FirstC] at h
  | (x, dx) :: rest, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold sp2FirstC at h; dsimp only at h
    cases hsec : sp2SecondC ctx baseEq u1 u2 (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx)) rest with
    | true =>
      obtain ⟨py, hpy, pz, hpz, hyz, hxy, hxz, hyz_mt⟩ := sp2SecondC_sound rest hnd.2 hsec
      have hxy_ne : x ≠ py.1 := fun eq => hnd.1 (List.mem_map.mpr ⟨py, hpy, eq.symm⟩)
      have hxz_ne : x ≠ pz.1 := fun eq => hnd.1 (List.mem_map.mpr ⟨pz, hpz, eq.symm⟩)
      exact ⟨(x, dx), List.mem_cons_self, py, List.mem_cons_of_mem _ hpy, pz, List.mem_cons_of_mem _ hpz,
        hxy_ne, hxz_ne, hyz, hxy, hxz, hyz_mt⟩
    | false =>
      rw [hsec] at h; dsimp only at h
      obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3, m1, m2, m3⟩ := sp2FirstC_sound rest hnd.2 h
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, h1, h2, h3, m1, m2, m3⟩
theorem allPairsWithC_sound {ctx : Ctx} {eqX maskX : Nat} :
    ∀ ys : List (Nat × Nat), allPairsWithC ctx eqX maskX ys = true →
      ∀ py ∈ ys, matrixTriple ctx (Nat.lor eqX (Nat.land maskX py.2)) = true
  | [], _, _, h => by cases h
  | (y, dy) :: ys, h, q, hq => by
    unfold allPairsWithC at h
    cases hm : matrixTriple ctx (Nat.lor eqX (Nat.land maskX dy)) with
    | false => rw [hm] at h; exact Bool.noConfusion h
    | true =>
      rw [hm] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hm
      · exact allPairsWithC_sound ys h q hq
theorem isFullCliqueC_sound {ctx : Ctx} {baseEq u1 u2 : Nat} :
    ∀ cands : List (Nat × Nat), (cands.map Prod.fst).Nodup →
      isFullCliqueC ctx baseEq u1 u2 cands = true →
      ∀ px ∈ cands, ∀ py ∈ cands, px.1 ≠ py.1 → matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true
  | [], _, _, _, hx, _, _, _ => by cases hx
  | (x, dx) :: rest, hnd, h, a, ha, b, hb, hne => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold isFullCliqueC at h; dsimp only at h
    cases hm : allPairsWithC ctx (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx)) rest with
    | false => rw [hm] at h; exact Bool.noConfusion h
    | true =>
      rw [hm] at h; dsimp only at h
      rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hne
      · exact allPairsWithC_sound rest hm b hb
      · rw [eqPairVal_symm]; exact allPairsWithC_sound rest hm a ha
      · exact isFullCliqueC_sound rest hnd.2 h a ha b hb hne
theorem filterFFC_sound {ctx : Ctx} {baseEq u1 u2 dx : Nat} :
    ∀ (miss : Nat) (ys acc : List (Nat × Nat)) (acnt : Nat) (nbrs : List (Nat × Nat)) (ncnt : Nat),
      (∀ p ∈ acc, matrixTriple ctx (eqPairVal baseEq u1 u2 dx p.2) = true) →
      acc.length = acnt →
      filterFFC ctx (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx)) miss ys acc acnt = some (nbrs, ncnt) →
      nbrs.length = ncnt ∧
      (∀ p ∈ nbrs, p ∈ ys ∨ p ∈ acc) ∧
      (∀ p ∈ nbrs, matrixTriple ctx (eqPairVal baseEq u1 u2 dx p.2) = true) ∧
      (((ys ++ acc).map Prod.fst).Nodup → (nbrs.map Prod.fst).Nodup)
  | _, [], acc, acnt, nbrs, ncnt, hacc, halen, h => by
    simp only [filterFFC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨halen, fun _ hp => Or.inr hp, hacc, fun hnd => by simpa using hnd⟩
  | miss, p :: ys, acc, acnt, nbrs, ncnt, hacc, halen, h => by
    unfold filterFFC at h
    cases hm : matrixTriple ctx (Nat.lor (Nat.lor baseEq (Nat.land u1 dx)) (Nat.land (Nat.lor u1 (Nat.land u2 dx)) p.2)) with
    | true =>
      simp only [hm] at h
      have hacc' : ∀ q ∈ p :: acc, matrixTriple ctx (eqPairVal baseEq u1 u2 dx q.2) = true := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact hm; exact hacc q hq
      obtain ⟨h1, h2, h3, h4⟩ := filterFFC_sound miss ys (p :: acc) (Nat.add acnt 1) nbrs ncnt hacc' (by simp [halen]) h
      refine ⟨h1, fun q hq => by rcases h2 q hq with hq | hq; exact Or.inl (List.mem_cons_of_mem _ hq); rcases List.mem_cons.mp hq with rfl | hq; exact Or.inl List.mem_cons_self; exact Or.inr hq, h3, fun hnd => h4 ?_⟩
      have hp : ((ys ++ p :: acc).map Prod.fst).Perm ((p :: ys ++ acc).map Prod.fst) := by
        simp only [List.map_append, List.map_cons]; exact List.perm_middle
      exact hp.nodup_iff.mpr hnd
    | false =>
      simp only [hm] at h
      cases miss with
      | zero => simp at h
      | succ m' =>
        obtain ⟨h1, h2, h3, h4⟩ := filterFFC_sound m' ys acc acnt nbrs ncnt hacc halen h
        refine ⟨h1, fun q hq => by rcases h2 q hq with hq | hq; exact Or.inl (List.mem_cons_of_mem _ hq); exact Or.inr hq, h3, fun hnd => h4 ?_⟩
        simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd; exact hnd.2
theorem cliqueLoopFFC_sound {ctx : Ctx} {baseEq u1 u2 k : Nat}
    {sub : Nat → List (Nat × Nat) → Bool}
    (hsub : ∀ cnt cands, cands.length = cnt → (cands.map Prod.fst).Nodup →
      sub cnt cands = true →
      ∃ F : List (Nat × Nat), F.length = k ∧ (F.map Prod.fst).Nodup ∧ (∀ p ∈ F, p ∈ cands) ∧
        ∀ px ∈ F, ∀ py ∈ F, px.1 ≠ py.1 → matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true) :
    ∀ (miss : Nat) (cands : List (Nat × Nat)),
      cands.length = k + 1 + miss →
      (cands.map Prod.fst).Nodup →
      cliqueLoopFFC ctx baseEq u1 u2 k sub miss cands = true →
      ∃ F : List (Nat × Nat), F.length = k + 1 ∧ (F.map Prod.fst).Nodup ∧ (∀ p ∈ F, p ∈ cands) ∧
        ∀ px ∈ F, ∀ py ∈ F, px.1 ≠ py.1 → matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true
  | _, [], _, _, h => by simp [cliqueLoopFFC] at h
  | miss, p :: rest, hlen, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold cliqueLoopFFC at h
    cases miss with
    | zero =>
      have hfull := isFullCliqueC_sound (p :: rest) (by simp [hnd.1, hnd.2]) h
      exact ⟨p :: rest, by simpa using hlen, by simp [hnd.1, hnd.2], fun _ hq => hq, hfull⟩
    | succ m' =>
      dsimp only at h
      cases hf : filterFFC ctx (Nat.lor baseEq (Nat.land u1 p.2)) (Nat.lor u1 (Nat.land u2 p.2)) (m' + 1) rest [] 0 with
      | none =>
        rw [hf] at h; dsimp only at h
        obtain ⟨F, hFl, hFnd, hFm, hFtri⟩ :=
          cliqueLoopFFC_sound hsub m' rest (by simp at hlen; omega) hnd.2 h
        exact ⟨F, hFl, hFnd, fun q hq => List.mem_cons_of_mem _ (hFm q hq), hFtri⟩
      | some res =>
        obtain ⟨nbrs, ncnt⟩ := res
        rw [hf] at h; dsimp only at h
        cases hs1 : sub ncnt nbrs with
        | true =>
          obtain ⟨hnlen, hnmem, hntri, hnnd⟩ := filterFFC_sound (dx := p.2) (m' + 1) rest [] 0 nbrs ncnt (by simp) rfl hf
          have hnd_nbrs : (nbrs.map Prod.fst).Nodup := hnnd (by simpa using hnd.2)
          obtain ⟨F, hFl, hFnd, hFm, hFtri⟩ := hsub ncnt nbrs hnlen hnd_nbrs hs1
          have hxnot : p.1 ∉ F.map Prod.fst := by
            intro hxin
            obtain ⟨q, hq, hqx⟩ := List.mem_map.mp hxin
            have hqr : q ∈ rest := (hnmem q (hFm q hq)).resolve_right (by simp)
            exact hnd.1 (List.mem_map.mpr ⟨q, hqr, hqx⟩)
          refine ⟨p :: F, by simp [hFl], by simp [hxnot, hFnd], ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ ((hnmem q (hFm q hq)).resolve_right (by simp))
          · intro a ha b hb hne
            rcases List.mem_cons.mp ha with rfl | ha'
            · rcases List.mem_cons.mp hb with rfl | hb'
              · exact absurd rfl hne
              · exact hntri b (hFm b hb')
            · rcases List.mem_cons.mp hb with rfl | hb'
              · rw [eqPairVal_symm]; exact hntri a (hFm a ha')
              · exact hFtri a ha' b hb' hne
        | false =>
          rw [hs1] at h; dsimp only at h
          obtain ⟨F, hFl, hFnd, hFm, hFtri⟩ :=
            cliqueLoopFFC_sound hsub m' rest (by simp at hlen; omega) hnd.2 h
          exact ⟨F, hFl, hFnd, fun q hq => List.mem_cons_of_mem _ (hFm q hq), hFtri⟩
theorem hasCliqueFFC_sound {ctx : Ctx} {baseEq u1 u2 : Nat} :
    ∀ (need cnt : Nat) (cands : List (Nat × Nat)),
      cands.length = cnt → (cands.map Prod.fst).Nodup →
      hasCliqueFFC ctx baseEq u1 u2 need cnt cands = true →
      ∃ F : List (Nat × Nat), F.length = need ∧ (F.map Prod.fst).Nodup ∧ (∀ p ∈ F, p ∈ cands) ∧
        ∀ px ∈ F, ∀ py ∈ F, px.1 ≠ py.1 → matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true
  | 0, _, _, _, _, _ => ⟨[], rfl, List.nodup_nil, by simp, by simp⟩
  | 1, cnt, cands, hlen, _, h => by
    unfold hasCliqueFFC at h
    cases cands with
    | nil => simp at hlen; subst hlen; simp at h
    | cons p rest =>
      exact ⟨[p], rfl, List.nodup_singleton _, fun q hq => by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self,
        fun a ha b hb hne => absurd (congrArg Prod.fst ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)) hne⟩
  | 2, _, cands, _, hnd, h => by
    unfold hasCliqueFFC at h
    obtain ⟨px, hx, py, hy, hne, hok⟩ := anyPairEdgeC_sound cands hnd h
    refine ⟨[px, py], rfl, by simp [hne], ?_, ?_⟩
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact hx; exact hy
    · intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hok
      · rw [eqPairVal_symm]; exact hok
      · exact absurd rfl hab
  | 3, _, cands, _, hnd, h => by
    unfold hasCliqueFFC at h
    obtain ⟨px, hx, py, hy, pz, hz, hxy, hxz, hyz, mxy, mxz, myz⟩ := sp2FirstC_sound cands hnd h
    refine ⟨[px, py, pz], rfl, by simp [hxy, hxz, hyz], ?_, ?_⟩
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl; exact hx; exact hy; exact hz
    · intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact mxy
      · exact mxz
      · rw [eqPairVal_symm]; exact mxy
      · exact absurd rfl hab
      · exact myz
      · rw [eqPairVal_symm]; exact mxz
      · rw [eqPairVal_symm]; exact myz
      · exact absurd rfl hab
  | k + 4, cnt, cands, hlen, hnd, h => by
    unfold hasCliqueFFC at h
    cases hle : Nat.ble (Nat.add (k + 3) 1) cnt with
    | false => simp [hle] at h
    | true =>
      simp only [hle] at h
      have hge : k + 4 ≤ cnt := Nat.le_of_ble_eq_true hle
      exact cliqueLoopFFC_sound
        (fun cnt' cands' hlen' hnd' h' => hasCliqueFFC_sound (k + 3) cnt' cands' hlen' hnd' h')
        (Nat.sub cnt (Nat.add (k + 3) 1)) cands (by change cands.length = k + 3 + 1 + (cnt - (k + 3 + 1)); omega) hnd h
theorem pruneDegC_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {c1 c2 c3 : Nat} (h3 : OnceMore3Inv c1 c2 c3 ws ctx.mm)
    {fuel : Nat} (hle_len : ws.length ≤ fuel + 2)
    (hpr : pruneDegC ctx fuel ws.length c1 c2 c3 ws = true) :
    ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
  intro k hk plan
  have hom := h3.toOnceMore
  have hdiff : toW r.g ≠ toW r.h := fun eq => hne_gh (toW_inj hs.hg hs.hh eq)
  unfold pruneDegC at hpr
  dsimp only at hpr
  cases huA : Nat.beq (Nat.land (Nat.sub c1 c2) ctx.needA) 0 with
  | true => rw [huA] at hpr; exact Bool.noConfusion hpr
  | false =>
    rw [huA] at hpr; dsimp only at hpr
    cases huB : Nat.beq (Nat.land (Nat.sub c1 c2) ctx.needB) 0 with
    | true => rw [huB] at hpr; exact Bool.noConfusion hpr
    | false =>
      rw [huB] at hpr; dsimp only at hpr
      cases hsp0 : Nat.beq (Nat.sub (Nat.add fuel 2) ws.length) 0 with
      | true =>
        rw [hsp0] at hpr
        have hsp_eq : fuel + 2 = ws.length := by
          have h0 : fuel + 2 - ws.length = 0 := Nat.eq_of_beq_eq_true hsp0
          omega
        obtain ⟨p, hp, hug, huh⟩ := anySingle_sound hs hinv hom ws (fun _ h => h) hpr
        have hdeg := degree (F := {toW p.1}) hdiff plan (by
          intro x hx w hw
          have hxp := Finset.mem_singleton.mp hx; subst hxp
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hug
          · obtain rfl := Finset.mem_singleton.mp hw; exact huh) (by
          intro x hx y hy hne
          exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hne)
        rw [Finset.card_singleton, toWSet_card hinv] at hdeg
        omega
      | false =>
        rw [hsp0] at hpr; dsimp only at hpr
        have hcs := collectSings_spec (uA := Nat.land (Nat.sub c1 c2) ctx.needA)
          (uB := Nat.land (Nat.sub c1 c2) ctx.needB) ws [] 0 (by simp) rfl
        generalize hres : collectSings (Nat.land (Nat.sub c1 c2) ctx.needA) (Nat.land (Nat.sub c1 c2) ctx.needB) ws [] 0 = res at hpr hcs
        obtain ⟨sings, scnt⟩ := res
        dsimp only at hpr hcs
        obtain ⟨hslen, hsmem0, hsok, hsnd0⟩ := hcs
        have hsmem : ∀ p ∈ sings, p ∈ ws := fun p hp => (hsmem0 p hp).resolve_right (by simp)
        have hsnd : (sings.map Prod.fst).Nodup := hsnd0 (by simpa using hinv.2)
        cases hble : Nat.ble scnt (Nat.sub (Nat.add fuel 2) ws.length) with
        | true => rw [hble] at hpr; exact Bool.noConfusion hpr
        | false =>
          rw [hble] at hpr; dsimp only at hpr
          have hclq : ∃ F : List (Nat × Nat), F.length = (fuel + 2 - ws.length) + 1 ∧
              (F.map Prod.fst).Nodup ∧ (∀ p ∈ F, p ∈ sings) ∧
              ∀ px ∈ F, ∀ py ∈ F, px.1 ≠ py.1 →
                matrixTriple ctx (eqPairVal (Nat.sub ctx.mm c1) (Nat.sub c1 c2) (Nat.sub c2 c3) px.2 py.2) = true := by
            cases hsp1 : Nat.beq (Nat.sub (Nat.add fuel 2) ws.length) 1 with
            | true =>
              rw [hsp1] at hpr
              have h1 : fuel + 2 - ws.length = 1 := Nat.eq_of_beq_eq_true hsp1
              obtain ⟨px, hx, py, hy, hne, hmt⟩ := anyPairEdgeC_sound sings hsnd hpr
              refine ⟨[px, py], by simp [h1], by simp [hne], ?_, ?_⟩
              · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl; exact hx; exact hy
              · intro a ha b hb hab
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · exact absurd rfl hab
                · exact hmt
                · rw [eqPairVal_symm]; exact hmt
                · exact absurd rfl hab
            | false =>
              rw [hsp1] at hpr; dsimp only at hpr
              cases hsp2 : Nat.beq (Nat.sub (Nat.add fuel 2) ws.length) 2 with
              | true =>
                rw [hsp2] at hpr
                have h2 : fuel + 2 - ws.length = 2 := Nat.eq_of_beq_eq_true hsp2
                obtain ⟨px, hx, py, hy, pz, hz, hxy, hxz, hyz, mxy, mxz, myz⟩ := sp2FirstC_sound sings hsnd hpr
                refine ⟨[px, py, pz], by simp [h2], by simp [hxy, hxz, hyz], ?_, ?_⟩
                · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl | rfl; exact hx; exact hy; exact hz
                · intro a ha b hb hab
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
                  · exact absurd rfl hab
                  · exact mxy
                  · exact mxz
                  · rw [eqPairVal_symm]; exact mxy
                  · exact absurd rfl hab
                  · exact myz
                  · rw [eqPairVal_symm]; exact mxz
                  · rw [eqPairVal_symm]; exact myz
                  · exact absurd rfl hab
              | false =>
                rw [hsp2] at hpr
                exact hasCliqueFFC_sound (Nat.add (Nat.sub (Nat.add fuel 2) ws.length) 1) scnt sings hslen hsnd hpr
          obtain ⟨F, hFl, hFnd, hFm, hFtri⟩ := hclq
          have hFlt : ∀ a ∈ F.map Prod.fst, a < 2 ^ 64 := by
            intro a ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
            exact (hinv.1 p (hsmem p (hFm p hp))).1
          have hdeg := degree (F := (toWList (F.map Prod.fst)).toFinset) hdiff plan (by
            intro w hw g gmem
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
            have hps := hFm p hp
            have hsing := single_uniqueAt hs hinv hom (hsmem p hps) (hsok p hps).1 (hsok p hps).2
            rcases Finset.mem_insert.mp gmem with rfl | gmem
            · exact hsing.1
            · obtain rfl := Finset.mem_singleton.mp gmem; exact hsing.2) (by
            intro u hu v hv huv
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
            obtain ⟨px, hpx, rfl⟩ := List.mem_map.mp ha
            obtain ⟨py, hpy, rfl⟩ := List.mem_map.mp hb
            have hab : px.1 ≠ py.1 := fun eq => huv (congrArg toW eq)
            exact eqPair_tripleAt hs hinv h3 (hsmem px (hFm px hpx)) (hsmem py (hFm py hpy)) hab (hFtri px hpx py hpy hab))
          rw [List.toFinset_card_of_nodup (toWList_nodup hFlt hFnd), toWSet_card hinv] at hdeg
          simp only [toWList, List.length_map, hFl] at hdeg
          omega
theorem BTree_set_preserves {α : Type} {P : α → Prop} {val : α} (hv : P val) :
    ∀ (t : BTree α) (idx j : Nat) (x : α),
      (∀ i y, t.get? i = some y → P y) → (t.set val idx).get? j = some x → P x
  | .empty, _, j, x, _, h => by
    unfold BTree.set BTree.get? at h
    cases hj : Nat.beq j 0 with
    | true => simp [hj] at h; exact h ▸ hv
    | false =>
      rw [hj] at h; dsimp only at h
      cases hbit : Nat.beq (Nat.land (Nat.sub j 1) 1) 0 <;> (rw [hbit] at h; dsimp only at h; cases h)
  | .node v l r, idx, j, x, ht, h => by
    have hv0 : P v := ht 0 v (by simp [BTree.get?])
    have hl : ∀ i y, l.get? i = some y → P y := by
      intro i y hy
      apply ht (2 * i + 1) y
      have hne : Nat.beq (2 * i + 1) 0 = false := nbeq_false.mpr (by omega)
      have hsub : Nat.sub (2 * i + 1) 1 = 2 * i := by change (2 * i + 1) - 1 = 2 * i; omega
      have hbit : Nat.beq (Nat.land (2 * i) 1) 0 = true := by
        rw [Nat.beq_eq]
        apply Nat.eq_of_testBit_eq; intro k
        simp only [nland_eq, Nat.testBit_and, Nat.zero_testBit]
        cases k with
        | zero => simp [Nat.testBit_zero]
        | succ k =>
          have hpow : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h1k : (1 : Nat).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by omega)
          simp [h1k]
      have hshr : Nat.shiftRight (2 * i) 1 = i := by simp [Nat.shiftRight_eq_div_pow]
      unfold BTree.get?; rw [hne]; dsimp only; rw [hsub, hbit]; dsimp only; rw [hshr]; exact hy
    have hr : ∀ i y, r.get? i = some y → P y := by
      intro i y hy
      apply ht (2 * i + 2) y
      have hne : Nat.beq (2 * i + 2) 0 = false := nbeq_false.mpr (by omega)
      have hsub : Nat.sub (2 * i + 2) 1 = 2 * i + 1 := by change (2 * i + 2) - 1 = 2 * i + 1; omega
      have hbit : Nat.beq (Nat.land (2 * i + 1) 1) 0 = false := by
        apply nbeq_false.mpr; intro hz
        have := congrArg (fun n => n.testBit 0) hz
        simp [nland_eq, Nat.testBit_and, Nat.testBit_zero] at this
      have hshr : Nat.shiftRight (2 * i + 1) 1 = i := by simp [Nat.shiftRight_eq_div_pow]; omega
      unfold BTree.get?; rw [hne]; dsimp only; rw [hsub, hbit]; dsimp only; rw [hshr]; exact hy
    unfold BTree.set at h
    cases hi : Nat.beq idx 0 with
    | true =>
      simp only [hi] at h
      unfold BTree.get? at h
      cases hj : Nat.beq j 0 with
      | true => simp [hj] at h; exact h ▸ hv
      | false =>
        simp only [hj] at h
        cases hbit : Nat.beq (Nat.land (Nat.sub j 1) 1) 0 with
        | true => simp only [hbit] at h; exact hl _ _ h
        | false => simp only [hbit] at h; exact hr _ _ h
    | false =>
      simp only [hi] at h
      cases hbi : Nat.beq (Nat.land (Nat.sub idx 1) 1) 0 with
      | true =>
        simp only [hbi] at h
        unfold BTree.get? at h
        cases hj : Nat.beq j 0 with
        | true => simp [hj] at h; exact h ▸ hv0
        | false =>
          simp only [hj] at h
          cases hbj : Nat.beq (Nat.land (Nat.sub j 1) 1) 0 with
          | true => simp only [hbj] at h; exact BTree_set_preserves hv l _ _ x hl h
          | false => simp only [hbj] at h; exact hr _ _ h
      | false =>
        simp only [hbi] at h
        unfold BTree.get? at h
        cases hj : Nat.beq j 0 with
        | true => simp [hj] at h; exact h ▸ hv0
        | false =>
          simp only [hj] at h
          cases hbj : Nat.beq (Nat.land (Nat.sub j 1) 1) 0 with
          | true => simp only [hbj] at h; exact hl _ _ h
          | false => simp only [hbj] at h; exact BTree_set_preserves hv r _ _ x hr h
theorem BTree_ofListGo_preserves {α : Type} {P : α → Prop} :
    ∀ (t : BTree α) (idx : Nat) (xs : List α),
      (∀ i y, t.get? i = some y → P y) → (∀ x ∈ xs, P x) →
      ∀ i y, (BTree.ofListGo t idx xs).get? i = some y → P y
  | t, _, [], ht, _, i, y, hy => ht i y hy
  | t, idx, x :: xs, ht, hxs, i, y, hy =>
    BTree_ofListGo_preserves (t.set x idx) (Nat.add idx 1) xs
      (fun j z hz => BTree_set_preserves (hxs x List.mem_cons_self) t idx j z ht hz)
      (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) i y hy
theorem BTree_ofList_preserves {α : Type} {P : α → Prop} {xs : List α} (hxs : ∀ x ∈ xs, P x) :
    ∀ i y, (BTree.ofList xs).get? i = some y → P y :=
  BTree_ofListGo_preserves .empty 0 xs (by intro _ _ h; cases h) hxs
def RestValid (c : RestN) : Prop :=
  c.mask < 2 ^ 64 ∧ c.g < 2 ^ 64 ∧ c.h < 2 ^ 64 ∧
  c.g ≠ 0 ∧ c.h ≠ 0 ∧
  (∃ anc : Fin 64, c.anchorBit = Nat.shiftLeft 1 anc.val) ∧
  (∀ w ∈ c.base, w < 2 ^ 64) ∧
  Lower (toW c.g) (toW c.h) c.lb (toWList c.base)
theorem getDNat_spec : ∀ (bank : List Nat) (i : Nat), getDNat bank i = 0 ∨ getDNat bank i ∈ bank
  | [], _ => Or.inl rfl
  | x :: xs, i => by
    unfold getDNat
    cases h : Nat.beq i 0 with
    | true => exact Or.inr List.mem_cons_self
    | false => exact (getDNat_spec xs (Nat.sub i 1)).imp id (List.mem_cons_of_mem _)
theorem runOps_supply {G : Finset Word} :
    ∀ (rlen bits : Nat) (bank : List Nat) (cost : Nat),
      (0 : Nat) ∈ bank →
      (∀ w ∈ bank, w < 2 ^ 64) →
      Supply G cost (toWList (runOps bank rlen bits)).toFinset →
      Supply G (cost + rlen) (toWList bank).toFinset
  | 0, _, bank, cost, _, _, p => by simpa [runOps] using p
  | r + 1, bits, bank, cost, hz, hlt, p => by
    unfold runOps at p
    let x := getDNat bank (Nat.land bits 15)
    let y := getDNat bank (Nat.land (Nat.shiftRight bits 4) 15)
    let d := Nat.land (Nat.shiftRight bits 8) 3
    have hx_mem : x ∈ bank := by
      rcases getDNat_spec bank (Nat.land bits 15) with e | h
      · dsimp only [x]; rw [e]; exact hz
      · exact h
    have hy_mem : y ∈ bank := by
      rcases getDNat_spec bank (Nat.land (Nat.shiftRight bits 4) 15) with e | h
      · dsimp only [y]; rw [e]; exact hz
      · exact h
    have hx_lt : x < 2 ^ 64 := hlt x hx_mem
    have hy_lt : y < 2 ^ 64 := hlt y hy_mem
    have hd_lt : d < 4 := by
      have : d ≤ 3 := by simpa [d, nland_eq] using Nat.and_le_right
      omega
    have hlt' : ∀ w ∈ opN d x y :: bank, w < 2 ^ 64 := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw
      · exact opN_lt hx_lt hy_lt
      · exact hlt w hw
    have ih := runOps_supply r (Nat.shiftRight bits 10) (opN d x y :: bank) cost
      (List.mem_cons_of_mem _ hz) hlt' p
    have hwx : toW x ∈ (toWList bank).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hx_mem)
    have hwy : toW y ∈ (toWList bank).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hy_mem)
    have hstep := Supply.step (d := ⟨d, hd_lt⟩) hwx hwy (by
      have heq : op ⟨d, hd_lt⟩ (toW x) (toW y) = toW (opN d x y) := (opN_toW ⟨d, hd_lt⟩ hx_lt hy_lt).symm
      rw [heq]
      simpa [toWList] using ih)
    simpa [Nat.add_assoc] using hstep
theorem checkProjCovers_spec {m anc : Nat} {bank : List Nat} :
    ∀ (ws : List (Nat × Nat)) (flat out : Nat),
      checkProjCovers m anc bank flat ws = some out →
      out = flat + (ws.filter fun p => projN m anc p.1 == 0).length ∧
      ∀ p ∈ ws, projN m anc p.1 = 0 ∨ projN m anc p.1 ∈ bank
  | [], flat, out, h => by simp [checkProjCovers] at h; subst h; simp
  | (w, dw) :: ws, flat, out, h => by
    unfold checkProjCovers at h
    cases hz : Nat.beq (projN m anc w) 0 with
    | true =>
      have hw0 : projN m anc w = 0 := Nat.eq_of_beq_eq_true hz
      simp only [hz] at h
      obtain ⟨h1, h2⟩ := checkProjCovers_spec ws (Nat.add flat 1) out h
      refine ⟨?_, ?_⟩
      · simp [hw0, h1]; omega
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact Or.inl hw0; exact h2 p hp
    | false =>
      have hwnz : projN m anc w ≠ 0 := nbeq_false.mp hz
      simp only [hz] at h
      cases hm : memNat (projN m anc w) bank with
      | false => simp [hm] at h
      | true =>
        simp only [hm] at h
        obtain ⟨h1, h2⟩ := checkProjCovers_spec ws flat out h
        refine ⟨?_, ?_⟩
        · simp [hwnz, h1]
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
          · exact Or.inr ((memNat_iff bank).mp hm)
          · exact h2 p hp
theorem cutOKN_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {fuel hint : Nat}
    (hok : cutOKN ctx fuel ws hint = true) :
    ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
  intro k hk plan
  unfold cutOKN at hok
  dsimp only at hok
  cases hget : ctx.cuts.get? (Nat.land (Nat.shiftRight hint 1) 1023) with
  | none => rw [hget] at hok; exact Bool.noConfusion hok
  | some c =>
    rw [hget] at hok; dsimp only at hok
    obtain ⟨hcm, hcg, hch, hcgnz, hchnz, ⟨anc, hanc⟩, hcblt, hclow⟩ := hcuts _ c hget
    cases heg : Nat.beq (projN c.mask c.anchorBit ctx.g) c.g with
    | false => rw [heg] at hok; exact Bool.noConfusion hok
    | true =>
      rw [heg] at hok; dsimp only at hok
      cases heh : Nat.beq (projN c.mask c.anchorBit ctx.h) c.h with
      | false => rw [heh] at hok; exact Bool.noConfusion hok
      | true =>
        rw [heh] at hok; dsimp only at hok
        let rlen := Nat.land (Nat.shiftRight hint 11) 3
        let bank := runOps (0 :: c.base) rlen (Nat.shiftRight hint 13)
        cases hcov : checkProjCovers c.mask c.anchorBit bank 0 ws with
        | none => rw [hcov] at hok; exact Bool.noConfusion hok
        | some flat =>
          rw [hcov] at hok; dsimp only at hok
          have hbound : rlen + fuel + 1 ≤ c.lb + flat := Nat.le_of_ble_eq_true hok
          obtain ⟨hflat_eq, hcov_mem⟩ := checkProjCovers_spec ws 0 flat hcov
          rw [Nat.zero_add] at hflat_eq
          let P := proj (toW c.mask) anc
          have hPg : P (toW r.g) = toW c.g := by
            dsimp only [P]
            rw [← projN_toW hcm hs.hg, ← hanc, ← hs.g_eq, Nat.eq_of_beq_eq_true heg]
          have hPh : P (toW r.h) = toW c.h := by
            dsimp only [P]
            rw [← projN_toW hcm hs.hh, ← hanc, ← hs.h_eq, Nat.eq_of_beq_eq_true heh]
          obtain ⟨cost, hcharged, hbuilt⟩ := projectPlan plan P (projOp (toW c.mask) anc)
          have hcg_w : toW c.g ≠ 0 := fun e => hcgnz (toW_inj hcg (by decide) e)
          have hch_w : toW c.h ≠ 0 := fun e => hchnz (toW_inj hch (by decide) e)
          have hfg : (flats P {toW r.g, toW r.h}).card = 0 := by
            apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
            intro w hw; rcases Finset.mem_filter.mp hw with ⟨hw, hz⟩
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hcg_w (hPg.symm.trans hz)
            · obtain rfl := Finset.mem_singleton.mp hw; exact hch_w (hPh.symm.trans hz)
          rw [hfg, Nat.add_zero] at hcharged
          have hfl_eq : (flats P (toWSet ws)).card = flat := by
            have hset : flats P (toWSet ws) = ((ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).map (fun p => toW p.1)).toFinset := by
              ext w
              simp only [flats, Finset.mem_filter, mem_toWSet_iff hinv, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
              constructor
              · rintro ⟨⟨p, hp, rfl⟩, hP0⟩
                refine ⟨p, ⟨hp, ?_⟩, rfl⟩
                have := projN_toW (anc := anc) hcm (hinv.1 p hp).1
                rw [← hanc] at this
                exact toW_inj (projN_lt hcm) (by decide) (this.trans hP0)
              · rintro ⟨p, ⟨hp, hP0⟩, rfl⟩
                refine ⟨⟨p, hp, rfl⟩, ?_⟩
                have := projN_toW (anc := anc) hcm (hinv.1 p hp).1
                rw [← hanc, hP0] at this; exact this.symm
            rw [hset, List.toFinset_card_of_nodup]
            · simp [hflat_eq]
            · have hfilt_nd : ((ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).map Prod.fst).Nodup := by
                have hsub : (ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).Sublist ws := List.filter_sublist
                exact hinv.2.sublist (hsub.map Prod.fst)
              have hlt_f : ∀ x ∈ (ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).map Prod.fst, x < 2 ^ 64 := by
                intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                exact (hinv.1 p (List.mem_filter.mp hp).1).1
              have heq_map : (ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).map (fun p => toW p.1) =
                  toWList ((ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).map Prod.fst) := by
                simp [toWList, List.map_map, Function.comp_def]
              rw [heq_map]; exact toWList_nodup hlt_f hfilt_nd
          rw [hfl_eq] at hcharged
          have hbank0 : (0 : Nat) ∈ bank := by
            have keep0 : ∀ r b (l : List Nat), (0 : Nat) ∈ l → (0 : Nat) ∈ runOps l r b := by
              intro r; induction r with
              | zero => intro _ _ h; exact h
              | succ r ih => intro b l h; exact ih _ _ (List.mem_cons_of_mem _ h)
            exact keep0 rlen _ (0 :: c.base) List.mem_cons_self
          have hsub_bank : projected P (toWSet ws) ⊆ (toWList bank).toFinset := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact List.mem_toFinset.mpr (List.mem_map_of_mem hbank0)
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
              obtain ⟨p, hp, rfl⟩ := (mem_toWSet_iff hinv).mp hw
              have hPw : P (toW p.1) = toW (projN c.mask c.anchorBit p.1) := by
                rw [hanc, projN_toW hcm (hinv.1 p hp).1]
              rw [hPw]
              rcases hcov_mem p hp with hz | hmem
              · rw [hz]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hbank0)
              · exact List.mem_toFinset.mpr (List.mem_map_of_mem hmem)
          have hgs : Finset.image P {toW r.g, toW r.h} = {toW c.g, toW c.h} := by simp [hPg, hPh]
          rw [hgs] at hbuilt
          have h0blt : ∀ w ∈ (0 :: c.base), w < 2 ^ 64 := by
            intro w hw; rcases List.mem_cons.mp hw with rfl | hw; decide; exact hcblt w hw
          have hsup := runOps_supply rlen (Nat.shiftRight hint 13) (0 :: c.base) cost List.mem_cons_self h0blt
            (supplyLarger hsub_bank hbuilt)
          have h0list : toWList (0 :: c.base) = (0 : Word) :: toWList c.base := rfl
          rw [h0list] at hsup
          exact hclow (cost + rlen) (by omega) hsup
theorem insertSortNat_mem (x : Nat) : ∀ xs y, y ∈ insertSortNat x xs ↔ y = x ∨ y ∈ xs
  | [], y => by simp [insertSortNat]
  | a :: xs, y => by
    unfold insertSortNat
    cases Nat.ble x a with
    | true => simp
    | false =>
      simp only [List.mem_cons, insertSortNat_mem x xs y]
      tauto
theorem sortW_mem : ∀ (ws : List (Nat × Nat)) (y : Nat), y ∈ sortW ws ↔ ∃ p ∈ ws, p.1 = y
  | [], y => by simp [sortW]
  | (w, dw) :: ws, y => by
    simp only [sortW, insertSortNat_mem, sortW_mem ws, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (rfl | ⟨p, hp, rfl⟩); exact Or.inl rfl; exact Or.inr ⟨p, hp, rfl⟩
    · rintro (rfl | ⟨p, hp, rfl⟩); exact Or.inl rfl; exact Or.inr ⟨p, hp, rfl⟩
theorem eqListNat_eq : ∀ xs ys : List Nat, eqListNat xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    unfold eqListNat at h
    cases hb : Nat.beq x y with
    | false => simp [hb] at h
    | true => simp only [hb] at h; rw [Nat.eq_of_beq_eq_true hb, eqListNat_eq xs ys h]
  | [], _ :: _, h => by simp [eqListNat] at h
  | _ :: _, [], h => by simp [eqListNat] at h
theorem toWSet_eq_of_sortW {ws : List (Nat × Nat)} {ys : List Nat} (heq : sortW ws = ys) :
    toWSet ws = (toWList ys).toFinset := by
  ext w
  simp only [toWSet, toWList, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, heq ▸ (sortW_mem ws p.1).mpr ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (sortW_mem ws x).mp (heq.symm ▸ hx)
    exact ⟨p, hp, rfl⟩
def ValidTree (r : RestN) (t : BTree (Nat × List Nat)) : Prop :=
  ∀ idx f ws, t.get? idx = some (f, ws) →
    ∀ k, k ≤ f → Plan {toW r.g, toW r.h} k (toWList ws).toFinset → False
theorem checkLeafHint_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c)
    {fuel : Nat} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws)
    {st st' : DState} (hvt : ValidTree r st.1)
    (hok : checkLeafHint ctx fuel ws st = some st') :
    ValidTree r st'.1 ∧ ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
  obtain ⟨tree, nid, stream⟩ := st
  unfold checkLeafHint at hok
  cases stream with
  | nil => simp at hok
  | cons hint rest =>
    dsimp only at hok
    cases hbit : Nat.beq (Nat.land hint 1) 1 with
    | true =>
      simp only [hbit] at hok
      cases hc : cutOKN ctx fuel ws hint with
      | false => simp [hc] at hok
      | true =>
        simp only [hc, Option.some.injEq] at hok; subst hok
        exact ⟨hvt, cutOKN_sound hs hcuts hinv hc⟩
    | false =>
      rw [hbit] at hok
      dsimp only at hok
      cases hg : tree.get? (Nat.sub (Nat.shiftRight hint 1) 1) with
      | none => rw [hg] at hok; dsimp only at hok; cases hok
      | some entry =>
        obtain ⟨f', ws'⟩ := entry
        rw [hg] at hok; dsimp only at hok
        cases hle : Nat.ble fuel f' with
        | false => rw [hle] at hok; dsimp only at hok; cases hok
        | true =>
          rw [hle] at hok; dsimp only at hok
          cases heq : eqListNat (sortW ws) ws' with
          | false => rw [heq] at hok; dsimp only at hok; cases hok
          | true =>
            rw [heq] at hok; dsimp only at hok; cases hok
            refine ⟨hvt, fun k hk plan => ?_⟩
            have hsw := toWSet_eq_of_sortW (eqListNat_eq _ _ heq)
            rw [hsw] at plan
            exact hvt _ f' ws' hg k (Nat.le_trans hk (Nat.le_of_ble_eq_true hle)) plan
theorem kill00_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {o m : Nat} (hom : OnceMoreInv o m ws ctx.mm)
    (hmt : matrixTriple ctx (Nat.sub ctx.mm o) = true) :
    ∀ (z : Word) (k : Nat), Plan {toW r.g, toW r.h} k (insert z (toWSet ws)) → False := by
  intro z k plan
  have hmm_lt : ctx.mm < 2 ^ 4096 := hs.mm_eq ▸ mm_lt hs.hm
  have heq_lt : Nat.sub ctx.mm o < 2 ^ 4096 := sub_lt_pow hmm_lt
  obtain ⟨row, i, j, l, hi, hj, hl, hij, hjl, hil⟩ := matrixTriple_witness hs heq_lt hmt
  have hconst (u : Fin 64) (hu : (Nat.sub ctx.mm o).testBit (64 * row.val + u.val) = true) :
      ∀ p ∈ ws, p.1.testBit row.val = p.1.testBit u.val := by
    rw [testBit_sub_of_sub hom.2.1, Bool.and_eq_true, Bool.not_eq_true'] at hu
    intro p hp
    have hp2 : p.2.testBit (64 * row.val + u.val) = false := by
      cases h : p.2.testBit (64 * row.val + u.val) with
      | false => rfl
      | true => have := (hom.2.2.1 _).mpr ⟨p, hp, h⟩; rw [hu.2] at this; exact Bool.noConfusion this
    rw [(hinv.1 p hp).2, nland_eq, Nat.testBit_and, diffPairs_testBit (hinv.1 p hp).1 row.isLt u.isLt,
      hu.1, Bool.and_true] at hp2
    simpa using hp2
  have hpair (u v : Fin 64)
      (hu : (Nat.sub ctx.mm o).testBit (64 * row.val + u.val) = true)
      (hv : (Nat.sub ctx.mm o).testBit (64 * row.val + v.val) = true)
      (hdiff : r.g.testBit u.val ≠ r.g.testBit v.val ∨ r.h.testBit u.val ≠ r.h.testBit v.val) :
      z.getLsbD u.val ≠ z.getLsbD v.val := by
    have hhit : ∃ w ∈ ({toW r.g, toW r.h} : Finset Word), validChange w u v := by
      rcases hdiff with hdg | hdh
      · refine ⟨toW r.g, by simp, ?_⟩
        simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt]; exact hdg
      · refine ⟨toW r.h, by simp, ?_⟩
        simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt]; exact hdh
    obtain ⟨w, hw, hchg⟩ := backwardRise plan hhit
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hchg
    · obtain ⟨p, hp, rfl⟩ := (mem_toWSet_iff hinv).mp hw
      simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt] at hchg
      exact absurd ((hconst u hu p hp).symm.trans (hconst v hv p hp)) hchg
  have p1 := hpair i j hi hj hij
  have p2 := hpair j l hj hl hjl
  have p3 := hpair i l hi hl hil
  exact (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → a ≠ c → False) _ _ _ p1 p2 p3
theorem checkSurvC_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h)
    {n : Nat} {base : List (Nat × Nat)} (hbinv : WsInv ctx base)
    {c1Base c2Base c3Base z : Nat}
    (h3 : OnceMore3Inv c1Base c2Base c3Base base ctx.mm)
    (hz_lt : z < 2 ^ 64) (hz_fresh : ∀ q ∈ base, q.1 ≠ z)
    (hlen_le : base.length + 1 ≤ n + 2)
    {cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState}
    (hcont : ∀ len c1 c2 c3 ys st st',
      WsInv ctx ys → ys.length = len → OnceMore3Inv c1 c2 c3 ys ctx.mm → ValidTree r st.1 →
      cont len c1 c2 c3 ys st = some st' →
      ValidTree r st'.1 ∧ ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (toWSet ys) → False)
    {st st' : DState} (hvt : ValidTree r st.1)
    (hok : checkSurvC ctx n (base.length + 1) c1Base c2Base c3Base z (Nat.land (diffPairs z) ctx.mm) base cont st = some st') :
    ValidTree r st'.1 ∧ ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet base)) → False := by
  let dz := Nat.land (diffPairs z) ctx.mm
  have hdz_sub : ∀ k, dz.testBit k = true → ctx.mm.testBit k = true := by
    intro k hk; simp only [dz, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
  have hys_inv : WsInv ctx ((z, dz) :: base) := by
    refine ⟨?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hz_lt, rfl⟩
      · exact hbinv.1 p hp
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by obtain ⟨q, hq, hqz⟩ := List.mem_map.mp hm; exact hz_fresh q hq hqz, hbinv.2⟩
  have hys_set : toWSet ((z, dz) :: base) = insert (toW z) (toWSet base) := by simp [toWSet]
  have h3' := onceMore3_step h3 hdz_sub hz_fresh
  change checkSurvC ctx n (base.length + 1) c1Base c2Base c3Base z dz base cont st = some st' at hok
  unfold checkSurvC at hok; dsimp only at hok
  cases hpr : pruneDegC ctx n (base.length + 1) (Nat.lor c1Base dz) (Nat.lor c2Base (Nat.land c1Base dz))
      (Nat.lor c3Base (Nat.land c2Base dz)) ((z, dz) :: base) with
  | true =>
    rw [hpr] at hok; dsimp only at hok; cases hok
    refine ⟨hvt, fun k hk plan => ?_⟩
    rw [← hys_set] at plan
    exact pruneDegC_sound hs hne_gh hys_inv h3' (by simpa using hlen_le) hpr k hk plan
  | false =>
    rw [hpr] at hok; dsimp only at hok
    obtain ⟨hvt', hex⟩ := hcont (base.length + 1) _ _ _ ((z, dz) :: base) st st' hys_inv rfl h3' hvt hok
    exact ⟨hvt', fun k hk plan => hex k hk (hys_set.symm ▸ plan)⟩
theorem r1_miss_excluded {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {base : List (Nat × Nat)} (hbinv : WsInv ctx base)
    {z missBase : Nat} (hz_lt : z < 2 ^ 64) (hz_fresh : ∀ q ∈ base, q.1 ≠ z)
    (hmiss : ∀ k, missBase.testBit k = true → ctx.want.testBit k = true ∧ ∀ q ∈ base, q.2.testBit k = false)
    (hr1 : Nat.beq (Nat.land (Nat.land (diffPairs z) ctx.mm) missBase) missBase = false) :
    ∀ k, Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet base)) → False := by
  let dz := Nat.land (diffPairs z) ctx.mm
  have hdz_sub : ∀ k, dz.testBit k = true → ctx.mm.testBit k = true := by
    intro k hk; simp only [dz, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
  have hys_inv : WsInv ctx ((z, dz) :: base) := by
    refine ⟨?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hz_lt, rfl⟩
      · exact hbinv.1 p hp
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by obtain ⟨q, hq, hqz⟩ := List.mem_map.mp hm; exact hz_fresh q hq hqz, hbinv.2⟩
  have hys_set : toWSet ((z, dz) :: base) = insert (toW z) (toWSet base) := by simp [toWSet]
  have h3b := onceMore3All_spec hbinv
  have h3' := onceMore3_step h3b hdz_sub hz_fresh
  intro k plan
  rw [← hys_set] at plan
  apply r1_excluded hs hys_inv h3'.toOnceMore _ k plan
  apply nbeq_false.mpr
  intro heq
  apply nbeq_false.mp hr1
  apply Nat.eq_of_testBit_eq; intro b
  rw [nland_eq, Nat.testBit_and]
  cases hmb : missBase.testBit b with
  | false => simp
  | true =>
    obtain ⟨hwb, hq0⟩ := hmiss b hmb
    have hob : (onceMore3All 0 0 0 base).1.testBit b = false := by
      cases ho : (onceMore3All 0 0 0 base).1.testBit b with
      | false => rfl
      | true => obtain ⟨q, hq, hqk⟩ := (h3b.2.2.2.1 b).mp ho; rw [hq0 q hq] at hqk; exact Bool.noConfusion hqk
    have := congrArg (fun x => x.testBit b) heq
    rw [nland_eq, nlor_eq, Nat.testBit_and, Nat.testBit_or, hob, hwb] at this
    simpa [dz] using this
theorem lor_shift65_eq_add {a b : Nat} (hb : b < 2 ^ 65) :
    Nat.lor (Nat.shiftLeft a 65) b = a * 2 ^ 65 + b := by
  have hdisj : ((a <<< 65) &&& b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hk : 65 ≤ k
    · have hbk : b.testBit k = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hk))
      simp [hbk]
    · simp [hk]
  have hxor : ((a <<< 65) ||| b) = ((a <<< 65) ^^^ b) := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, Nat.testBit_xor]
    have h0 := congrArg (fun x => x.testBit k) hdisj
    rw [Nat.testBit_and, Nat.zero_testBit] at h0
    cases ha : (a <<< 65).testBit k <;> cases hbb : b.testBit k <;> simp_all
  rw [nlor_eq, nshl_eq, hxor, ← nxor_eq, ← nat_add_eq_xor_of_and_zero (a <<< 65) b hdisj, Nat.shiftLeft_eq]
theorem memWSwar_step (pack ones low high w z : Nat) (hw : w < 2 ^ 64) (hz : z < 2 ^ 64) :
    memWSwar
      (Nat.lor (Nat.shiftLeft pack 65) w)
      (Nat.lor (Nat.shiftLeft ones 65) 1)
      (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000) z = true ↔
    (memWSwar pack ones low high z = true ∨ w = z) := by
  have h264 : 2 ^ 64 < 2 ^ 65 := by decide
  have hlo_v : (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 := by decide
  have hhi_v : (0x10000000000000000 : Nat) = 2 ^ 64 := by decide
  have hw65 : w < 2 ^ 65 := Nat.lt_trans hw h264
  have h1_65 : 1 < 2 ^ 65 := by decide
  have hlo65 : (0xffffffffffffffff : Nat) < 2 ^ 65 := by decide
  have hhi65 : (0x10000000000000000 : Nat) < 2 ^ 65 := by decide
  have hpk : Nat.lor (Nat.shiftLeft pack 65) w = pack * 2 ^ 65 + w := lor_shift65_eq_add hw65
  have hon : Nat.lor (Nat.shiftLeft ones 65) 1 = ones * 2 ^ 65 + 1 := lor_shift65_eq_add h1_65
  have hlo : Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff = low * 2 ^ 65 + (2 ^ 64 - 1) := by
    rw [lor_shift65_eq_add hlo65, hlo_v]
  have hhi : Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000 = high * 2 ^ 65 + 2 ^ 64 := by
    rw [lor_shift65_eq_add hhi65, hhi_v]
  have hdiff_eq : Nat.xor (Nat.lor (Nat.shiftLeft pack 65) w) (Nat.mul (Nat.lor (Nat.shiftLeft ones 65) 1) z) =
      (Nat.xor pack (Nat.mul ones z)) * 2 ^ 65 + (w ^^^ z) := by
    rw [hpk, hon]
    have hmul : Nat.mul (ones * 2 ^ 65 + 1) z = (Nat.mul ones z) * 2 ^ 65 + z := by
      change (ones * 2 ^ 65 + 1) * z = (ones * z) * 2 ^ 65 + z
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm]
    rw [hmul]
    have hlt1 : w < 2 ^ 65 := hw65
    have hlt2 : z < 2 ^ 65 := Nat.lt_trans hz h264
    have hlt3 : (w ^^^ z) < 2 ^ 65 := Nat.lt_trans (Nat.xor_lt_two_pow hw hz) h264
    apply Nat.eq_of_testBit_eq; intro k
    rw [nxor_eq, Nat.testBit_xor]
    have hsplit : ∀ (q r : Nat), r < 2 ^ 65 → (q * 2 ^ 65 + r).testBit k = if k < 65 then r.testBit k else q.testBit (k - 65) := by
      intro q r hr
      by_cases hk : k < 65
      · rw [if_pos hk, Nat.mul_comm, Nat.testBit_two_pow_mul_add q hr, if_pos hk]
      · rw [if_neg hk, Nat.mul_comm, Nat.testBit_two_pow_mul_add q hr, if_neg hk]
    rw [hsplit _ _ hlt1, hsplit _ _ hlt2, hsplit _ _ hlt3]
    by_cases hk : k < 65
    · simp [hk, Nat.testBit_xor]
    · simp [hk, nxor_eq, Nat.testBit_xor]
  have hwz_lt : (w ^^^ z) < 2 ^ 64 := Nat.xor_lt_two_pow hw hz
  have hsum_eq : Nat.add (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.xor (Nat.lor (Nat.shiftLeft pack 65) w) (Nat.mul (Nat.lor (Nat.shiftLeft ones 65) 1) z)) =
      (Nat.add low (Nat.xor pack (Nat.mul ones z))) * 2 ^ 65 + ((2 ^ 64 - 1) + (w ^^^ z)) := by
    rw [hlo, hdiff_eq]
    change low * 2 ^ 65 + (2 ^ 64 - 1) + ((Nat.xor pack (Nat.mul ones z)) * 2 ^ 65 + (w ^^^ z)) =
      (low + Nat.xor pack (Nat.mul ones z)) * 2 ^ 65 + ((2 ^ 64 - 1) + (w ^^^ z))
    rw [Nat.add_mul]; omega
  have hlow_lt : (2 ^ 64 - 1) + (w ^^^ z) < 2 ^ 65 := by
    have h2 : 2 ^ 65 = 2 ^ 64 + 2 ^ 64 := by decide
    omega
  have hbit64 : (((2 ^ 64 - 1) + (w ^^^ z)).testBit 64) = decide (w ≠ z) := by
    by_cases hne : w = z
    · subst hne
      have : (w ^^^ w) = 0 := Nat.xor_self w
      rw [this, Nat.add_zero, decide_eq_false (not_not.mpr rfl)]
      exact Nat.testBit_eq_false_of_lt (by decide)
    · rw [decide_eq_true hne]
      have hpos : 0 < (w ^^^ z) := by
        cases h0 : (w ^^^ z) with
        | zero => exact absurd (Nat.eq_of_xor_eq_zero h0) hne
        | succ m => exact Nat.succ_pos m
      have hge : 2 ^ 64 ≤ (2 ^ 64 - 1) + (w ^^^ z) := by omega
      have hlt2 : (2 ^ 64 - 1) + (w ^^^ z) < 2 * 2 ^ 64 := by
        have h2 : 2 * 2 ^ 64 = 2 ^ 65 := by decide
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : ((2 ^ 64 - 1) + (w ^^^ z)) / 2 ^ 64 = 1 := by omega
      rw [hdiv]; rfl
  have hand_iff : (Nat.land (Nat.add (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.xor (Nat.lor (Nat.shiftLeft pack 65) w) (Nat.mul (Nat.lor (Nat.shiftLeft ones 65) 1) z)))
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000) =
      Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000) ↔
      (Nat.land (Nat.add low (Nat.xor pack (Nat.mul ones z))) high = high ∧ w ≠ z) := by
    rw [hsum_eq, hhi]
    have hsplit : ∀ (q r k : Nat), r < 2 ^ 65 → (q * 2 ^ 65 + r).testBit k = if k < 65 then r.testBit k else q.testBit (k - 65) := by
      intro q r k hr
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add q hr]
    constructor
    · intro heq
      constructor
      · apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun x => x.testBit (k + 65)) heq
        rw [nland_eq, Nat.testBit_and, hsplit _ _ _ hlow_lt, hsplit _ _ _ h264] at hk
        have hnk : ¬ (k + 65 < 65) := by omega
        simp only [hnk, ↓reduceIte, Nat.add_sub_cancel] at hk
        rw [nland_eq, Nat.testBit_and]; exact hk
      · have h64 := congrArg (fun x => x.testBit 64) heq
        rw [nland_eq, Nat.testBit_and, hsplit _ _ _ hlow_lt, hsplit _ _ _ h264] at h64
        have hlt64 : 64 < 65 := by omega
        simp only [hlt64, ↓reduceIte, Nat.testBit_two_pow_self, Bool.and_true] at h64
        rw [hbit64, decide_eq_true_eq] at h64
        exact h64
    · rintro ⟨hhigh, hne⟩
      apply Nat.eq_of_testBit_eq; intro k
      rw [nland_eq, Nat.testBit_and, hsplit _ _ _ hlow_lt, hsplit _ _ _ h264]
      by_cases hk : k < 65
      · simp only [hk, ↓reduceIte]
        by_cases hk64 : k = 64
        · subst hk64; rw [Nat.testBit_two_pow_self, Bool.and_true, hbit64, decide_eq_true hne]
        · have hb : (2 ^ 64 : Nat).testBit k = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hk64)
          rw [hb, Bool.and_false]
      · simp only [hk, ↓reduceIte]
        have := congrArg (fun x => x.testBit (k - 65)) hhigh
        rw [nland_eq, Nat.testBit_and] at this; exact this
  unfold memWSwar
  dsimp only
  cases h1 : Nat.beq (Nat.land (Nat.add (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.xor (Nat.lor (Nat.shiftLeft pack 65) w) (Nat.mul (Nat.lor (Nat.shiftLeft ones 65) 1) z)))
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000))
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    obtain ⟨hh, hne⟩ := hand_iff.mp h1'
    have h2 : Nat.beq (Nat.land (Nat.add low (Nat.xor pack (Nat.mul ones z))) high) high = true := by
      rw [hh]; exact Nat.beq_refl _
    rw [h2]; simp [hne]
  | false =>
    have h1' := nbeq_false.mp h1
    cases h2 : Nat.beq (Nat.land (Nat.add low (Nat.xor pack (Nat.mul ones z))) high) high with
    | false => simp
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hweq : w = z := by
        by_contra hne
        exact h1' (hand_iff.mpr ⟨h2', hne⟩)
      simp [hweq]
theorem packWs_memWSwar_iff :
    ∀ (ws : List (Nat × Nat)) (pack ones low high z : Nat),
      (∀ q ∈ ws, q.1 < 2 ^ 64) → z < 2 ^ 64 →
      let pk := packWs pack ones low high ws
      (memWSwar pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 z = true ↔
        memWSwar pack ones low high z = true ∨ ∃ q ∈ ws, q.1 = z)
  | [], pack, ones, low, high, z, _, _ => by simp [packWs]
  | (w, dw) :: rest, pack, ones, low, high, z, hlt, hz => by
    dsimp only [packWs]
    have hw : w < 2 ^ 64 := hlt (w, dw) List.mem_cons_self
    have ih := packWs_memWSwar_iff rest
      (Nat.lor (Nat.shiftLeft pack 65) w)
      (Nat.lor (Nat.shiftLeft ones 65) 1)
      (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000) z
      (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) hz
    dsimp only at ih
    rw [ih, memWSwar_step pack ones low high w z hw hz]
    constructor
    · rintro ((hm | rfl) | ⟨q, hq, rfl⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨(w, dw), List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
    · rintro (hm | ⟨q, hq, rfl⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨q, hq, rfl⟩
theorem packWs0_memWSwar_iff (ws : List (Nat × Nat)) {z : Nat}
    (hlt : ∀ q ∈ ws, q.1 < 2 ^ 64) (hz : z < 2 ^ 64) :
    let pk := packWs 0 0 0 0 ws
    (memWSwar pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 z = true ↔ ∃ q ∈ ws, q.1 = z) := by
  have h := packWs_memWSwar_iff ws 0 0 0 0 z hlt hz
  dsimp only at h ⊢
  have h0 : memWSwar 0 0 0 0 z = false := by
    unfold memWSwar; simp
  rw [h, h0]; simp
def PairCtxValid (r : RestN) (ctx : Ctx) (pc : PairCtx) (x : Nat) : Prop :=
  (pc.wpack, pc.wones, pc.wlow, pc.whigh) = packWs 0 0 0 0 pc.ws ∧
  pc.fit01 = Nat.ble pc.len (Nat.add pc.n 2) ∧
  pc.fit11 = Nat.ble (Nat.add pc.len 1) (Nat.add pc.n 2) ∧
  WsInv ctx pc.ws ∧ pc.ws.length = pc.len ∧
  OnceMore3Inv pc.c1W pc.c2W pc.c3W pc.ws ctx.mm ∧
  (∃ px ∈ pc.ws, px.1 = x) ∧ (∃ py ∈ pc.ws, py.1 = pc.y) ∧ x ≠ pc.y ∧
  pc.wsNoX = dropOneW x pc.ws ∧
  pc.wsNoY = dropOneW pc.y pc.ws ∧
  (pc.len ≤ pc.n + 2 → OnceMore3Inv pc.ox pc.mx pc.tx pc.wsNoX ctx.mm ∧ OnceMore3Inv pc.oy pc.my pc.ty pc.wsNoY ctx.mm) ∧
  (pc.kill00 = false → pc.len - 1 ≤ pc.n + 2 ∧
    ∀ k, pc.missXY.testBit k = true → ctx.want.testBit k = true ∧ ∀ q ∈ dropOneW pc.y pc.wsNoX, q.2.testBit k = false) ∧
  (pc.kill00 = true → pc.len - 1 > pc.n + 2 ∨
    ∀ (z : Word) (k : Nat), Plan {toW r.g, toW r.h} k (insert z (toWSet (dropOneW pc.y pc.wsNoX))) → False) ∧
  (∀ k, pc.missX.testBit k = true → ctx.want.testBit k = true ∧ ∀ q ∈ pc.wsNoX, q.2.testBit k = false) ∧
  (∀ k, pc.missY.testBit k = true → ctx.want.testBit k = true ∧ ∀ q ∈ pc.wsNoY, q.2.testBit k = false)
theorem size_excluded {r : RestN} {ctx : Ctx} {base : List (Nat × Nat)} (hbinv : WsInv ctx base)
    {z n : Nat} (hz_lt : z < 2 ^ 64) (hz_fresh : ∀ q ∈ base, q.1 ≠ z) (hgt : n + 2 < base.length + 1) :
    ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet base)) → False := by
  intro k hk plan
  have hsz := planSize plan
  have hgc : ({toW r.g, toW r.h} : Finset Word).card ≤ 2 := Finset.card_le_two
  have hznot : toW z ∉ toWSet base := by
    intro hm; obtain ⟨q, hq, heq⟩ := (mem_toWSet_iff hbinv).mp hm
    exact hz_fresh q hq (toW_inj (hbinv.1 q hq).1 hz_lt heq)
  rw [Finset.card_insert_of_notMem hznot, toWSet_card hbinv] at hsz
  omega
theorem checkZ_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) {pc : PairCtx} {x z : Nat}
    (hpc : PairCtxValid r ctx pc x) (hz_lt : z < 2 ^ 64)
    {cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState}
    (hcont : ∀ len c1 c2 c3 ys st st',
      WsInv ctx ys → ys.length = len → OnceMore3Inv c1 c2 c3 ys ctx.mm → ValidTree r st.1 →
      cont len c1 c2 c3 ys st = some st' →
      ValidTree r st'.1 ∧ ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (toWSet ys) → False)
    {st st' : DState} (hvt : ValidTree r st.1)
    (hok : checkZ ctx pc z cont st = some st') :
    ValidTree r st'.1 ∧
    (z ≠ 0 → toW z ∉ toWSet pc.ws →
      ∀ (U : Finset Word), toWSet pc.ws = insert (toW x) (insert (toW pc.y) U) →
      ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) U) → False) := by
  obtain ⟨hpk, hfit01, hfit11, hinv, hlen, h3W, hxin, hyin, hxy, hnoX, hnoY, homXY_len, h00f, h00t, hmissX, hmissY⟩ := hpc
  have hmem_iff : memWSwar pc.wpack pc.wones pc.wlow pc.whigh z = true ↔ ∃ q ∈ pc.ws, q.1 = z := by
    have h0 := packWs0_memWSwar_iff pc.ws (fun q hq => (hinv.1 q hq).1) hz_lt
    dsimp only at h0
    have h1 : pc.wpack = (packWs 0 0 0 0 pc.ws).1 := congrArg Prod.fst hpk
    have h2 : pc.wones = (packWs 0 0 0 0 pc.ws).2.1 := congrArg (fun t => t.2.1) hpk
    have h3 : pc.wlow = (packWs 0 0 0 0 pc.ws).2.2.1 := congrArg (fun t => t.2.2.1) hpk
    have h4 : pc.whigh = (packWs 0 0 0 0 pc.ws).2.2.2 := congrArg (fun t => t.2.2.2) hpk
    rw [h1, h2, h3, h4]; exact h0
  have hx_lt : x < 2 ^ 64 := by obtain ⟨p, hp, rfl⟩ := hxin; exact (hinv.1 p hp).1
  have hy_lt : pc.y < 2 ^ 64 := by obtain ⟨p, hp, hp1⟩ := hyin; exact hp1 ▸ (hinv.1 p hp).1
  let wsNoXY := dropOneW pc.y pc.wsNoX
  have hinvX : WsInv ctx pc.wsNoX := hnoX ▸ dropOneW_inv hinv
  have hinvY : WsInv ctx pc.wsNoY := hnoY ▸ dropOneW_inv hinv
  have hinvXY : WsInv ctx wsNoXY := dropOneW_inv hinvX
  have hlenX : pc.wsNoX.length + 1 = pc.len := by rw [hnoX, ← hlen]; exact dropOneW_length hinv.2 hxin
  have hlenY : pc.wsNoY.length + 1 = pc.len := by rw [hnoY, ← hlen]; exact dropOneW_length hinv.2 hyin
  have hy_in_X : ∃ p ∈ pc.wsNoX, p.1 = pc.y := by
    obtain ⟨p, hp, hp1⟩ := hyin
    refine ⟨p, ?_, hp1⟩
    rw [hnoX, (dropOneW_nodup pc.ws hinv.2).2]
    exact ⟨hp, hp1 ▸ Ne.symm hxy⟩
  have hlenXY : wsNoXY.length + 1 = pc.wsNoX.length := dropOneW_length hinvX.2 hy_in_X
  unfold checkZ at hok; dsimp only at hok
  cases hz0 : Nat.beq z 0 with
  | true =>
    rw [hz0] at hok; dsimp only at hok; cases hok
    exact ⟨hvt, fun hnz => absurd (Nat.eq_of_beq_eq_true hz0) hnz⟩
  | false =>
    rw [hz0] at hok; dsimp only at hok
    cases hmem : memWSwar pc.wpack pc.wones pc.wlow pc.whigh z with
    | true =>
      rw [hmem] at hok; dsimp only at hok; cases hok
      refine ⟨hvt, fun _ hnot => False.elim (hnot ?_)⟩
      obtain ⟨p, hp, hpz⟩ := hmem_iff.mp hmem
      exact (mem_toWSet_iff hinv).mpr ⟨p, hp, congrArg toW hpz⟩
    | false =>
      rw [hmem] at hok; dsimp only at hok
      have hfresh : ∀ q ∈ pc.ws, q.1 ≠ z := by
        intro q hq heq; have := hmem_iff.mpr ⟨q, hq, heq⟩; rw [hmem] at this; exact Bool.noConfusion this
      have hfreshX : ∀ q ∈ pc.wsNoX, q.1 ≠ z := fun q hq => hfresh q (dropOneW_sub pc.ws q (hnoX ▸ hq))
      have hfreshY : ∀ q ∈ pc.wsNoY, q.1 ≠ z := fun q hq => hfresh q (dropOneW_sub pc.ws q (hnoY ▸ hq))
      have hfreshXY : ∀ q ∈ wsNoXY, q.1 ≠ z := fun q hq => hfreshX q (dropOneW_sub pc.wsNoX q hq)
      let dz := Nat.land (diffPairs z) ctx.mm
      have hs1_ex : ∃ st1,
          (match pc.kill00 with
          | true => some st
          | false =>
            match Nat.beq (Nat.land dz pc.missXY) pc.missXY with
            | false => some st
            | true => checkSurv00 ctx pc.n (Nat.sub pc.len 1) pc.y z dz pc.wsNoX cont st) = some st1 ∧
          (match pc.fit01 with
          | false => some st1
          | true =>
            match (match Nat.beq (Nat.land dz pc.missY) pc.missY with
              | false => some st1
              | true => checkSurvC ctx pc.n pc.len pc.oy pc.my pc.ty z dz pc.wsNoY cont st1) with
            | none => none
            | some st2 =>
              match (match Nat.beq (Nat.land dz pc.missX) pc.missX with
                | false => some st2
                | true => checkSurvC ctx pc.n pc.len pc.ox pc.mx pc.tx z dz pc.wsNoX cont st2) with
              | none => none
              | some st3 =>
                match pc.fit11 with
                | false => some st3
                | true => checkSurvC ctx pc.n (Nat.add pc.len 1) pc.c1W pc.c2W pc.c3W z dz pc.ws cont st3) = some st' := by
        cases h1 : (match pc.kill00 with
          | true => some st
          | false =>
            match Nat.beq (Nat.land dz pc.missXY) pc.missXY with
            | false => some st
            | true => checkSurv00 ctx pc.n (Nat.sub pc.len 1) pc.y z dz pc.wsNoX cont st) with
        | none => rw [h1] at hok; dsimp only at hok; cases hok
        | some st1 => rw [h1] at hok; dsimp only at hok; exact ⟨st1, rfl, hok⟩
      obtain ⟨st1, hs1, hrest1⟩ := hs1_ex
      have h00_res : ValidTree r st1.1 ∧ ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet wsNoXY)) → False := by
        cases hk0 : pc.kill00 with
        | true =>
          rw [hk0] at hs1; dsimp only at hs1; cases hs1
          rcases h00t hk0 with hszgt | hkill
          · exact ⟨hvt, size_excluded hinvXY hz_lt hfreshXY (by omega)⟩
          · exact ⟨hvt, fun k _ plan => hkill (toW z) k plan⟩
        | false =>
          rw [hk0] at hs1; dsimp only at hs1
          obtain ⟨hle00, hmissXY⟩ := h00f hk0
          cases hr1 : Nat.beq (Nat.land dz pc.missXY) pc.missXY with
          | false =>
            rw [hr1] at hs1; dsimp only at hs1; cases hs1
            exact ⟨hvt, fun k _ plan => r1_miss_excluded hs hinvXY hz_lt hfreshXY hmissXY hr1 k plan⟩
          | true =>
            rw [hr1] at hs1; dsimp only at hs1
            unfold checkSurv00 at hs1; dsimp only at hs1
            have hlen_eq : Nat.sub pc.len 1 = wsNoXY.length + 1 := by change pc.len - 1 = wsNoXY.length + 1; omega
            rw [hlen_eq] at hs1
            exact checkSurvC_sound hs hne_gh hinvXY (onceMore3All_spec hinvXY) hz_lt hfreshXY (by omega) hcont hvt hs1
      have hrest_res : ValidTree r st'.1 ∧
          (∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.wsNoY)) → False) ∧
          (∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.wsNoX)) → False) ∧
          (∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.ws)) → False) := by
        cases hf01 : pc.fit01 with
        | false =>
          rw [hf01] at hrest1; dsimp only at hrest1; cases hrest1
          have hble_f : Nat.ble pc.len (Nat.add pc.n 2) = false := hfit01.symm.trans hf01
          have hgt01 : pc.n + 2 < pc.len := Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hble_f; exact Bool.noConfusion hble_f)
          exact ⟨h00_res.1,
            size_excluded hinvY hz_lt hfreshY (by omega),
            size_excluded hinvX hz_lt hfreshX (by omega),
            size_excluded hinv hz_lt hfresh (by omega)⟩
        | true =>
          rw [hf01] at hrest1; dsimp only at hrest1
          have hble_t : Nat.ble pc.len (Nat.add pc.n 2) = true := hfit01.symm.trans hf01
          have hle01 : pc.len ≤ pc.n + 2 := Nat.le_of_ble_eq_true hble_t
          obtain ⟨h3X, h3Y⟩ := homXY_len hle01
          have hs2_ex : ∃ st2,
              (match Nat.beq (Nat.land dz pc.missY) pc.missY with
              | false => some st1
              | true => checkSurvC ctx pc.n pc.len pc.oy pc.my pc.ty z dz pc.wsNoY cont st1) = some st2 ∧
              (match (match Nat.beq (Nat.land dz pc.missX) pc.missX with
                | false => some st2
                | true => checkSurvC ctx pc.n pc.len pc.ox pc.mx pc.tx z dz pc.wsNoX cont st2) with
              | none => none
              | some st3 =>
                match pc.fit11 with
                | false => some st3
                | true => checkSurvC ctx pc.n (Nat.add pc.len 1) pc.c1W pc.c2W pc.c3W z dz pc.ws cont st3) = some st' := by
            cases h2 : (match Nat.beq (Nat.land dz pc.missY) pc.missY with
              | false => some st1
              | true => checkSurvC ctx pc.n pc.len pc.oy pc.my pc.ty z dz pc.wsNoY cont st1) with
            | none => rw [h2] at hrest1; dsimp only at hrest1; cases hrest1
            | some st2 => rw [h2] at hrest1; dsimp only at hrest1; exact ⟨st2, rfl, hrest1⟩
          obtain ⟨st2, hs2, hrest2⟩ := hs2_ex
          have h10_res : ValidTree r st2.1 ∧ ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.wsNoY)) → False := by
            cases hr1 : Nat.beq (Nat.land dz pc.missY) pc.missY with
            | false =>
              rw [hr1] at hs2; dsimp only at hs2; cases hs2
              exact ⟨h00_res.1, fun k _ plan => r1_miss_excluded hs hinvY hz_lt hfreshY hmissY hr1 k plan⟩
            | true =>
              rw [hr1] at hs2; dsimp only at hs2
              rw [← hlenY] at hs2
              exact checkSurvC_sound hs hne_gh hinvY h3Y hz_lt hfreshY (by omega) hcont h00_res.1 hs2
          have hs3_ex : ∃ st3,
              (match Nat.beq (Nat.land dz pc.missX) pc.missX with
              | false => some st2
              | true => checkSurvC ctx pc.n pc.len pc.ox pc.mx pc.tx z dz pc.wsNoX cont st2) = some st3 ∧
              (match pc.fit11 with
              | false => some st3
              | true => checkSurvC ctx pc.n (Nat.add pc.len 1) pc.c1W pc.c2W pc.c3W z dz pc.ws cont st3) = some st' := by
            cases h3 : (match Nat.beq (Nat.land dz pc.missX) pc.missX with
              | false => some st2
              | true => checkSurvC ctx pc.n pc.len pc.ox pc.mx pc.tx z dz pc.wsNoX cont st2) with
            | none => rw [h3] at hrest2; dsimp only at hrest2; cases hrest2
            | some st3 => rw [h3] at hrest2; dsimp only at hrest2; exact ⟨st3, rfl, hrest2⟩
          obtain ⟨st3, hs3, hs4⟩ := hs3_ex
          have h01_res : ValidTree r st3.1 ∧ ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.wsNoX)) → False := by
            cases hr1 : Nat.beq (Nat.land dz pc.missX) pc.missX with
            | false =>
              rw [hr1] at hs3; dsimp only at hs3; cases hs3
              exact ⟨h10_res.1, fun k _ plan => r1_miss_excluded hs hinvX hz_lt hfreshX hmissX hr1 k plan⟩
            | true =>
              rw [hr1] at hs3; dsimp only at hs3
              rw [← hlenX] at hs3
              exact checkSurvC_sound hs hne_gh hinvX h3X hz_lt hfreshX (by omega) hcont h10_res.1 hs3
          have h11_res : ValidTree r st'.1 ∧ ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.ws)) → False := by
            cases hf11 : pc.fit11 with
            | false =>
              rw [hf11] at hs4; dsimp only at hs4; cases hs4
              have hble_f : Nat.ble (Nat.add pc.len 1) (Nat.add pc.n 2) = false := hfit11.symm.trans hf11
              have hgt11 : pc.n + 2 < pc.len + 1 := Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hble_f; exact Bool.noConfusion hble_f)
              exact ⟨h01_res.1, size_excluded hinv hz_lt hfresh (by omega)⟩
            | true =>
              rw [hf11] at hs4; dsimp only at hs4
              have hble_t : Nat.ble (Nat.add pc.len 1) (Nat.add pc.n 2) = true := hfit11.symm.trans hf11
              have hle11 : pc.len + 1 ≤ pc.n + 2 := Nat.le_of_ble_eq_true hble_t
              rw [← hlen] at hs4
              exact checkSurvC_sound hs hne_gh hinv h3W hz_lt hfresh (by omega) hcont h01_res.1 hs4
          exact ⟨h11_res.1, h10_res.2, h01_res.2, h11_res.2⟩
      refine ⟨hrest_res.1, fun _ _ U hU k hk plan => ?_⟩
      have hwx_ne_wy : toW x ≠ toW pc.y := fun e => hxy (toW_inj hx_lt hy_lt e)
      have hsetX : toWSet pc.wsNoX = (toWSet pc.ws).erase (toW x) := by
        ext w; simp only [mem_toWSet_iff hinvX, Finset.mem_erase, mem_toWSet_iff hinv]
        rw [hnoX]
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨hpw, hpne⟩ := ((dropOneW_nodup (x := x) pc.ws hinv.2).2 p).mp hp
          exact ⟨fun e => hpne (toW_inj (hinv.1 p hpw).1 hx_lt e), p, hpw, rfl⟩
        · rintro ⟨hne, p, hpw, rfl⟩
          exact ⟨p, ((dropOneW_nodup (x := x) pc.ws hinv.2).2 p).mpr ⟨hpw, fun e => hne (congrArg toW e)⟩, rfl⟩
      have hsetY : toWSet pc.wsNoY = (toWSet pc.ws).erase (toW pc.y) := by
        ext w; simp only [mem_toWSet_iff hinvY, Finset.mem_erase, mem_toWSet_iff hinv]
        rw [hnoY]
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨hpw, hpne⟩ := ((dropOneW_nodup (x := pc.y) pc.ws hinv.2).2 p).mp hp
          exact ⟨fun e => hpne (toW_inj (hinv.1 p hpw).1 hy_lt e), p, hpw, rfl⟩
        · rintro ⟨hne, p, hpw, rfl⟩
          exact ⟨p, ((dropOneW_nodup (x := pc.y) pc.ws hinv.2).2 p).mpr ⟨hpw, fun e => hne (congrArg toW e)⟩, rfl⟩
      have hsetXY : toWSet wsNoXY = ((toWSet pc.ws).erase (toW x)).erase (toW pc.y) := by
        ext w; simp only [wsNoXY, mem_toWSet_iff hinvXY, Finset.mem_erase, ← hsetX, mem_toWSet_iff hinvX]
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨hpw, hpne⟩ := ((dropOneW_nodup (x := pc.y) pc.wsNoX hinvX.2).2 p).mp hp
          exact ⟨fun e => hpne (toW_inj (hinvX.1 p hpw).1 hy_lt e), p, hpw, rfl⟩
        · rintro ⟨hne, p, hpw, rfl⟩
          exact ⟨p, ((dropOneW_nodup (x := pc.y) pc.wsNoX hinvX.2).2 p).mpr ⟨hpw, fun e => hne (congrArg toW e)⟩, rfl⟩
      by_cases hxU : toW x ∈ U <;> by_cases hyU : toW pc.y ∈ U
      · have heq : U = toWSet pc.ws := by rw [hU, Finset.insert_eq_of_mem hyU, Finset.insert_eq_of_mem hxU]
        exact hrest_res.2.2.2 k hk (heq ▸ plan)
      · have heq : U = toWSet pc.wsNoY := by
          rw [hsetY, hU]; ext w; simp only [Finset.mem_erase, Finset.mem_insert]; grind
        exact hrest_res.2.1 k hk (heq ▸ plan)
      · have heq : U = toWSet pc.wsNoX := by
          rw [hsetX, hU]; ext w; simp only [Finset.mem_erase, Finset.mem_insert]; grind
        exact hrest_res.2.2.1 k hk (heq ▸ plan)
      · have heq : U = toWSet wsNoXY := by
          rw [hsetXY, hU]; ext w; simp only [Finset.mem_erase, Finset.mem_insert]; grind
        exact h00_res.2 k hk (heq ▸ plan)
def LeaveOneEntry (ctx : Ctx) (ws : List (Nat × Nat)) (needOM : Bool)
    (e : Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat)) : Prop :=
  let (x, dx, ox, mx, tx, missX, wsNoX) := e
  (x, dx) ∈ ws ∧
  wsNoX = dropOneW x ws ∧
  (needOM = true → OnceMore3Inv ox mx tx wsNoX ctx.mm) ∧
  (∀ k, missX.testBit k = true → ctx.want.testBit k = true ∧ ∀ q ∈ wsNoX, q.2.testBit k = false)
theorem prepLeaveOne_spec {ctx : Ctx} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws)
    {c1W c2W c3W : Nat} (h3W : OnceMore3Inv c1W c2W c3W ws ctx.mm) (needOM : Bool) :
    ∀ sub : List (Nat × Nat), (∀ p ∈ sub, p ∈ ws) →
      let lo := prepLeaveOne (Nat.land (Nat.sub c1W c2W) ctx.want) needOM ws sub
      lo.map Prod.fst = sub.map Prod.fst ∧
      ∀ e ∈ lo, LeaveOneEntry ctx ws needOM e
  | [], _ => by simp [prepLeaveOne]
  | (x, dx) :: rest, hsub => by
    have hx_mem : (x, dx) ∈ ws := hsub (x, dx) List.mem_cons_self
    have ih := prepLeaveOne_spec hinv h3W needOM rest (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
    have homW := h3W.toOnceMore
    unfold prepLeaveOne
    refine ⟨by dsimp only; simp only [List.map_cons, ih.1], fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨hx_mem, rfl, ?_, ?_⟩
      · intro htr; rw [htr]; exact onceMore3All_spec (dropOneW_inv hinv)
      · intro k hk
        simp only [nland_eq, Nat.testBit_and, testBit_sub_of_sub homW.1, Bool.and_eq_true, Bool.not_eq_true'] at hk
        obtain ⟨⟨⟨ho1, hm0⟩, hwk⟩, hdxk⟩ := hk
        refine ⟨hwk, fun q hq => ?_⟩
        obtain ⟨hqw, hqne⟩ := ((dropOneW_nodup (x := x) ws hinv.2).2 q).mp hq
        cases hq2 : q.2.testBit k with
        | false => rfl
        | true =>
          obtain ⟨p, hp, _, huniq⟩ := (homW.2.2.2 k).mp ⟨ho1, hm0⟩
          have h1 : x = p.1 := huniq (x, dx) hx_mem hdxk
          have h2 : q.1 = p.1 := huniq q hqw hq2
          exact absurd (h2.trans h1.symm) hqne
    · exact ih.2 e he
theorem branchJD_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) {wpack wones wlow whigh n len : Nat} {fit00 fit01 fit11 : Bool}
    {c1W c2W c3W x dx ox mx tx missX : Nat}
    {ws wsNoX : List (Nat × Nat)} (hinv : WsInv ctx ws) (hlen : ws.length = len)
    (hpk : (wpack, wones, wlow, whigh) = packWs 0 0 0 0 ws)
    (hf00 : fit00 = Nat.ble (Nat.sub len 1) (Nat.add n 2))
    (hf01 : fit01 = Nat.ble len (Nat.add n 2))
    (hf11 : fit11 = Nat.ble (Nat.add len 1) (Nat.add n 2))
    (h3W : OnceMore3Inv c1W c2W c3W ws ctx.mm)
    (hx_ent : LeaveOneEntry ctx ws fit01 (x, dx, ox, mx, tx, missX, wsNoX))
    {cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState}
    (hcont : ∀ len' c1 c2 c3 ys st st',
      WsInv ctx ys → ys.length = len' → OnceMore3Inv c1 c2 c3 ys ctx.mm → ValidTree r st.1 →
      cont len' c1 c2 c3 ys st = some st' →
      ValidTree r st'.1 ∧ ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (toWSet ys) → False) :
    ∀ (restJ : List (Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat))) (st st' : DState),
      (∀ e ∈ restJ, LeaveOneEntry ctx ws fit01 e ∧ e.1 ≠ x) →
      ValidTree r st.1 →
      branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x
        (Nat.lor (Nat.sub ctx.mm c1W) (Nat.land (Nat.sub c1W c2W) dx))
        (Nat.lor (Nat.sub c1W c2W) (Nat.land (Nat.sub c2W c3W) dx))
        ox mx tx missX ws wsNoX cont restJ st = some st' →
      ValidTree r st'.1 ∧
      ∀ y ∈ restJ.map Prod.fst, ∀ (d : Fin 4) (U : Finset Word),
        toWSet ws = insert (toW x) (insert (toW y) U) →
        op d (toW x) (toW y) ≠ 0 → op d (toW x) (toW y) ∉ toWSet ws →
        ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (insert (op d (toW x) (toW y)) U) → False
  | [], st, st', _, hvt, hok => by
    simp only [branchJD, Option.some.injEq] at hok; subst hok
    exact ⟨hvt, fun _ hy => by cases hy⟩
  | (y, dy, oy, my, ty, missY, wsNoY) :: restJ, st, st', hrest, hvt, hok => by
    obtain ⟨hy_ent, hyx⟩ := hrest (y, dy, oy, my, ty, missY, wsNoY) List.mem_cons_self
    have hinvX : WsInv ctx wsNoX := hx_ent.2.1 ▸ dropOneW_inv hinv
    let wsNoXY := dropOneW y wsNoX
    have hinvXY : WsInv ctx wsNoXY := dropOneW_inv hinvX
    have hx_lt : x < 2 ^ 64 := (hinv.1 (x, dx) hx_ent.1).1
    have hy_lt : y < 2 ^ 64 := (hinv.1 (y, dy) hy_ent.1).1
    have hlenX : wsNoX.length + 1 = len := by rw [hx_ent.2.1, ← hlen]; exact dropOneW_length hinv.2 ⟨(x, dx), hx_ent.1, rfl⟩
    have hy_in_X : ∃ p ∈ wsNoX, p.1 = y :=
      ⟨(y, dy), by rw [hx_ent.2.1, (dropOneW_nodup ws hinv.2).2]; exact ⟨hy_ent.1, hyx⟩, rfl⟩
    have hlenXY : wsNoXY.length + 1 = wsNoX.length := dropOneW_length hinvX.2 hy_in_X
    have h3xy := onceMore3All_spec hinvXY
    have hmem_xy : ∀ u, u ∈ wsNoXY ↔ u ∈ ws ∧ u.1 ≠ x ∧ u.1 ≠ y := by
      intro u
      have h1 := (dropOneW_nodup (x := y) wsNoX hinvX.2).2 u
      have h2 := (dropOneW_nodup (x := x) ws hinv.2).2 u
      change u ∈ dropOneW y wsNoX ↔ u ∈ ws ∧ u.1 ≠ x ∧ u.1 ≠ y
      rw [h1, hx_ent.2.1, h2]
      tauto
    have heq_sub : eqPairVal (Nat.sub ctx.mm c1W) (Nat.sub c1W c2W) (Nat.sub c2W c3W) dx dy =
        Nat.sub ctx.mm (onceMore3All 0 0 0 wsNoXY).1 := by
      apply Nat.eq_of_testBit_eq; intro k
      have hbit := eqPairVal_bit hinv.2 h3W (px := (x, dx)) (py := (y, dy)) hx_ent.1 hy_ent.1 (Ne.symm hyx) k
      have hsub_xy := h3xy.toOnceMore.2.1
      have h1_xy := h3xy.toOnceMore.2.2.1 k
      rw [Bool.eq_iff_iff, hbit, testBit_sub_of_sub hsub_xy, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨hmk, hzero⟩
        refine ⟨hmk, ?_⟩
        cases ho : (onceMore3All 0 0 0 wsNoXY).1.testBit k with
        | false => rfl
        | true =>
          obtain ⟨u, hu, huk⟩ := h1_xy.mp ho
          obtain ⟨huw, hux, huy⟩ := (hmem_xy u).mp hu
          rw [hzero u huw hux huy] at huk; exact Bool.noConfusion huk
      · rintro ⟨hmk, ho0⟩
        refine ⟨hmk, fun u huw hux huy => ?_⟩
        cases huk : u.2.testBit k with
        | false => rfl
        | true =>
          have := h1_xy.mpr ⟨u, (hmem_xy u).mpr ⟨huw, hux, huy⟩, huk⟩
          rw [ho0] at this; exact Bool.noConfusion this
    unfold branchJD at hok; dsimp only at hok
    let eqXY := match fit00 with
      | false => 0
      | true => Nat.lor (Nat.lor (Nat.sub ctx.mm c1W) (Nat.land (Nat.sub c1W c2W) dx))
          (Nat.land (Nat.lor (Nat.sub c1W c2W) (Nat.land (Nat.sub c2W c3W) dx)) dy)
    let kill00 := match fit00 with | false => true | true => matrixTriple ctx eqXY
    have hkill00_t : kill00 = true → len - 1 > n + 2 ∨ ∀ (z : Word) (k : Nat), Plan {toW r.g, toW r.h} k (insert z (toWSet wsNoXY)) → False := by
      intro hk
      cases hf : fit00 with
      | false =>
        left
        have hf' : Nat.ble (len - 1) (n + 2) = false := hf00.symm.trans hf
        exact Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hf'; exact Bool.noConfusion hf')
      | true =>
        right
        have hmt : matrixTriple ctx (eqPairVal (Nat.sub ctx.mm c1W) (Nat.sub c1W c2W) (Nat.sub c2W c3W) dx dy) = true := by
          simpa [kill00, eqXY, eqPairVal, hf] using hk
        rw [heq_sub] at hmt
        exact kill00_sound hs hinvXY h3xy.toOnceMore hmt
    cases hany : (match kill00 with | false => true | true => fit01) with
    | false =>
      rw [hany] at hok; dsimp only at hok
      have hk_true : kill00 = true := by cases hk : kill00 <;> simp_all
      have hlen_gt : len > n + 2 := by
        have hble : Nat.ble len (n + 2) = false := by
          have : fit01 = false := by simpa [hk_true] using hany
          exact hf01.symm.trans this
        exact Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hble; exact Bool.noConfusion hble)
      obtain ⟨hvt', htail⟩ := branchJD_sound hs hne_gh hinv hlen hpk hf00 hf01 hf11 h3W hx_ent hcont restJ st st'
        (fun e he => hrest e (List.mem_cons_of_mem _ he)) hvt hok
      refine ⟨hvt', fun y' hy' d U hU hznz hznot k hk plan => ?_⟩
      rcases List.mem_cons.mp hy' with hyeq | hy'
      · rw [hyeq] at hU hznz hznot plan
        have hsetXY : toWSet wsNoXY = ((toWSet ws).erase (toW x)).erase (toW y) := by
          ext w; simp only [wsNoXY, mem_toWSet_iff hinvXY, Finset.mem_erase, mem_toWSet_iff hinv]
          constructor
          · rintro ⟨p, hp, rfl⟩
            obtain ⟨hpw, hpx, hpy⟩ := (hmem_xy p).mp hp
            exact ⟨fun e => hpy (toW_inj (hinv.1 p hpw).1 hy_lt e), fun e => hpx (toW_inj (hinv.1 p hpw).1 hx_lt e), p, hpw, rfl⟩
          · rintro ⟨hpy, hpx, p, hpw, rfl⟩
            exact ⟨p, (hmem_xy p).mpr ⟨hpw, fun e => hpx (congrArg toW e), fun e => hpy (congrArg toW e)⟩, rfl⟩
        by_cases hboth : toW x ∉ U ∧ toW y ∉ U
        · have heq : U = toWSet wsNoXY := by
            rw [hsetXY, hU]; ext w; simp only [Finset.mem_erase, Finset.mem_insert]
            have hne : toW x ≠ toW y := fun e => hyx (toW_inj hy_lt hx_lt e.symm)
            grind
          rcases hkill00_t hk_true with hgt00 | hkill
          · have hsz := planSize plan
            have hgc : ({toW r.g, toW r.h} : Finset Word).card ≤ 2 := Finset.card_le_two
            have hzU : op d (toW x) (toW y) ∉ U := fun hm => hznot (by rw [hU]; simp [hm])
            rw [Finset.card_insert_of_notMem hzU, heq, toWSet_card hinvXY] at hsz
            omega
          · exact hkill _ k (heq ▸ plan)
        · have hsz := planSize plan
          have hgc : ({toW r.g, toW r.h} : Finset Word).card ≤ 2 := Finset.card_le_two
          have hzU : op d (toW x) (toW y) ∉ U := fun hm => hznot (by rw [hU]; simp [hm])
          rw [Finset.card_insert_of_notMem hzU] at hsz
          have hcard : (toWSet ws).card ≤ U.card + 1 := by
            rw [hU]
            by_cases hxU : toW x ∈ U
            · rw [Finset.insert_comm, Finset.insert_eq_of_mem hxU]
              exact Finset.card_insert_le _ _
            · have hyU : toW y ∈ U := by tauto
              have hyU' : toW (y, dy, oy, my, ty, missY, wsNoY).1 ∈ U := hyU
              rw [Finset.insert_eq_of_mem hyU']
              exact Finset.card_insert_le _ _
          rw [toWSet_card hinv, hlen] at hcard
          omega
      · exact htail y' hy' d U hU hznz hznot k hk plan
    | true =>
      rw [hany] at hok; dsimp only at hok
      let missXY := match kill00 with | true => 0 | false => Nat.land eqXY ctx.want
      let pc : PairCtx := ⟨wpack, wones, wlow, whigh, n, len, fit01, fit11, c1W, c2W, c3W, ox, mx, tx, missX, oy, my, ty, missY, y, missXY, ws, wsNoX, wsNoY, kill00⟩
      have hpc : PairCtxValid r ctx pc x := by
        refine ⟨hpk, hf01, hf11, hinv, hlen, h3W, ⟨(x, dx), hx_ent.1, rfl⟩, ⟨(y, dy), hy_ent.1, rfl⟩, Ne.symm hyx,
          hx_ent.2.1, hy_ent.2.1, ?_, ?_, hkill00_t, hx_ent.2.2.2, hy_ent.2.2.2⟩
        · intro hle
          have htr : fit01 = true := hf01.trans (Nat.ble_eq_true_of_le hle)
          exact ⟨hx_ent.2.2.1 htr, hy_ent.2.2.1 htr⟩
        · intro hkf
          change kill00 = false at hkf
          have hf00t : fit00 = true := by cases hf : fit00 <;> simp_all [kill00]
          have hle00 : len - 1 ≤ n + 2 := Nat.le_of_ble_eq_true (hf00.symm.trans hf00t)
          refine ⟨hle00, fun k hk => ?_⟩
          change missXY.testBit k = true at hk
          have hmeq : missXY = Nat.land (eqPairVal (Nat.sub ctx.mm c1W) (Nat.sub c1W c2W) (Nat.sub c2W c3W) dx dy) ctx.want := by
            dsimp only [missXY, eqXY, eqPairVal]; rw [hkf, hf00t]
          rw [hmeq, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk
          obtain ⟨heqk, hwk⟩ := hk
          have hzero := ((eqPairVal_bit hinv.2 h3W (px := (x, dx)) (py := (y, dy)) hx_ent.1 hy_ent.1 (Ne.symm hyx) k).mp heqk).2
          refine ⟨hwk, fun q hq => ?_⟩
          obtain ⟨hqw, hqx, hqy⟩ := (hmem_xy q).mp hq
          exact hzero q hqw hqx hqy
      let ab := Nat.land x y
      have run_ex : ∃ st1 st2 st3 st4,
          checkZ ctx pc ab cont st = some st1 ∧
          checkZ ctx pc (Nat.sub x ab) cont st1 = some st2 ∧
          checkZ ctx pc (Nat.sub y ab) cont st2 = some st3 ∧
          checkZ ctx pc (Nat.lor x y) cont st3 = some st4 ∧
          branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x
            (Nat.lor (Nat.sub ctx.mm c1W) (Nat.land (Nat.sub c1W c2W) dx))
            (Nat.lor (Nat.sub c1W c2W) (Nat.land (Nat.sub c2W c3W) dx))
            ox mx tx missX ws wsNoX cont restJ st4 = some st' := by
        cases h1 : checkZ ctx pc ab cont st with | none => rw [h1] at hok; dsimp only at hok; cases hok | some st1 =>
        rw [h1] at hok; dsimp only at hok
        cases h2 : checkZ ctx pc (Nat.sub x ab) cont st1 with | none => rw [h2] at hok; dsimp only at hok; cases hok | some st2 =>
        rw [h2] at hok; dsimp only at hok
        cases h3 : checkZ ctx pc (Nat.sub y ab) cont st2 with | none => rw [h3] at hok; dsimp only at hok; cases hok | some st3 =>
        rw [h3] at hok; dsimp only at hok
        cases h4 : checkZ ctx pc (Nat.lor x y) cont st3 with | none => rw [h4] at hok; dsimp only at hok; cases hok | some st4 =>
        rw [h4] at hok; dsimp only at hok
        exact ⟨st1, st2, st3, st4, rfl, h2, h3, h4, hok⟩
      obtain ⟨st1, st2, st3, st4, hc0, hc1, hc2, hc3, htail_ok⟩ := run_ex
      have r0 := checkZ_sound hs hne_gh hpc (opN_lt (d := 0) hx_lt hy_lt) hcont hvt hc0
      have r1 := checkZ_sound hs hne_gh hpc (opN_lt (d := 1) hx_lt hy_lt) hcont r0.1 hc1
      have r2 := checkZ_sound hs hne_gh hpc (opN_lt (d := 2) hx_lt hy_lt) hcont r1.1 hc2
      have r3 := checkZ_sound hs hne_gh hpc (opN_lt (d := 3) hx_lt hy_lt) hcont r2.1 hc3
      obtain ⟨hvt', htail⟩ := branchJD_sound hs hne_gh hinv hlen hpk hf00 hf01 hf11 h3W hx_ent hcont restJ st4 st'
        (fun e he => hrest e (List.mem_cons_of_mem _ he)) r3.1 htail_ok
      refine ⟨hvt', fun y' hy' d U hU hznz hznot k hk plan => ?_⟩
      rcases List.mem_cons.mp hy' with hyeq | hy'
      · rw [hyeq] at hU hznz hznot plan
        have hop : op d (toW x) (toW y) = toW (opN d.val x y) := (opN_toW d hx_lt hy_lt).symm
        have hnz : opN d.val x y ≠ 0 := fun e => hznz (by rw [hop, e]; rfl)
        rw [hop] at hznot plan
        fin_cases d
        · exact r0.2 hnz hznot U hU k hk plan
        · exact r1.2 hnz hznot U hU k hk plan
        · exact r2.2 hnz hznot U hU k hk plan
        · exact r3.2 hnz hznot U hU k hk plan
      · exact htail y' hy' d U hU hznz hznot k hk plan
theorem branchID_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) {wpack wones wlow whigh n len : Nat} {fit00 fit01 fit11 : Bool}
    {c1W c2W c3W : Nat} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) (hlen : ws.length = len)
    (hpk : (wpack, wones, wlow, whigh) = packWs 0 0 0 0 ws)
    (hf00 : fit00 = Nat.ble (Nat.sub len 1) (Nat.add n 2))
    (hf01 : fit01 = Nat.ble len (Nat.add n 2))
    (hf11 : fit11 = Nat.ble (Nat.add len 1) (Nat.add n 2))
    (h3W : OnceMore3Inv c1W c2W c3W ws ctx.mm)
    {cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState}
    (hcont : ∀ len' c1 c2 c3 ys st st',
      WsInv ctx ys → ys.length = len' → OnceMore3Inv c1 c2 c3 ys ctx.mm → ValidTree r st.1 →
      cont len' c1 c2 c3 ys st = some st' →
      ValidTree r st'.1 ∧ ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (toWSet ys) → False) :
    ∀ (lo : List (Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat))) (st st' : DState),
      (lo.map Prod.fst).Nodup →
      (∀ e ∈ lo, LeaveOneEntry ctx ws fit01 e) →
      ValidTree r st.1 →
      branchID ctx wpack wones wlow whigh n len fit00 fit01 fit11
        (Nat.sub ctx.mm c1W) (Nat.sub c1W c2W) (Nat.sub c2W c3W) c1W c2W c3W ws cont lo st = some st' →
      ValidTree r st'.1 ∧
      ∀ x y, x ∈ lo.map Prod.fst → y ∈ lo.map Prod.fst → x ≠ y →
        ∀ (d : Fin 4) (U : Finset Word),
          toWSet ws = insert (toW x) (insert (toW y) U) →
          op d (toW x) (toW y) ≠ 0 → op d (toW x) (toW y) ∉ toWSet ws →
          ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (insert (op d (toW x) (toW y)) U) → False
  | [], st, st', _, _, hvt, hok => by
    simp only [branchID, Option.some.injEq] at hok; subst hok
    exact ⟨hvt, fun _ _ hx => by cases hx⟩
  | (x, dx, ox, mx, tx, missX, wsNoX) :: restI, st, st', hnd, hent, hvt, hok => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold branchID at hok; dsimp only at hok
    cases hj : branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x
        (Nat.lor (Nat.sub ctx.mm c1W) (Nat.land (Nat.sub c1W c2W) dx))
        (Nat.lor (Nat.sub c1W c2W) (Nat.land (Nat.sub c2W c3W) dx))
        ox mx tx missX ws wsNoX cont restI st with
    | none => rw [hj] at hok; dsimp only at hok; cases hok
    | some st1 =>
      rw [hj] at hok; dsimp only at hok
      have hrest : ∀ e ∈ restI, LeaveOneEntry ctx ws fit01 e ∧ e.1 ≠ x := by
        intro e he
        refine ⟨hent e (List.mem_cons_of_mem _ he), fun eq => hnd.1 (List.mem_map.mpr ⟨e, he, eq⟩)⟩
      obtain ⟨hvt1, hcur⟩ := branchJD_sound hs hne_gh hinv hlen hpk hf00 hf01 hf11 h3W
        (hent _ List.mem_cons_self) hcont restI st st1 hrest hvt hj
      obtain ⟨hvt', htail⟩ := branchID_sound hs hne_gh hinv hlen hpk hf00 hf01 hf11 h3W hcont restI st1 st' hnd.2
        (fun e he => hent e (List.mem_cons_of_mem _ he)) hvt1 hok
      refine ⟨hvt', fun a b ha hb hab d U hU hznz hznot k hk plan => ?_⟩
      simp only [List.map_cons, List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hcur b hb d U hU hznz hznot k hk plan
      · have hU' : toWSet ws = insert (toW b) (insert (toW a) U) := by rw [Finset.insert_comm, ← hU]
        have hcomm := opComm d (toW a) (toW b)
        exact hcur a ha (swapOp d) U hU' (hcomm.symm ▸ hznz) (hcomm.symm ▸ hznot) k hk (hcomm.symm ▸ plan)
      · exact htail a b ha hb hab d U hU hznz hznot k hk plan
theorem stepExclude_of_branchID {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hgnz : r.g ≠ 0) (hhnz : r.h ≠ 0) {n : Nat}
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws)
    (hstop : (match memW ctx.g ws with | true => memW ctx.h ws | false => false) = false)
    (hbr : ∀ x y, x ∈ ws.map Prod.fst → y ∈ ws.map Prod.fst → x ≠ y →
      ∀ (d : Fin 4) (U : Finset Word),
        toWSet ws = insert (toW x) (insert (toW y) U) →
        op d (toW x) (toW y) ≠ 0 → op d (toW x) (toW y) ∉ toWSet ws →
        ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (insert (op d (toW x) (toW y)) U) → False) :
    ∀ k, k ≤ n + 1 → Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
  intro k hk plan
  have hgood : ∀ v ∈ ({toW r.g, toW r.h} : Finset Word), v ≠ 0 := by
    intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv
    · exact fun e => hgnz (toW_inj hs.hg (by decide) e)
    · obtain rfl := Finset.mem_singleton.mp hv; exact fun e => hhnz (toW_inj hs.hh (by decide) e)
  generalize hS : toWSet ws = S at plan
  cases plan with
  | stop =>
    have hg_in : toW r.g ∈ toWSet ws := by rw [hS]; simp
    have hh_in : toW r.h ∈ toWSet ws := by rw [hS]; simp
    obtain ⟨pg, hpg, heqg⟩ := (mem_toWSet_iff hinv).mp hg_in
    obtain ⟨ph, hph, heqh⟩ := (mem_toWSet_iff hinv).mp hh_in
    have hmg : memW ctx.g ws = true := (memW_iff ws).mpr ⟨pg, hpg, hs.g_eq ▸ toW_inj (hinv.1 pg hpg).1 hs.hg heqg⟩
    have hmh : memW ctx.h ws = true := (memW_iff ws).mpr ⟨ph, hph, hs.h_eq ▸ toW_inj (hinv.1 ph hph).1 hs.hh heqh⟩
    rw [hmg, hmh] at hstop; exact Bool.noConfusion hstop
  | @step k' U a b d _ _ hab hfresh tail =>
    have ha_in : a ∈ toWSet ws := by rw [hS]; simp
    have hb_in : b ∈ toWSet ws := by rw [hS]; simp
    obtain ⟨pa, hpa, rfl⟩ := (mem_toWSet_iff hinv).mp ha_in
    obtain ⟨pb, hpb, rfl⟩ := (mem_toWSet_iff hinv).mp hb_in
    have hne : pa.1 ≠ pb.1 := fun e => hab (congrArg toW e)
    have hznz : op d (toW pa.1) (toW pb.1) ≠ 0 := planProper hgood tail _ (Finset.mem_insert_self ..)
    have hznot : op d (toW pa.1) (toW pb.1) ∉ toWSet ws := by rw [hS]; exact hfresh
    exact hbr pa.1 pb.1 (List.mem_map.mpr ⟨pa, hpa, rfl⟩) (List.mem_map.mpr ⟨pb, hpb, rfl⟩) hne
      d U hS hznz hznot k' (by omega) tail
theorem checkNode_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) (hgnz : r.g ≠ 0) (hhnz : r.h ≠ 0)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c) :
    ∀ (fuel len c1 c2 c3 : Nat) (ws : List (Nat × Nat)) (st st' : DState),
      WsInv ctx ws → ws.length = len → OnceMore3Inv c1 c2 c3 ws ctx.mm → ValidTree r st.1 →
      checkNode ctx fuel len c1 c2 c3 ws st = some st' →
      ValidTree r st'.1 ∧ ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet ws) → False
  | fuel, len, c1, c2, c3, ws, (tree, nextId, stream), st', hinv, hlen, h3, hvt, hok => by
    unfold checkNode at hok
    cases stream with
    | nil => simp at hok
    | cons hint rest =>
      cases hh0 : Nat.beq hint 0 with
      | true =>
        simp only [hh0] at hok
        cases hreach : (match memW ctx.g ws with | true => memW ctx.h ws | false => false) with
        | true => simp [hreach] at hok
        | false =>
          simp only [hreach] at hok
          cases fuel with
          | zero =>
            simp only [Option.some.injEq] at hok; subst hok
            have hex : ∀ k, k ≤ 0 → Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
              intro k hk plan
              have hk0 : k = 0 := by omega
              subst hk0
              generalize hS : toWSet ws = S at plan
              cases plan
              have hg_in : toW r.g ∈ toWSet ws := by rw [hS]; simp
              have hh_in : toW r.h ∈ toWSet ws := by rw [hS]; simp
              obtain ⟨pg, hpg, heqg⟩ := (mem_toWSet_iff hinv).mp hg_in
              obtain ⟨ph, hph, heqh⟩ := (mem_toWSet_iff hinv).mp hh_in
              have hmg : memW ctx.g ws = true := (memW_iff ws).mpr ⟨pg, hpg, hs.g_eq ▸ toW_inj (hinv.1 pg hpg).1 hs.hg heqg⟩
              have hmh : memW ctx.h ws = true := (memW_iff ws).mpr ⟨ph, hph, hs.h_eq ▸ toW_inj (hinv.1 ph hph).1 hs.hh heqh⟩
              rw [hmg, hmh] at hreach; exact Bool.noConfusion hreach
            have hvt' : ValidTree r (tree.set (0, sortW ws) nextId) := by
              intro idx f ws' hget k hk plan
              exact BTree_set_preserves (P := fun e : Nat × List Nat => ∀ k ≤ e.1, Plan {toW r.g, toW r.h} k (toWList e.2).toFinset → False)
                (fun k hk pl => hex k hk (toWSet_eq_of_sortW rfl ▸ pl)) tree nextId idx (f, ws')
                (fun i ⟨f0, ws0⟩ hg => hvt i f0 ws0 hg) hget k hk plan
            exact ⟨hvt', hex⟩
          | succ n =>
            dsimp only at hok
            let u1 := Nat.sub c1 c2
            let u2 := Nat.sub c2 c3
            let baseEq := Nat.sub ctx.mm c1
            let uWant := Nat.land u1 ctx.want
            let fit00 := Nat.ble (Nat.sub len 1) (Nat.add n 2)
            let fit01 := Nat.ble len (Nat.add n 2)
            let fit11 := Nat.ble (Nat.add len 1) (Nat.add n 2)
            let pk := packWs 0 0 0 0 ws
            let lo := prepLeaveOne uWant fit01 ws ws
            change (match branchID ctx pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 n len fit00 fit01 fit11 baseEq u1 u2 c1 c2 c3 ws (checkNode ctx n) lo (tree, nextId, rest) with
              | none => none
              | some (t', nid', rest') => some (t'.set (Nat.add n 1, sortW ws) nid', Nat.add nid' 1, rest')) = some st' at hok
            cases hbr : branchID ctx pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 n len fit00 fit01 fit11 baseEq u1 u2 c1 c2 c3 ws (checkNode ctx n) lo (tree, nextId, rest) with
            | none => rw [hbr] at hok; dsimp only at hok; cases hok
            | some res =>
              obtain ⟨t', nid', rest'⟩ := res
              rw [hbr] at hok; dsimp only at hok; cases hok
              have hlo := prepLeaveOne_spec hinv h3 fit01 ws (fun _ h => h)
              have hlo_nd : (lo.map Prod.fst).Nodup := hlo.1 ▸ hinv.2
              obtain ⟨hvt1, hall⟩ := branchID_sound hs hne_gh hinv hlen rfl rfl rfl rfl h3
                (fun len' c1' c2' c3' ys s1 s2 hi hl h3' hv hk => checkNode_sound hs hne_gh hgnz hhnz hcuts n len' c1' c2' c3' ys s1 s2 hi hl h3' hv hk)
                lo (tree, nextId, rest) (t', nid', rest') hlo_nd hlo.2 hvt hbr
              have hex := stepExclude_of_branchID hs hgnz hhnz hinv hreach
                (fun x y hx hy => hall x y (hlo.1 ▸ hx) (hlo.1 ▸ hy))
              have hvt' : ValidTree r (t'.set (Nat.add n 1, sortW ws) nid') := by
                intro idx f ws' hget k hk plan
                exact BTree_set_preserves (P := fun e : Nat × List Nat => ∀ k ≤ e.1, Plan {toW r.g, toW r.h} k (toWList e.2).toFinset → False)
                  (fun k hk pl => hex k hk (toWSet_eq_of_sortW rfl ▸ pl)) t' nid' idx (f, ws')
                  (fun i ⟨f0, ws0⟩ hg => hvt1 i f0 ws0 hg) hget k hk plan
              exact ⟨hvt', hex⟩
      | false =>
        simp only [hh0] at hok
        have hlh : checkLeafHint ctx fuel ws (tree, nextId, hint :: rest) = some st' := by
          unfold checkLeafHint; exact hok
        exact checkLeafHint_sound hs hcuts hinv hvt hlh
theorem checkSubsetsD_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) (hgnz : r.g ≠ 0) (hhnz : r.h ≠ 0)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c) (fuel : Nat) :
    ∀ (rest acc : List (Nat × Nat)) (len c1 c2 c3 : Nat) (st st' : DState),
      WsInv ctx (rest ++ acc) → acc.length = len → OnceMore3Inv c1 c2 c3 acc ctx.mm → ValidTree r st.1 →
      checkSubsetsD ctx fuel acc len c1 c2 c3 rest st = some st' →
      ValidTree r st'.1 ∧
      ∀ sub : List (Nat × Nat), sub.Sublist rest →
        ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet (sub ++ acc)) → False
  | [], acc, len, c1, c2, c3, st, st', hinv, hlen, h3, hvt, hok => by
    unfold checkSubsetsD at hok
    have hex_acc : ValidTree r st'.1 ∧ ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet acc) → False := by
      cases hle : Nat.ble len (Nat.add fuel 2) with
      | false =>
        simp only [hle, Option.some.injEq] at hok; subst hok
        refine ⟨hvt, fun k hk plan => ?_⟩
        have hgt : fuel + 2 < acc.length := by
          rw [hlen]; exact Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hle; exact Bool.noConfusion hle)
        have hsz := planSize plan; have hgc : ({toW r.g, toW r.h} : Finset Word).card ≤ 2 := Finset.card_le_two
        rw [toWSet_card (by simpa using hinv)] at hsz; omega
      | true =>
        simp only [hle] at hok
        cases hr1 : Nat.beq (Nat.land c1 ctx.want) ctx.want with
        | false =>
          simp only [hr1, Option.some.injEq] at hok; subst hok
          exact ⟨hvt, fun k _ plan => r1_excluded hs hinv h3.toOnceMore hr1 k plan⟩
        | true =>
          simp only [hr1] at hok
          cases hpr : pruneDegC ctx fuel len c1 c2 c3 acc with
          | true =>
            simp only [hpr, Option.some.injEq] at hok; subst hok
            have hle' : acc.length ≤ fuel + 2 := hlen ▸ Nat.le_of_ble_eq_true hle
            exact ⟨hvt, pruneDegC_sound hs hne_gh hinv h3 hle' (hlen ▸ hpr)⟩
          | false =>
            simp only [hpr] at hok
            exact checkNode_sound hs hne_gh hgnz hhnz hcuts fuel len c1 c2 c3 acc st st' hinv hlen h3 hvt hok
    refine ⟨hex_acc.1, fun sub hsub k hk plan => ?_⟩
    have hnil : sub = [] := List.sublist_nil.mp hsub
    subst hnil; exact hex_acc.2 k hk plan
  | (w, dw) :: rest, acc, len, c1, c2, c3, st, st', hinv, hlen, h3, hvt, hok => by
    unfold checkSubsetsD at hok
    cases h1 : checkSubsetsD ctx fuel acc len c1 c2 c3 rest st with
    | none => simp [h1] at hok
    | some st1 =>
      simp only [h1] at hok
      have hinv1 : WsInv ctx (rest ++ acc) := by
        refine ⟨fun p hp => hinv.1 p (List.mem_cons_of_mem _ hp), ?_⟩
        have := hinv.2; simp only [List.cons_append, List.map_cons, List.nodup_cons] at this; exact this.2
      have hinv2 : WsInv ctx (rest ++ (w, dw) :: acc) := by
        have hp : (rest ++ (w, dw) :: acc).Perm ((w, dw) :: rest ++ acc) := List.perm_middle
        exact ⟨fun p h => hinv.1 p (hp.subset h), (hp.map Prod.fst).nodup_iff.mpr hinv.2⟩
      have hdw_sub : ∀ k, dw.testBit k = true → ctx.mm.testBit k = true := by
        intro k hk
        have heq : dw = Nat.land (diffPairs w) ctx.mm := (hinv.1 (w, dw) List.mem_cons_self).2
        rw [heq, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
      have hfresh : ∀ q ∈ acc, q.1 ≠ w := by
        intro q hq heq
        have hnd := hinv.2; simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_map.mpr ⟨q, List.mem_append_right rest hq, heq⟩)
      have h3' := onceMore3_step h3 hdw_sub hfresh
      obtain ⟨hvt1, hex1⟩ := checkSubsetsD_sound hs hne_gh hgnz hhnz hcuts fuel rest acc len c1 c2 c3 st st1 hinv1 hlen h3 hvt h1
      obtain ⟨hvt2, hex2⟩ := checkSubsetsD_sound hs hne_gh hgnz hhnz hcuts fuel rest ((w, dw) :: acc) (Nat.add len 1)
        (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw)) st1 st' hinv2 (by simp [hlen]) h3' hvt1 hok
      refine ⟨hvt2, fun sub hsub k hk plan => ?_⟩
      cases hsub with
      | cons _ hsub' => exact hex1 sub hsub' k hk plan
      | cons_cons _ hsub' =>
        rename_i s'
        have heq : toWSet ((w, dw) :: s' ++ acc) = toWSet (s' ++ (w, dw) :: acc) := by
          ext v; simp only [toWSet, List.mem_toFinset, List.mem_map, List.mem_append, List.mem_cons]
          constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, by tauto, rfl⟩
        exact hex2 s' hsub' k hk (heq ▸ plan)
theorem checkSubsetsTopo_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c) (fuel : Nat) :
    ∀ (rest acc : List (Nat × Nat)) (len c1 c2 c3 : Nat) (st st' : DState),
      WsInv ctx (rest ++ acc) → acc.length = len → OnceMore3Inv c1 c2 c3 acc ctx.mm → ValidTree r st.1 →
      checkSubsetsTopo ctx fuel acc len c1 c2 c3 rest st = some st' →
      ValidTree r st'.1 ∧
      ∀ sub : List (Nat × Nat), sub.Sublist rest →
        ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet (sub ++ acc)) → False
  | [], acc, len, c1, c2, c3, st, st', hinv, hlen, h3, hvt, hok => by
    unfold checkSubsetsTopo at hok
    have hex_acc : ValidTree r st'.1 ∧ ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet acc) → False := by
      cases hle : Nat.ble len (Nat.add fuel 2) with
      | false =>
        simp only [hle, Option.some.injEq] at hok; subst hok
        refine ⟨hvt, fun k hk plan => ?_⟩
        have hgt : fuel + 2 < acc.length := by
          rw [hlen]; exact Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hle; exact Bool.noConfusion hle)
        have hsz := planSize plan; have hgc : ({toW r.g, toW r.h} : Finset Word).card ≤ 2 := Finset.card_le_two
        rw [toWSet_card (by simpa using hinv)] at hsz; omega
      | true =>
        simp only [hle] at hok
        cases hr1 : Nat.beq (Nat.land c1 ctx.want) ctx.want with
        | false =>
          simp only [hr1, Option.some.injEq] at hok; subst hok
          exact ⟨hvt, fun k _ plan => r1_excluded hs hinv h3.toOnceMore hr1 k plan⟩
        | true =>
          simp only [hr1] at hok
          cases hpr : pruneDegC ctx fuel len c1 c2 c3 acc with
          | true =>
            simp only [hpr, Option.some.injEq] at hok; subst hok
            have hle' : acc.length ≤ fuel + 2 := hlen ▸ Nat.le_of_ble_eq_true hle
            exact ⟨hvt, pruneDegC_sound hs hne_gh hinv h3 hle' (hlen ▸ hpr)⟩
          | false =>
            simp only [hpr] at hok
            exact checkLeafHint_sound hs hcuts hinv hvt hok
    refine ⟨hex_acc.1, fun sub hsub k hk plan => ?_⟩
    have hnil : sub = [] := List.sublist_nil.mp hsub
    subst hnil; exact hex_acc.2 k hk plan
  | (w, dw) :: rest, acc, len, c1, c2, c3, st, st', hinv, hlen, h3, hvt, hok => by
    unfold checkSubsetsTopo at hok
    cases h1 : checkSubsetsTopo ctx fuel acc len c1 c2 c3 rest st with
    | none => simp [h1] at hok
    | some st1 =>
      simp only [h1] at hok
      have hinv1 : WsInv ctx (rest ++ acc) := by
        refine ⟨fun p hp => hinv.1 p (List.mem_cons_of_mem _ hp), ?_⟩
        have := hinv.2; simp only [List.cons_append, List.map_cons, List.nodup_cons] at this; exact this.2
      have hinv2 : WsInv ctx (rest ++ (w, dw) :: acc) := by
        have hp : (rest ++ (w, dw) :: acc).Perm ((w, dw) :: rest ++ acc) := List.perm_middle
        exact ⟨fun p h => hinv.1 p (hp.subset h), (hp.map Prod.fst).nodup_iff.mpr hinv.2⟩
      have hdw_sub : ∀ k, dw.testBit k = true → ctx.mm.testBit k = true := by
        intro k hk
        have heq : dw = Nat.land (diffPairs w) ctx.mm := (hinv.1 (w, dw) List.mem_cons_self).2
        rw [heq, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
      have hfresh : ∀ q ∈ acc, q.1 ≠ w := by
        intro q hq heq
        have hnd := hinv.2; simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_map.mpr ⟨q, List.mem_append_right rest hq, heq⟩)
      have h3' := onceMore3_step h3 hdw_sub hfresh
      obtain ⟨hvt1, hex1⟩ := checkSubsetsTopo_sound hs hne_gh hcuts fuel rest acc len c1 c2 c3 st st1 hinv1 hlen h3 hvt h1
      obtain ⟨hvt2, hex2⟩ := checkSubsetsTopo_sound hs hne_gh hcuts fuel rest ((w, dw) :: acc) (Nat.add len 1)
        (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw)) st1 st' hinv2 (by simp [hlen]) h3' hvt1 hok
      refine ⟨hvt2, fun sub hsub k hk plan => ?_⟩
      cases hsub with
      | cons _ hsub' => exact hex1 sub hsub' k hk plan
      | cons_cons _ hsub' =>
        rename_i s'
        have heq : toWSet ((w, dw) :: s' ++ acc) = toWSet (s' ++ (w, dw) :: acc) := by
          ext v; simp only [toWSet, List.mem_toFinset, List.mem_map, List.mem_append, List.mem_cons]
          constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, by tauto, rfl⟩
        exact hex2 s' hsub' k hk (heq ▸ plan)
theorem isStrictSorted64_spec : ∀ xs : List Nat, isStrictSorted64 xs = true →
    xs.Nodup ∧ ∀ x ∈ xs, x < 2 ^ 64
  | [], _ => ⟨List.nodup_nil, by simp⟩
  | [x], h => by
    unfold isStrictSorted64 at h
    have hle : x ≤ full64 := Nat.le_of_ble_eq_true h
    exact ⟨List.nodup_singleton x, fun y hy => by rw [List.mem_singleton.mp hy]; exact Nat.lt_of_le_of_lt hle (by decide)⟩
  | x :: y :: rest, h => by
    unfold isStrictSorted64 at h
    cases hlt : Nat.blt x y with
    | false => rw [hlt] at h; exact Bool.noConfusion h
    | true =>
      rw [hlt] at h; dsimp only at h
      obtain ⟨hnd, hlt_all⟩ := isStrictSorted64_spec (y :: rest) h
      have hxy : x < y := Nat.le_of_ble_eq_true hlt
      have hall_gt : ∀ z ∈ y :: rest, x < z := by
        have mono : ∀ a l, isStrictSorted64 (a :: l) = true → ∀ z ∈ l, a < z := by
          intro a l; induction l generalizing a with
          | nil => intro _ _ hz; cases hz
          | cons b ls ih =>
            intro hs z hz
            unfold isStrictSorted64 at hs
            cases hab : Nat.blt a b with
            | false => rw [hab] at hs; exact Bool.noConfusion hs
            | true =>
              rw [hab] at hs; dsimp only at hs
              have hltab : a < b := Nat.le_of_ble_eq_true hab
              rcases List.mem_cons.mp hz with rfl | hz
              · exact hltab
              · exact Nat.lt_trans hltab (ih b hs z hz)
        intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact Nat.lt_trans hxy (mono y rest h z hz)
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl x (hall_gt x hmem), hnd⟩, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.lt_trans hxy (hlt_all y List.mem_cons_self)
      · exact hlt_all z hz
theorem checkBatch_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) (hgnz : r.g ≠ 0) (hhnz : r.h ≠ 0)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c) :
    ∀ (idx : Nat) (t : BTree (Nat × List Nat)) (batch : List (Nat × List Nat × List Nat)),
      ValidTree r t →
      checkBatch ctx idx t batch = true →
      ValidTree r (insertBatch idx t batch)
  | _, t, [], hvt, _ => hvt
  | idx, t, (fuel, wsRaw, hints) :: rest, hvt, hok => by
    unfold checkBatch at hok
    cases h1 : checkOneTopoNode ctx t fuel wsRaw hints with
    | false => rw [h1] at hok; exact Bool.noConfusion hok
    | true =>
      rw [h1] at hok; dsimp only at hok
      have hex : ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWList wsRaw).toFinset → False := by
        unfold checkOneTopoNode at h1
        dsimp only at h1
        cases hss : isStrictSorted64 wsRaw with
        | false => rw [hss] at h1; exact Bool.noConfusion h1
        | true =>
          rw [hss] at h1; dsimp only at h1
          obtain ⟨hnd, hlt⟩ := isStrictSorted64_spec wsRaw hss
          let ws := wsRaw.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))
          have hmap : ws.map Prod.fst = wsRaw := by simp [ws, List.map_map, Function.comp_def]
          have hinv : WsInv ctx ws := ⟨by intro p hp; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp; exact ⟨hlt w hw, rfl⟩, hmap ▸ hnd⟩
          have hset : toWSet ws = (toWList wsRaw).toFinset := by rw [toWSet_eq_toFinset, hmap]
          rw [← hset]
          cases hreach : (match memW ctx.g ws with | true => memW ctx.h ws | false => false) with
          | true =>
            have hreach' := hreach; dsimp only [ws] at hreach'
            rw [hreach'] at h1; dsimp only at h1; exact Bool.noConfusion h1
          | false =>
            have hreach' := hreach; dsimp only [ws] at hreach'
            rw [hreach'] at h1; dsimp only at h1
            cases fuel with
            | zero =>
              intro k hk plan
              have hk0 : k = 0 := by omega
              subst hk0
              generalize hS : toWSet ws = S at plan
              cases plan
              have hg_in : toW r.g ∈ toWSet ws := by rw [hS]; simp
              have hh_in : toW r.h ∈ toWSet ws := by rw [hS]; simp
              obtain ⟨pg, hpg, heqg⟩ := (mem_toWSet_iff hinv).mp hg_in
              obtain ⟨ph, hph, heqh⟩ := (mem_toWSet_iff hinv).mp hh_in
              have hmg : memW ctx.g ws = true := (memW_iff ws).mpr ⟨pg, hpg, hs.g_eq ▸ toW_inj (hinv.1 pg hpg).1 hs.hg heqg⟩
              have hmh : memW ctx.h ws = true := (memW_iff ws).mpr ⟨ph, hph, hs.h_eq ▸ toW_inj (hinv.1 ph hph).1 hs.hh heqh⟩
              rw [hmg, hmh] at hreach; exact Bool.noConfusion hreach
            | succ n =>
              dsimp only at h1
              let pm := onceMore3All 0 0 0 ws
              have h3 := onceMore3All_spec hinv
              let u1 := Nat.sub pm.1 pm.2.1
              let u2 := Nat.sub pm.2.1 pm.2.2
              let baseEq := Nat.sub ctx.mm pm.1
              let fit00 := Nat.ble (Nat.sub ws.length 1) (Nat.add n 2)
              let fit01 := Nat.ble ws.length (Nat.add n 2)
              let fit11 := Nat.ble (Nat.add ws.length 1) (Nat.add n 2)
              let pk := packWs 0 0 0 0 ws
              let lo := prepLeaveOne (Nat.land u1 ctx.want) fit01 ws ws
              cases hbr : branchID ctx pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 n ws.length fit00 fit01 fit11 baseEq u1 u2 pm.1 pm.2.1 pm.2.2 ws
                  (fun _ _ _ _ ys s => checkLeafHint ctx n ys s) lo (t, 0, hints) with
              | none =>
                have hbr' := hbr; dsimp only [ws, pm, u1, u2, baseEq, fit00, fit01, fit11, pk, lo] at hbr'
                rw [hbr'] at h1; dsimp only at h1; exact Bool.noConfusion h1
              | some st' =>
                have hlo := prepLeaveOne_spec hinv h3 fit01 ws (fun _ h => h)
                obtain ⟨_, hall⟩ := branchID_sound hs hne_gh hinv rfl rfl rfl rfl rfl h3
                  (fun _ _ _ _ ys s1 s2 hi _ _ hv hk => checkLeafHint_sound hs hcuts hi hv hk)
                  lo (t, 0, hints) st' (hlo.1 ▸ hinv.2) hlo.2 hvt hbr
                exact stepExclude_of_branchID hs hgnz hhnz hinv hreach
                  (fun x y hx hy => hall x y (hlo.1 ▸ hx) (hlo.1 ▸ hy))
      have hvt1 : ValidTree r (t.set (fuel, wsRaw) idx) := by
        intro j f ws' hget k hk plan
        exact BTree_set_preserves (P := fun e : Nat × List Nat => ∀ k ≤ e.1, Plan {toW r.g, toW r.h} k (toWList e.2).toFinset → False)
          hex t idx j (f, ws') (fun i ⟨f0, ws0⟩ hg => hvt i f0 ws0 hg) hget k hk plan
      exact checkBatch_sound hs hne_gh hgnz hhnz hcuts (Nat.add idx 1) (t.set (fuel, wsRaw) idx) rest hvt1 hok
theorem lower_of_subsets {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hgnz : r.g ≠ 0) (hhnz : r.h ≠ 0) (hlb : 0 < r.lb)
    (_hblt : ∀ w ∈ r.base, w < 2 ^ 64)
    (hall : ∀ sub : List (Nat × Nat), sub.Sublist (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))) →
      ∀ k, k ≤ Nat.sub r.lb 1 → Plan {toW r.g, toW r.h} k (toWSet sub) → False) :
    Lower (toW r.g) (toW r.h) r.lb (toWList r.base) := by
  intro t ht sup
  have hgood : ∀ w ∈ ({toW r.g, toW r.h} : Finset Word), w ≠ 0 := by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
    · exact fun e => hgnz (toW_inj hs.hg (by decide) e)
    · obtain rfl := Finset.mem_singleton.mp hw; exact fun e => hhnz (toW_inj hs.hh (by decide) e)
  obtain ⟨k, U, hk, plan, hUsub⟩ := supplyPlan hgood sup
  let baseP := r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))
  let sub := baseP.filter (fun p => decide (toW p.1 ∈ U))
  have hsub_eq : toWSet sub = U := by
    ext w
    simp only [toWSet, sub, baseP, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨_, hpin⟩, rfl⟩; exact hpin
    · intro hw
      have hmem := List.mem_toFinset.mp (hUsub hw)
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact False.elim (planProper hgood plan 0 hw rfl)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
        exact ⟨(x, Nat.land (diffPairs x) ctx.mm), ⟨⟨x, hx, rfl⟩, hw⟩, rfl⟩
  exact hall sub List.filter_sublist k (by change k ≤ r.lb - 1; omega) (hsub_eq ▸ plan)
theorem seqProof {p q : Prop} (_ : p) (hq : q) : q := hq
def factsN (r : RestN) (anc : Fin 64) : Bool :=
  Nat.ble r.mask full64 &&
  Nat.beq (Nat.land r.g r.mask) r.g &&
  Nat.beq (Nat.land r.h r.mask) r.h &&
  !(Nat.beq r.g r.h) && !(Nat.beq r.g 0) && !(Nat.beq r.h 0) &&
  Nat.beq r.anchorBit (Nat.shiftLeft 1 anc.val) &&
  decide r.base.Nodup &&
  r.base.all (fun w => Nat.ble w full64) &&
  Nat.ble 1 r.lb
theorem factsN_spec {r : RestN} {anc : Fin 64} (hf : factsN r anc = true) :
    r.mask < 2 ^ 64 ∧
    (∀ i, r.g.testBit i = true → r.mask.testBit i = true) ∧
    (∀ i, r.h.testBit i = true → r.mask.testBit i = true) ∧
    r.g ≠ r.h ∧ r.g ≠ 0 ∧ r.h ≠ 0 ∧
    r.anchorBit = Nat.shiftLeft 1 anc.val ∧
    r.base.Nodup ∧ (∀ w ∈ r.base, w < 2 ^ 64) ∧ 0 < r.lb := by
  simp only [factsN, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hgs⟩, hhs⟩, hne⟩, hgnz⟩, hhnz⟩, hanc⟩, hnd⟩, hblt⟩, hlb⟩ := hf
  have hm_lt : r.mask < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hm) (by decide)
  have hgsub : ∀ i, r.g.testBit i = true → r.mask.testBit i = true := by
    intro i hi; have := congrArg (fun x => x.testBit i) (Nat.eq_of_beq_eq_true hgs)
    rw [nland_eq, Nat.testBit_and, hi, Bool.true_and] at this; exact this
  have hhsub : ∀ i, r.h.testBit i = true → r.mask.testBit i = true := by
    intro i hi; have := congrArg (fun x => x.testBit i) (Nat.eq_of_beq_eq_true hhs)
    rw [nland_eq, Nat.testBit_and, hi, Bool.true_and] at this; exact this
  refine ⟨hm_lt, hgsub, hhsub, nbeq_false.mp hne, nbeq_false.mp hgnz,
    nbeq_false.mp hhnz, Nat.eq_of_beq_eq_true hanc, hnd, ?_, Nat.le_of_ble_eq_true hlb⟩
  intro w hw; exact Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true (hblt w hw)) (by decide)
theorem bAndL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b ▸ h).1
theorem bAndR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b ▸ h).2
theorem restValid_nil : ∀ c ∈ ([] : List RestN), RestValid c := fun _ h => by cases h
theorem restValid_cons {x : RestN} {xs : List RestN} (hx : RestValid x) (hxs : ∀ c ∈ xs, RestValid c) :
    ∀ c ∈ x :: xs, RestValid c := fun c hc => (List.mem_cons.mp hc).elim (· ▸ hx) (hxs c)
theorem packD_raw (r : RestN) (anc : Fin 64) (ds : List RestN) (stream : List Nat)
    (hds : ∀ c ∈ ds, RestValid c)
    (hf : factsN r anc = true) (hpass : checkMaskD r ds stream = true) : RestValid r := by
  obtain ⟨hm, hgs, hhs, hne, hgnz, hhnz, hanc, hnd, hblt, hlb⟩ := factsN_spec hf
  let ctx := makeCtx r ds
  have hs : CtxSpec r ctx := makeCtx_spec r ds hm hgs hhs
  have hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c :=
    BTree_ofList_preserves (P := RestValid) hds
  unfold checkMaskD at hpass
  dsimp only at hpass
  change (match checkSubsetsD ctx (Nat.sub r.lb 1) [] 0 0 0 0 (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))) (.empty, 0, stream) with
    | some _ => true | none => false) = true at hpass
  cases hsub : checkSubsetsD ctx (Nat.sub r.lb 1) [] 0 0 0 0 (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))) (.empty, 0, stream) with
  | none => rw [hsub] at hpass; exact Bool.noConfusion hpass
  | some st' =>
    have hinv0 : WsInv ctx (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm)) ++ []) := by
      simp only [List.append_nil]
      refine ⟨fun p hp => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp; exact ⟨hblt w hw, rfl⟩, ?_⟩
      simpa [List.map_map, Function.comp_def] using hnd
    have hvt0 : ValidTree r .empty := fun _ _ _ h => by cases h
    obtain ⟨_, hall⟩ := checkSubsetsD_sound hs hne hgnz hhnz hcuts (Nat.sub r.lb 1) _ [] 0 0 0 0 _ st' hinv0 rfl (onceMore3_nil ctx.mm) hvt0 hsub
    have hlow := lower_of_subsets hs hgnz hhnz hlb hblt (fun sub hs' => by simpa using hall sub hs')
    exact ⟨hm, hs.hg, hs.hh, hgnz, hhnz, ⟨anc, hanc⟩, hblt, hlow⟩
theorem packTopo_raw (r : RestN) (anc : Fin 64) (ds : List RestN) (t : BTree (Nat × List Nat)) (rootHints : List Nat)
    (hds : ∀ c ∈ ds, RestValid c)
    (hf : factsN r anc = true)
    (hvt : ValidTree r t)
    (hroot : checkTopoRoot r (makeCtx r ds) t rootHints = true) : RestValid r := by
  obtain ⟨hm, hgs, hhs, hne, hgnz, hhnz, hanc, hnd, hblt, hlb⟩ := factsN_spec hf
  let ctx := makeCtx r ds
  have hs : CtxSpec r ctx := makeCtx_spec r ds hm hgs hhs
  have hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c :=
    BTree_ofList_preserves (P := RestValid) hds
  unfold checkTopoRoot at hroot
  dsimp only at hroot
  change (match checkSubsetsTopo ctx (Nat.sub r.lb 1) [] 0 0 0 0 (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))) (t, 0, rootHints) with
    | some _ => true | none => false) = true at hroot
  cases hsub : checkSubsetsTopo ctx (Nat.sub r.lb 1) [] 0 0 0 0 (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))) (t, 0, rootHints) with
  | none => rw [hsub] at hroot; exact Bool.noConfusion hroot
  | some st' =>
    have hinv0 : WsInv ctx (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm)) ++ []) := by
      simp only [List.append_nil]
      refine ⟨fun p hp => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp; exact ⟨hblt w hw, rfl⟩, ?_⟩
      simpa [List.map_map, Function.comp_def] using hnd
    obtain ⟨_, hall⟩ := checkSubsetsTopo_sound hs hne hcuts (Nat.sub r.lb 1) _ [] 0 0 0 0 _ st' hinv0 rfl (onceMore3_nil ctx.mm) hvt hsub
    have hlow := lower_of_subsets hs hgnz hhnz hlb hblt (fun sub hs' => by simpa using hall sub hs')
    exact ⟨hm, hs.hg, hs.hh, hgnz, hhnz, ⟨anc, hanc⟩, hblt, hlow⟩
theorem extendValidTree_raw (r : RestN) (anc : Fin 64) (ds : List RestN) (idx : Nat) (t : BTree (Nat × List Nat))
    (batch : List (Nat × List Nat × List Nat))
    (hds : ∀ c ∈ ds, RestValid c)
    (hf : factsN r anc = true) (hvt : ValidTree r t)
    (hok : checkBatch (makeCtx r ds) idx t batch = true) :
    ValidTree r (insertBatch idx t batch) := by
  obtain ⟨hm, hgs, hhs, hne, hgnz, hhnz, _, _, _, _⟩ := factsN_spec hf
  let ctx := makeCtx r ds
  have hs : CtxSpec r ctx := makeCtx_spec r ds hm hgs hhs
  have hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c :=
    BTree_ofList_preserves (P := RestValid) hds
  exact checkBatch_sound hs hne hgnz hhnz hcuts idx t batch hvt hok
def goal : Word := 0xeeeceecceae0eac0
def other : Word := 0xfefefeaafeeefeaa
def raw : List Word := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def pins : List Nat := [584, 388, 386, 577, 1349, 2178]
theorem pinOK : raw.all (fun w => singleOK raw w goal (pins.getD (raw.idxOf w) 0)) = true := by decide +kernel
theorem goodGoals : ∀ v ∈ ({goal,other} : Finset _), v ≠ 0 := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro v (rfl|rfl) <;> decide
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem rowFromExclusion (root : Excluded goal other 11 raw) : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1230346034297640255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374403540093173418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  rintro ⟨C,fan,budget,_,u,v,_,_,wa,wb⟩
  let final := C.gates.foldl hcsStep raw
  let input (i : Fin 64) (j : Fin 6) := i.val.testBit j.val
  have eqraw : ∀ i : Fin 64, raw.map (fun w => w.getLsbD i.val) = List.ofFn (input i) := by decide +kernel
  have bits (i : Fin 64) : final.map (fun w => w.getLsbD i.val) = C.wires (List.ofFn (input i)) := by
    change (C.gates.foldl hcsStep raw).map _ = _
    rw [hcsFoldBits raw i C.gates fan,eqraw]
    rfl
  have readWord (w : Word) (num id : Nat)
      (correct : ∀ i : Fin 64, w.getLsbD i.val = num.testBit (tableIndex (input i)))
      (given : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD id false = num.testBit (tableIndex x)) :
      final.getD id 0 = w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hcsGetDBit,bits ⟨i,hi⟩,correct ⟨i,hi⟩]
    exact given _
  have ra := readWord 0x11131133151f153f 1230346034297640255 u (by decide +kernel) wa
  have rb := readWord 0xfefefeaafeeefeaa 18374403540093173418 v (by decide +kernel) wb
  have mem (w : Word) (j : Nat) (nz : w ≠ 0) (eq : final.getD j 0 = w) : w ∈ final := by
    have h := getMem final j
    rwa [eq,or_iff_right nz] at h
  have ma := mem _ _ (by decide) ra
  have mb := mem _ _ (by decide) rb
  have present : ∀ w ∈ ({goal,other} : Finset _), w ∈ final.map PEqualNP.Outside.L_meta_98956.norm := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro w (rfl|rfl)
    · exact (by decide : PEqualNP.Outside.L_meta_98956.norm 0x11131133151f153f = goal) ▸ List.mem_map_of_mem ma
    · exact (by decide : PEqualNP.Outside.L_meta_98956.norm 0xfefefeaafeeefeaa = other) ▸ List.mem_map_of_mem mb
  obtain ⟨k,S,hk,p,sub⟩ := extract _ goodGoals raw C.gates fan present
  have ns : raw.map PEqualNP.Outside.L_meta_98956.norm = raw := by decide
  rw [ns] at sub
  have start : S = raw.toFinset := by
    ext w
    constructor
    · exact fun hw => List.mem_toFinset.mpr (sub w hw)
    · intro hw
      obtain ⟨i,j,up,only⟩ := singleSound (List.all_eq_true.mp pinOK w (List.mem_toFinset.mp hw))
      obtain ⟨z,hz,changes⟩ := backwardRise p (show ∃ x ∈ ({goal,other} : Finset _), validChange x i j from ⟨goal,by simp,up⟩)
      simpa [only z (List.mem_toFinset.mpr (sub z hz)) changes] using hz
  have ordered : ∀ z ∈ raw, nondecreasing z := by
    simp only [raw,List.mem_cons,List.not_mem_nil,or_false]
    rintro w (rfl|rfl|rfl|rfl|rfl|rfl) <;> unfold nondecreasing <;> decide
  have strict : binCount C.gates < C.gates.length := by
    rcases countStrictOrOrdered C.gates raw (fun q he => (fan q he).1) ordered with h|h
    · exact h
    · exact False.elim ((by decide : ¬ ((0x11131133151f153f : Word).getLsbD 0 = true → (0x11131133151f153f : Word).getLsbD 63 = true)) (h _ ma))
  change C.gates.length ≤ 12 at budget
  exact root k (by omega) (start ▸ p)
def r0 : RestN := ⟨0x33333300,0x100,0x22202200,0x32223200,[0x330000,0x22222200,0x30303000,0x33330000],4⟩
def r1 : RestN := ⟨0x11005500110055,0x1,0x4400000040,0x10000000000000,[0x4400000044,0x10005000100050,0x11000000110000,0x11005500000000],4⟩
def r2 : RestN := ⟨0xbbbb,0x1,0xaa80,0xbaaa,[0x8888,0xaaaa,0xb0b0,0xbb00],5⟩
def r3 : RestN := ⟨0x333333,0x1,0x202200,0x223222,[0x3300,0x222222,0x303030,0x330000],5⟩
def r4 : RestN := ⟨0x33ff0000,0x10000,0x22e00000,0x32ee0000,[0xcc0000,0x22aa0000,0x30f00000,0x33000000],5⟩
def r5 : RestN := ⟨0x3f3f0000,0x10000,0x2a200000,0x3e2e0000,[0xc0c0000,0x2a2a0000,0x30300000,0x3f000000],5⟩
def r6 : RestN := ⟨0x55554444,0x4,0x40404040,0x54444400,[0x11110000,0x50504040,0x55004400,0x55550000],5⟩
def r7 : RestN := ⟨0xfcfc0000,0x40000,0xe8e00000,0x100000,[0x30300000,0xa8a80000,0xf0f00000,0xfc000000],5⟩
def r8 : RestN := ⟨0xa0a00000f0f,0x1,0xa0800000a00,0xa0a00000e0a,[0x80800000c0c,0xa0000000f00,0xa0a00000000,0xa0a00000a0a],5⟩
def r9 : RestN := ⟨0x30303000303030,0x10,0x20200000202000,0x30302000203020,[0x300000003000,0x20202000202020,0x30000000300000,0x30303000000000],5⟩
def r10 : RestN := ⟨0x33333300000000,0x100000000,0x20220000000000,0x32322200000000,[0x330000000000,0x22222200000000,0x30303000000000,0x33000000000000],5⟩
def r11 : RestN := ⟨0x55004400550044,0x4,0x44004400400040,0x54000000440000,[0x11000000110000,0x50004000500040,0x55000000550000,0x55004400000000],5⟩
def r12 : RestN := ⟨0x55005500550000,0x10000,0x44004400400000,0x54000000440000,[0x5500000000,0x44004400440000,0x50005000500000,0x55005500000000],5⟩
def r13 : RestN := ⟨0x5f0000005f0000,0x10000,0x4c000000400000,0x5e0000004e0000,[0xa0000000a0000,0x4c0000004c0000,0x50000000500000,0x5f000000000000],5⟩
def r14 : RestN := ⟨0xbb000000bb0000,0x10000,0xa8000000a00000,0xba000000aa0000,[0x88000000880000,0xaa000000aa0000,0xb0000000b00000,0xbb000000000000],5⟩
def r15 : RestN := ⟨0xfa000000fa0000,0x20000,0xe8000000e00000,0x100000,[0x50000000500000,0xc8000000c80000,0xf0000000f00000,0xfa000000000000],5⟩
def r16 : RestN := ⟨0x1010101030303030,0x10,0x20202000,0x1010100030203020,[0x20202020,0x1000100030003000,0x1010000030300000,0x1010101000000000],5⟩
def r17 : RestN := ⟨0x3333000030300000,0x100000,0x2220000020200000,0x3232000030200000,[0x303000000000000,0x2222000020200000,0x3300000030000000,0x3333000000000000],5⟩
def r18 : RestN := ⟨0x5511000055110000,0x10000,0x4400000040000000,0x5410000054000000,[0x4400000044000000,0x5010000050100000,0x5500000055000000,0x5511000000000000],5⟩
def r19 : RestN := ⟨0x5550000055500000,0x100000,0x4440000040400000,0x5450000054400000,[0x500000005000000,0x4440000044400000,0x5500000055000000,0x5550000000000000],5⟩
def r20 : RestN := ⟨0xffaa000000000000,0x2000000000000,0xeea8000000000000,0x100000000000000,[0x5500000000000000,0xcc88000000000000,0xf0a0000000000000,0xff00000000000000],5⟩
def r21 : RestN := ⟨0xf0f0f0,0x10,0xe0e0c0,0xe0f0a0,[0xf000,0xa0a0a0,0xc0c0c0,0xf00000],6⟩
def r22 : RestN := ⟨0x30f030f0,0x10,0x20e020c0,0x30e030a0,[0xc000c0,0x20a020a0,0x30003000,0x30f00000],6⟩
def r23 : RestN := ⟨0x70707070,0x10,0x60606040,0x70607020,[0x20202020,0x40404040,0x70007000,0x70700000],6⟩
def r24 : RestN := ⟨0xff330000,0x10000,0xea200000,0xfe220000,[0xaa220000,0xcc000000,0xf0300000,0xff000000],6⟩
def r25 : RestN := ⟨0x3f0000003f0000,0x10000,0x2c000000200000,0x3e0000002e0000,[0xc0000000c0000,0x2a0000002a0000,0x30000000300000,0x3f000000000000],6⟩
def r26 : RestN := ⟨0x77000000770000,0x10000,0x64000000600000,0x76000000660000,[0x22000000220000,0x44000000440000,0x70000000700000,0x77000000000000],6⟩
def r27 : RestN := ⟨0xff000000550000,0x10000,0xec000000400000,0xfe000000440000,[0xaa000000000000,0xcc000000440000,0xf0000000500000,0xff000000000000],6⟩
def r28 : RestN := ⟨0x55550000555500,0x100,0x44440000404000,0x54540000445400,[0x44440000444400,0x50500000505000,0x55000000550000,0x55550000000000],5⟩
def r29 : RestN := ⟨0x66006600660066,0x2,0x64004400600040,0x4400000044,[0x44004400440044,0x60006000600060,0x66000000660000,0x66006600000000],5⟩
def r30 : RestN := ⟨0xff0000ff00,0x100,0xcc0000ea00,0xaa0000fe00,[0xaa0000aa00,0xcc0000cc00,0xf00000f000,0xff00000000],7⟩
def r31 : RestN := ⟨0xeeeeeeee,0x2,0xeae0eac0,0x44,[0x44444444,0xcccccccc,0xe0e0e0e0,0xee00ee00,0xeeee0000],6⟩
def r32 : RestN := ⟨0xff55ff55,0x1,0xea40ea40,0xfe44fe00,[0xaa00aa00,0xcc44cc44,0xf050f050,0xff00ff00,0xff550000],7⟩
def r33 : RestN := ⟨0xff330000ff33,0x1,0xee000000ea00,0xfe220000fe22,[0xaa220000aa22,0xcc000000cc00,0xf0300000f030,0xff000000ff00,0xff3300000000],7⟩
def r34 : RestN := ⟨0xf000f00ff00ff,0x1,0xc000c00e000c0,0xe000a00ee00aa,[0xf000f0,0xa000a00aa00aa,0xc000c00cc00cc,0xf000000ff0000,0xf000f00000000],7⟩
def r35 : RestN := ⟨0x3300ff003300ff,0x1,0x2000cc002000c0,0x3200aa002200aa,[0xcc000000cc,0x2200aa002200aa,0x3000f0003000f0,0x33000000330000,0x3300ff00000000],7⟩
def r36 : RestN := ⟨0x33333300333333,0x1,0x20220000202200,0x32322200223222,[0x330000003300,0x22222200222222,0x30303000303030,0x33000000330000,0x33333300000000],7⟩
def r37 : RestN := ⟨0x55005555555555,0x1,0x44004440404040,0x54000054445400,[0x55005500,0x44004444444444,0x50005050505050,0x55000055550000,0x55005500000000],7⟩
def r38 : RestN := ⟨0x55555500555555,0x1,0x44444400404040,0x54540000445400,[0x550000005500,0x44444400444444,0x50505000505050,0x55000000550000,0x55555500000000],7⟩
def r39 : RestN := ⟨0x55ff000055ff00,0x100,0x44ee000040ea00,0x54fe000044fe00,[0xaa000000aa00,0x44cc000044cc00,0x50f0000050f000,0x55000000550000,0x55ff0000000000],7⟩
def r40 : RestN := ⟨0xaaff0000aaff00,0x100,0xa8ee0000a0ea00,0xaafe0000aafe00,[0x88cc000088cc00,0xa0f00000a0f000,0xaa000000aa0000,0xaaaa0000aaaa00,0xaaff0000000000],7⟩
def r41 : RestN := ⟨0xbb00bb00bb00bb,0x1,0xa8008800a00080,0xba00aa00aa00aa,[0x88008800880088,0xaa00aa00aa00aa,0xb000b000b000b0,0xbb000000bb0000,0xbb00bb00000000],7⟩
def r42 : RestN := ⟨0xf0ff0000f0ff00,0x100,0xe0ee0000e0ea00,0xf0fe0000e0fe00,[0xa0aa0000a0aa00,0xc0cc0000c0cc00,0xf0000000f00000,0xf0f00000f0f000,0xf0ff0000000000],7⟩
def r43 : RestN := ⟨0xfa00fa00fa00fa,0x2,0xe800c800e000c0,0x5000100050,[0x50005000500050,0xc800c800c800c8,0xf000f000f000f0,0xfa000000fa0000,0xfa00fa00000000],7⟩
def r44 : RestN := ⟨0xff00ff00aa00aa,0x2,0xec00cc00a00080,0x1005500000000,[0x55005500000000,0xcc00cc00880088,0xf000f000a000a0,0xff000000aa0000,0xff00ff00000000],7⟩
def r45 : RestN := ⟨0xff00ff00f000f0,0x10,0xec00cc00e000c0,0xfe00aa00e000a0,[0xf000f00000000,0xaa00aa00a000a0,0xcc00cc00c000c0,0xff000000f00000,0xff00ff00000000],7⟩
def r46 : RestN := ⟨0xffffff00000000,0x100000000,0xeceecc00000000,0xfefeaa00000000,[0xff0000000000,0xaaaaaa00000000,0xcccccc00000000,0xf0f0f000000000,0xff000000000000],7⟩
def r47 : RestN := ⟨0xfff0fff00000000,0x100000000,0xeec0ecc00000000,0xefe0eaa00000000,[0xf000f000000000,0xaaa0aaa00000000,0xccc0ccc00000000,0xf000f0000000000,0xfff000000000000],7⟩
def r48 : RestN := ⟨0x1111111133333333,0x1,0x22202200,0x1010100032223222,[0x22222222,0x1010101030303030,0x1100110033003300,0x1111000033330000,0x1111111100000000],7⟩
def r49 : RestN := ⟨0x1155115511551155,0x1,0x44004400400040,0x1054100010441000,[0x44004400440044,0x1050105010501050,0x1100110011001100,0x1155000011550000,0x1155115500000000],7⟩
def r50 : RestN := ⟨0x333333330c0c0c0c,0x4,0x2220220008000800,0x323232220c0c0c08,[0x2222222208080808,0x3030303000000000,0x330033000c000c00,0x333300000c0c0000,0x3333333300000000],7⟩
def r51 : RestN := ⟨0x3333333330303030,0x10,0x2220220020202000,0x3232322230203020,[0x303030300000000,0x2222222220202020,0x3300330030003000,0x3333000030300000,0x3333333300000000],7⟩
def r52 : RestN := ⟨0x3f3f3f3f00000000,0x100000000,0x2e2c2e0c00000000,0x3e3e3e2a00000000,[0xc0c0c0c00000000,0x2a2a2a2a00000000,0x3030303000000000,0x3f003f0000000000,0x3f3f000000000000],7⟩
def r53 : RestN := ⟨0x5050555550505555,0x1,0x4040444440404040,0x5050540050405400,[0x4040444440404444,0x5000550050005500,0x5050000050500000,0x5050505050505050,0x5050555500000000],7⟩
def r54 : RestN := ⟨0x5550555055505550,0x10,0x4440444040404040,0x5450540054405400,[0x500050005000500,0x4440444044404440,0x5500550055005500,0x5550000055500000,0x5550555000000000],7⟩
def r55 : RestN := ⟨0x5555444455554444,0x4,0x4444444440404040,0x5454440054444400,[0x1111000011110000,0x5050404050504040,0x5500440055004400,0x5555000055550000,0x5555444400000000],7⟩
def r56 : RestN := ⟨0x7777777700000000,0x100000000,0x6664664400000000,0x7676762200000000,[0x2222222200000000,0x4444444400000000,0x7070707000000000,0x7700770000000000,0x7777000000000000],7⟩
def r57 : RestN := ⟨0xaaaaffff00000000,0x100000000,0xaaa8eecc00000000,0xaaaafeaa00000000,[0x8888cccc00000000,0xa0a0f0f000000000,0xaa00ff0000000000,0xaaaa000000000000,0xaaaaaaaa00000000],7⟩
def r58 : RestN := ⟨0xafafafaf00000000,0x100000000,0xaeacae8c00000000,0xaeaeaeaa00000000,[0x8c8c8c8c00000000,0xa0a0a0a000000000,0xaaaaaaaa00000000,0xaf00af0000000000,0xafaf000000000000],7⟩
def r59 : RestN := ⟨0xf0f0f0f0f0f00000,0x100000,0xe0e0e0c0e0e00000,0xf0f0f0a0f0e00000,[0xf0f000000000,0xa0a0a0a0a0a00000,0xc0c0c0c0c0c00000,0xf000f000f0000000,0xf0f0f0f000000000],7⟩
def r60 : RestN := ⟨0xfcfc0000fcfc0000,0x40000,0xecec0000e8e00000,0x100000,[0x3030000030300000,0xa8a80000a8a80000,0xf0f00000f0f00000,0xfc000000fc000000,0xfcfc000000000000],7⟩
def r61 : RestN := ⟨0xff550000ff550000,0x10000,0xee440000ea400000,0xfe540000fe440000,[0xaa000000aa000000,0xcc440000cc440000,0xf0500000f0500000,0xff000000ff000000,0xff55000000000000],7⟩
def r62 : RestN := ⟨0xffaa0000ffaa0000,0x20000,0xeea80000eaa00000,0x100000001000000,[0x5500000055000000,0xcc880000cc880000,0xf0a00000f0a00000,0xff000000ff000000,0xffaa000000000000],7⟩
def r63 : RestN := ⟨0xfff00000fff00000,0x100000,0xeee00000eae00000,0xfef00000fee00000,[0xf0000000f000000,0xaaa00000aaa00000,0xccc00000ccc00000,0xff000000ff000000,0xfff0000000000000],7⟩
def r64 : RestN := ⟨0xffff0000cccc0000,0x40000,0xeeec0000c8c00000,0x101000000000000,[0x3333000000000000,0xaaaa000088880000,0xf0f00000c0c00000,0xff000000cc000000,0xffff000000000000],7⟩
def r65 : RestN := ⟨0xffffff,0x1,0xe0eac0,0xeefeaa,[0xff00,0xaaaaaa,0xcccccc,0xf0f0f0,0xff0000],8⟩
def r66 : RestN := ⟨0x5555ffff,0x1,0x4040eac0,0x5444feaa,[0xaaaa,0x4444cccc,0x5050f0f0,0x5500ff00,0x55550000],8⟩
def r67 : RestN := ⟨0x77777777,0x1,0x62606240,0x76667622,[0x22222222,0x44444444,0x70707070,0x77007700,0x77770000],8⟩
def r68 : RestN := ⟨0xf3f3f3f3,0x1,0xe2e0e2c0,0xf2e2f2a2,[0xa2a2a2a2,0xc0c0c0c0,0xf0f0f0f0,0xf300f300,0xf3f30000],8⟩
def r69 : RestN := ⟨0xfff0fff0,0x10,0xeae0eac0,0xfee0fea0,[0xf000f00,0xaaa0aaa0,0xccc0ccc0,0xff00ff00,0xfff00000],8⟩
def r70 : RestN := ⟨0x33333300cccccc,0x4,0x20220000c0c8c0,0x32322200cccc88,[0x33000000cc00,0x22222200888888,0x30303000c0c0c0,0x33000000cc0000,0x33333300000000],8⟩
def r71 : RestN := ⟨0x3c3c3c003c3c3c,0x4,0x2c2c0c00202800,0x3c3c28002c3c28,[0x3c0000003c00,0x28282800282828,0x30303000303030,0x3c0000003c0000,0x3c3c3c00000000],8⟩
def r72 : RestN := ⟨0x3f003f003f003f,0x1,0x2c000c00200000,0x3e002a002e002a,[0xc000c000c000c,0x2a002a002a002a,0x30003000300030,0x3f0000003f0000,0x3f003f00000000],8⟩
def r73 : RestN := ⟨0x5f5f00005f5f00,0x100,0x4c4e0000404a00,0x5e5e00004e5e00,[0xa0a00000a0a00,0x4c4c00004c4c00,0x50500000505000,0x5f0000005f0000,0x5f5f0000000000],8⟩
def r74 : RestN := ⟨0x77007700770077,0x1,0x64004400600040,0x76002200660022,[0x22002200220022,0x44004400440044,0x70007000700070,0x77000000770000,0x77007700000000],8⟩
def r75 : RestN := ⟨0xf00ff000f00ff0,0x10,0xe00ec000e00ac0,0xf00ea000e00ea0,[0xf0000000f00,0xa00aa000a00aa0,0xc00cc000c00cc0,0xf0000000f00000,0xf00ff000000000],8⟩
def r76 : RestN := ⟨0xf500f500f500f5,0x1,0xe400c400e000c0,0xf400a000e400a0,[0xa000a000a000a0,0xc400c400c400c4,0xf000f000f000f0,0xf5000000f50000,0xf500f500000000],8⟩
def r77 : RestN := ⟨0xff00ff00550055,0x1,0xec00cc00400040,0xfe00aa00440000,[0xaa00aa00000000,0xcc00cc00440044,0xf000f000500050,0xff000000550000,0xff00ff00000000],8⟩
def r78 : RestN := ⟨0xff00ff00ff0000,0x10000,0xec00cc00e00000,0xfe00aa00ee0000,[0xff00000000,0xaa00aa00aa0000,0xcc00cc00cc0000,0xf000f000f00000,0xff00ff00000000],8⟩
def r79 : RestN := ⟨0x33ff000033ff0000,0x10000,0x22ec000022e00000,0x32fe000032ee0000,[0xcc000000cc0000,0x22aa000022aa0000,0x30f0000030f00000,0x3300000033000000,0x33ff000000000000],8⟩
def r80 : RestN := ⟨0x3f3f00003f3f0000,0x10000,0x2e2c00002a200000,0x3e3e00003e2e0000,[0xc0c00000c0c0000,0x2a2a00002a2a0000,0x3030000030300000,0x3f0000003f000000,0x3f3f000000000000],8⟩
def r81 : RestN := ⟨0x5f5f00005f5f0000,0x10000,0x4e4c00004a400000,0x5e5e00005e4e0000,[0xa0a00000a0a0000,0x4c4c00004c4c0000,0x5050000050500000,0x5f0000005f000000,0x5f5f000000000000],8⟩
def r82 : RestN := ⟨0x7777000077770000,0x10000,0x6664000062600000,0x7676000076660000,[0x2222000022220000,0x4444000044440000,0x7070000070700000,0x7700000077000000,0x7777000000000000],8⟩
def r83 : RestN := ⟨0x3030fcfc3030fcfc,0x4,0x2020eccc2020e8c0,0x3030fca83020fca8,[0x2020a8a82020a8a8,0x3000fc003000fc00,0x3030000030300000,0x3030303030303030,0x3030f0f03030f0f0,0x3030fcfc00000000],8⟩
def r84 : RestN := ⟨0x3f303f303f303f30,0x10,0x2e202e002a202a00,0x3e303e203e203e20,[0xc000c000c000c00,0xf000f000f000f00,0x2a202a202a202a20,0x3f003f003f003f00,0x3f3000003f300000,0x3f303f3000000000],8⟩
def r85 : RestN := ⟨0xbbbbbbbb88888888,0x8,0xaaa8aa8888808880,0x101011100000000,[0x1111111100000000,0x3333333300000000,0xb0b0b0b080808080,0xbb00bb0088008800,0xbbbb000088880000,0xbbbbbbbb00000000],8⟩
def r86 : RestN := ⟨0xffffffff,0x1,0xeae0eac0,0xfeeefeaa,[0xaaaaaaaa,0xcccccccc,0xf0f0f0f0,0xff00ff00,0xffff0000],9⟩
def r87 : RestN := ⟨0x550055ff55ff55,0x1,0x440044ea40ea40,0x540000fe44fe00,[0xaa00aa00,0xff00ff00,0x440044cc44cc44,0x500050f050f050,0x550000ff550000,0x55005500000000],9⟩
def r88 : RestN := ⟨0xf0fff000f0fff0,0x10,0xe0eec000e0eac0,0xf0fea000e0fea0,[0xf0000000f00,0xff000000ff00,0xa0aaa000a0aaa0,0xc0ccc000c0ccc0,0xf0000000f00000,0xf0fff000000000],9⟩
def r89 : RestN := ⟨0xffcccc00ffcccc,0x4,0xeccccc00e0c8c0,0xfecc8800eecc88,[0xcc000000cc00,0x33000000330000,0xaa888800aa8888,0xf0c0c000f0c0c0,0xff000000ff0000,0xffcccc00000000],9⟩
def r90 : RestN := ⟨0x3f3f3f3f30303030,0x10,0x2e2c2e0c20202000,0x3e3e3e2a30203020,[0xc0c0c0c00000000,0xf0f0f0f00000000,0x2a2a2a2a20202020,0x3f003f0030003000,0x3f3f000030300000,0x3f3f3f3f00000000],9⟩
def r91 : RestN := ⟨0x50505f5f50505f5f,0x1,0x40404e4c40404a40,0x50505e0a50405e0a,[0xa0a00000a0a,0x40404c4c40404c4c,0x50005f0050005f00,0x5050000050500000,0x5050505050505050,0x50505f5f00000000],9⟩
def r92 : RestN := ⟨0x5555cccc5555cccc,0x4,0x4444cccc4040c8c0,0x5454cc885444cc88,[0x888800008888,0x1111000011110000,0x5050c0c05050c0c0,0x5500cc005500cc00,0x5555000055550000,0x5555cccc00000000],9⟩
def r93 : RestN := ⟨0x7474747474747474,0x4,0x6464644460606040,0x7474742074647420,[0x2020202020202020,0x3030303030303030,0x7070707070707070,0x7400740074007400,0x7474000074740000,0x7474747400000000],9⟩
def r94 : RestN := ⟨0xffff0000ffff0000,0x10000,0xeeec0000eae00000,0xfefe0000feee0000,[0xaaaa0000aaaa0000,0xcccc0000cccc0000,0xf0f00000f0f00000,0xff000000ff000000,0xffff000000000000],9⟩
def r95 : RestN := ⟨0xeeeeeeee0e0e0e0e,0x2,0xeeeceecc0a000a00,0x4400000004,[0x4444444404040404,0xcccccccc0c0c0c0c,0xe0e0e0e000000000,0xee00ee000e000e00,0xeeee00000e0e0000,0xeeeeeeee00000000],7⟩
def r96 : RestN := ⟨0xff33ff330f030f03,0x1,0xee20ee000a000a00,0xfe32fe220e020e02,[0xaa22aa220a020a02,0xcc00cc000c000c00,0xf030f03000000000,0xff00ff000f000f00,0xff3300000f030000,0xff33ff3300000000],8⟩
def r97 : RestN := ⟨0x5f5f5f005f5f5f,0x1,0x4c4e4c00404a40,0x5e5e0a004e5e0a,[0x5f0000005f00,0xa0a0a000a0a0a,0x4c4c4c004c4c4c,0x50505000505050,0x5f0000005f0000,0x5f5f5f00000000],9⟩
def r98 : RestN := ⟨0xbbbbbb00bbbbbb,0x1,0xa8aa8800a0aa80,0xbabaaa00aabaaa,[0xbb000000bb00,0x88888800888888,0xaaaaaa00aaaaaa,0xb0b0b000b0b0b0,0xbb000000bb0000,0xbbbbbb00000000],9⟩
def r99 : RestN := ⟨0xdddddd00dddddd,0x1,0xcccccc00c0c8c0,0xdcdc8800ccdc88,[0xdd000000dd00,0x88888800888888,0xcccccc00cccccc,0xd0d0d000d0d0d0,0xdd000000dd0000,0xdddddd00000000],9⟩
def r100 : RestN := ⟨0xffffff00aaaaaa,0x2,0xeceecc00a0aa80,0x1015500000000,[0xff000000aa00,0x55555500000000,0xcccccc00888888,0xf0f0f000a0a0a0,0xff000000aa0000,0xffffff00000000],9⟩
def r101 : RestN := ⟨0xffffff00cccccc,0x4,0xeceecc00c0c8c0,0xfefeaa00cccc88,[0xff000000cc00,0x33333300000000,0xaaaaaa00888888,0xf0f0f000c0c0c0,0xff000000cc0000,0xffffff00000000],9⟩
def r102 : RestN := ⟨0x32fa32fa32fa32fa,0x2,0x22e822c822e022c0,0x5000100050,[0xc800c800c800c8,0x1050105010501050,0x30f030f030f030f0,0x3200320032003200,0x32fa000032fa0000,0x32fa32fa00000000],9⟩
def r103 : RestN := ⟨0x55115511ff33ff33,0x1,0x44004400ea20ea00,0x54105400fe22fe22,[0xaa22aa22,0x44004400cc00cc00,0x50105010f030f030,0x55005500ff00ff00,0x55110000ff330000,0x5511551100000000],9⟩
def r104 : RestN := ⟨0x7777777777007700,0x100,0x6664664462006200,0x7676762276007600,[0x77007700000000,0x2222222222002200,0x4444444444004400,0x7070707070007000,0x7777000077000000,0x7777777700000000],9⟩
def r105 : RestN := ⟨0xfcfc00fcfcfc00fc,0x4,0xecec00cce8e000c0,0xfcfc00a8fcec00a8,[0x3030003030300030,0xa8a800a8a8a800a8,0xf0f000f0f0f000f0,0xfc000000fc000000,0xfcfc0000fcfc0000,0xfcfc00fc00000000],9⟩
def r106 : RestN := ⟨0x3f3f3f003f3f3f,0x1,0x2c2e0c00202a00,0x3e3e2a002e3e2a,[0x3f0000003f00,0xc0c0c000c0c0c,0x2a2a2a002a2a2a,0x30303000303030,0x3f0000003f0000,0x3f3f3f00000000],10⟩
def r107 : RestN := ⟨0x77777700777777,0x1,0x64664400606240,0x76762200667622,[0x770000007700,0x22222200222222,0x44444400444444,0x70707000707070,0x77000000770000,0x77777700000000],10⟩
def r108 : RestN := ⟨0xfcfcfcfccccccccc,0x4,0xecececccc8c0c8c0,0xfcfcfca8cccccc88,[0x3030303000000000,0xa8a8a8a888888888,0xf0f0f0f0c0c0c0c0,0xfc00fc00cc00cc00,0xfcfc0000cccc0000,0xfcfcfcfc00000000],7⟩
def r109 : RestN := ⟨0xff11ff11ff11ff11,0x1,0xee00ee00ea00ea00,0xfe10fe00fe00fe00,[0xaa00aa00aa00aa00,0xcc00cc00cc00cc00,0xf010f010f010f010,0xff00ff00ff00ff00,0xff110000ff110000,0xff11ff1100000000],8⟩
def r110 : RestN := ⟨0x33ffff0033ffff,0x1,0x20eecc0020eac0,0x32feaa0022feaa,[0xcccc0000cccc,0xff000000ff00,0x22aaaa0022aaaa,0x30f0f00030f0f0,0x33000000330000,0x33ffff00000000],9⟩
def r111 : RestN := ⟨0x55ffff0055ffff,0x1,0x44eecc0040eac0,0x54feaa0044feaa,[0xaaaa0000aaaa,0xff000000ff00,0x44cccc0044cccc,0x50f0f00050f0f0,0x55000000550000,0x55ffff00000000],9⟩
def r112 : RestN := ⟨0xf5f0f5f0f5f0f5f,0x1,0xe4c0e4c0a400a40,0xe5e0e0a0e4e0e0a,[0x50005000500050,0xa0a0a0a0a0a0a0a,0xc4c0c4c0c4c0c4c,0xf000f000f000f00,0xf5f00000f5f0000,0xf5f0f5f00000000],9⟩
def r113 : RestN := ⟨0x5757575757575757,0x1,0x4644464442404240,0x5656560256465602,[0x202020202020202,0x4444444444444444,0x5050505050505050,0x5700570057005700,0x5757000057570000,0x5757575700000000],9⟩
def r114 : RestN := ⟨0xffffffff00f000f0,0x10,0xeeeceecc00e000c0,0xfefefeaa00e000a0,[0xf0f0f0f00000000,0xaaaaaaaa00a000a0,0xcccccccc00c000c0,0xff00ff0000000000,0xffff000000f00000,0xffffffff00000000],9⟩
def r115 : RestN := ⟨0xffffffff50505050,0x10,0xeeeceecc40404040,0xfefefeaa50405000,[0xf0f0f0f00000000,0xaaaaaaaa00000000,0xcccccccc40404040,0xff00ff0050005000,0xffff000050500000,0xffffffff00000000],9⟩
def r116 : RestN := ⟨0xf0ffff00f0ffff,0x1,0xe0eecc00e0eac0,0xf0feaa00e0feaa,[0xff000000ff00,0xa0aaaa00a0aaaa,0xc0cccc00c0cccc,0xf0000000f00000,0xf0f0f000f0f0f0,0xf0ffff00000000],10⟩
def r117 : RestN := ⟨0xff00ff55ff55ff,0x1,0xec00cc40e040c0,0xfe00aa54ee54aa,[0x55005500,0xaa00aa00aa00aa,0xcc00cc44cc44cc,0xf000f050f050f0,0xff000055ff0000,0xff00ff00000000],10⟩
def r118 : RestN := ⟨0xff00fff0fff0ff,0x1,0xec00cce0e0e0c0,0xfe00aaf0eef0aa,[0xf000f000,0xaa00aaa0aaa0aa,0xcc00ccc0ccc0cc,0xf000f0f0f0f0f0,0xff0000f0ff0000,0xff00ff00000000],10⟩
def r119 : RestN := ⟨0xfff0fff00ff00ff,0x1,0xeec0ecc00e000c0,0xefe0eaa00ee00aa,[0xf000f000f000f0,0xaaa0aaa00aa00aa,0xccc0ccc00cc00cc,0xf000f0000000000,0xfff000000ff0000,0xfff0fff00000000],10⟩
def r120 : RestN := ⟨0xeeeeeeeeeeeeeeee,0x2,0xeeeceecceae0eac0,0x4400000044,[0x4444444444444444,0xcccccccccccccccc,0xe0e0e0e0e0e0e0e0,0xee00ee00ee00ee00,0xeeee0000eeee0000,0xeeeeeeee00000000],8⟩
def r121 : RestN := ⟨0x3333ffff3333ffff,0x1,0x2220eecc2220eac0,0x3232feaa3222feaa,[0xcccc0000cccc,0x2222aaaa2222aaaa,0x3030f0f03030f0f0,0x3300ff003300ff00,0x3333000033330000,0x3333ffff00000000],10⟩
def r122 : RestN := ⟨0x5f5f5f5f5f5f5f5f,0x1,0x4e4c4e4c4a404a40,0x5e5e5e0a5e4e5e0a,[0xa0a0a0a0a0a0a0a,0x4c4c4c4c4c4c4c4c,0x5050505050505050,0x5f005f005f005f00,0x5f5f00005f5f0000,0x5f5f5f5f00000000],10⟩
def r123 : RestN := ⟨0xfff0fff0fff0fff0,0x10,0xeee0eec0eae0eac0,0xfef0fea0fee0fea0,[0xf000f000f000f00,0xaaa0aaa0aaa0aaa0,0xccc0ccc0ccc0ccc0,0xff00ff00ff00ff00,0xfff00000fff00000,0xfff0fff000000000],10⟩
def r124 : RestN := ⟨0xffffffffcccccccc,0x4,0xeeeceeccc8c0c8c0,0xfefefeaacccccc88,[0x3333333300000000,0xaaaaaaaa88888888,0xf0f0f0f0c0c0c0c0,0xff00ff00cc00cc00,0xffff0000cccc0000,0xffffffff00000000],10⟩
def r125 : RestN := ⟨0xffffff00ffffff,0x1,0xeceecc00e0eac0,0xfefeaa00eefeaa,[0xff000000ff00,0xaaaaaa00aaaaaa,0xcccccc00cccccc,0xf0f0f000f0f0f0,0xff000000ff0000,0xffffff00000000],11⟩
def r126 : RestN := ⟨0xffffffffffffffff,0x1,0xeeeceecceae0eac0,0xfefefeaafeeefeaa,[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],12⟩
set_option maxHeartbeats 0 in
theorem hAllFacts : ((((((factsN r0 8 && (factsN r1 0 && factsN r2 0)) && ((factsN r3 0 && factsN r4 16) && (factsN r5 16 && factsN r6 2))) && (((factsN r7 18 && factsN r8 0) && (factsN r9 4 && factsN r10 32)) && ((factsN r11 2 && factsN r12 16) && (factsN r13 16 && factsN r14 16)))) && ((((factsN r15 17 && factsN r16 4) && (factsN r17 20 && factsN r18 16)) && ((factsN r19 20 && factsN r20 49) && (factsN r21 4 && factsN r22 4))) && (((factsN r23 4 && factsN r24 16) && (factsN r25 16 && factsN r26 16)) && ((factsN r27 16 && factsN r28 8) && (factsN r29 1 && factsN r30 8))))) && (((((factsN r31 1 && factsN r32 0) && (factsN r33 0 && factsN r34 0)) && ((factsN r35 0 && factsN r36 0) && (factsN r37 0 && factsN r38 0))) && (((factsN r39 8 && factsN r40 8) && (factsN r41 0 && factsN r42 8)) && ((factsN r43 1 && factsN r44 1) && (factsN r45 4 && factsN r46 32)))) && ((((factsN r47 32 && factsN r48 0) && (factsN r49 0 && factsN r50 2)) && ((factsN r51 4 && factsN r52 32) && (factsN r53 0 && factsN r54 4))) && (((factsN r55 2 && factsN r56 32) && (factsN r57 32 && factsN r58 32)) && ((factsN r59 20 && factsN r60 18) && (factsN r61 16 && factsN r62 17)))))) && ((((((factsN r63 20 && factsN r64 18) && (factsN r65 0 && factsN r66 0)) && ((factsN r67 0 && factsN r68 0) && (factsN r69 4 && factsN r70 2))) && (((factsN r71 2 && factsN r72 0) && (factsN r73 8 && factsN r74 0)) && ((factsN r75 4 && factsN r76 0) && (factsN r77 0 && factsN r78 16)))) && ((((factsN r79 16 && factsN r80 16) && (factsN r81 16 && factsN r82 16)) && ((factsN r83 2 && factsN r84 4) && (factsN r85 3 && factsN r86 0))) && (((factsN r87 0 && factsN r88 4) && (factsN r89 2 && factsN r90 4)) && ((factsN r91 0 && factsN r92 2) && (factsN r93 2 && factsN r94 16))))) && (((((factsN r95 1 && factsN r96 0) && (factsN r97 0 && factsN r98 0)) && ((factsN r99 0 && factsN r100 1) && (factsN r101 2 && factsN r102 1))) && (((factsN r103 0 && factsN r104 8) && (factsN r105 2 && factsN r106 0)) && ((factsN r107 0 && factsN r108 2) && (factsN r109 0 && factsN r110 0)))) && ((((factsN r111 0 && factsN r112 0) && (factsN r113 0 && factsN r114 4)) && ((factsN r115 4 && factsN r116 0) && (factsN r117 0 && factsN r118 0))) && (((factsN r119 0 && factsN r120 1) && (factsN r121 0 && factsN r122 0)) && ((factsN r123 4 && factsN r124 2) && (factsN r125 0 && factsN r126 0))))))) = true := by decide +kernel
def u0 : Nat := 0xaaaaaaaaaaaaaaaa
def u1 : Nat := 0xff00ff00ff00ff00
def u2 : Nat := 0xf0f0f0f0f0f0f0f0
def u3 : Nat := 0xcccccccccccccccc
def u4 : Nat := 0xffffffff00000000
def u5 : Nat := 0xffff0000ffff0000
def u6 : Nat := 0xeeeeeeeeeeeeeeee
def u7 : Nat := 0xffffff00ffffff00
def u8 : Nat := 0xffaaffaaffaaffaa
def u9 : Nat := 0xaa00aa00aa00aa
def u10 : Nat := 0xf0f0f0f0
def u11 : Nat := 0xfcfcfcfcfcfcfcfc
def u12 : Nat := 0xfafafafafafafafa
def u13 : Nat := 0xffccffccffccffcc
def u14 : Nat := 0xfffffffff0f0f0f0
def u15 : Nat := 0xffffffffff00ff00
def u16 : Nat := 0xffffffffaaaaaaaa
def u17 : Nat := 0x4444444444444444
def u18 : Nat := 0xcc00cc00cc00cc
def u19 : Nat := 0x3030303030303030
def u20 : Nat := 0xcccccccc
def u21 : Nat := 0x3333000033330000
def u22 : Nat := 0x5500550055005500
def u23 : Nat := 0x5050505050505050
def u24 : Nat := 0xf0f00000f0f00000
def u25 : Nat := 0xffff0000
def u26 : Nat := 0xccccccccc0c0c0c0
def u27 : Nat := 0x5555000055550000
def u28 : Nat := 0xf000f000f000f0
def u29 : Nat := 0xfcfcccccfcfccccc
def u30 : Nat := 0xfff0ff00fff0ff00
def u31 : Nat := 0xee00ee00ee00ee
def u32 : Nat := 0x2222222222222222
def u33 : Nat := 0xc0c0c0c0c0c0c0c
def u34 : Nat := 0xffffffffe0e0e0e0
def u35 : Nat := 0xff55ff00ff55ff00
def u36 : Nat := 0xaaaaaaaafafafafa
def u37 : Nat := 0xe0e0e0e0e0e0e0e0
def u38 : Nat := 0xe0e0e0e0e0e0e0e
def u39 : Nat := 0xaaeeaaeeaaeeaaee
def u40 : Nat := 0xeeee0000eeee0000
def u41 : Nat := 0xf0f0f0f0fcfcfcfc
def u42 : Nat := 0xcceecceecceeccee
def u43 : Nat := 0xeeeeeeee
def u44 : Nat := 0xfafafafa
def u45 : Nat := 0xfafaaaaafafaaaaa
def u46 : Nat := 0x5555555550505050
def u47 : Nat := 0xaaaa0000aaaa0000
def u48 : Nat := 0xff33ff00ff33ff00
def u49 : Nat := 0xeeeeeeeee0e0e0e0
def u50 : Nat := 0xaaaaaaaaffffaaaa
def u51 : Nat := 0xff00ff00ffffff00
def u52 : Nat := 0xaaaaaaaaeeeeeeee
def u53 : Nat := 0x3300330033003300
def u54 : Nat := 0xffe0ffe0ffe0ffe0
def u55 : Nat := 0xdcdcdcdcdcdcdcdc
def u56 : Nat := 0xeeeecccceeeecccc
def u57 : Nat := 0x5454545454545454
def u58 : Nat := 0xff44ff44ff44ff44
def u59 : Nat := 0xffaaff00ffaaff00
def u60 : Nat := 0xaaaaaaaa
def u61 : Nat := 0xfcfcfcfcfc00fc00
def u62 : Nat := 0xcc00cc00cc00cc00
def u63 : Nat := 0x5555555555005500
def u64 : Nat := 0xf0f0f0f0f000f000
def u65 : Nat := 0xff50ff50ff50ff50
def u66 : Nat := 0xbabababababababa
def u67 : Nat := 0x22ee22ee22ee22ee
def u68 : Nat := 0xffffffff0a0a0a0a
def u69 : Nat := 0xa0a0a0a0a0a0a0a
def u70 : Nat := 0xfafafafafa00fa00
def u71 : Nat := 0xffffffff00aa00aa
def u72 : Nat := 0xf0f0f0f0fafafafa
def u73 : Nat := 0xf0f0f0f0a0a0a0a
def u74 : Nat := 0xff00ff00aa00aa
def u75 : Nat := 0xff30ff30ff30ff30
def u76 : Nat := 0xffffffff00cc00cc
def u77 : Nat := 0x3333333320202020
def u78 : Nat := 0x1010101010101010
def u79 : Nat := 0xee00ee00ee00ee00
def u80 : Nat := 0xaafaaafaaafaaafa
def u81 : Nat := 0xfafafafafaaafaaa
def u82 : Nat := 0xaa00aa00ff00aa
def u83 : Nat := 0xf0f0f0f00000f0f0
def u84 : Nat := 0x3322332233223322
def u85 : Nat := 0xaeaeaeaeaeaeaeae
def u86 : Nat := 0xbbaabbaabbaabbaa
def u87 : Nat := 0x5544554455445544
def u88 : Nat := 0xbbbbaaaabbbbaaaa
def u89 : Nat := 0x5511550055115500
def u90 : Nat := 0xc0ccccc0c0ccccc
def u91 : Nat := 0x5550550055505500
def ds126 : List RestN := [r125,r119,r118,r107,r122,r121,r106,r116,r117,r123,r124,r111,r110,r113,r91,r112,r93,r102,r89,r92,r87,r114,r98,r105,r86,r104,r90,r103,r115,r100,r94,r65,r74,r77,r67,r96,r69,r109,r78,r79,r72,r76,r81,r80,r82,r66,r68,r85,r120,r56,r37,r61,r51,r45,r55,r108,r44,r36,r60,r48,r50,r59,r57,r53,r54,r49,r58,r33,r41,r95,r62,r30,r34,r23,r22,r21,r31,r27,r24,r26,r7,r8,r9,r10,r12,r17,r18,r19,r5,r20]
def ctx126 : Ctx := makeCtx r126 ds126
def tr126_0 : BTree (Nat × List Nat) := .empty
def b126_0 : List (Nat × List Nat × List Nat) := [(8,[u0,u3,u6,u2,u12,u1,u5,u4],[0x5f,0x90625023]),(8,[u0,u3,u6,u2,u1,u8,u5,u4],[0x669a0265811,0x19824303d,0x19824303d]),(8,[u18,u0,u6,u2,u1,u5,u4],[]),(8,[u0,u3,u6,u2,u1,u7,u4],[0x19824303d,0x19824303d,0x19824303d,0x19824303d,0x19824303d,0x6a888b,0x686869]),(9,[u0,u3,u6,u2,u1,u5,u4],[0x664807,0x664807,0x664807,7,0x664807,0x664807,0x442821,2,0x1a0265011,0x65,0x642841,4,0x27,0x19824303d,0x65,0x5f,0x642841,6,0x69,0x642841,0x4b,0x61,0x1a0265005,0x1a0265013,0x8b,0x69,0x1a0265001,0x1a0265001,8,0x19824303d,0x1a0265003,0x664833]),(9,[u0,u3,u2,0xf2f2f2f2f2f2f2f2,u1,u5,u4],[0x2b,0x2b]),(9,[u0,u3,u2,u1,0xff22ff22ff22ff22,u5,u4],[0x624807,0x27,0x27,0x190265011,0x29,7,0x624807,0x23,0x190265001,0x41,0x25,0x3d]),(9,[u0,u3,0xdddd0000dddd0000,u2,u1,u5,u4],[7,0x130265011,0x482841,0x67,0x24283d]),(9,[u32,u0,u3,u2,u12,u1,u5,u4],[2,0x1b,0x63,0x624823]),(9,[u32,u0,u3,u2,u1,u8,u5,u4],[4,0x29,0x684815,0x624807,0x191a65011,0x24682d,0x24283d,0x24283d]),(9,[u32,u0,u3,u2,u1,u5,u4,u16],[0x5f,0x31,0x264839,0x624823]),(8,[u67,u0,u3,u2,u1,u5,u4],[0x198227007]),(9,[u18,u32,u0,u3,u2,u1,u5,u4],[0x18,0x226807,0x83,6,0x69,0x284831,0x682815]),(8,[u10,u32,u0,u3,u2,u1,u7,u4],[0x6a888b]),(9,[u10,u32,u0,u3,u2,u1,u5,u4],[0x2c6809,0x93,0x93,0x8b,0x31,0x2c6815,0x2c8807,0x1c]),(8,[u0,u3,0xddddddddd0d0d0d0,u2,u1,u5,u4],[0x264839,0x2b]),(8,[u32,u0,u3,u2,u1,u7,u4,u14],[0x686869,0x686869]),(9,[u32,u0,u3,u2,u1,u5,u4,u14],[0x69,0x31,0x6c6815,0x20,0x6c6815,0x6c8807,0x264839,0x624823,0x69,0x22,0x26482b,0x264813]),(9,[u32,u0,u3,u2,u1,u7,u4],[0x6a8827,8,0x6a8827,0x6a8809,0x6a8809,0x6a8827,0x41,0x6a8827,0x6a2825,0x24283d,0x3d,0x6a8831,0x6a8827,0x6a8815,0x6a8827,0x6a2807,0x6a8827,0x6a8827,0x24283d,0x24283d,0x24283d,0x24283d,0x24283d,0x6a8827,0x1c,0x22]),(10,[u32,u0,u3,u2,u1,u5,u4],[7,7,7,0x27,0xa,0x27,9,0x21,9,0xc,0x11,0x27,0x11,0x27,0xe,0x27,0x17,0x25,0x10,0x3d,0x27,0x15,0x31,0x27,0x31,0x15,0x27,0x15,7,7,7,7,7,0x27,0x27,0x21,0x12,0x264811,0x65,0x41,0x14,0x27,0x24283d,0x65,0x16,0x41,0x1a,0x264805,0x264813,0x1e,0x24,0x264801,0x264801,0x26,0x24283d,0x264803,0x33]),(8,[u23,u0,u3,u2,u1,u58,u5,u4],[]),(8,[u0,u3,u2,u58,u7,u4],[0x6a282d,0x1a844303d,0x1a844303d,0x6a8837,0x1a844303d,0x6a880b]),(9,[u0,u3,u2,u1,u58,u5,u4],[0x626807,0x2d,0x2a,0x41,0x8d,0x11,0x37,7,0x2d,0x2d,0x190465001,0x2c,0x41,0x1a844303d]),(8,[u0,u3,0xf0f0f0f040404040,u2,u1,u5,u4],[]),(9,[u0,u3,u2,u1,u5,u4,0xffffffff44444444],[0x2d,0x35,0x2c4821,7,0x442831,0x35,0x30])]
def tr126_1 : BTree (Nat × List Nat) := insertBatch 0 tr126_0 b126_0
def b126_1 : List (Nat × List Nat × List Nat) := [(8,[u17,u23,u0,u3,u2,u1,u7,u4],[]),(9,[u17,u23,u0,u3,u2,u1,u5,u4],[0x48682d,0x21,0x21,0x48682d,0x462821,0x2a,0x48682d,0x21,0x81,0x6483b,0x464839,0x129c65001,0x34]),(9,[u17,u0,u3,u2,u12,u1,u5,u4],[2,0x442809,0x5f,0x24823]),(8,[0x44ee44ee44ee44ee,u0,u3,u2,u1,u5,u4],[0x1a0225007,0x462829,0x62091c65801,0x642841]),(9,[u9,u17,u0,u3,u2,u1,u5,u4],[0x3a,0x462829,0x22682d,0x442809,0x462829,0x41,0x22682d,0x65,0x224807,0x22682d,0x462829,0x91c65001,0x41]),(9,[u17,u0,u3,u2,u1,u8,u5,u4],[0x62682d,4,0x41,0x62682d,0x8d,0x62682d,0x2d,0x25,0x624807,0x62682d,0x191c65011,0x462829,0x46481f,0x464811,0x462829,0x191c65001,0x41,0x44283d,0x44283d]),(8,[u0,u3,0xeeee4444eeee4444,u2,u1,u5,u4],[0x60231c65811,0x181883041,0x19044303d]),(8,[u17,u0,u3,u2,u1,u59,u5,u4],[]),(9,[u17,u47,u0,u3,u2,u1,u5,u4],[0x40,0x442809,0x42,0x31c65011,0x82841,0x44283d]),(8,[u17,u0,u3,u2,u1,u35,u5,u4],[0x2d,0x44283d]),(9,[u17,u27,u0,u3,u2,u1,u5,u4],[0x46,0x131c65011,0x482841,0x44283d,0x44283d]),(8,[0x44444444eeeeeeee,u0,u3,u2,u1,u5,u4],[]),(9,[u60,u17,u0,u3,u2,u1,u5,u4],[0x4a,0x65]),(9,[u19,u17,u0,u3,u2,u1,u5,u4],[0x61,0x48482d,0x464831,0x121c43031,0x121c43031,0x69,0x426835]),(9,[u18,u17,u0,u2,u1,u5,u4],[7,0x226807,7,0x226807,0x22482d,0x22482d,0x22482d,6,0x22482d,0x92465001,0x41]),(9,[u17,u0,u2,u1,u13,u5,u4],[0x62482d,0x442837,0x41]),(9,[u17,u0,u3,u2,u1,u13,u5,u4],[0x62482d]),(9,[u21,u17,u0,u3,u2,u1,u5,u4],[0xab,0x4a2823,0x484841,0x44283d]),(9,[u28,u17,u0,u3,u2,u1,u5,u4],[]),(8,[u17,u0,u2,u29,u1,u5,u4],[0x1a1c4303d]),(8,[u17,u0,u3,u2,u1,u30,u5,u4],[0x462829]),(9,[u17,u0,u3,u24,u2,u1,u5,u4],[0x42480b,0x5a,0x5c,0x44283d]),(8,[u10,u17,u0,u3,u2,u1,u7,u4],[0x6a888b]),(9,[u10,u17,u0,u3,u2,u1,u5,u4],[0x6483b,0x5f,0x46482b,0x46482b,0x2c882d,0x8b,0x2c882d,0x2c880d,0x2c882d,0x2c6821,0x2c6821,0x2c8807,0x2c882d,0x2c882d,0x69,0x2c6821,0x442831,0x426835,0x46482b,0xbac65001,0x60]),(9,[u17,u0,u3,u2,u1,u7,u4],[0x6a282d,8,0x6a282d,0x6a282d,0x41,0x6a282d,0x2c,0x6a282d,0x41,0x6a282d,0x6a282d,0x6a282d,0x6a282d,0x44283d,0x6a282d,0x3d,0x6a282d,0x6a2807,0x6a282d,0x6a282d,0x1b2c43009,0x34,0x41,0x41,0x44283d,0x44283d,0x44283d,0x44283d,0x41,0x41,0x44283d,0x44283d,0x44283d,0x44283d,0x44283d,0x44283d,0x44283d,0x60,0x686869,0x464801,0x1b1465001,0x1b1465001,0x44283d])]
def tr126_2 : BTree (Nat × List Nat) := insertBatch 25 tr126_1 b126_1
def b126_2 : List (Nat × List Nat × List Nat) := [(9,[u25,u17,u0,u3,u2,u1,u5,u4],[0x33,0x63,0x44283d]),(10,[u17,u0,u3,u2,u1,u5,u4],[0x2d,0xa,0x2d,7,7,7,0xd,0x44680d,0x23,0x2d,0xd,0x2d,0x21,0x21,0x23,0x2d,0x2d,0x2d,0x41,0x2d,0x2e,0x2d,0xb,0x42480b,0x2d,0x2d,0xb,0x2d,0x3d,0x2d,0x2d,0x2d,0x2d,0x2d,0x31,0x2d,0x32,0x2d,7,7,7,7,7,0x2d,0x2d,0x442809,0x21,0x36,0x38,0x464811,0x3c,0x41,0x3e,0x44,0x44283d,0x48,0x44283d,0x442831,0x4c,0x442831,0x5f,0x44680d,0x69,0x4e,0x21,0x41,0x50,0x69,0x41,0x52,0x54,0x42480b,0x44283d,0x56,0x44283d,0x442831,0x69,0x442831,0x624815,0x464803,0x58,0x464805,0x464813,0x5e,0x44283d,0x46480f,0x44283d,0x442831,0x62,0x442831,0x69,0x464801,0x464801,0x464801,0x464801,0x64,0x44283d,0x464805,0x464803,0x442831,0x33,0x442831,0x66,0x442831,0x44283d]),(8,[u0,u3,0xe4e4e4e4e4e4e4e4,u6,u2,u1,u5,u4],[]),(8,[u0,u3,u6,u2,u1,u5,u4,u68],[0x66482b,0x224823]),(9,[u69,u0,u3,u6,u2,u1,u5,u4],[0x664807,0x664807,0x1b,0x1b,0x6a,0x442821,0x224823,0x664805,0x664805,0x664813,0x442821,0x66480f,0x442821,0x64283d,0x442821,0x64283d,0x442821,0x6c,0x442821,0x642853,0x642853,0x642853,0x642893,0x66487b,0xa9e65001,0x642853,0xa164303d]),(8,[u23,u0,u3,u6,u2,u1,u7,u4],[]),(9,[u23,u0,u3,u6,u2,u1,u5,u4],[0x224823,0x664803,0x81,0x26483b,0x664839,0x484807,0x626885,0x191e65013,0x70,0x626885]),(8,[u9,u3,u6,u2,u12,u1,u5,u4],[]),(8,[u3,u6,u2,u12,u1,u8,u5,u4],[0x191e65005]),(8,[u0,u3,u6,u2,u12,u1,u5,u4,u16],[0x664839,0x224823]),(8,[u0,u3,u37,u12,u1,u5,u4],[]),(8,[u0,u3,u37,u6,u12,u1,u5,u4],[]),(8,[u31,u0,u3,u2,u12,u1,u5,u4],[]),(8,[u43,u0,u3,u6,u2,u12,u1,u5,u4],[0x224823,0x26483b]),(8,[u28,u0,u3,u6,u12,u1,u5,u4],[]),(7,[u44,u0,u3,u6,u2,u1,u7,u4],[]),(8,[u44,u0,u3,u6,u2,u1,u5,u4],[0x1a1643031,0x224823,0x224823,0x664839,0x1a1643031,0x626835,0x1a1643031,0x26483b,0x66482b,0x301a9e65801,0x84]),(8,[u0,u3,u6,u2,u12,u1,u7,u4],[0x1a164303d,0x1b1665005,0x1a164303d,0x1b2a25023,0x84,0x1b2a25023]),(7,[u0,u3,u6,u2,u70,u1,u5,u4],[]),(8,[u0,u3,u6,u2,u12,u1,u5,u4,u15],[0x1baa25023,0x8a]),(8,[u25,u0,u3,u6,u2,u12,u1,u5,u4],[]),(9,[u0,u3,u6,u2,u12,u1,u5,u4],[0x442821,0x74,0x76,0x1a1643031,0x78,0x2d,0x224823,0x224823,0x1a1643031,0xa5,0x1a1643031,0x1a1c25015,0x7a,0x7c,0x224823,0xd,0x64680d,0x224823,0x7e,0x1a1643031,0x80,0x1a1643031,0x1a1c25015,0x642809,0x442821,0x82,0x111e65013,0x1a1643031,0x642893,0x1a1643031,0x66487b,0x664805,0x664813,0x664805,0x664813,0x64283d,0x224823,0x224823,0x86,0x224823,0x224823,0x224823,0x224823,0x1a9e65001,0x88,0x1a164303d,0x1a1643031,0x8c,0x1a1643031,0x8e]),(8,[u0,u3,u6,u2,u1,u5,u4,u71],[]),(8,[u9,u3,u6,u2,u1,u5,u4,u16],[]),(8,[u9,u0,u6,u2,u1,u13,u5,u4],[])]
def tr126_3 : BTree (Nat × List Nat) := insertBatch 50 tr126_2 b126_2
def b126_3 : List (Nat × List Nat × List Nat) := [(8,[u9,u0,u3,u40,u6,u2,u1,u5,u4],[0x84889,0x64284b]),(7,[u9,u36,u3,u6,u2,u1,u5,u4],[]),(8,[u10,u9,u0,u3,u6,u2,u1,u5,u4],[0x9a]),(7,[u9,u0,u26,u6,u2,u1,u5,u4],[]),(8,[u9,u0,u3,u6,u2,u1,u5,u4,u14],[0x9e]),(8,[u9,u0,u3,u6,u2,u1,u7,u4],[0x1b1e63029,0x64283d,0x1b1e63029,0xa964303d,0xa964303d,0x6e691e65801]),(8,[u25,u9,u0,u3,u6,u2,u1,u5,u4],[]),(9,[u9,u0,u3,u6,u2,u1,u5,u4],[0x664811,0x664811,0x664807,0x664807,0x41,0x662829,0x89,0x664813,0x662829,4,0x282827,0x662829,0x662829,0x662829,0x64283d,0x662829,0x92,0x91e65007,0x22682d,0x224807,0x22682d,0x642853,0x74,0x664811,0x662829,0x282827,0xa964303d,0x65,0xa964303d,0x662829,0x94,0x64284b,0x96,0xa9e2500b,0xa964303d,0x6d,0x282827,0x98,0xa964303d,0x7f,0xa964303d,0x9c,0xa0,0x91e65001,0x91e65001,0xa2,0xa964303d,0xa4]),(8,[u22,u27,u0,u3,u6,u2,u1,u5,u4],[0x64283d]),(8,[u21,u22,u0,u3,u6,u2,u1,u5,u4],[0x62484f]),(8,[u31,u22,u0,u3,u2,u5,u4],[]),(8,[u31,u22,u0,u3,u6,u2,u5,u4],[]),(8,[u22,u0,u3,u40,u2,u1,u5,u4],[0x442817]),(8,[u22,u0,u3,u40,u6,u2,u1,u5,u4],[0x129e2500b,0x12964303d,0x28643041]),(8,[u22,u0,u3,u6,u24,u2,u1,u5,u4],[0xaf,0xaf]),(8,[u10,u22,u0,u3,u6,u2,u1,u5,u4],[]),(9,[u22,u0,u3,u6,u2,u1,u5,u4],[0x642841,4,0x224823,0x2d,0x642841,0x2d,0x642841,0x224823,0x2d,0x642841,0x2d,0x642841,0x664805,0x664805,0x664811,0x664811,0x111e65001,0x664801,0x111e65001,0x111e65001,0x64283d,0x642841,0x64283d,0x12964303d,0x664803,0x664803,0x664811,0x642841,0x482827,0x12964303d,0x12964303d,0xa8,0x12964303d,0x12964303d,0x642841,0x642841,0x129e2500b,0x12964303d,0xaa,0x482827,0x642841,0xac,0xae,0x642841,0x642841,0xb0,0xb2,0x12964303d,0xb4,0x12964303d,0xb6,0x66486b,0x111e65001,0x111e65001,0x642841,0x12964303d,0x66484d]),(8,[u27,u0,u3,u6,u2,u1,u8,u5,u4],[0x642867,0x64283d,0x4e991e65811]),(8,[u3,u6,u2,u1,u8,u5,u4,u16],[0x1a9e65003]),(8,[u18,u0,u6,u2,u1,u8,u5,u4],[]),(8,[u0,u6,u2,u1,u8,u13,u5,u4],[0x66b91e65811]),(8,[u21,u0,u3,u6,u2,u1,u8,u5,u4],[0x64289f,0x4a2823,0x64283d]),(8,[u31,u0,u3,u6,u2,u8,u5,u4],[0x191e65011]),(8,[u0,u3,u40,u6,u2,u1,u8,u5,u4],[0xe391e65811,0x83,0x1a9e2500b,0x82883,0xa682d,0x64283d]),(8,[u0,u3,u6,u24,u2,u1,u8,u5,u4],[0x1a9643009,0xed91e65811,0xaf,0xa9,0x64283d])]
def tr126_4 : BTree (Nat × List Nat) := insertBatch 75 tr126_3 b126_3
def b126_4 : List (Nat × List Nat × List Nat) := [(7,[u36,u3,u6,u2,u1,u8,u5,u4],[]),(8,[u10,u0,u3,u6,u2,u1,u8,u5,u4],[0xca]),(7,[u0,u26,u6,u2,u1,u8,u5,u4],[0xbbae65833]),(8,[u0,u3,u6,u2,u1,u8,u5,u4,u14],[0xce,0x1bae65033]),(8,[u0,u3,u6,u2,u1,u8,u7,u4],[0x6e791e65811,0x1a964303d,0x1a964303d,0x1a964303d,0x6e791e65801,0x1b1e63029,0x64283d]),(8,[u25,u0,u3,u6,u2,u1,u8,u5,u4],[0x24288d]),(9,[u0,u3,u6,u2,u1,u8,u5,u4],[0x191e65007,0x62682d,0x624807,0x62682d,0x642853,0x76,0x191e65011,0x191e65011,0x191e65011,0x662829,0x642841,0x664811,0x642841,0x682827,0x1a964303d,0xba,0x1a964303d,0x642843,0xbc,0xbe,0xc0,0x2d,0x2d,0x1a9e2500b,0x1a964303d,0xc2,0x682827,0x41,0x83,0x4b,0xc4,0x23,0x2d,0x2d,0x2d,0xc6,0x1a964303d,0x664813,0x664813,0xc8,0x1a964303d,0xcc,0xd0,0x664811,0x662829,0x191e65001,0x191e65001,0xd2,0x1a964303d,0x24288d,0x64283d,0x1a964303d,0x24288d,0x64283d,0x1a964303d,0x642843,0x664833,0xd4]),(8,[u0,u3,u6,u2,u1,u35,u5,u4],[0x642867,0x64283d,0x64283d,0x89,0x68a827]),(9,[u27,u0,u3,u6,u2,u1,u5,u4],[0x64283d,0x664801,0xd8,0x131e65011,0x65,0xa8,0xba,0x64283d]),(8,[u0,u3,u6,u2,u72,u1,u5,u4],[0x66482b,0x66482b,0x224823,0x224823]),(9,[u60,u0,u3,u6,u2,u1,u5,u4],[0x664807,0x664807,0x45,0x664839,0x77,0x442821,0xdc,0x664803,0x664803,0x642843,0x664839,0x64283d,0x664839,0x642831,0x662829,0x642843,0x664839,0x642837,0x642831,0x642831,0xb9e65001,0x642843,0xb164303d]),(8,[u19,u0,u3,u6,u2,u1,u5,u4,u16],[0x121e43031,0x48482d,0x1ba627035]),(8,[u0,u3,u6,u2,u11,u1,u5,u4,u16],[0x112665039]),(8,[u18,u0,u6,u2,u1,u5,u4,u16],[]),(8,[u0,u3,u37,u6,u2,u1,u5,u4,u16],[0x642863,0x1ba64700d,0x8682d]),(8,[u38,u0,u3,u6,u2,u1,u5,u4,u16],[0x1b9e6502b,0x224823]),(8,[u73,u0,u3,u6,u2,u1,u5,u4],[0x224823]),(8,[u0,u3,u6,u2,u1,u7,u4,u16],[0x1b164303d,0x1b2e65039,0x1b2a25023,0x1b164303d,0x1b126503b]),(8,[u0,u3,u6,u2,u1,u5,u16,u15],[0x1baa25023,0x664803]),(8,[u74,u0,u3,u6,u2,u1,u5,u4],[0x13ae65039]),(9,[u0,u3,u6,u2,u1,u5,u4,u16],[0x626885,0x78,0x94,0xbc,0x664839,0x1ba64700d,0x64285d,0xe0,0xe2,0xe4,0x642831,0x5f,0x2d,0x2d,0xe6,0xe8,0x2c2861,0x2c2861,0x642831,0x26483b,0x2d,0x2d,0x2d,0x1b164303d,0x642831,0x642831,0x664839,0x642831,0x26483b,0x26483b,0xea,0x224823,0x664839,0x1b9e65001,0xec,0x1b164303d,0x642831,0xee,0x664803,0x664803,0xf0,0x664833,0x64283d,0x26483b,0x642831,0x664839]),(8,[u31,u33,u0,u3,u2,u1,u5,u4],[]),(8,[u33,u0,u3,u6,u2,u1,u7,u4],[0x1b2e6502b,0x1b2e4305d]),(9,[u33,u0,u3,u6,u2,u1,u5,u4],[0x664807,0x224823,0x664805,0x664813,0x66482b,0x64285d,0x64285d,0x69,0xf4,0x662815,0x662815,0xf6,0x64285d]),(8,[u0,u3,u6,u2,u1,u75,u5,u4],[])]
def tr126_5 : BTree (Nat × List Nat) := insertBatch 100 tr126_4 b126_4
def b126_5 : List (Nat × List Nat × List Nat) := [(7,[u10,u19,u0,u3,u6,u1,u7,u4],[]),(8,[u10,u19,u0,u3,u6,u1,u5,u4],[0xfc]),(8,[u19,u0,u3,u6,u2,u1,u7,u4],[0x6ed21e43831,0x6ed21e43831,0xfc,0x1b2e27035]),(8,[u19,u0,u3,u6,u2,u1,u5,u4,u15],[0x121e43031,0x19266502b]),(9,[u19,u0,u3,u6,u2,u1,u5,u4],[0x642809,0x61,0x61,0x642809,0x664803,0xfa,0xe0,0x121e43031,0x121e43031,0x21,0x464831,0x464831,0xfe,0x626835,0x100,0x102]),(8,[u18,u0,u6,u2,u11,u1,u5,u4],[0x224823,0x1a1e43047,0x69,0x1a9425015]),(8,[u31,u0,u3,u2,u11,u1,u5,u4],[0x90665005]),(8,[u10,u0,u3,u6,u11,u1,u5,u4],[0x1a1e43047,0xba42502f]),(7,[u0,u3,u6,u2,u61,u1,u5,u4],[]),(8,[u0,u3,u6,u2,u11,u1,u5,u4,u15],[0x11266502b,0x10c]),(9,[u0,u3,u6,u2,u11,u1,u5,u4],[0x64281b,0x61,0x61,0xe2,0x106,9,0x108,0x262815,0x262815,0x10a,0x69,0x664805,0x664813,0x66480f,0x27,0x642831,0x424815,0x42482f,0x10e]),(8,[u67,u0,u3,u6,u2,u1,u5,u4],[]),(9,[u0,u62,u3,u6,u2,u1,u5,u4],[0x664807,0x664807,0x224823,0x2d,0x29e4303d,0x29e4303d,0x642837,0x224823,0x642837,0x18,0x224823,0x112,0x664805,0x664805,0x12665001,0x664801,0x12665001,0x64283d,0x224823,0x64283d,0x664803,0x664803,0x224823,0x642841,0x642841,0x642841,0x62484f,0x69,0x69,0x12665001,0x642841]),(8,[u18,u38,u0,u6,u2,u1,u5,u4],[]),(8,[u43,u18,u0,u6,u2,u1,u5,u4],[]),(8,[u18,u0,u6,u2,u1,u7,u4],[]),(9,[u18,u0,u6,u2,u1,u5,u4],[0x92665007,0x22482d,0x664807,0x642837,0x642837,0x642837,0x83,0x642837,0x226807,0x22482d,0x22482d,0x642853,0x224823,0x92665011,0x64284b,0x642841,0xbe,0xa9e4303d,0xa9e4303d,0x642837,0xe4,0x116,0x224823,0x642841,0x642841,0x118,0x1a9425015,0x642847,0x69,0x92665001,0x11a]),(8,[u0,u3,u6,u2,u1,u5,u4,u76],[0x626835]),(8,[u18,u0,u3,u6,u2,u1,u7,u4],[]),(9,[u18,u0,u3,u6,u2,u1,u5,u4],[0x664807,0x2d,0x664807,0x2d,0x224823,0x224823,0x41,0x642837,0x83,0x664813,0x664813,0x642837,0x64283d,0x664833,0x11e,0x92665007,0x22482d,0x22482d,0xa9e4303d,0xa9e4303d,0x69,0x106,0x224823,0x642841,0x69,0x1a9425015,0x642847,0x69,0x92665001,0x120]),(9,[u53,u0,u3,u6,u2,u1,u5,u4],[0x664811,0x664811,0x61,0x61,0x664811,0x224823,0x664801,0x27,0x664805,0x664803,0x642841,0x642841,0x642841]),(8,[u0,u6,u2,u1,u13,u7,u4],[0x1b1665011]),(9,[u0,u6,u2,u1,u13,u5,u4],[0x62482d,0x192665011,0x96,0x642841,0xc0,0x642841,0x11,0x664811,0x642837,0x126]),(8,[u0,u3,u6,u2,u1,u13,u7,u4],[]),(9,[u0,u3,u6,u2,u1,u13,u5,u4],[0x62482d,0x27,0x61,0x61,0x642841,0x11,0x642837,0x12a])]
def tr126_6 : BTree (Nat × List Nat) := insertBatch 125 tr126_5 b126_5
def b126_6 : List (Nat × List Nat × List Nat) := [(8,[u0,u3,u6,u2,u1,u48,u5,u4],[0xa9e4303d,0x1ab62500b]),(9,[u21,u0,u3,u6,u2,u1,u5,u4],[0x27,0x27,0x61,0x61,0x25,0x664801,0x12e,0x132665011,0x6d,0xaa,0xc2,0x64283d,0x25,0x64283d]),(7,[u0,u3,u6,u2,u41,u1,u7,u4],[]),(8,[u0,u3,u6,u2,u41,u1,u5,u4],[0x224823,0x664839,0x132,0x66482b]),(8,[u20,u0,u3,u6,u2,u1,u7,u4],[0x1b2e6502b,0x132,0x1b2e27035]),(8,[u20,u0,u3,u6,u2,u1,u5,u15],[0x66482b,0x66482b]),(9,[u20,u0,u3,u6,u2,u1,u5,u4],[0x664807,0x2d,0x66482b,0x134,0x664803,0x664833,0xa5,0x5f,0x69,0x93,0x6c4821,0x626835,0x136,0x138]),(7,[u0,u3,u2,u54,u7,u4],[]),(8,[u0,u3,u2,u1,u54,u5,u4],[0x13c]),(8,[u0,u3,u2,u1,u5,u34],[0x63,0x63]),(8,[u0,u3,u37,u2,u1,u7,u4],[0x6a8809,0x13c]),(9,[u0,u3,u37,u2,u1,u5,u4],[0x8682d,0xd,0x7a,9,0x20643031,0x20643031,0x13e,0x31,0x140,0x63,0x142,0x20643031]),(7,[u0,u3,u6,u2,u54,u7,u4],[]),(8,[u0,u3,u6,u2,u1,u54,u5,u4],[0x146]),(6,[u0,u26,u6,u2,u1,u7,u34],[]),(7,[u0,u26,u6,u2,u1,u5,u34],[0x642863,0x14a,0x642863]),(6,[u77,u0,u6,u2,u1,u7,u34],[]),(7,[u77,u0,u6,u2,u1,u5,u34],[0x14e]),(7,[u0,u3,u49,u2,u1,u5,u34],[0x1b808702d]),(7,[u0,u3,u6,u2,u1,u7,u34],[0x14a,0x14e]),(8,[u0,u3,u6,u2,u1,u5,u34],[0x642863,0x14c,0x150,0x152,0x20643031,0x154,0x642863]),(7,[u0,u3,u6,u2,u1,u7,u4,u34],[0x1b2e6502b]),(8,[u0,u3,u6,u2,u1,u5,u4,u34],[0x642863,0x26483b,0x66482b,0x20643031,0x66482b,0x158,0x642863]),(8,[u0,u3,u37,u6,u2,u1,u7,u4],[0x1b2e65003,0x146,0x1b2e43031,0x154,0x158]),(8,[u0,u3,u37,u6,u2,u1,u5,u4,u15],[0x642863])]
def tr126_7 : BTree (Nat × List Nat) := insertBatch 150 tr126_6 b126_6
def b126_7 : List (Nat × List Nat × List Nat) := [(9,[u0,u3,u37,u6,u2,u1,u5,u4],[0x642809,0x64680d,0x8682d,0x7c,0xe6,0x664803,0x148,0x642831,0x156,0x15a,0x20643031,0x20643031,0x15c,0x15e]),(9,[u38,u0,u3,u2,u1,u5,u4],[0x21,0x2b,0x2b,0x21,0x93,0x1a0425015]),(8,[u31,u38,u0,u3,u2,u1,u5,u4],[]),(8,[u43,u38,u0,u3,u2,u1,u5,u4],[]),(8,[u38,u0,u3,u6,u2,u1,u7,u4],[0x1b2e6502b,0x6a888b]),(8,[u38,u0,u3,u6,u2,u1,u5,u4,u15],[0x66482b]),(9,[u38,u0,u3,u6,u2,u1,u5,u4],[0x642809,0x224823,0x664805,0x664813,0x66482b,0x8b,0x224823,0xe8,0x116,0x61,0x164,0x166,0x1a0425015,0x168,0x16a]),(8,[u0,u3,u2,u1,0xff10ff10ff10ff10,u5,u4],[]),(8,[u78,u0,u3,u2,u1,u7,u4],[]),(9,[u78,u0,u3,u2,u1,u5,u4],[0x16e,0x48682d,0x120643031,0x120643031,0x170,0x120643031]),(8,[u0,u3,u79,u40,u2,u1,u5,u4],[0xa682d,0x2862500b,0x28643041,0x82883,0x2864303d,0x64283d]),(9,[u0,u3,u79,u6,u2,u1,u5,u4],[0x664811,0x664811,0x224823,0x2d,0x642841,0x83,0x2864303d,0x2864303d,0x224823,0x642837,0x642837,0x642841,0x664811,0x642841,0x642841,0x642841,0x4b,0x642841,0x61,0x664805,0x664805,0x10665001,0x664801,0x10665001,0x64283d,0x642841,0x64283d,0x664803,0x664803,0x642841,0x642841,0x174,0x8b,0x66486b,0x10665001,0x642841]),(8,[u31,u0,u3,u2,u1,u7,u4],[0x6a282d,0x6a8827]),(9,[u31,u0,u3,u2,u1,u5,u4],[0x11,0x2d,0x90665011,0x2d,0x4b,0x23,0x642841,0x27,0x4b,0x3d,0x22682d,0x61,0x7e,0x90665011,0xac,0x642841,0x4b,0xf4,0x108,0x642841,0x642841,0x90665001,0x178]),(8,[u0,u3,u6,u2,u1,u5,u4,0xffffffff00ee00ee],[0x642863,0x64283d]),(7,[u31,u0,u26,u6,u2,u1,u5,u4],[]),(8,[u31,u0,u3,u6,u2,u1,u5,u4,u14],[0x642863,0x17e]),(8,[u31,u0,u3,u6,u2,u1,u7,u4],[]),(9,[u31,u0,u3,u6,u2,u1,u5,u4],[0x664811,0x2d,0x664811,0x2d,0x642837,0x642837,0x224823,0x642841,0x642841,0x664813,0x664813,0x64283d,0x64283d,0x664833,0x17c,0x22682d,0x22682d,0x22682d,0xae,0xc4,0xa864303d,0xa864303d,0x164,0x61,0x642841,0x642841,0x8b,0x180,0x90665001,0x182]),(9,[u0,u3,u2,u1,0xffeeffeeffeeffee,u5,u4],[0x190665011,0x642841,0x642841,0x4b,0x8d]),(9,[u0,u3,u40,u2,u1,u5,u4],[0xb,0x30665011,0xb0,0x17,0x62484f,0x8d,0x64283d]),(8,[u0,u3,u6,u2,u1,0xffeeff00ffeeff00,u5,u4],[0x66030665811,0x64284b,0x89,0x1a864303d,0x1a864303d,0x64283d,0x42482f]),(9,[u0,u3,u40,u6,u2,u1,u5,u4],[0x27,0x62480b,0x30665011,0x98,0xb2,0xc6,0x64283d,0x664801,0x18a,0x174,0x64283d]),(9,[0x1111000011110000,u0,u3,u2,u1,u5,u4],[]),(8,[u43,u0,u3,u6,u2,u1,u7,u4],[0x1b2e6502b,0x6a8899,0x6a888b])]
def tr126_8 : BTree (Nat × List Nat) := insertBatch 175 tr126_7 b126_7
def b126_8 : List (Nat × List Nat × List Nat) := [(8,[u43,u0,u3,u6,u2,u1,u5,u15],[0x66482b,0x66482b]),(9,[u43,u0,u3,u6,u2,u1,u5,u4],[0x642831,0x2d,0x66482b,0x99,0x664803,0x664833,0x80,0x26483b,0x118,0x166,0x61,0x8b,0x190,0x192]),(8,[u0,u80,u3,u6,u2,u1,u5,u4],[]),(8,[u28,u0,u3,u6,u2,u1,u7,u4],[0xb1665033,0x1b2e6502b]),(9,[u28,u0,u3,u6,u2,u1,u5,u4],[0x642809,0x196,0x664805,0x664833,0x66482b,0x82,0x198,0x664803]),(8,[u3,u6,u2,u45,u1,u5,u4],[]),(8,[u0,u3,u6,u2,u45,u1,u5,u4],[]),(8,[u0,u6,u2,u29,u1,u5,u4],[0x1a1e4303d]),(8,[u0,u3,u6,u2,u1,u30,u5,u4],[0xaf,0xaf,0x662829,0x662829,0x1aa64303d,0x192e6500f]),(9,[u0,u3,u6,u24,u2,u1,u5,u4],[0x642809,0x642809,0x19c,0x19e,0x32e65011,0x7f,0xb4,0xc8,0x64283d,0x62480b,0x1a0,0x664801,0x1a2,0x64283d]),(7,[u0,u36,u3,u6,u2,u1,u7,u4],[]),(8,[u0,u36,u3,u6,u2,u1,u5,u4],[0x9a,0xca,0x192643031,0x224823,0x224823,0x192643031,0xa3e27035,0x192643031,0x26483b,0x9be6502b,0x680bae65801,0x1a6]),(8,[u10,u0,u3,u6,u2,u1,u7,u4],[0x1a6,0xb1665033,0x1b2e65049,0x1b2e6502b,0x1b2e6502b,0xfc,0xba42502f,0x1b2e43031,0x1b2e27035,0xb264303d,0x1b2e43031,0x6a888b,0xb264303d,0xb264303d,0x1b2e6502b]),(9,[u10,u0,u3,u6,u2,u1,u5,u4],[0x26483b,0x642809,0x8b,0x1a8,0x8b,0x664833,0x664803,0xbae65005,0x664849,0x664849,0x66482b,0x66482b,0xbae65007,0x2c882d,0x2c882d,0x2c8807,0x2c882d,0x2c882d,0x642893,0x642893,0xbae65011,0x9c,0xb6,0xcc,0xb264303d,0xb264303d,0x642831,0x642831,0xfe,0x10a,0x69,0x642847,0x642847,0x642831,0x626835,0x8b,0x8b,0x31,0x642831,0x2c6815,0x8b,0xbae65005,0x1b9665013,0x66482b,0xbae65001,0xbae65001,0x1aa,0xb264303d,0xb9665003,0x642831]),(8,[u46,u0,u3,u6,u2,u1,u5,u4],[0x224823,0x2d,0x101ec7015]),(7,[u0,u26,u6,u2,u1,u7,u4],[0x6ec21e43831,0x1b2e65039,0x1b2e27035,0x6ec21e43831,0x686869,0x686869,0x6ec21e43831,0x1b2e27035,0x9b264383d,0x6ec21e43831,0x6ec01ec7861,0x9b264383d,0x6ec21e43831,0x1b2e6502b,0x6ec21e43831,0x1b2e6502b,0x6ec21e43831,0x9b264383d]),(7,[u25,u0,u26,u6,u2,u1,u5],[0x6248b1,0x6248b1,0x9b264383d]),(8,[u0,u26,u6,u2,u1,u5,u4],[0x69,0x66482b,0x26c9007,0x1ec902d,0x66487b,0x66487b,0xbbae65811,0x9e,0x66486b,0xce,0x9b264383d,0x9b264383d,0x21e43031,0x21e43031,0x664839,0x21e43031,0x626835,0x21e43031,0x69,0x642837,0x69,0x21e43031,0x626835,0x66486b,0x17e,0x21e43031,0x407ba425815,0xbbae65805,0x20ab9665813,0x21e43031,0x66482b,0xbbae65801,0xbbae65801,0x1b0,0x9b264383d,0xbb9665803,0x21e43031,0x66482b,0x66482b,0x21e43031,0x1b2]),(7,[u0,u3,u49,u2,u1,u7,u4],[0x1b2e6502b]),(8,[u0,u3,u49,u2,u1,u5,u4],[0x66482b,0x2d,0x66482b,0x66482b,0x66487b,0x66487b,0x3bae65811,0x66486b,0x20643031,0x20643031,0x664839,0x20643031,0x2b,0x626835,0x69,0x20643031,0x403ba425815,0x20643031,0x152,0x20643031,0x66482b,0x3bae65801,0x1b6,0x20643031,0x66482b,0x20643031,0xa3]),(7,[u0,u3,u49,u6,u2,u1,u7,u4],[0x1b2e6502b]),(8,[u0,u3,u49,u6,u2,u1,u5,u4],[0x66482b,0x664839,0x66482b,0x69,0x20643031,0x403ba425815,0x1ba,0x66482b]),(8,[u0,u3,u6,u2,u1,u7,u4,u14],[0x1b2e43031,0x1b2e65039,0x1b2a25023,0x1b2e27035,0x1ba42502f,0x1b2e43031,0x6edba425815,0x1b0,0x686869,0x1b2e6502b,0x1b2e6502b,0x1b2c25015,0x1b2e6502b,0x1b264303d,0x1b2e43031,0x6edba425815,0x1b6,0x1ba,0x1b2e6502b,0x1b264303d,0x1b264303d,0x1b2e43031,0x1b2e6502b,0x1b2e43031,0x1b2e6502b,0x1b2e65013,0x1b2e65013,0x1b2e43031,0x1b264303d,0x1b2e65013,0x1b2e43031,0x1b2e6502b]),(7,[u0,u50,u3,u6,u2,u1,u5,u14],[0x6248b1]),(7,[u0,u3,u6,u2,u1,u51,u5,u14],[0x6248b1])]
def tr126_9 : BTree (Nat × List Nat) := insertBatch 200 tr126_8 b126_8
def b126_9 : List (Nat × List Nat × List Nat) := [(8,[u25,u0,u3,u6,u2,u1,u5,u14],[0x1c0,0x1c2,0x1b2,0xa3,0x1b264303d]),(9,[u0,u3,u6,u2,u1,u5,u4,u14],[0x1bae65007,0x6c882d,0x6c882d,0x6c8807,0x6c882d,0x6c882d,0x66487b,0x66487b,0x1bae65011,0xa0,0x66486b,0xd0,0x1b264303d,0x1b264303d,0x642831,0x642831,0x664839,0x642831,0x442821,0x66482b,0x1ae,0x224823,0x66482b,0x626835,0x69,0x69,0x69,0x69,0x642831,0x1ba425015,0x1b4,0x69,0x66482b,0x66482b,0x424815,0x66482b,0x66486b,0x180,0x31,0x642831,0x6c6815,0x1ba425015,0x1b8,0x1bc,0x66482b,0x6c6815,0x66482b,0x424815,0x66482b,0x1bae65005,0xb9665013,0x642831,0x66482b,0x1bae65001,0x1bae65001,0x1be,0x1b264303d,0x1b9665003,0x642831,0x66482b,0x66482b,0x664803,0x1b9665003,0x664813,0x664813,0xb9665013,0x642831,0x1c4,0x64283d,0x66482b,0x642831,0x66482b]),(8,[u0,u3,u6,u2,u1,u7,u4,u15],[0x70db2e65813,0x1b2e6502b,0x664891,0xb1665033,0x1b2e65013,0x1b2e65013]),(9,[u0,u3,u6,u2,u1,u7,u4],[0x1b1665007,0x6a8827,0x6a8827,0x6a282d,0x6a282d,0x6a2807,0x6a282d,0x6a282d,0x1b2e43009,0x642853,0x70,0x88,0x1b1665011,0xa2,0x642841,0xd2,0x64283d,0x64283d,0x64283d,0x64283d,0x1b2e43031,0x642843,0x1b2e43031,0xec,0x6a2807,0x6a8827,0x6a8827,0x1b164700d,0xf6,0x100,0x42482f,0x642841,0x11a,0x120,0x642841,0x126,0x12a,0x64283d,0x64283d,0x64283d,0x6a8827,0x1b2e43031,0x136,0x1b2e43031,0x1b2c25015,0x142,0x15c,0x168,0x170,0x6a8861,0x42482f,0x642841,0x178,0x182,0x642841,0x8d,0x6a8861,0x64283d,0x64283d,0x3d,0x64283d,0x64283d,0x64283d,0x6a8827,0x1b2e43031,0x190,0x1b2e43031,0x1b2c25015,0x1b2e65003,0x198,0x1b1665005,0x1b2e65013,0x64283d,0x64283d,0x64283d,0x1b2e65013,0x1b2e43031,0x1aa,0x1b2e43031,0x1be,0x664801,0x1b1665001,0x1b1665001,0x1b1665005,0x1b2e65003,0x1b2e43031,0x1c8,0x1b2e43031,0x64283d,0x1b2e43031,0x64283d]),(8,[u63,u0,u3,u6,u2,u1,u5,u4],[0x139e6502b]),(8,[u0,u3,0xeeeeeeeeee00ee00,u6,u2,u1,u5,u4],[]),(7,[u0,u3,u6,u2,u81,u1,u5,u4],[]),(8,[u0,u3,u6,u64,u2,u1,u5,u4],[0x1d0,0x61,0x664891]),(9,[u0,u3,u6,u2,u1,u5,u4,u15],[0x626885,0x8c,0x1b2e4303d,0x1b2e4303d,0x642831,0xee,0x65,0x1cc,0x664833,0x1b964700d,0x64285d,0x102,0x10e,0x642831,0x138,0x69,0x664833,0x15e,0x16a,0x6c8861,0x6c8861,0x642831,0x192,0x1ce,0x664833,0x664803,0x1bae65013,0x1b2e4303d,0x642831,0x642831,0x66482b,0x66482b,0x1d2,0x664833,0x664833,0x664833,0x664813,0x664833,0x664813,0x1bae65013,0x1b9665001,0x1c8,0x664803,0x64283d,0x664833,0x664803,0x664803]),(7,[u82,u0,u3,u6,u2,u1,u5,u4],[]),(8,[u0,u50,u3,u6,u2,u1,u5,u4],[0x1d6,0x24288d,0x1c0,0x9364303d]),(8,[u0,u3,u6,u83,u2,u1,u5,u4],[]),(8,[u0,u3,u6,u2,u1,u51,u5,u4],[0x242871,0x24288d,0x1c2,0x42482f]),(9,[u25,u0,u3,u6,u2,u1,u5,u4],[0x27,0x1d8,0x1da,0x664801,0x1dc,0x8e,0xbb665011,0xa4,0x66484d,0xd4,0x1c4,0x64283d]),(10,[u0,u3,u6,u2,u1,u5,u4],[0x664807,0x664807,0x664807,0x27,0x27,0x2d,0x2d,7,0x2d,0x2d,0x642809,0x6e,0x72,0x90,0x664811,0xa6,0xb8,0xd6,0x27,0x64283d,0xda,0x64283d,0x642831,0xde,0x642831,0xf2,7,0x27,0x27,0x64680d,0xf8,0x104,0x110,0x114,0x11c,0x122,0x124,0x128,0x12c,0x62480b,0x64283d,0x130,0x27,0x642831,0x13a,0x642831,0x424815,0x144,0x160,0x162,0x16c,0x172,0x61,0x21,0x61,0x41,0x176,0x17a,0x184,0x25,0x61,0x186,0x61,0x188,0x18c,0x3d,0x64283d,0x18e,0x61,0x25,0x27,0x31,0x642831,0x15,0x194,0x31,0x642831,0x15,0x424815,0x664803,0x19a,0x664805,0x664813,0x1a4,0x64283d,0x66480f,0x64283d,0x642831,0x1ac,0x642831,0x1c6,0x664801,0x664801,0x664801,0x664801,0x1ca,0x64283d,0x664805,0x664803,0x642831,0x1d4,0x642831,0x1de,0x642831,0x64283d]),(9,[u0,u3,0xcececececececece,u2,u1,u5,u4],[7,0x642809,0x53,0x53,0x53,0x4b,0x93,0x7b,0x1a0285001,0x2f,0x2f]),(9,[u0,u3,u2,u1,u5,u4,u68],[0x6c,0x2b,0x2b,0x23]),(10,[u69,u0,u3,u2,u1,u5,u4],[9,9,9,7,0x21,7,0x21,0x1e2,0x21,0x21,0x23,5,0x13,5,0x13,0xf,0x21,0xf,0x21,0xf,0x3d,0x21,0x3d,0x21,0x21,0x31,0x1e4,0x21,0x21,0x6e,9,9,9,9,0x21,0x53,0x53,0x26283d,0x26283d,0x28680d,0x21,0x53,0x53,0x26283d,0x26283d,0x93,0x7b,0x284801,0x53,0x26283d]),(9,[u23,0x8c8c8c8c8c8c8c8c,u0,u3,u2,u1,u5,u4],[]),(8,[u18,u0,u3,u55,u2,u1,u5,u4],[]),(8,[0xdc00dc00dc00dc,u0,u3,u2,u1,u5,u4],[]),(8,[u0,u3,u55,u2,u1,u7,u4],[]),(9,[u0,u3,u55,u2,u1,u5,u4],[0x21,0x21,0x1ea,0x85,0x110465015,0x1ec,0x31,0x15,0x1ee]),(9,[u23,u0,u3,u55,u2,u1,u5,u4],[]),(9,[0x50005000500050,u0,u3,u2,u1,u5,u4],[0x81,0x8d])]
def tr126_10 : BTree (Nat × List Nat) := insertBatch 225 tr126_9 b126_9
def b126_10 : List (Nat × List Nat × List Nat) := [(9,[u23,u0,0xaf00af00af00af00,u3,u2,u1,u5,u4],[0x81,0x46283d]),(8,[u0,u3,u2,u1,u65,u7,u4],[]),(9,[u0,u3,u2,u1,u65,u5,u4],[0x81,0x81,0x81,0x11,0x13,0x190485001,0x1f8]),(9,[u23,u0,u3,u2,u1,u65,u5,u4],[]),(8,[u0,u3,u2,u45,u1,u5,u4],[]),(8,[u0,u3,0xdcdcccccdcdccccc,u2,u1,u5,u4],[]),(9,[0x5050000050500000,u0,u3,u2,u1,u5,u4],[0x1fe,0xb,0x200]),(9,[u9,u23,u0,u3,u2,u1,u5,u4],[0x484807]),(9,[u23,u22,u0,u3,u2,u1,u5,u4],[0x484805,0x46281d,0x46283d]),(9,[u23,u0,u3,u2,u1,u8,u5,u4],[0x684803,0x81,0x684803]),(9,[u33,u23,u0,u3,u2,u1,u5,u4],[0x21]),(8,[u0,0xacacacacacacacac,u3,u2,u1,u5,u4],[]),(9,[u23,u0,u3,u2,u11,u1,u5,u4],[0x20c]),(8,[0x50dc50dc50dc50dc,u0,u3,u2,u1,u5,u4],[]),(8,[u23,u0,u39,u3,u2,u1,u5,u4],[]),(9,[u18,u23,u0,u3,u2,u1,u5,u4],[0x210,0x212,0x1ea]),(8,[u28,u23,u0,u3,u1,u7,u4],[]),(9,[u28,u23,u0,u3,u1,u5,u4],[3,0x216]),(9,[u23,u0,u3,u2,u1,u7,u4],[0x170,0x1ee,0x6a8809,0x6a8809,0x8d,0x1f8,0x46283d,0x3d,0x6a283b,0x6a8839,0x34,0x70,0x6a8809,0x46283d,0x46283d,0x46283d,0x46283d,0x6a8885,0x1b2c65015,0x216,0x1b2e25013,0x6a8885]),(10,[u23,u0,u3,u2,u1,u5,u4],[0x23,0x23,0x23,0xd,0x172,0xd,0x1e8,0x1f0,0x1f2,9,9,3,0x1f4,3,0x1f6,0x1fa,0x1fc,0x202,0x3d,0x1d,0x3d,0x31,0x462831,0x3b,0x85,0x31,0x462831,0x39,0x85,0x484807,0x36,0x72,9,9,9,0x23,0x23,0x484811,0x204,0x206,0x208,0x46283d,0x46283d,0x462831,0x85,0x20a,0x20e,0x23,0x214,0x462831,0x85,0x462831,0x464815,0x218,0x484805,0x624813,0x624813,0x462831,0x85,0x462831,0x85,0x484801,0x484801,0x21a,0x46283d,0x462831,0x85,0x462831,0x85,0x462831,0x46283d]),(8,[u0,u3,u42,u2,u12,u1,u5,u4],[]),(8,[u0,u3,u2,0xfa50fa50fa50fa50,u1,u5,u4],[]),(8,[u44,u9,u0,u3,u2,u1,u5,u4],[]),(9,[u9,u0,u3,u2,u12,u1,u5,u4],[0x21e,0x220,0x74,0x222,0x684823]),(9,[u0,u3,u2,u12,u1,u8,u5,u4],[0x76,0x624805,0x684813,3,0xb3,0x284823,0x66283d,0x66283d])]
def tr126_11 : BTree (Nat × List Nat) := insertBatch 250 tr126_10 b126_10
def b126_11 : List (Nat × List Nat × List Nat) := [(8,[u0,u3,u56,u2,u12,u1,u5,u4],[]),(8,[u0,u3,u2,u12,u1,u59,u5,u4],[]),(9,[u47,u0,u3,u2,u12,u1,u5,u4],[0x228,0x55,0x22a]),(8,[u0,u3,u2,u12,u1,u35,u5,u4],[]),(9,[u27,u0,u3,u2,u12,u1,u5,u4],[0x22e,0x66283d]),(9,[u0,u3,u2,u12,u1,u5,u4,u16],[0x78,0x39,0x31,0x39,0x23]),(8,[u0,0xcacacacacacacaca,u3,u2,u1,u5,u4],[]),(9,[u19,u0,u3,u2,u12,u1,u5,u4],[0x234]),(9,[u0,0xc8c8c8c8c8c8c8c8,u3,u2,u1,u5,u4],[0xd,0x2d,0x35,0x1e63031,0x1e63031]),(9,[0x3232323232323232,u0,u3,u2,u1,u5,u4],[0x101e63031,0x101e63031]),(8,[u44,u0,u3,u2,u1,u13,u5,u4],[]),(9,[u0,u3,u2,u12,u1,u13,u5,u4],[0x23c,0x682823]),(8,[u0,u52,u3,u2,u12,u1,u5,u4],[0x1182c3023]),(9,[u20,u0,u3,u2,u12,u1,u5,u4],[0x240,0x23,0x23,0xa5,0x2c2823,0x6c4821,0x35]),(9,[u28,u0,u3,u12,u1,u5,u4],[0x82,0xaa66303d,0xaa66303d]),(8,[u44,u0,u3,u2,u1,u7,u4],[0x84]),(9,[u44,u0,u3,u2,u1,u5,u4],[0x39,0x662831,0x2b,0x23,0x23,0x63,0x5f,0x86,0x222,0xb3,0x662831,0x39,0x23,0x23c,0x662831,0x35,0x2b,0xb8685001,0x246]),(9,[u0,u3,u2,u12,u1,u7,u4],[0x88,0x6a8809,0x66283d,0x66283d,0x66283d,0x66283d,0x66283d,0x66283d,0x66283d,0x66283d,0x6a2805,0x6a8813,0x66283d,0x6a8813,0x6a8823,0x246,0x6a8823]),(8,[u0,u3,u2,u70,u1,u5,u4],[0x8a,0x6f]),(9,[u0,u3,u2,u12,u1,u5,u4,u15],[0x8c,0x6c8823,0x24c]),(8,[u0,u50,u3,u2,u12,u1,u5,u4],[]),(9,[u25,u0,u3,u2,u12,u1,u5,u4],[0x250,0x664815,0x8e]),(10,[u0,u3,u2,u12,u1,u5,u4],[0x12,0x38,0x90,0x662809,0x662809,0x21,0x23,0x23,9,0x23,0x23,0x224,0x226,0x22c,0x66283d,0x230,0x66283d,0x662831,0x232,0x68680d,0x236,0x238,0x23,0x23,0x23a,0x23,0x21,0x23,0x23e,0x66283d,0x66283d,0x662831,0x242,0x662831,0x664815,9,0x21,0x244,0x424813,0x662831,0x93,0x662831,0x7b,5,0x13,5,0x13,0xf,0x3d,0xf,0x23,0x31,0x23,0x248,0x23,0x23,0x23,0x23,0x23,0x684801,0x24a,0x66283d,0x662831,0x24e,0x662831,0x252]),(8,[u10,u0,u3,u42,u2,u1,u5,u4],[]),(7,[u0,u26,u42,u2,u1,u5,u4],[])]
def tr126_12 : BTree (Nat × List Nat) := insertBatch 275 tr126_11 b126_11
def b126_12 : List (Nat × List Nat × List Nat) := [(7,[u0,u3,0xcceecceec0e0c0e0,u2,u1,u5,u4],[0x2d]),(8,[u0,u3,u42,u2,u1,u5,u4,u14],[0x258,0x25a]),(8,[u0,u3,u42,u2,u1,u7,u4],[0x1b1665011,0x6a4829,0x19828303d,0x19828303d]),(8,[u0,u3,u42,u2,u1,u5,u4,u15],[0x1a0285013]),(9,[u0,u3,u42,u2,u1,u5,u4],[7,0x664811,0x21e,0x664811,0x664811,0x664811,0x29,0x642841,0x4b,0x4b,0x642841,0x4b,0x4b,0x1a0225005,0x1a0285013,0x256,0x25c,0x1a0225001,0x1a0225001,0x25e,0x19828303d,0x1a0285003,0x260]),(9,[u0,u3,u2,u1,u8,u5,u4],[0x41,0xd6,0x624811,0x624811,0x2d,0x11,0x624811,0x190225001,0x41,0x3d,0x3d]),(9,[u0,u3,u2,u1,0xff550000ff550000,u5,u4],[0x4a4811,0x4a4811,0x28283d,0x28283d]),(9,[u0,u3,u2,u1,u5,u4,u71],[0x92,0x39,0x39,0x2b]),(9,[u9,u27,u0,u3,u2,u1,u5,u4],[0x9b,0x4a4811,0x65,0x282827,0x28283d]),(9,[u9,u0,u3,u2,u1,u5,u4,u16],[0x94,0x284839,0x684823]),(9,[u9,u33,u0,u3,u2,u1,u5,u4],[0x28482b,0x28285d,0x22680d]),(9,[u9,u19,u0,u3,u2,u1,u5,u4],[0x22680d,0x121a83031,0x121a83031]),(8,[u0,u3,u2,0xfc54fc54fc54fc54,u1,u5,u4],[]),(8,[u9,u21,u0,u3,u2,u11,u1,u5,u4],[]),(8,[u20,u9,u0,u3,u2,u11,u1,u5,u4],[]),(8,[u10,u9,u0,u3,u11,u1,u5,u4],[]),(8,[u9,u0,u3,u11,u1,u5,u4,u14],[]),(9,[u9,u0,u3,u2,u11,u1,u5,u4],[0x272,0x1a128500b,0x274,0x276,0xa1285015,0x278,0x27a,0x224805,0x284813,0x22480f,0x28283d,0x282831,0x284815]),(9,[u9,u0,u3,u2,u1,u13,u5,u4],[0x626807,0x96,0x41]),(9,[u9,u21,u0,u3,u2,u1,u5,u4],[0x6d,0x28283d,0x274]),(8,[u9,u0,u3,u2,u41,u1,u5,u4],[]),(8,[u20,u25,u9,u0,u3,u2,u1,u5],[]),(9,[u20,u9,u0,u3,u2,u1,u5,u4],[0x28482b,0x282,0x276,0x286835,0x282831,0x284]),(9,[u9,u28,u0,u3,u2,u1,u5,u4],[]),(8,[u9,u0,u3,u2,u29,u1,u5,u4],[])]
def tr126_13 : BTree (Nat × List Nat) := insertBatch 300 tr126_12 b126_12
def b126_13 : List (Nat × List Nat × List Nat) := [(9,[u9,u0,u3,u24,u2,u1,u5,u4],[0x282809,0x7f,0x282809,0x28283d,0x28a]),(8,[u9,u0,u36,u3,u2,u1,u5,u4],[0x9a]),(9,[u10,u9,u0,u3,u2,u1,u5,u4],[0x2c6809,0x49,0x28e,0x2c8807,0x256,0x9c,0x278,0x282831,0x286835]),(8,[u0,u3,u2,u1,0xff55ff55f050f050,u5,u4],[0x63]),(8,[u9,u46,u0,u3,u2,u1,u5,u4],[]),(8,[u9,u0,u26,u3,u2,u1,u5,u4],[0x26c9007,0x89,0x26c9007,0x258,0x64831,0x39,0x22682d,0x22682d,0x9e]),(9,[u9,u0,u3,u2,u1,u5,u4,u14],[0x6c8807,0x25c,0x31,0x39,0x292,0x2c2813,0xa0,0x6c8829,0x284839,0x294,0x684823,0x27a,0x282831,0x1ba285015,0x296,0x28482b,0x284815]),(9,[u9,u0,u3,u2,u1,u7,u4],[0x6a8827,0x6a2807,0x6a4829,0x25e,0x6a4829,0x6a8809,0x6a8809,0x6a4829,0x41,0x6a4817,0x6a4829,0x28283d,0x3d,0x41,0xa2,0x6a4829,0x6a4829,0x6a4829,0x28283d,0x28283d,0x28283d,0x28283d,0x28283d,0x28283d,0x224801,0x1b1225001]),(9,[u9,u0,u3,u2,u1,u5,u4,u15],[0x260,0x91,0x284813]),(9,[u25,u9,u0,u3,u2,u1,u5,u4],[0xa4,0x284]),(10,[u9,u0,u3,u2,u1,u5,u4],[0x11,0x11,0x11,7,0x224807,0x27,0x29,7,0x29,0x262,0x29,9,0x282809,0x13,0x284813,9,0x29,0x13,0x29,0x29,0x264,0x29,0x17,0x29,0x29,0x29,0x266,0x29,0x3d,0x29,0x29,0x29,0x29,0x29,0x31,0x29,0x268,0x29,0x224807,0x65,0x3c,0xa6,0x282809,0x53,0x204,0x224,0x11,0x11,0x11,0x11,0x29,0x29,0x65,0x28283d,0x26a,0x28283d,0x29,0x29,0x29,0x26c,0x22680d,0x26e,0x270,0x27c,0x41,0x4b,0x41,0x27e,0x28480b,0x28283d,0x280,0x28283d,0x282831,0x286,0x282831,0x284815,0x284803,0x288,0x224805,0x284813,0x28c,0x28283d,0x22480f,0x28283d,0x282831,0x290,0x282831,0x298,0x224801,0x224801,0x224801,0x224801,0x29a,0x28283d,0x224805,0x284803,0x11,0x29c,0x282831,0x29e,0x282831,0x28283d]),(9,[0x88cc88cc88cc88cc,u0,u3,u2,u1,u5,u4],[0x2d,0x41,0x2d,0x2d,0x462811,0x3d,0x3d,0x41,0x2d,0x2d,0x2d,0x120425001,0x41]),(9,[u0,u3,0xddccddccddccddcc,u2,u1,u5,u4],[0x662811,0x41,0x23,0x41]),(8,[u22,u0,u3,u56,u2,u1,u5,u4],[0x1a00a5011,0x1a00a5011,0x6a031c25801,0x64283d,0x19948303d,0x1a00a5011,0x442817,0x19948303d,0x6a031c25801,0x19948303d]),(9,[u22,u47,u0,u3,u2,u1,u5,u4],[0x8d,0x82841,0x442817,0xa4811,0xa4811,0x31c25001,0x31c25001,0x3d,0x48283d,0x3d,0x442817,0x442817,0x2a6,0x442817,0x482809,0x482809,0x31c25001,0x82841,0x442817,0x48283d,0x82841,0x482827,0xa4811,0x442817,0x48283d,0x31c25001,0x48283d]),(8,[u22,u0,u3,u2,u35,u5,u4],[]),(8,[u21,u22,u27,u0,u3,u2,u1,u4],[0x3d]),(8,[u22,u27,u0,u3,u24,u2,u1,u4],[0x3d,0xaf]),(9,[u22,u27,u0,u3,u2,u1,u5,u4],[0x131c25001,0x131c25001,0x3d,0x48283d,0x3d,0x4a4811,0x4a4811,0x131c25001,0x131c25001,0x3d,0x48283d,0x3d,0x131c25001,0x131c25001,0x2aa,0xad,0x482841,0x442817,0x442817,0x482841,0xa8,0x4a4811,0x442817,0x2ac,0x482827,0x2ae,0x48283d,0x131c25001,0x48283d]),(9,[u21,u22,u0,u3,u2,u1,u5,u4],[0x4f,0x442817,0x4a2823,0x3d,0xaa,0x2ac,0x48283d]),(8,[u0,u3,u2,0xf5f05500f5f05500,u1,u5,u4],[0xaf]),(8,[u22,u0,u3,u2,u29,u1,u5,u4],[0x66483d]),(8,[u22,u0,u3,u2,u30,u5,u4],[0xaf,0x442829,0xaf]),(9,[u22,u0,u3,u24,u2,u1,u5,u4],[0x2b4,0x3d,0xb4,0x482809,0x482809,0x2ae,0x2b6,0x2b8]),(9,[u10,u22,u0,u3,u2,u1,u5,u4],[0x2c8801,0x2a683d,0xb6])]
def tr126_14 : BTree (Nat × List Nat) := insertBatch 325 tr126_13 b126_13
def b126_14 : List (Nat × List Nat × List Nat) := [(10,[u22,u0,u3,u2,u1,u5,u4],[0x41,0x264,0x41,0x23,0x25,0x2a2,0x41,0x2a4,0x41,3,5,3,5,0x11,0x11,1,0x424801,1,0x424801,1,0x424801,0x3d,0x41,0x3d,0x48283d,5,3,5,3,0x41,0x41,0xb8,0x482809,0x206,0x11,0x11,0x11,0x41,0x41,0x2a8,0x48283d,0x2b0,0x48283d,0x41,0x41,0x48480b,0x48283d,0x2b2,0x48283d,0x2ba,0x48283d,0x2bc,0x6b,0x424801,0x424801,0x41,0x48283d,0x4d]),(8,[u0,u3,u56,u2,u1,u8,u5,u4],[0x6a031e25811,0x1a00a5011,0x64283d]),(9,[u47,u0,u3,u2,u1,u8,u5,u4],[0x624807,0x2c0,0x682809,0x9b,0x682827,0x31e25011,0xa4811,0x3d]),(9,[u27,u0,u3,u2,u1,u8,u5,u4],[0x624801,0x67,0x624801,0x3d,0xba,0x131e25011,0x4a4811,0x682827,0x68283d,0x3d]),(9,[u0,u3,u2,u1,u8,u5,u4,u16],[0xbc,0x684839,0x284823,0x684803,0x29,0x684803]),(9,[u33,u0,u3,u2,u1,u8,u5,u4],[0x68482b,0x68285d,0x62680d,0x26483d,0x26483d]),(9,[u19,u0,u3,u2,u1,u8,u5,u4],[0x62680d,0x121e83031,0x121e83031]),(8,[u21,u0,u3,u2,u11,u1,u8,u5,u4],[0x484853]),(8,[u20,u0,u3,u2,u11,u1,u8,u5,u4],[]),(8,[u10,u0,u3,u11,u1,u8,u5,u4],[]),(8,[u0,u3,u11,u1,u8,u5,u4,u14],[]),(9,[u0,u3,u2,u11,u1,u8,u5,u4],[0x1a168500b,0x2cc,0x2ce,0xa1685015,0x2d0,0x2d2,0x53,0x684813,0x62480f,0x68283d,0x682831,0x684815,0x66483d,0x66483d]),(9,[u18,u0,u3,u2,u1,u8,u5,u4],[0x624807,0x8d,0x8d,0x226807,0x624807,0xbe,0x41,0x41]),(9,[u0,u3,u2,u1,u8,u13,u5,u4],[0xc0,0x192625011,0x41,0x41,0x41,0x192625005,0x2d]),(9,[u84,u0,u3,u2,u1,u5,u4],[0x25,0x27,0x29,0x15,0x41,0x41]),(9,[u84,u0,u3,u2,u1,u8,u5,u4],[0x29,0x684815,0x41,0x101e8303d,0x101e8303d]),(9,[u21,u0,u3,u2,u1,u8,u5,u4],[0x9f,0xc2,0x68283d,0x2cc,0x484841,0x3d]),(8,[u0,u3,u2,u41,u1,u8,u5,u4],[]),(9,[u20,u0,u3,u2,u1,u8,u5,u4],[0x68482b,0x2e0,0x2ce,0x686835,0x682831,0xb3]),(9,[u28,u0,u3,u2,u1,u8,u5,u4],[]),(8,[u0,u3,u2,0xfcecfcecfcecfcec,u1,u8,u5,u4],[0x6080268383d,0x6080268383d]),(9,[u0,u3,0xf0a0f0a0f0a0f0a0,u2,u1,u8,u5,u4],[0x62680d,0x2e6,0x8d,0x29,0x43,0x268303d,0x268303d]),(8,[u0,u3,u2,u29,u1,u8,u5,u4],[0x66483d]),(8,[u0,u3,u2,u8,u30,u5,u4],[0xaf,0x29]),(8,[0xf0affaa0f0affaa,u0,u3,u2,u1,u5,u4],[0xa9])]
def tr126_15 : BTree (Nat × List Nat) := insertBatch 350 tr126_14 b126_14
def b126_15 : List (Nat × List Nat × List Nat) := [(9,[u0,u3,u24,u2,u1,u8,u5,u4],[0xc8,0x682809,0x32e25011,0x68283d,0x2ea,0x624801,0x2ec,0x2ee,0x3d]),(8,[u0,u36,u3,u2,u1,u8,u5,u4],[0xca]),(9,[u10,u0,u3,u2,u1,u8,u5,u4],[0x2f2,0xcc,0x2d0,0x682831,0x686835]),(8,[u46,u0,u3,u2,u1,u8,u5,u4],[]),(8,[u0,u26,u3,u2,u1,u8,u5,u4],[0x62682d,0x62682d,0xce,0x64831,0x26c9033]),(9,[u0,u3,u2,u1,u8,u5,u4,u14],[0xd0,0x682831,0x684839,0x2f6,0x284823,0x2d2,0x682831,0x1ba685015,0x2f8,0x68482b,0x684815,0x31,0x6c8833,0x43,0x684813]),(9,[u0,u3,u2,u1,u8,u7,u4],[0x41,0xd2,0x1b1625011,0x6a4829,0x68283d,0x68283d,0x68283d,0x68283d,0x6a282d,0x41,0x8d,0x68283d,0x68283d,0x1b1625005,0x1b2e85013,0x6a881f,0x8d,0x68283d,0x68283d,0x6a2811,0x6a4829,0x624801,0x1b1625001,0x68283d,0x6a4829,0x68283d,0x3d]),(9,[u0,u3,u2,u1,u8,u5,u4,u15],[0x91,0x684813]),(8,[u0,u3,0xccddccccccddcccc,u2,u1,u5,u4],[]),(9,[0x55000000550000,u0,u3,u2,u1,u5,u4],[0x300,0x67,0x130625011,0x482841,0x68283d]),(9,[u25,u0,u3,u2,u1,u8,u5,u4],[0x43,0x8d,0xd4,0xb3]),(10,[u0,u3,u2,u1,u8,u5,u4],[0x624807,0x14,0x3e,0xd6,0x682809,0x53,0x208,0x226,0x624811,0x624811,0x624811,0x29,0x29,0x41,0x41,0x11,0x41,0x41,0x2c2,0x68283d,0x2c4,0x68283d,0x29,0x43,0x682831,0x2c6,0x62680d,0x2c8,0x2ca,0x2d4,0x41,0x2d6,0x41,0x2d8,0x41,0x41,0x2d,0x8d,0x2da,0x2dc,0x186,0x8d,0x68480b,0x68283d,0x2de,0x68283d,0x682831,0x2e2,0x682831,0x684815,0x684803,0x2e4,0x624805,0x684813,0x1f,0x2e8,0x1f4,0x8d,0x13,0x53,0x13,0x684813,0x2f0,0x68283d,0x62480f,0x68283d,0x682831,0x2f4,0x682831,0x2fa,0x11,0x29,0x29,0x624801,0x624801,0x624801,0x624801,0x2fc,0x68283d,0x624805,0x684803,0x682831,0x2fe,0x17,0x8d,0x3d,0x68283d,0x302,0x8d,0x3d,0x68283d,0x29,0x29,0x43,0x43,0x31,0x682831,0x33,0x8d,0x682831,0x304,0x682831,0x68283d]),(9,[u0,u3,u56,u2,u1,u5,u4],[7,0x27,0x228,0x1a00a5011,0x65,0x2a6,0x2c0,0x17,0x17,0x64283d,0x64283d,0x62484f,0x87,0x87,0x83,0x4b,0x87,0x5b,0x5b,0x1a00a5001,0x1a00a5001,0x64283d,0x64283d,0x5b]),(9,[u0,u3,u2,u1,u59,u5,u4],[0x42,0x27,0x22a,0x1900a5011,0x1900a5011,0x29,0x82841,0x29,0x29,0x82841,0x29,0x17,0x68283d,0x37,0x1900a5001,0x1900a5001,0x68283d,0x17,0x2f,0x68283d,0x2f]),(10,[u47,u0,u3,u2,u1,u5,u4],[0x17,0x3d,0x17,7,0x17,7,0x17,0x308,0x17,9,0xf,9,0xf,1,0xa4801,1,0xa4801,0x30a,0x17,0x17,0x3d,0x17,0x17,0x31,0x5b,0x44,0x27,0x22c,0xa4811,0x65,0x2a8,0x2c2,0x17,0x17,0x17,0x3d,0x3d,0x4f,0x87,0x27,0x27,0x5b,0x5b,0xa4801,0xa4801,0x3d,0x3d,0x5b]),(8,[u21,u0,u3,u2,u1,u35,u4],[0x3d,0x4a4837]),(7,[u0,u3,u2,u29,u1,u35,u4],[]),(8,[u0,u3,u24,u2,u1,u35,u4],[0x3d,0x310,0xa6837]),(9,[u0,u3,u2,u1,u35,u5,u4],[0x46,0xd8,0x22e,0x1904a5011,0x2aa,0x482841,0x67,0x1904a5011,0x11,0x3d,0x28283d,0x3d,0x64a817,0x28283d,0x37,0x67,0x37,0x27,0x67,0x30e,0x68a827,0x13,0x312,0x28283d,0x1904a5001,0x1904a5001,0x28283d,0x7d,0x64a817,0x2f,0x28283d,0x2f,0x33]),(9,[u27,u0,u3,u2,u1,u35,u5,u4],[0x64a817,0xad,0x4a4811,0x3d,0x59,0x3d]),(9,[u0,u3,u2,u1,u5,u4,0xffffffff55550000],[]),(8,[u27,u0,u3,u2,u1,u48,u4],[]),(9,[u21,u27,u0,u3,u2,u1,u4],[7,0x31a,0x3d,0x30e,0x1324a5011,0x2ac,0x4f]),(8,[u27,u0,u3,u2,u29,u1,u4],[0x310]),(8,[u27,u0,u3,u2,u1,u30,u4],[0xaf,0x4a2829])]
def tr126_16 : BTree (Nat × List Nat) := insertBatch 375 tr126_15 b126_15
def b126_16 : List (Nat × List Nat × List Nat) := [(9,[u27,u0,u3,u24,u2,u1,u4],[0x4a2809,0x312,0x32ca5011,0x2ae,0x31e,0x320]),(10,[u27,u0,u3,u2,u1,u5,u4],[0x3d,0x3d,0x3d,0xb,0x18e,0xb,0x59,0x27,0x27,0x202,0xf,0x55,0xf,1,0x4a4801,1,0x4a4801,0x314,0x316,0x17,0x17,0x31,0x3b,0x31,0x318,0x48,0xda,0x230,0x4a4811,0x26a,0x2b0,0x2c4,0x17,0x3d,0x3d,0x3d,0x3d,0x4f,0x87,0x3d,0x31c,0x27,0x27,0x322,0x3d,0x7d,0x7d,0x4a4801,0x4a4801,0x3d,0x3d,0x7d]),(9,[u0,u3,u2,u72,u1,u5,u4],[0xdc,0x2b,0x2b,0x23,0x23]),(9,[u0,u3,u2,u1,0xffff000055550000,u5,u4],[0x43,0x2a283d]),(10,[u60,u0,u3,u2,u1,u5,u4],[0x29,0x29,0x29,7,0x15,7,0x39,0x15,0x39,9,0x21,9,0x326,3,0x29,3,0x43,0x17,0x39,0x328,0x3d,0x39,0x31,0x65,0x4c,0xde,0x29,0x43,0x29,0x29,0x31,0x31,0x39,0x37,0x43,0x31,0x31,0x31,0x31,0x31,0x31,0x2c4801,0x43,0x2a283d]),(9,[u19,u0,u3,u2,u1,u5,u4,u16],[0x31,0xe0,0x464831,0x35,0x62815,0x6c6835]),(8,[u20,u0,u3,u2,u11,u1,u5,u16],[]),(9,[u0,u3,u2,u11,u1,u5,u4,u16],[0xe2,0x32e,0x68482d,0x262815,0x426839]),(9,[u18,u0,u3,u2,u1,u5,u4,u16],[0x5f,0xe4,0x286839,0x23]),(9,[u0,u3,u2,u1,u13,u5,u4,u16],[0x686839,0x682823]),(9,[u20,u0,u3,u2,u1,u5,u16],[0x6c482b,0x39,0x6c4807,0x5f,0x6c6835,0x32e,0x6c6835]),(8,[u0,u3,u2,0xfcfcfcfcecececec,u1,u5,u4],[0x1824c3039]),(9,[u0,u3,0xf0f0f0f0a0a0a0a0,u2,u1,u5,u4],[0x31,0xd,0x338,0x39,9,0x4c2839]),(9,[u73,u0,u3,u2,u1,u5,u4],[0x23,0xea]),(9,[u0,u3,u2,u1,u7,u4,u16],[0xec,0x6a283d,0x6a283d,0x6a283d,0x6a283d,0x6a8839,0x6a283b,0x6a8823,0x6a283d,0x6a283b,0x3d]),(9,[u0,u3,u2,u1,u5,u16,u15],[0xee,0x6c8823,3]),(9,[u74,u0,u3,u2,u1,u5,u4],[0x11,0x71,0xf0,0x85,0x29,0x4c8839]),(10,[u0,u3,u2,u1,u5,u4,u16],[0x16,0x5f,0xf2,0x85,0x232,0x26c,0x2c6,0x31,0x31,0x39,0x31,0x31,0x31,0x31,0x31,0x6c680d,0x5d,0x32c,0x330,0x332,0x334,0x31,0x31,0x336,0x31,0x45,0x3b,0x2d,0x15,0x3b,0x15,0x6a283d,0x31,0x31,0x31,0x31,0x39,0x31,0x33a,0x3b,0x3b,0x3b,0x33c,0x3b,0x23,0x39,0x6c4801,0x33e,0x6a283d,0x31,0x340,3,3,0x342,0x33,0x5b,0x3b,0x3d,0x3b,0x31,0x39]),(8,[u0,u85,u3,u2,u1,u7,u4],[0x1b166500d]),(9,[u0,u85,u3,u2,u1,u5,u4],[0x2d,0x2d,0x190265031,0x5d,0x66480d,0x4b,0x39,0x39,0x23,0x190265031,0x662835,0x190265031,0x98663015,0x346]),(9,[u33,u0,u3,u2,u1,u13,u5,u4],[0x68682b,0x68485d,0x662815,0x662815]),(9,[u33,u21,u0,u3,u2,u1,u5,u4],[0xab,0x662815,0x662815,0x26483d]),(9,[u33,u0,u3,u2,u1,u7,u4],[0x6a2807,0x346,0x26483d,0x6a8813,0x6a882b,0x6a885d,0xf6,0x26483d,0x26483d,0x26483d,0x26483d,0x6a280d,0x26483d,0x26483d,0x26483d,0x26483d,0x6a8835,0x1b2e63015,0x26483d,0x26483d]),(10,[u33,u0,u3,u2,u1,u5,u4],[7,0x23,7,0x5d,0x348,0x5d,0xd,0xd,0xd,0x21,0x21,5,0x13,5,0x13,0xb,0x3d,0xb,0x3d,0x31,0x264831,0x2b,0x35,0x31,0x264831,0x5d,0x5d,0x69,0xf8,0x264809,0x20a,0x26e,0x2c8,0x26483d,0x26483d,0x264831,0x5d,0xd,0xd,0xd,0xd,0xd,0x21,0x69,0x34a,0x26280b,0x26483d,0x34c,0x26483d,0x264831,0x35,0x264831,0x662815,0x264831,0x5d,0x264831,0x35,0x286801,0x34e,0x26483d,0x264831,0x5d,0x264831,0x5d]),(9,[u0,u66,u3,u2,u1,u5,u4],[0x61,0x61,7,0x190465031,0x190465031])]
def tr126_17 : BTree (Nat × List Nat) := insertBatch 400 tr126_16 b126_16
def b126_17 : List (Nat × List Nat × List Nat) := [(8,[u10,u19,u0,u66,u3,u1,u5,u4],[]),(9,[u19,u0,u66,u3,u2,u1,u5,u4],[0x354,0x264835]),(9,[0x30003000300030,u0,u3,u2,u1,u5,u4],[]),(8,[0x5510551055105510,u0,u3,u2,u1,u5,u4],[]),(9,[u0,u3,u2,u1,u75,u5,u4],[0xfa,0x21,0x35a,0x23,0x25,0x3d]),(8,[u0,0xbabaaaaababaaaaa,u3,u2,u1,u5,u4],[]),(8,[u0,u3,u2,u1,0xff30ff00ff30ff00,u5,u4],[0x29]),(9,[0x3030000030300000,u0,u3,u2,u1,u5,u4],[9,0x35e,0x75,0x360,0x46483d]),(8,[u0,u3,u2,u1,0xffcfff00ffcfff00,u5,u4],[0x37]),(9,[u0,u3,0xcfcf0000cfcf0000,u2,u1,u5,u4],[0x364,0x46483d]),(8,[u19,u0,u39,u3,u2,u1,u5,u4],[]),(9,[u18,u19,u0,u3,u2,u1,u5,u4],[0x368,0x464831]),(8,[u10,u19,u0,u3,u1,u7,u4],[0xfc]),(9,[u10,u19,u0,u3,u1,u5,u4],[0xd,0x2c880d,0x93,0x93,0xd,0x2c880d,0x93,0x62682b,0x62682b,0x2c6821,0x354,0x2c6821,0x2c6821,0x69,0xfe,0x464831,0x464831,0x35,0x464831,0xbac87001,0x36c]),(9,[u10,u19,u0,u3,u2,u1,u5,u4],[0x93,0x62815,0x62815,0x31,0x2c6815,0x2c6821,0x464831,0x62682b]),(9,[u19,u0,u3,u2,u1,u7,u4],[0x6a8809,0x170,0x46483d,0x6a2825,0x46483d,0x3d,0x100,0x46483d,0x46483d,0x6a280d,0x46483d,0x46483d,0x1b2c65031,0x1b2c65031,0x36c,0x6a8835,0x1b2c65031]),(8,[u19,u63,u0,u3,u2,u1,u5,u4],[]),(9,[u19,u0,u3,u2,u1,u5,u4,u15],[0x62815,0x102,0x374,0x464831,0x62815,0x62682b]),(9,[u25,u19,u0,u3,u2,u1,u5,u4],[0x62815,0x464831,0x2ca835]),(10,[u19,u0,u3,u2,u1,u5,u4],[9,0x172,9,0x21,0x352,0x356,0x21,0x21,0x21,0xd,0xd,3,0x358,3,0x35c,0x362,0x25,0x366,0x3d,0x31,0x464831,0x15,0x62815,0x31,0x464831,0x15,0x35,0x4e,0x104,0x21,0x236,0x270,0x2ca,0x464831,0x32c,0xd,0xd,0xd,0xd,0x21,0x21,0x36a,0x46483d,0x46483d,0x464831,0x35,0x464831,0x62815,0x464831,0x36e,0x370,0x464831,0x35,0x35,0x486801,0x372,0x46483d,0x464831,0x376,0x464831,0x378,0x464831]),(8,[u57,u0,u3,u2,u1,u13,u5,u4],[]),(8,[u21,u57,u0,u3,u2,u1,u5,u4],[]),(8,[u20,u57,u0,u3,u2,u1,u5,u4],[0x99,0x99]),(9,[u57,u0,u3,u2,u1,u5,u4],[7,0x21,0x61,0x8d,0x81,0x21,0x61,0x61,0x101665031,0x10268500d,0x21,0x23,0x37c,0x101e6300b,0x37e,0x101665031,0x380,0x101665031,0x181a63015,0x101e87001,0x2f]),(8,[u0,u39,u3,u2,u11,u1,u5,u4],[0x442823,0x664847,0x69,0x19822700f,0x19028503d,0x190285031,0x98683015])]
def tr126_18 : BTree (Nat × List Nat) := insertBatch 425 tr126_17 b126_17
def b126_18 : List (Nat × List Nat × List Nat) := [(9,[u18,u0,u3,u2,u11,u1,u5,u4],[0x384,0x664837,0x66483d,0x95,0x106,0x23,0x664847,0x69,0x22680f,0x28483d,0x284831,0x682815]),(8,[u10,u0,u3,u11,u1,u13,u5,u4],[]),(9,[u0,u3,u2,u11,u1,u13,u5,u4],[0x37c,0x388,0x69,3,0x282815,0x262815,0x262815]),(8,[u0,u3,u2,u11,u1,u48,u5,u4],[]),(8,[u10,u21,u0,u3,u11,u1,u5,u4],[]),(9,[u21,u0,u3,u2,u11,u1,u5,u4],[0x25,0x38c,0x262815,0x262815,0x37e,0x274,0x2cc,0x38e,0x69,0x4a6805,0xa282f]),(8,[u0,u52,u3,u2,u11,u1,u5,u4],[0x99,0x99]),(8,[u0,u3,u2,0xfcfcfcfc30303030,u1,u5,u4],[]),(7,[u20,u0,u3,u2,u61,u1,u5],[]),(8,[u20,u0,u3,u2,u11,u1,u5,u15],[0x396]),(8,[u20,u25,u0,u3,u2,u11,u1,u5],[]),(9,[u20,u0,u3,u2,u11,u1,u5,u4],[0x6c4821,0x392,0xb9e8500d,0x42682b,0x442835,0x394,0x442835,0x6c4821,0x262815,0x262815,0x380,0x6c4821,0x276,0x2ce,0x664831,0x32e,0xb9e8500d,0x6c4821,0x262815,0x2c480d,0x6c4821,0x664831,0x442835,0x442835,0x664831,0x664831,0x6c4821,0x6c4821,0x31,0x6c4821,0x262815,0xba687001,0x6c282f,0x664831,0x398,0x664831,0x39a]),(9,[u10,u0,u3,u11,u1,u5,u4],[0xbae8500d,0xba263015,0x5d,0x2c6821,0x42682b,0x42682b,0x2c6821,0x10a,0x2c6821,0x2c6821,0x278,0x2d0,0xb266503d,0xb266503d,0x2c880d,0x2c6821,0x664847,0x388,0xba66300b,0xb266503d,0x38e,0xb266503d,0x442835,0x664831,0xba263015,0x2c6821,0x2c6821,0x31,0x2c6821,0x2c6821,0xbae87001,0x2c682f]),(9,[u0,u3,u11,u1,u5,u4,u14],[0x6c6821,0x69,0x6c6821,0x6c6821,0x27a,0x2d2,0x1b266503d,0x1b266503d,0x664831,0x426839,0x6c6821,0x42682b,0x6c880d,0x6c6821,0x69,0x69,0x1ba66300b,0x1b266503d,0x69,0x1b266503d,0x664831,0x664831,0x1ba263015,0x1ba263015,0x5d,0x42682b,0x42682b,0x6c6821,0x6c6821,0x6c6821,0x6c6821,0x6c6821,0x6c6821,0x6c6821,0x31,0x6c6821,0x42682b,0x6c6821,0x1bae87001,0x6c682f,0x664831,0x42682b,0x664831,0x7b,0x664831,0x42682b]),(8,[u0,u3,u2,u61,u1,u5,u4],[0x10c,0x686833,0x396]),(9,[u0,u3,u2,u11,u1,u5,u4,u15],[0x10e,0x398,0x262815,0x42682b,0x3a2]),(9,[u25,u0,u3,u2,u11,u1,u5,u4],[0xa1,0x262815,0x262815,0x39a,0x7b]),(10,[u0,u3,u2,u11,u1,u5,u4],[0x21,0x110,0x664809,0x20e,0x1b,0x21,0x21,0x382,0x21,0x21,0x27c,0x2d4,0x66483d,0x66483d,0x664831,0x330,0x68480d,0x68480d,0x21,0x21,0x21,0xd,0x21,0x21,0x386,0x38a,0x66280b,0x66483d,0x390,0x66483d,0x664831,0x39c,0x664831,0x262815,0xd,0x21,0x664831,0x39e,0x93,0x664831,0x3a0,0x7b,5,0x13,5,0x13,0xf,0x21,0xf,0x3d,0x21,0x3d,0xf,0x21,0x31,0x21,0x31,0x21,0x15,0x21,0x15,0x21,0x21,0x15,0x686801,0x2f,0x2f,0x664831,0x3a4,0x664831,0x3a6]),(9,[u0,u3,0xeeaaeeaaeeaaeeaa,u2,u1,u5,u4],[0x2d,0x2d,0x2d,0x4f,0x18108503d,0x4f,0x18108503d,0x2d,0x2d,0x27,0x2d,0x23,0x23,0x41,0x18188300b,0x18108503d,0x4f,0x626825,0x11,0x29,0x4f,0x3d,0x18108503d,0x4f,0x3d,0x18108503d,0x4f,0x18108503d,0x18182700f,0x95,0x69,0x181827001,0x181827001,0x41,0x18108503d,0x4d]),(8,[0x33cc33cc33cc33cc,u0,u3,u2,u5,u4],[]),(9,[u0,u62,u3,u2,u13,u5,u4],[0x3ac]),(10,[u0,u62,u3,u2,u1,u5,u4],[7,7,0x23,0x23,0x3aa,0x23,0x41,0x41,0x114,0x84809,0x23,0x41,0x41,0x4f,0x8483d,0x4f,0x8483d,0x23,0x37,0x23,3,5,3,5,0x23,0x25,1,0x26801,1,0x26801,1,0x26801,0x3d,0x23,0x3d,0x23,5,3,5,3,0x23,0x23,0x23,0x3ae,0x41,0x8280b,0x8483d,0x4f,0x25,0x4f,0x8483d,0x2680f,0x95,0x69,0x26801,0x26801,0x41,0x8483d,0x4d]),(8,[0x5010501050105010,u0,u39,u3,u2,u1,u5,u4],[]),(8,[u28,u0,u39,u3,u2,u1,u5,u4],[]),(8,[u0,u39,u3,u2,u1,u7,u4],[0x6a8827,0x19028503d,0x6a8837,0x19028503d,0x198227001,0x6e798227801])]
def tr126_19 : BTree (Nat × List Nat) := insertBatch 450 tr126_18 b126_18
def b126_19 : List (Nat × List Nat × List Nat) := [(8,[u0,u39,u3,u2,u1,u5,u4,u15],[]),(9,[u0,u39,u3,u2,u1,u5,u4],[0x2d,0x2d,0x2d,0x198227007,0x83,0x2d,0x2d,0x2d,0x190285009,0x624853,0x212,0x442823,0x198227011,0x4b,0x624841,0x8d,0x8d,0x83,0x19028503d,0x19028503d,0x87,0x19028503d,0x19028503d,0x190285031,0x37,0x190285031,0x5f,0x23,0x2d,0x83,0x442823,0x27,0x2d,0xad,0xad,0x3b2,0x442823,0x198227011,0x4b,0x4b,0x624841,0x8d,0x87,0x3d,0x19028503d,0x87,0x19028503d,0x190285031,0x37,0x190285031,0x5f,0x1a022500d,0x69,0x368,0x384,0x442823,0x37,0x624841,0x37,0x19828300b,0x19028503d,0x87,0x19028503d,0x190285031,0x69,0x190285031,0x98683015,0x198287003,0x3b4,0x198227005,0x198287013,0x87,0x19028503d,0x19822700f,0x19028503d,0x190285031,0x47,0x190285031,0x69,0x198227001,0x198227001,0x198227001,0x198227001,0x3b6,0x19028503d,0x198227005,0x198287003,0x190285031,0x3b8,0x190285031,0x87,0x190285031,0x19028503d]),(9,[u0,u3,u2,u1,u13,u5,u4],[0x23,0x41]),(9,[u0,u3,u2,u1,u5,u4,u76],[0x11e,0x35,0x95,3,0x35]),(9,[u18,u53,u0,u3,u2,u5,u4],[0x3ac]),(9,[u18,u28,u0,u3,u2,u1,u5,u4],[0x3b4]),(9,[u18,u0,u3,u2,u1,u7,u4],[0x6a282d,0x6a2807,0x6a8837,0x3b6,0x6a8837,0x6a8837,0x41,0x6a880b,0x6a8837,0x6a880b,0x6a2825,0x41,0x11a,0x120,0x28483d,0x28483d,0x6a8837,0x6a8837,0x6a8837,0x28483d,0x28483d,0x226801,0x1b1227001]),(9,[u18,u0,u3,u2,u1,u5,u4,u15],[0x3b8]),(10,[u18,u0,u3,u2,u1,u5,u4],[7,0x226807,0x2d,0x37,7,0x37,0x3ba,0x37,0x23,0x23,0x23,0xd,0x22480d,0x13,0x286813,0xd,0x37,0x13,0x37,0x37,0x3bc,0x37,0xb,0x28280b,0x37,0x37,0xb,0x37,0x3d,0x37,0x31,0x284831,0x33,0x37,0x31,0x284831,0x3be,0x37,0x226807,0x1a,0x50,0x69,0x11c,0x122,0x284809,0x53,0x214,0x23,0x226811,0x4b,0x41,0x2d6,0x87,0x28483d,0x87,0x28483d,0x284831,0x37,0x284831,0x332,0x22480d,0x69,0x36a,0x386,0x23,0x23,0x3c0,0x41,0x37,0x37,0x28280b,0x28483d,0x87,0x28483d,0x284831,0x69,0x284831,0x682815,0x286803,0x3c2,0x226805,0x286813,0x87,0x28483d,0x22680f,0x28483d,0x284831,0x47,0x284831,0x69,0x226801,0x226801,0x226801,0x226801,0x3c4,0x28483d,0x226805,0x286803,0x284831,0x3c6,0x284831,0x87,0x284831,0x28483d]),(8,[u10,u0,u86,u3,u2,u1,u5,u4],[]),(9,[u0,u86,u3,u2,u1,u5,u4],[0x61,0x61,7,0x11,0x29,0x41,0x25,0x3ca,0x6b,0x198427001,0x41,0x19048503d]),(9,[u10,u53,u0,u3,u2,u1,u5,u4],[0x2c2803,0x2c8805,0x3ca,0x2c8801,0x2a683d,0x2c8805,0x2c2803]),(10,[u53,u0,u3,u2,u1,u5,u4],[0x11,0x25,0x11,0x25,0x3cc,0x25,0x25,0x3bc,0x25,3,5,3,5,0x23,0x23,1,0x426801,1,0x426801,1,0x3d,0x25,0x3d,5,3,5,0x25,5,3,0x25,3,0x41,0x124,0x41,0x41,0x48483d,0x48483d,0x23,0x3c0,0x41,0x25,0x25,0x48280b,0x25,0x25,0x25,0x3ce,0x6b,0x426801,0x41,0x48483d]),(9,[u87,u0,u3,u2,u1,u5,u4],[7,0x2d,0x2d,0x61,0x61,0x41,0x41,0x41,0x41]),(9,[u87,u0,u3,u2,u1,u13,u5,u4],[]),(8,[u0,u3,u2,u41,u1,u13,u5,u4],[]),(9,[u20,u0,u3,u2,u1,u13,u5,u4],[0x68682b,0x3d6,0x682835]),(8,[u0,u36,u3,u2,u1,u13,u5,u4],[]),(9,[u10,u0,u3,u2,u1,u13,u5,u4],[0x3da,0x388,0x682835,0x31,0x2c6815]),(8,[u0,u3,u2,u1,0xffccffccf0c0f0c0,u5,u4],[0x686839,0x2b,0x403ba283815]),(9,[u0,u3,u2,u1,u13,u5,u4,u14],[0x686839,0x682823,0x69,0x1ba283015,0x69,0x68682b,0x31,0x6c6815,0x3de,0x2c2813]),(9,[u0,u3,u2,u1,u13,u7,u4],[0x41,0x126,0x12a,0x1b1627011,0x6a8827,0x41,0x8d,0x68483d,0x68483d,0x6a8837,0x68483d,0x68483d,0x68483d,0x68483d,0x6a8837,0x6a8837,0x6a880b,0x6a8837,0x68483d,0x6a2825]),(9,[u0,u3,u2,u1,u13,u5,u4,u15],[]),(9,[0x33000000330000,u0,u3,u2,u1,u5,u4],[0x25,0x4f,0x25,0x68483d]),(10,[u0,u3,u2,u1,u13,u5,u4],[0x626807,0x52,0x54,0x128,0x12c,0x53,0x23e,0x626811,0x27e,0x41,0x2d8,0x41,0x41,0x27,0x3d2,0x3d4,0x186,0x68483d,0x68483d,0x43,0x334,0x34a,0x38a,0x3ae,0x41,0x37,0x37,0x25,0x25,0x25,0x25,0x25,0x68483d,0x25,0x3d8,0x282815,0x626805,0x686813,0x51,0x358,0x13,0x13,0x3dc,0x3e0,0x37,0x37,0x37,0x626801,0x626801,0x3e2,0x68483d,0x686803,0x3e4,0x19,0x3d,0x3e6,0x25,0x31,0x15,0x31,0x15])]
def tr126_20 : BTree (Nat × List Nat) := insertBatch 475 tr126_19 b126_19
def b126_20 : List (Nat × List Nat × List Nat) := [(9,[u0,u88,u3,u2,u1,u5,u4],[0x61,0x61,7]),(9,[u21,u0,u88,u3,u2,u1,u5,u4],[0xab,0x64a80b,0x22483d]),(8,[u89,u0,u3,u2,u1,u5,u4],[]),(9,[u0,u3,u2,u1,u48,u5,u4],[0xab,0x12e,0x29,0x9d,0x3ee,0x9d,0x31a,0x28483d,0xab,0x38c,0x484841,0x624825,0x484841,0x23,0x25,0x28483d,0x68a80b,0x68a80b,0x1904a7001,0x1904a7001,0x6a880b,0x68a80b,0x68a80b,0x68a80b,0x68a80b]),(8,[u21,u89,u0,u3,u2,u1,u5,u4],[0x18128503d]),(9,[u21,u0,u3,u2,u1,u48,u5,u4],[0xab,0x68a80b,0x3f2,0x28483d,0x4a2823,0x68a80b]),(9,[u10,u21,u0,u3,u2,u1,u5,u4],[0x31,0x2c6815,0x2a683d,0x38e]),(8,[u0,u3,0xccccffffc0c0f0f0,u2,u1,u5,u4],[0x2b]),(9,[u21,u0,u3,u2,u1,u5,u4,u14],[0x31,0x6c6815,0x3f8,0x6ca80f,0x6a683d,0x69,0x69]),(10,[u21,u0,u3,u2,u1,u5,u4],[0x17,0x18e,0x59,0x59,0x3ea,0x3ec,0x25,0x25,0x25,0x362,0xf,0x57,0xf,1,0x4a6801,1,0x4a6801,0x3f0,0x3f4,0xb,0xb,0x31,0x15,0x31,0x15,0x56,0x130,0x4a6811,0x280,0x2b2,0x2de,0x3d,0x31c,0x3d,0x3d,0x34c,0x390,0x4f,0x87,0x25,0xb,0xb,0xb,0x25,0x25,0x4a6805,0x3f6,0x3fa,0x4a6801,0x4a6801,0x3d,0x3d,0x4a6803,0x8f]),(8,[u0,u52,u3,u2,u1,u7,u4],[0x6a8827]),(8,[u0,u52,u3,u2,u1,u5,u15],[]),(9,[u0,u52,u3,u2,u1,u5,u4],[0x2d,0x2d,0x85,0x240,0x27,0x23,0x23,0x4b,0x1a02c500d,0x35,0x35,0x392,0x69,0x3fe,0x400]),(8,[u0,u3,u2,u41,u1,u7,u4],[0x132]),(9,[u0,u3,u2,u41,u1,u5,u4],[0x69,0x134,0x23,0x23,0x282,0x2e0,0x664831,0x39,0x1a82c500d,0x35,0x69,0x3d6,0x26c815,0x26c815,0x2b,0x2b,0x664831,0x2b,0x2b,0x2b,0x664831,0x15,0x26c815,0x1a82c7001,0x404,0x664831,0x2b,0x664831,0x7b]),(9,[u0,u3,u2,u1,0xff00ff00ffccffcc,u5,u4],[]),(9,[u20,u0,u3,u2,u1,u7,u4],[0x6a2807,0x3fe,0x6a882b,0x404,0x2a483d,0x3d,0x136,0x6a8885,0x2a483d,0x2a483d,0x6a8835,0x6c282f,0x2a483d,0x2a483d,0x2a483d,0x6a8835,0x6a8831,0x2a483d]),(8,[u20,u0,u3,u64,u2,u1,u5],[0x6f]),(9,[u20,u0,u3,u2,u1,u5,u15],[0x400,0x2b,0x2b,3,0x138,0x6c8835,0x398,0x15,0x40c]),(8,[u20,u0,u3,u2,u1,u51,u5],[]),(9,[u20,u25,u0,u3,u2,u1,u5],[0x15,0x2ca82b,0x7b,0x410,0x284,0xb3,0x2ca835,0x39a,0x2a8869,0x2a483d]),(10,[u20,u0,u3,u2,u1,u5,u4],[7,0x2d,7,0x35,0x402,0x35,0x31,0x31,0x31,0xd,0x2c480d,0x2b,0x35,0xd,0x35,0x406,0x35,3,0x33,3,0x408,0xb,0x35,0xb,0x3d,0x15,0x15,0x69,0x13a,0x85,0x242,0x286,0x2e2,0x31,0x31,0x31,0x336,0x2c480d,0x35,0x35,0x39c,0x69,0x3d8,0x2a483d,0x2a483d,0x31,0x31,0x15,0x15,0x15,0x2a483d,0x31,0x31,0x35,0x31,0x31,0x31,0x2c6801,0x40a,0x2a483d,0x31,0x40e,0x31,0x412]),(9,[u0,u80,u3,u2,u1,u5,u4],[0x196]),(9,[u0,u3,0xccfcccfcccfcccfc,u2,u1,u5,u4],[0xf,0x25,0x31,0x15]),(9,[u10,u28,u0,u3,u2,u1,u5,u4],[0x2b])]
def tr126_21 : BTree (Nat × List Nat) := insertBatch 500 tr126_20 b126_20
def b126_21 : List (Nat × List Nat × List Nat) := [(8,[u28,u0,u26,u3,u2,u1,u5,u4],[0x64831,0x2b,0x22882d]),(9,[u28,u0,u3,u2,u1,u5,u4,u14],[0x31,0x2b,0x41c]),(9,[u28,u0,u3,u2,u1,u7,u4],[0x6a8809,0x8d,0x68280f,0x6a8813,0x2a2833,0x6a882b,0x198,0x216,0x28683d,0x28683d,0x28683d,0x28683d,0x28683d,0x6a8813]),(10,[u28,u0,u3,u2,u1,u5,u4],[9,0x1f4,9,0x416,0xd,0x358,0xd,0x418,3,3,0x13,5,0xf,0x3d,0xf,0x3d,0x31,0x33,0x31,0x2b,0x58,0x19a,0x218,0x244,0x288,0x2e4,0x3c2,0x28683d,0x28683d,0x286831,0x286831,3,0x13,0x41a,0x41e,0x228801,0x420,0x28683d,0x286831,3]),(9,[0xa0aaaaa0a0aaaaa,u0,u3,u24,u2,u1,u5,u4],[0x1fe,0x818a9001,0xaf,0x26283d]),(9,[u0,u3,u2,u45,u1,u5,u4],[0x19c,0x19e,0x7d,0x7d,0x1818a9001,0x66283d,0x66283d]),(8,[u0,u3,u2,u45,u1,u30,u5,u4],[0x7f]),(9,[u0,u3,u24,u2,u45,u1,u5,u4],[9,0x428,0x66283d]),(8,[u90,u0,u3,u2,u1,u30,u5,u4],[]),(9,[u90,u0,u3,u24,u2,u1,u5,u4],[0x75,0x42c,0x26483d]),(8,[u10,u0,u3,u2,u29,u1,u5,u4],[]),(7,[u0,u26,u2,u29,u1,u5,u4],[]),(8,[u0,u3,u2,u29,u1,u5,u4,u14],[0x432]),(9,[u0,u3,u2,u29,u1,u5,u4],[0x5a,0x1a0,0x1820a9011,0x28a,0x2b6,0x2ea,0x31e,0x66483d,0x66284f,0x87,0x66483d,0x1820a9005,0x430,0x434,0x75,0x87,0x75,0xf,0x68680f,0x66483d,0x31,0x75,0x15,0x75,0x1820a9001,0x1820a9001,0x66483d,0x66483d,0x8f]),(8,[u0,u3,u2,u29,u1,u30,u5,u4],[0x192e8700f]),(9,[u0,u3,u24,u2,u29,u1,u5,u4],[0xb,0x1820a9001,0x438,0x66483d]),(8,[u91,u0,u3,u2,u1,u5,u4],[]),(8,[u10,u0,u3,u2,u1,u30,u5,u4],[0x2c8829]),(7,[u0,u26,u3,u2,u1,u30,u5,u4],[0x26c9029]),(8,[u0,u3,u2,u1,u30,u5,u4,u14],[0x6c8829,0x440]),(9,[u0,u3,u2,u1,u30,u5,u4],[0x5c,0x1a2,0x2b8,0x2ec,0x29,0xaf,0x29,0x43c,0xaf,0x320,0x68683d,0x1a80a700b,0x68683d,0x43e,0x442,0x1900a9001,0x1900a9001,0x68280f,0x8f,0x62880f,0x62880f,0x62880f]),(8,[u91,u0,u3,u24,u2,u1,u5,u4],[]),(9,[u0,u3,u24,u2,u1,u30,u5,u4],[0xaf,0x428,0x7f,0x446,0x42c,0x438,0x62880f]),(9,[0xf0f00000,u0,u3,u2,u1,u5,u4],[9,0x3b,0xb,0x15,0x47]),(9,[u0,u3,u2,u1,u5,u4,0xfffffffff0f00000],[0x47,0x2b])]
def tr126_22 : BTree (Nat × List Nat) := insertBatch 525 tr126_21 b126_21
def b126_22 : List (Nat × List Nat × List Nat) := [(9,[u10,u0,u3,u24,u2,u1,u5,u4],[0x2c6809,0x7d,0x2c680b,0x430,0x43e,0x47]),(8,[u0,u26,u3,u24,u2,u1,u5,u4],[0xa882d,0x16c700b,0x432,0x440,0x64831,0xc4847]),(9,[u0,u3,u24,u2,u1,u5,u4,u14],[0x6c6809,0x7d,0x6c680b,0x434,0x450,0x442,0x31,0x47,0x9d]),(10,[u0,u3,u24,u2,u1,u5,u4],[0x5e,0x1a4,9,9,0x424,0x202,0x426,0x42a,0xa8811,0x28c,0x2ba,0x2f0,0x322,0x3d,0xb,0xb,0x42e,0x362,0x436,0x43a,0x4f,0x87,0xa680b,0x3d,0x3d,0x3d,1,0xa8801,1,0xa8801,0x444,0x448,0xf,0xf,0x31,0x44a,0x31,0x44c,0xa8805,0x3d,0xf,0x44e,0x452,0xa8801,0xa8801,0x3d,0x3d,0x8f]),(8,[u0,u36,u3,u2,u1,u7,u4],[0x1a6]),(9,[u0,u36,u3,u2,u1,u5,u4],[0x39,0x3b,0x3b,0x93,0x5f,0x1a8,0x1902c7009,0x85,0x85,0x28e,0x2f2,0x1902a703d,0x1902a703d,0x626831,0x626831,0x626831,0x63,0x93,0x31,0x49,0x23,0x23,0x1a02c900d,0x93,0x47,0x3da,0x1902a703d,0x1902a703d,0x626831,0x26c835,0x626831,0x1982c7015,0x24c82b,0x1982c9001,0x456]),(9,[u0,u3,u2,u1,0xffff00000f0f0000,u5,u4],[0x31,0xac82b]),(9,[u10,u0,u3,u2,u1,u7,u4],[0x6a283b,0x456,0x2a2833,0x6a8849,0x6a882b,0x6a882b,0x1c,0x60,0x1aa,0x2a683d,0x2a683d,0x36c,0x2c682f,0x2a683d,0x2a683d,0x6a8831,0x6a8835,0x2a683d,0x2a683d,0x6a882b,0x2c8801,0x1b12c9001]),(10,[u10,u0,u3,u2,u1,u5,u4],[9,0x2c6809,0x3b,0x47,9,0x93,0x458,0x93,0xd,0x2c880d,0x15,0x2c6815,0xd,0x5d,0x15,0x93,0x31,0x31,0x31,3,0x2c2803,0x33,0x47,3,0x2c8805,0x49,0x49,0x44a,0x47,0x3d,0x2a683d,0x45a,0x93,0x3d,0x2a683d,0x2b,0x2b,0x2b,0x2c8807,0x1e,0x62,0x1ac,0x2c6809,0x93,0x85,0x93,0x2c8811,0x290,0x2bc,0x2f4,0x5b,0x2a683d,0x7d,0x2a683d,0x31,0x31,0x31,0x31,0x2c880d,0x5d,0x36e,0x370,0x39e,0x93,0x95,0x47,0x3ce,0x3dc,0x2c680b,0x2a683d,0x3f6,0x2a683d,0x31,0x31,0x35,0x31,0x31,0x2c6815,0x2c2803,0x41a,0x2c8805,0x6c2813,0x44e,0x2a683d,0x2ca80f,0x2a683d,0x31,0x31,0x31,0x31,0x31,0x2b,0x2b,0x2c8801,0x2c8801,0x2c8801,0x2c8801,0x45c,0x2a683d,0x2c8805,0x2c2803,0x31,0x31,0x31,0x31,0x31,0x31]),(9,[0xaaaaaaaaa0a0a0a0,u0,u3,u2,u1,u5,u4],[7,0x27,0x29,9,0x43]),(8,[u46,u0,u3,0xdddddddddcdcdcdc,u2,u1,u5,u4],[]),(8,[u46,u0,u3,u2,u1,u7,u4],[0x6a282d]),(9,[u46,u0,u3,u2,u1,u5,u4],[0x23,0x23,0x23,0x2d,0x5f,0x61,0xa3,0x2d,0x63,0x462,0x23,0x8d,0x81,0x3d,0x3d,0x462831,0x462831,0x5f,0x1ae,0x23,0x23,0x23,0x101ec9011,0x294,0x6b,0x2f6,0x462831,0x462831,0x462831,0x35,0x7b,0x23,0x23,0x462831,0x101ec7015,0x101ec9001,0x464,0x462831,0x2b]),(8,[u0,u26,u3,u2,u1,u7,u4],[0x686869,0x6a282d,0x6a282d,0x686869,0x686869,0x686869,0x1b0,0x686869,0x1ea703d,0x1ea703d,0x1b2865031,0x6a8839,0x6a8835,0x1b2865031,0x686869,0x686869,0x1ea703d,0x1b2865031,0x6a8835,0x6a8835,0x1016c702f,0x1ea703d,0x1ea703d,0x1b2865031,0x6ed016c7815,0x1ea703d,0x1ea703d,0x1b2865031,0x6a882b,0x26c9001,0x6e6026c9801,0x1b2865031,0x6a882b,0x1b2865031,0x1ea703d]),(8,[u25,u0,u26,u3,u2,u1,u5],[0x2ca839,0xb1,0x2ca835,0x2a8869,0x1016c7015,0x1016c7015,0x2ca82b,0x79,0x30e026c9801,0xb1,0x64831,0x64831,0x63,0x2a8869,0x63,0x1b2,0x2ca835,0x64831,0x2ca835,0x5d,0x30e026c9801,0x1ea703d]),(9,[u0,u26,u3,u2,u1,u5,u4],[0x26c9007,7,0x69,0x2d,0x69,0x2d,0x69,0x26c9007,0x69,0x69,0x69,0x1b4,0x69,0x1ec7009,0x7b,0x85,0x7b,0x26c9011,0x296,0x6b,0x2f8,0x6485b,0x1ea703d,0x7d,0x1ea703d,0x64831,0x64831,0x64831,0x64831,0x39,0x64831,0x2b,0x2b,0x2b,0x1ec900d,0x64831,0x35,0x35,0x31,0x64831,0x31,0x64831,0x69,0x69,0x69,0x37,0x69,0x16c700b,0x1ea703d,0x69,0x3d,0x1ea703d,0x64831,0x1ec900d,0x64831,0x64831,0xd,0x35,0xd,0x64831,0x1ec900d,0x35,0x35,0x35,0x35,0x5d,0x5d,0x5d,0x69,0x69,0x69,0x69,0x16c700b,0x1ea703d,0x69,0x1ea703d,0xc480d,0x64831,0x64831,0x64831,0x64831,0x1016c7015,0x1016c7015,0x1016c7015,0x26c3003,0x41c,0x26c9005,0x822c3013,0x450,0x1ea703d,0x26cb00f,0x1ea703d,0x64831,0x64831,0x2b,0x2b,0x2b,0x2b,0x26c9001,0x26c9001,0x26c9001,0x26c9001,0x468,0x1ea703d,0x26c9005,0x26c3003,0x64831,0x64831,0x2b,0x2b,0x64831,0x64831,0x46a,0x64831,0x64831,0x64831]),(9,[u0,u3,u2,u1,u7,u4,u14],[0x22,0x686869,0x1be,0x6a683d,0x6a683d,0x6a8831,0x6a8839,0x43,0x464,0x6a8823,0x6a8835,0x6c682f,0x6a683d,0x6a683d,0x6a8831,0x1b2ec7015,0x468,0x6a882b,0x6a882b,0x6a8815,0x6a882b,0x6a683d,0x6a683d,0x6a8831,0x6a882b,0x6c8801,0x1b16c9001,0x6a8831,0x6a882b,0x6a8813,0x6a8813,0x6a8831,0x6a683d,0x6a683d,0x6a8813,0x6a8831,0x6a882b]),(8,[u0,u50,u3,u2,u1,u5,u14],[0x1c0,0x24a87b,0xb1]),(8,[u0,u3,u2,u1,u51,u5,u14],[0x1c2,0xb1,0x660bb6c9801]),(9,[u25,u0,u3,u2,u1,u5,u14],[0x2ca839,0x470,0x6c6815,0x6c6815,0x2ca82b,0x7b,0xbb6c9001,0x472,0x31,0x31,0x2ca82b,0x3d,0x3d,0x2ca82b,0x63,0x1c4,0x2ca835,0x7b,0x46a,0x2ca82b,0x2ca82b,0x2ca82b,0xbb6c9001,0x6a683d,0x2ca82b]),(10,[u0,u3,u2,u1,u5,u4,u14],[0x6c8807,0x24,0x69,0x1c6,0x6c6809,0x7b,0x85,0x7b,0x6c8811,0x298,0x6b,0x2fa,0x5b,0x6a683d,0x7d,0x6a683d,0x31,0x31,0x31,0x31,0x39,0x31,0x460,0x2b,0x21,0x2b,0x466,0x2b,0x23,0x2b,0x6c880d,0x35,0x35,0x35,0x3a0,0x7b,0x69,0x69,0x6b,0x3e0,0x6c680b,0x6a683d,0x3fa,0x6a683d,0x31,0x31,0x31,0x31,0x6c6815,0x6c6815,0x46c,0x2b,0x2b,0x2b,0x15,0x2b,0x15,0x6c6815,0x6c2803,0x41e,0x6c8805,0x2c2813,0x452,0x6a683d,0x6ca80f,0x6a683d,0x31,0x31,0x31,0x2b,0x2b,0x2b,0x2b,0x31,0x2b,0x2b,0x6c8801,0x6c8801,0x6c8801,0x6c8801,0x46e,0x6a683d,0x6c8805,0x6c2803,0x31,0x31,0x2b,0x2b,3,0x2b,3,0x6c2803,0x13,0x2b,0x13,0x2c2813,0x31,0x31,0x474,0x31,0x31,0x31,0xf,0x2b,0xf,0x6ca80f,0x3d,0x2b,0x2b,0x2b,0x31,0x2b,0x2b]),(9,[u0,u3,u2,u1,u7,u4,u15],[0x1c8,0x6a8885,0x6a883d,0x6a883d,0x6a883d,0x6a883d,0x1baea9013,0x6a883d,0x6a882b,0x91,0x2a2833,0x6a8813,0x6a8813,0x1b96a3001,0x2a2833,0x2a2833]),(10,[u0,u3,u2,u1,u7,u4],[0x6a2807,0x26,0x64,0x1ca,0x6a8809,0x53,0x21a,0x24a,0x6a2811,0x29a,0x41,0x2fc,0x3d,0x3d,0x3d,0x3d,0x6a8831,0x43,0x6a8831,0x33e,0x6a280d,0x34e,0x372,0x2f,0x41,0x3c4,0x41,0x3e2,0x3d,0x3d,0x3d,0x3d,0x6a8831,0x40a,0x6a8831,0x6a8815,0x6a8803,0x420,0x6a2805,0x6a8813,0x3d,0x3d,0x3d,0x6a8813,0x6a8831,0x45c,0x6a8831,0x46e,1,0x6a2801,0x6a2801,0x6a2805,0x6a8803,0x6a8831,0x478,0x6a8831,0x3d,0x6a8831,0x3d]),(9,[0xaaaaaaaaaa00aa00,u0,u3,u2,u1,u5,u4],[7,0x27,3,0x65]),(9,[u63,u0,u3,u2,u1,u5,u4],[0x85,0x1cc,0x85,0x48285b,0x1016a903d,0x7d,0x1016a903d,0x1026c300d,0x374,0x1016a903d,0x1016a903d,0x4c482b])]
def tr126_23 : BTree (Nat × List Nat) := insertBatch 550 tr126_22 b126_22
def b126_23 : List (Nat × List Nat × List Nat) := [(9,[u0,0xcccccccccc00cc00,u3,u2,u1,u5,u4],[0x2d,0x69]),(8,[u0,u3,u2,u81,u1,u5,u4],[0x1d0,0x61]),(8,[u0,u3,u2,0xfcfcfcfcfcccfccc,u1,u5,u4],[0x61,0x61,0x91,0x91,0x181887031,0x6f,0x181887031,0x181887031,0x1824c302b,0x1824c302b,0x181887031,0x6f,0x60a02ec3801,0x91,0x608026a983d]),(9,[u0,u3,u64,u2,u1,u5,u4],[0x33,0x1d2,0x85,0x482,0x91,0x91,0xd,0x91,0x91,0x484,0x91,0x26a903d,0x86831,0x40c,0x86831,3,0xc2803,0x86831,0x86831,0x4c282b,0x4c282b,0x2ec3001,0x91,0x26a903d]),(10,[u0,u3,u2,u1,u5,u4,u15],[0x33,0x33,0x1d4,0x6c8809,0x85,0x24e,0x29c,0x2fe,0x5b,0x6a883d,0x7d,0x6a883d,0x31,0x340,0x47c,0x29,0x47e,0x33,0x6c280d,0x5d,0x376,0x3a4,0x3c6,0x3e4,0x6c880b,0x6a883d,0x8f,0x6a883d,0x31,0x40e,0x480,0x33,0x15,0x15,3,0x6c8813,0x8f,0x6a883d,0x31,0x31,0x2b,0x2b,0x486,0x33,0x33,0x33,0x13,0x33,0x13,0x6c8813,0x6c2801,0x6c2801,0x478,0x6a883d,3,0x31,5,0x31,0x31,0x31,0x3f,0x33,0x33,0x3d,0x33,0x33,3,3]),(9,[0xaaaaaaaa0000aaaa,u0,u3,u2,u1,u5,u4],[7,0x27,0x29,0x27,0x2a83d]),(8,[u82,u0,u3,u2,u1,u5,u4],[0x1d6]),(9,[u0,u50,u3,u2,u1,u5,u4],[0x1d8,0x250,0x1982cb011,0x24a84d,0x48c,0x8d,0x62a85d,0xa1,0x24a84d,0x470,0x22a83d]),(8,[u0,u3,u2,0xfcfcfcfcccccfcfc,u1,u5,u4],[0x6a687b]),(9,[u0,u3,u83,u2,u1,u5,u4],[0x1da,0xd,0x490,0x3d,0x7b]),(9,[u0,u3,u2,u1,u51,u5,u4],[0x33,0x1dc,0x71,0x8d,0x37,0x68a831,0x410,0x472,0x1902cb001,0x1902cb001,0x6a8831,0x68a831,0x2f,0x68a831,0x2f,0x68a831]),(10,[u25,u0,u3,u2,u1,u5,u4],[0x17,0x3b,0x48a,0x48e,0xb,0x15,0xb,0x15,0x44a,0xf,0x492,0x9d,0xf,0x9d,1,0x2ca801,1,0x2ca801,0x494,0x9d,0x31,0x31,0x3d,0x31,0x66,0x1de,0x85,0x252,0x2ca811,0x29e,0x4d,0x304,0x2ca80d,0x5d,0x378,0x3a6,0x4d,0x87,0x31,0x412,0x3d,0x3d,0x31,0x31,0x474,0x31,0x2ca801,0x2ca801,0x3d,0x3d,0x2ca803,0x31,0x31,0x3d]),(11,[u0,u3,u2,u1,u5,u4],[7,0x28,0x68,0x1e0,9,0x1e6,0x21c,0x254,0x11,0x2a0,0x2be,0x306,0x30c,0x3d,0x324,0x3d,0x31,0x32a,0x31,0x344,0xd,0x350,0x37a,0x3a8,0x3b0,0x3c8,0x3d0,0x3e8,0xb,0x3d,0x3fc,0x3d,0x31,0x414,0x31,0x15,3,0x422,5,0x13,0x454,0x3d,0xf,0x3d,0x31,0x45e,0x31,0x476,1,1,1,1,0x47a,0x3d,5,3,0x31,0x488,0x31,0x496,0x31,0x3d])]
def tr126_24 : BTree (Nat × List Nat) := insertBatch 575 tr126_23 b126_23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_0 : checkBatch ctx126 0 tr126_0 b126_0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_1 : checkBatch ctx126 25 tr126_1 b126_1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_2 : checkBatch ctx126 50 tr126_2 b126_2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_3 : checkBatch ctx126 75 tr126_3 b126_3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_4 : checkBatch ctx126 100 tr126_4 b126_4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_5 : checkBatch ctx126 125 tr126_5 b126_5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_6 : checkBatch ctx126 150 tr126_6 b126_6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_7 : checkBatch ctx126 175 tr126_7 b126_7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_8 : checkBatch ctx126 200 tr126_8 b126_8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_9 : checkBatch ctx126 225 tr126_9 b126_9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_10 : checkBatch ctx126 250 tr126_10 b126_10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_11 : checkBatch ctx126 275 tr126_11 b126_11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_12 : checkBatch ctx126 300 tr126_12 b126_12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_13 : checkBatch ctx126 325 tr126_13 b126_13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_14 : checkBatch ctx126 350 tr126_14 b126_14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_15 : checkBatch ctx126 375 tr126_15 b126_15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_16 : checkBatch ctx126 400 tr126_16 b126_16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_17 : checkBatch ctx126 425 tr126_17 b126_17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_18 : checkBatch ctx126 450 tr126_18 b126_18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_19 : checkBatch ctx126 475 tr126_19 b126_19 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_20 : checkBatch ctx126 500 tr126_20 b126_20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_21 : checkBatch ctx126 525 tr126_21 b126_21 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_22 : checkBatch ctx126 550 tr126_22 b126_22 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cb126_23 : checkBatch ctx126 575 tr126_23 b126_23 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem croot126 : checkTopoRoot r126 ctx126 tr126_24 [0x498] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v0 : RestValid r0 := packD_raw r0 8 [] [0] restValid_nil (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL hAllFacts)))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v1 : RestValid r1 := packD_raw r1 0 [] [0] restValid_nil (bAndL (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v2 : RestValid r2 := packD_raw r2 0 [] [0] restValid_nil (bAndR (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v3 : RestValid r3 := packD_raw r3 0 [] [0] restValid_nil (bAndL (bAndL (bAndR (bAndL (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v4 : RestValid r4 := packD_raw r4 16 [] [0,0] restValid_nil (bAndR (bAndL (bAndR (bAndL (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v5 : RestValid r5 := packD_raw r5 16 [] [0,0] restValid_nil (bAndL (bAndR (bAndR (bAndL (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v6 : RestValid r6 := packD_raw r6 2 [] [0,0,0] restValid_nil (bAndR (bAndR (bAndR (bAndL (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v7 : RestValid r7 := packD_raw r7 18 [] [0] restValid_nil (bAndL (bAndL (bAndL (bAndR (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v8 : RestValid r8 := packD_raw r8 0 [] [0] restValid_nil (bAndR (bAndL (bAndL (bAndR (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v9 : RestValid r9 := packD_raw r9 4 [] [0] restValid_nil (bAndL (bAndR (bAndL (bAndR (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v10 : RestValid r10 := packD_raw r10 32 [] [0] restValid_nil (bAndR (bAndR (bAndL (bAndR (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v11 : RestValid r11 := packD_raw r11 2 [] [0] restValid_nil (bAndL (bAndL (bAndR (bAndR (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v12 : RestValid r12 := packD_raw r12 16 [] [0] restValid_nil (bAndR (bAndL (bAndR (bAndR (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v13 : RestValid r13 := packD_raw r13 16 [] [0,0] restValid_nil (bAndL (bAndR (bAndR (bAndR (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v14 : RestValid r14 := packD_raw r14 16 [] [0] restValid_nil (bAndR (bAndR (bAndR (bAndR (bAndL (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v15 : RestValid r15 := packD_raw r15 17 [] [0] restValid_nil (bAndL (bAndL (bAndL (bAndL (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v16 : RestValid r16 := packD_raw r16 4 [] [0] restValid_nil (bAndR (bAndL (bAndL (bAndL (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v17 : RestValid r17 := packD_raw r17 20 [] [0] restValid_nil (bAndL (bAndR (bAndL (bAndL (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v18 : RestValid r18 := packD_raw r18 16 [] [0] restValid_nil (bAndR (bAndR (bAndL (bAndL (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v19 : RestValid r19 := packD_raw r19 20 [] [0] restValid_nil (bAndL (bAndL (bAndR (bAndL (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v20 : RestValid r20 := packD_raw r20 49 [] [0,0,0] restValid_nil (bAndR (bAndL (bAndR (bAndL (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v21 : RestValid r21 := packD_raw r21 4 [] [0,0] restValid_nil (bAndL (bAndR (bAndR (bAndL (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v22 : RestValid r22 := packD_raw r22 4 [] [0,0] restValid_nil (bAndR (bAndR (bAndR (bAndL (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v23 : RestValid r23 := packD_raw r23 4 [] [0,0] restValid_nil (bAndL (bAndL (bAndL (bAndR (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v24 : RestValid r24 := packD_raw r24 16 [] [0,0,0] restValid_nil (bAndR (bAndL (bAndL (bAndR (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v25 : RestValid r25 := packD_raw r25 16 [] [0,0,0] restValid_nil (bAndL (bAndR (bAndL (bAndR (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v26 : RestValid r26 := packD_raw r26 16 [] [0,0,0,0,0,2,0] restValid_nil (bAndR (bAndR (bAndL (bAndR (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v27 : RestValid r27 := packD_raw r27 16 [] [0,0,0] restValid_nil (bAndL (bAndL (bAndR (bAndR (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v28 : RestValid r28 := packD_raw r28 8 [] [0] restValid_nil (bAndR (bAndL (bAndR (bAndR (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v29 : RestValid r29 := packD_raw r29 1 [] [0,0,0] restValid_nil (bAndL (bAndR (bAndR (bAndR (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v30 : RestValid r30 := packD_raw r30 8 [] [0,0,0,0,0,0,0,6,0,0,0,8,0,0] restValid_nil (bAndR (bAndR (bAndR (bAndR (bAndR (bAndL (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v31 : RestValid r31 := packD_raw r31 1 [] [0,0,0] restValid_nil (bAndL (bAndL (bAndL (bAndL (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v32 : RestValid r32 := packD_raw r32 0 [r6] [0,0,0,0x224801,0x224801,0x224801,0x224801,0x224801,0,0x24801,0x24801,0x24801,0,0,1,1,1,1] (restValid_cons v6 restValid_nil) (bAndR (bAndL (bAndL (bAndL (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v33 : RestValid r33 := packD_raw r33 0 [] [0,0,0,0,0,0,0,4,8,0] restValid_nil (bAndL (bAndR (bAndL (bAndL (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v34 : RestValid r34 := packD_raw r34 0 [] [0,0,0,0,0,0,0,6,0,0,0,0,0xa,0,0xe,0,0,2,0] restValid_nil (bAndR (bAndR (bAndL (bAndL (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v35 : RestValid r35 := packD_raw r35 0 [r1] [0,0,0,1,0,1,0,1,0] (restValid_cons v1 restValid_nil) (bAndL (bAndL (bAndR (bAndL (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v36 : RestValid r36 := packD_raw r36 0 [r3,r9,r10] [0,1,5,1,3,1,5,1,5,3,3,0,0,0] (restValid_cons v3 (restValid_cons v9 (restValid_cons v10 restValid_nil))) (bAndR (bAndL (bAndR (bAndL (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v37 : RestValid r37 := packD_raw r37 0 [r11,r6] [0,3,3,1,1] (restValid_cons v11 (restValid_cons v6 restValid_nil)) (bAndL (bAndR (bAndR (bAndL (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v38 : RestValid r38 := packD_raw r38 0 [r12,r28] [0,0,0,0,3,1] (restValid_cons v12 (restValid_cons v28 restValid_nil)) (bAndR (bAndR (bAndR (bAndL (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v39 : RestValid r39 := packD_raw r39 8 [r28] [0,1,1,1,1] (restValid_cons v28 restValid_nil) (bAndL (bAndL (bAndL (bAndR (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v40 : RestValid r40 := packD_raw r40 8 [] [0,0,0,0,0,0,0,0,0,8,0xa,0,0,0,4,0x10,0,8,0x12] restValid_nil (bAndR (bAndL (bAndL (bAndR (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v41 : RestValid r41 := packD_raw r41 0 [r14] [0,0,0,0,1,1,1,0,1,0,4,0,0,0] (restValid_cons v14 restValid_nil) (bAndL (bAndR (bAndL (bAndR (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v42 : RestValid r42 := packD_raw r42 8 [] [0,0,0,0,0,0,0,0,0,0,2,6,0xe,0] restValid_nil (bAndR (bAndR (bAndL (bAndR (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v43 : RestValid r43 := packD_raw r43 1 [] [0,0,0] restValid_nil (bAndL (bAndL (bAndR (bAndR (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v44 : RestValid r44 := packD_raw r44 1 [] [0,0,0,0] restValid_nil (bAndR (bAndL (bAndR (bAndR (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v45 : RestValid r45 := packD_raw r45 4 [] [0,0] restValid_nil (bAndL (bAndR (bAndR (bAndR (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v46 : RestValid r46 := packD_raw r46 32 [r10] [0,1,1] (restValid_cons v10 restValid_nil) (bAndR (bAndR (bAndR (bAndR (bAndL (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v47 : RestValid r47 := packD_raw r47 32 [] [0,0,0] restValid_nil (bAndL (bAndL (bAndL (bAndL (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v48 : RestValid r48 := packD_raw r48 0 [r3,r16,r0] [0,1,0,1,0,5,1,3,0,0,1,1,5,3,3] (restValid_cons v3 (restValid_cons v16 (restValid_cons v0 restValid_nil))) (bAndR (bAndL (bAndL (bAndL (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v49 : RestValid r49 := packD_raw r49 0 [r11,r12,r1] [0,1,1,0,0,0,0,1,1,5,1,1,0,0,1] (restValid_cons v11 (restValid_cons v12 (restValid_cons v1 restValid_nil))) (bAndL (bAndR (bAndL (bAndL (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v50 : RestValid r50 := packD_raw r50 2 [r10] [0,1,0,0,0,1,1,0,4] (restValid_cons v10 restValid_nil) (bAndR (bAndR (bAndL (bAndL (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v51 : RestValid r51 := packD_raw r51 4 [r9,r10,r16,r17] [0,7,3,0,3,5,3,3,1,1,7,1,1] (restValid_cons v9 (restValid_cons v10 (restValid_cons v16 (restValid_cons v17 restValid_nil)))) (bAndL (bAndL (bAndR (bAndL (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v52 : RestValid r52 := packD_raw r52 32 [r10] [0,1,1] (restValid_cons v10 restValid_nil) (bAndR (bAndL (bAndR (bAndL (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v53 : RestValid r53 := packD_raw r53 0 [] [0,0,0,0,0,0] restValid_nil (bAndL (bAndR (bAndR (bAndL (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v54 : RestValid r54 := packD_raw r54 4 [r19] [0,0,0,0,0,1,0,1] (restValid_cons v19 restValid_nil) (bAndR (bAndR (bAndR (bAndL (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v55 : RestValid r55 := packD_raw r55 2 [r11,r18,r6] [0,5,5,1,1,0,3,3] (restValid_cons v11 (restValid_cons v18 (restValid_cons v6 restValid_nil))) (bAndL (bAndL (bAndL (bAndR (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v56 : RestValid r56 := packD_raw r56 32 [r10] [0,1,1] (restValid_cons v10 restValid_nil) (bAndR (bAndL (bAndL (bAndR (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v57 : RestValid r57 := packD_raw r57 32 [] [0,0,0,0,0,4] restValid_nil (bAndL (bAndR (bAndL (bAndR (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v58 : RestValid r58 := packD_raw r58 32 [] [0,0,0,0,0,0,0,0,2] restValid_nil (bAndR (bAndR (bAndL (bAndR (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v59 : RestValid r59 := packD_raw r59 20 [] [0,0,0,0,0] restValid_nil (bAndL (bAndL (bAndR (bAndR (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v60 : RestValid r60 := packD_raw r60 18 [r7] [0,1,1,1,1,1,0,0,0] (restValid_cons v7 restValid_nil) (bAndR (bAndL (bAndR (bAndR (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v61 : RestValid r61 := packD_raw r61 16 [r18] [0,1,1,1,1] (restValid_cons v18 restValid_nil) (bAndL (bAndR (bAndR (bAndR (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v62 : RestValid r62 := packD_raw r62 17 [r20] [0,1,0,0x268801,0,0,0,0,0,6,0,0,6,0,2,8,0xc] (restValid_cons v20 restValid_nil) (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndL hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v63 : RestValid r63 := packD_raw r63 20 [r19] [0,1,0,0,1,1,1,1] (restValid_cons v19 restValid_nil) (bAndL (bAndL (bAndL (bAndL (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v64 : RestValid r64 := packD_raw r64 18 [r20] [0,0,1,0,1,0,0,0,0,6,0,0,6,0,2,8,0xc] (restValid_cons v20 restValid_nil) (bAndR (bAndL (bAndL (bAndL (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v65 : RestValid r65 := packD_raw r65 0 [r21,r3] [0,1,1] (restValid_cons v21 (restValid_cons v3 restValid_nil)) (bAndL (bAndR (bAndL (bAndL (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v66 : RestValid r66 := packD_raw r66 0 [r2,r6] [0,0,0,1,0,0,0,0,0,3,0,4,0,0,0,1,6,0x224803,0x10,0,8,0x24803,0x12] (restValid_cons v2 (restValid_cons v6 restValid_nil)) (bAndR (bAndR (bAndL (bAndL (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v67 : RestValid r67 := packD_raw r67 0 [r23,r3] [0,1,1,0] (restValid_cons v23 (restValid_cons v3 restValid_nil)) (bAndL (bAndL (bAndR (bAndL (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v68 : RestValid r68 := packD_raw r68 0 [r21,r23,r3,r0] [0,1,0,0,7,7,7,7,1,1,5,0,5,0,0,0,5,0,7,0,7,0,0,0,5,1,1,1,3,3,0,0,0,0,0,0x646801,7,0x646801,0x646801,5,0xe,0x646801,5] (restValid_cons v21 (restValid_cons v23 (restValid_cons v3 (restValid_cons v0 restValid_nil)))) (bAndR (bAndL (bAndR (bAndL (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v69 : RestValid r69 := packD_raw r69 4 [r22] [0,0,0,1,0,2,0x642801,0x642801,0x642801,1,1,1] (restValid_cons v22 restValid_nil) (bAndL (bAndR (bAndR (bAndL (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v70 : RestValid r70 := packD_raw r70 2 [r10] [0,0,0,1,1] (restValid_cons v10 restValid_nil) (bAndR (bAndR (bAndR (bAndL (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v71 : RestValid r71 := packD_raw r71 2 [r9] [0,0,1,0,1] (restValid_cons v9 restValid_nil) (bAndL (bAndL (bAndL (bAndR (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v72 : RestValid r72 := packD_raw r72 0 [r25] [0,0,0,0,0,0,0,1,1,1,1,1,1,0,0x624801,6,0xa,0x624801,0x624801] (restValid_cons v25 restValid_nil) (bAndR (bAndL (bAndL (bAndR (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v73 : RestValid r73 := packD_raw r73 8 [r28,r13] [0,3,3,1,3,0,0,0,0,0,0,1,0,3,0,0x624803,0,1,1,0,1,0x624803,0xe,1] (restValid_cons v28 (restValid_cons v13 restValid_nil)) (bAndL (bAndR (bAndL (bAndR (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v74 : RestValid r74 := packD_raw r74 0 [r26,r12,r1] [0,1,1,1,1,0,0x624801] (restValid_cons v26 (restValid_cons v12 (restValid_cons v1 restValid_nil))) (bAndR (bAndR (bAndL (bAndR (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v75 : RestValid r75 := packD_raw r75 4 [] [0,0,0] restValid_nil (bAndL (bAndL (bAndR (bAndR (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v76 : RestValid r76 := packD_raw r76 0 [r11,r12,r1] [0,0,0,5,0,1,0,1,1,0,1,1,0,0,5] (restValid_cons v11 (restValid_cons v12 (restValid_cons v1 restValid_nil))) (bAndR (bAndL (bAndR (bAndR (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v77 : RestValid r77 := packD_raw r77 0 [r27,r12,r1] [0,1,1,1,1,0,0x624801] (restValid_cons v27 (restValid_cons v12 (restValid_cons v1 restValid_nil))) (bAndL (bAndR (bAndR (bAndR (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v78 : RestValid r78 := packD_raw r78 16 [r25,r12,r14] [0,0,0,0,1,1,0,0x642801,0x642801,0x642801,1,1,1,1] (restValid_cons v25 (restValid_cons v12 (restValid_cons v14 restValid_nil))) (bAndR (bAndR (bAndR (bAndR (bAndL (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v79 : RestValid r79 := packD_raw r79 16 [r27,r26,r15,r17,r4] [0,1,1,1,9,7,9,1,1,0,7,7,1,0,5,7,0,9,0,0x624809,3,3,3,0,0x642803,0x642803,0x642801,0x642801,7,0x624809,0x642801,7,7,6,0,0x642801,0x642801,0x642801,7,0x642803,0x642803] (restValid_cons v27 (restValid_cons v26 (restValid_cons v15 (restValid_cons v17 (restValid_cons v4 restValid_nil))))) (bAndL (bAndL (bAndL (bAndL (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v80 : RestValid r80 := packD_raw r80 16 [r17,r5] [0,3,3,1,3,0,0,0,0,0,0,1,0,3,0,0x624803,0,1,1,0,1,0x624803,0xe,1] (restValid_cons v17 (restValid_cons v5 restValid_nil)) (bAndR (bAndL (bAndL (bAndL (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v81 : RestValid r81 := packD_raw r81 16 [r18,r13] [0,3,3,1,3,0,0,0,0,0,0,1,0,3,0,0x624803,0,1,1,0,1,0x624803,0xe,1] (restValid_cons v18 (restValid_cons v13 restValid_nil)) (bAndL (bAndR (bAndL (bAndL (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v82 : RestValid r82 := packD_raw r82 16 [r26,r17,r18] [0,0,0x228801,0,0x191a29001,5,5,0,5,0,5,5,5,1,0,5,3,5,3,3,0,0,5,0,0,0,0x624801,0x624801,0x624801,3,3,0xc,0,0x624801,0x624801,5,5,5,0x10,0,2,5,6,5,0x624801,0x624801,5,3] (restValid_cons v26 (restValid_cons v17 (restValid_cons v18 restValid_nil))) (bAndR (bAndR (bAndL (bAndL (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v83 : RestValid r83 := packD_raw r83 2 [r9] [0,0,1,0,0,0,0,4] (restValid_cons v9 restValid_nil) (bAndL (bAndL (bAndR (bAndL (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v84 : RestValid r84 := packD_raw r84 4 [r9] [0,0,0,1,1,0,0,1,2,1,1,1] (restValid_cons v9 restValid_nil) (bAndR (bAndL (bAndR (bAndL (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v85 : RestValid r85 := packD_raw r85 3 [r10] [0,1,1,0,1,1,0,1,1,1,0,1,1,0,1,0,0,0,0,0,1,1,1,1,0,8,0,0,0,0xa,0,0xc,0xe,0,0,0x10,1,1,0,1,1,0,1] (restValid_cons v10 restValid_nil) (bAndL (bAndR (bAndR (bAndL (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v86 : RestValid r86 := packD_raw r86 0 [r65,r67,r69,r68,r32,r21,r23,r24,r31,r3] [0,1,0,0xf,0xf,0xf,0xf,0x68a807,0,0,0,0x191e8b007,2,0xf,0xf,0,0,0,5,5,0xf,9,0,0,0,7,0,0x246807,7,0x11,0xd,0x268801,4,0x246809,0x12,0x246807,0x246803,0,2,7,7,0,0xd,0x11,0xb,3,0,0,0x64680b,0x11,6,0x646805,0x624807,0x16,0x64680b] (restValid_cons v65 (restValid_cons v67 (restValid_cons v69 (restValid_cons v68 (restValid_cons v32 (restValid_cons v21 (restValid_cons v23 (restValid_cons v24 (restValid_cons v31 (restValid_cons v3 restValid_nil)))))))))) (bAndR (bAndR (bAndR (bAndL (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v87 : RestValid r87 := packD_raw r87 0 [r37,r32,r12] [0,3,3,3,3,0,1,3,1,1,0,0x228801,0x228801,0x228801,0x228801,0x228801,0,0x628801,0x628801,5,0x628801,0x628801,0x628801,1,1,0,0,0,0,0,0,0x446803,0x446803,0x446803,0xe,0,0,5,0x646803,0x646803,0x646803,5,5,1,1,1,1,1,5,5,1,1,1,1,1,1,1] (restValid_cons v37 (restValid_cons v32 (restValid_cons v12 restValid_nil))) (bAndL (bAndL (bAndL (bAndR (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v88 : RestValid r88 := packD_raw r88 4 [r42,r21,r9] [0,1,0,0,0,5,0,0,2,3,0,0x624801,8,0x646803,3] (restValid_cons v42 (restValid_cons v21 (restValid_cons v9 restValid_nil))) (bAndR (bAndL (bAndL (bAndR (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v89 : RestValid r89 := packD_raw r89 2 [r27,r11,r14,r15] [0,0,0,0,0,1,1,1,3,7,5,1,1,0,0,0,3,0,1,1,1] (restValid_cons v27 (restValid_cons v11 (restValid_cons v14 (restValid_cons v15 restValid_nil)))) (bAndL (bAndR (bAndL (bAndR (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v90 : RestValid r90 := packD_raw r90 4 [r52,r51,r9,r10,r16,r17] [0,0,0x8a803,0x8a803,1,0,0,0x26a803,0x26a803,0x26a803,0x26a803,1,1,0,4,0,0,0x24a803,0,0,8,0x24a803,0x24a803,0x24a803,9,0x24a803,1,1,1,0,0,0x22a803,0x22a803,0,1,1,3,1,0,0xc,0x268803,0x268803,0x268803,0,0xe,0x668803,0x668803,0x668803,0x668803,0,9,0,4,3,3,5,5,3,3,3,0,5,0x626801,9,3,3] (restValid_cons v52 (restValid_cons v51 (restValid_cons v9 (restValid_cons v10 (restValid_cons v16 (restValid_cons v17 restValid_nil)))))) (bAndR (bAndR (bAndL (bAndR (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v91 : RestValid r91 := packD_raw r91 0 [r53] [0,0,0x646801,0,0,1,1,1] (restValid_cons v53 restValid_nil) (bAndL (bAndL (bAndR (bAndR (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v92 : RestValid r92 := packD_raw r92 2 [r55,r11,r18,r19] [0,3,0,0,0,0,2,3,0,0x668801,0x668801,0x668801,5,0,1,3,7,3,5,1,1,1,1,0,0,3,0,3,5,1,1] (restValid_cons v55 (restValid_cons v11 (restValid_cons v18 (restValid_cons v19 restValid_nil)))) (bAndR (bAndL (bAndR (bAndR (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v93 : RestValid r93 := packD_raw r93 2 [r23,r9] [0,1,1,1,1,0,0,1,1,0,0,0,0,0x624801,0x624801] (restValid_cons v23 (restValid_cons v9 restValid_nil)) (bAndL (bAndR (bAndR (bAndR (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v94 : RestValid r94 := packD_raw r94 16 [r80,r81,r82,r61,r63,r60,r62,r64,r24,r25,r27,r26,r15,r17,r18,r19] [0,0x11,0x11,0x13,0,0,0,0,0,0,2,0,0,2,4,8,0x11,0xf,7,0xd,0x68a80b,0x19,0,0xc,0x11,0x11,0,1,0xf,3,0,0x46a80b,0,0,0x1b,0xb,0x66a80b,0x1b,0x11,0x11,0,5,0,0x624811,0x1b,0xf,0x11,0x11,0x15,0,0x11,0,0x624811,0x624811,0,0x13,0x13,0,1,0,3,0xd,0x19,0,9,0x13,0x13,0x11,0,0x13,0,0x624807,0x642813,0,0x13,0x13,7,0xd,1,1,1,0xb,3,3,3,0,0x13,0x19,9,0x19,0x626803,3,0xb,0x19,0x19,0x242809,0x626803,0x626805,0,0x642801,0x642813,0,0x642813,0x646809,5,5,5,0,0x624811,0,0x24280f,0x624811,0x24280f,0x642813,0x1d,0x642813,0x42480d,0,0,0x624811,0,0x642813,0x1d,0x624803,0x642801,0xb,0,0x24280b,0,0,0x24280b,0xb,0x24280b,0x624805,5,0x624805,0x624805,5,0x624805,0x624811,0x624811,0x642813,0x10,0x624811,0x624811,0x16,0x1b,0x624811,0x624811,0x624811,0x624811,0x1b,0x24280f,0x624811,0x624811,0x624815,0x624815,0x20,0x22,0x642813,0x642813,0x28,0x646809,0x642813,0x642813,0x624811,0x624811,0x2c,0x2e,0x642813,0x642813,0x642813,0x642813,0x624807,0x42480d,0x642801,0x642801,0x642801,0x642801,0x24280b,0x24280b,0x624803,0x624803,0x624803,0x624803,0x32,0x34,0x624805,0x624805,0x624805,0x624805,0x624805,0x624805,0x624805] (restValid_cons v80 (restValid_cons v81 (restValid_cons v82 (restValid_cons v61 (restValid_cons v63 (restValid_cons v60 (restValid_cons v62 (restValid_cons v64 (restValid_cons v24 (restValid_cons v25 (restValid_cons v27 (restValid_cons v26 (restValid_cons v15 (restValid_cons v17 (restValid_cons v18 (restValid_cons v19 restValid_nil)))))))))))))))) (bAndR (bAndR (bAndR (bAndR (bAndR (bAndL (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v95 : RestValid r95 := packD_raw r95 1 [] [0,0,0,0,0,2,0,4,0,2,0,6,0xa,0,0] restValid_nil (bAndL (bAndL (bAndL (bAndL (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v96 : RestValid r96 := packD_raw r96 0 [r10] [0,1,1,1,1,0,0,1,1,1] (restValid_cons v10 restValid_nil) (bAndR (bAndL (bAndL (bAndL (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v97 : RestValid r97 := packD_raw r97 0 [r73,r38,r12] [0,3,1,3,3] (restValid_cons v73 (restValid_cons v38 (restValid_cons v12 restValid_nil))) (bAndL (bAndR (bAndL (bAndL (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v98 : RestValid r98 := packD_raw r98 0 [r36,r41,r2,r3,r9,r10,r14] [0,5,5,5,5,5,5,0xb,9,5,5,0xb,0xb,1,1,1,1,3,3,3,3,3,3,0,5,9,0x68801,0x68801,0,5,0,0x68801,0x190069003,0x190069003,0x190069003,5,0x68801,5,0x68803,0x68803,0x68803,0,0x68801,0x68801,0x68803,5,5,0,0xd,0xd,5,5,0x468801,0x468801,0x468803,0x468803,0x468803,0x468803,0x468803,0x468803,0,0x468801,0x468803,0x468803,0x468801,0x468803,0xd,9,5,5,0xd,0xd,1,1,1,1,1,1,0,0x628801,1,0xd,0xd,0,0x628801,3,3,0,5,0xb,0x46803,0x46803,0,0,0x246803,0x246803,9,9,1,1,1,1,3,3,3,3,0,0,0,1,1,0x224803,0x224803,0x224803,0x224803,6,0xa,0xe,0x224803,1,1,3,3,3,3,1,1,1,1,3,1] (restValid_cons v36 (restValid_cons v41 (restValid_cons v2 (restValid_cons v3 (restValid_cons v9 (restValid_cons v10 (restValid_cons v14 restValid_nil))))))) (bAndR (bAndR (bAndL (bAndL (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v99 : RestValid r99 := packD_raw r99 0 [r38,r12,r1] [0,0,1,1,1,0,5,1,0,0x628801,0x628801,0x628801,1,1,1,1,1] (restValid_cons v38 (restValid_cons v12 (restValid_cons v1 restValid_nil))) (bAndL (bAndL (bAndR (bAndL (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v100 : RestValid r100 := packD_raw r100 1 [r46,r44,r10] [0,0,5,0,1,0,5,5,0,0,0,0,0x686801,0,0x1a004b003,5,5,5,0,5,0,5,0,0xc,0x4a803,5,5,1,1,1,0,5,1,3,1,0,0x14,0,3,5,0,0,0x668801,0x668801,5,0,0,0,0x646801,2,0x646801,5,0x646801,0x424803,0x646801,0x1a,0x424803,0,0x12,5,5,3,3,3,3] (restValid_cons v46 (restValid_cons v44 (restValid_cons v10 restValid_nil))) (bAndR (bAndL (bAndR (bAndL (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v101 : RestValid r101 := packD_raw r101 2 [r46,r10] [0,0,1,0,0x668801,3] (restValid_cons v46 (restValid_cons v10 restValid_nil)) (bAndL (bAndR (bAndR (bAndL (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v102 : RestValid r102 := packD_raw r102 1 [r43,r22,r9,r15] [0,1,1,3,3,1,1,3,3,7,7,5,0,5,7,1,1,1,1,0,5,1,0,3,3,3,5,0,0x242801,0x242801,0,0x120243001,0x120243001,0,0x624803,0x242801,0x242801,0x242801,0x242801,0x624803,0x624803,0x242801,0x242801,0x242801,0x242801,0x242801,5,0,5] (restValid_cons v43 (restValid_cons v22 (restValid_cons v9 (restValid_cons v15 restValid_nil)))) (bAndR (bAndR (bAndR (bAndL (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v103 : RestValid r103 := packD_raw r103 0 [r48,r24,r3,r16,r18] [0,1,1,3,0,0,0,3,0,0,3,0,0,3,0x62a801,0x62a801,0x62a801,0x62a801,0,2,0x624803,6,0x624803,0xa,0x624803,0x62a801,9,0x62a801,3,0,0x268801,8,0,6,0x268801,3,0,0x48801,0xc,7,0,0xa,7,0x48801,3,1,1,1,1,9,0,0,1,1,7,7,1,1,1,0,9,0,7,7,1,1,0xe,0x624803,9,0x12,0x624803,0x16,0x624803,9,0x1a,7,7,1] (restValid_cons v48 (restValid_cons v24 (restValid_cons v3 (restValid_cons v16 (restValid_cons v18 restValid_nil))))) (bAndL (bAndL (bAndL (bAndR (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v104 : RestValid r104 := packD_raw r104 8 [r56,r10] [0,1,1,1,0,0,0,3,0,3,1,0,0,0x624801,0,0,1,0,3,0,0,3,0,0x646801,0,0x624801,3,0,0x624801,0xc,0,0,0x624801,0x624801,0x624801,0x624801,6,3,0x624801,0xa,0xe,0x624801,3,0x14] (restValid_cons v56 (restValid_cons v10 restValid_nil)) (bAndR (bAndL (bAndL (bAndR (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v105 : RestValid r105 := packD_raw r105 2 [r60,r7] [0,0,0,0,0,0,0,4,0,0,0,0,2,6,0,0,4,0,0x14,0,8,1,1,1,1,1,1,1,1,0,0xa,0xe,0x16] (restValid_cons v60 (restValid_cons v7 restValid_nil)) (bAndL (bAndR (bAndL (bAndR (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v106 : RestValid r106 := packD_raw r106 0 [r71,r72,r36,r25,r3,r9,r10] [0,0,0,0x19008b005,0x8a805,7,0,0,0xd,0,0x19048b005,0x48a805,0,0,9,0x6a805,0x6a801,0,5,9,0x26a801,0,0,0,0x46a805,0xd,0x46a805,0x46a801,0,5,0xb,0x66a801,0,5,9,0x24a805,0,5,0xd,0x64a805,0xd,5,0,5,5,9,0xd,9,0xb,5,0,0x22a803,0x6a801,0x6a801,5,0,0x191a2b003,5,0,9,5,5,0x46a801,3,3,7,7,5,7,0,7,7,7,0x628805,0x628805,0x1e,3,3,0,0,1,1,5,0,9,9,0xd,5,0x20,0x624803,0x624803,3,3,3] (restValid_cons v71 (restValid_cons v72 (restValid_cons v36 (restValid_cons v25 (restValid_cons v3 (restValid_cons v9 (restValid_cons v10 restValid_nil))))))) (bAndR (bAndR (bAndL (bAndR (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v107 : RestValid r107 := packD_raw r107 0 [r74,r36,r38,r26,r10] [0,0,9,0,3,9,0,5,0,5,3,7,5,7,0,0x628803,7,0x628805,7,0,0x624807,1,1,0,0,0x624801,0,0x624801,0,9,9,5,5,3,0x624807,5,0x624807,0xa,0x624801,0x624801,0x624801,0x624801,0x624801,0x624801,1,1,1,1] (restValid_cons v74 (restValid_cons v36 (restValid_cons v38 (restValid_cons v26 (restValid_cons v10 restValid_nil))))) (bAndL (bAndL (bAndR (bAndR (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v108 : RestValid r108 := packD_raw r108 2 [] [0,0] restValid_nil (bAndR (bAndL (bAndR (bAndR (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v109 : RestValid r109 := packD_raw r109 0 [r18] [0,1,0,1,0,0,1,1,1] (restValid_cons v18 restValid_nil) (bAndL (bAndR (bAndR (bAndR (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v110 : RestValid r110 := packD_raw r110 0 [r35,r10] [0,1,1] (restValid_cons v35 (restValid_cons v10 restValid_nil)) (bAndR (bAndR (bAndR (bAndR (bAndL (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v111 : RestValid r111 := packD_raw r111 0 [r39,r38,r12] [0,1,3,3,3] (restValid_cons v39 (restValid_cons v38 (restValid_cons v12 restValid_nil))) (bAndL (bAndL (bAndL (bAndL (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v112 : RestValid r112 := packD_raw r112 0 [r12] [0,0,1,1,1,1,0,1,1,1,1,1,1,0,1] (restValid_cons v12 restValid_nil) (bAndR (bAndL (bAndL (bAndL (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v113 : RestValid r113 := packD_raw r113 0 [r37,r12] [0,0,0x628801,0x628801,3,1,1,1] (restValid_cons v37 (restValid_cons v12 restValid_nil)) (bAndL (bAndR (bAndL (bAndL (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v114 : RestValid r114 := packD_raw r114 4 [r52,r56,r45,r58,r10] [0,0,0,1,1,5,0,9,1,1,0,0,1,1,0,0,0,5,5,5,5,5,5,3,3,0,0,0x642801,2,0x642801,0x642801,0x646805,9,0x642801,8,0x642801,0x642801,0xe,0x646805,0x646805,9,0x642801,0,0x662801,9,1] (restValid_cons v52 (restValid_cons v56 (restValid_cons v45 (restValid_cons v58 (restValid_cons v10 restValid_nil))))) (bAndR (bAndR (bAndL (bAndL (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v115 : RestValid r115 := packD_raw r115 4 [r46,r52,r56,r58,r10,r20] [0,0,0,1,0,0xb,0,1,1,0,0,9,3,1,1,0,0,1,1,0,0,0,1,0,0,0,9,0,0x18,0,0xb,5,5,0,0,0x646801,2,0x646801,6,0x646801,0xa,9,0x646801,0x646801,0xe,0x646801,0x14,0x646801,0x1a,9,0x642803,0,0x686801,9,3] (restValid_cons v46 (restValid_cons v52 (restValid_cons v56 (restValid_cons v58 (restValid_cons v10 (restValid_cons v20 restValid_nil)))))) (bAndL (bAndL (bAndR (bAndL (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v116 : RestValid r116 := packD_raw r116 0 [r33,r42,r21,r9] [0,5,5,5,0,0,0,0,0,0,0,0,0,6,0,0x626803,0x626803,0,0,1,3,3,8,0x12,0,3,3,3,3,0,0,1,0,0,2,0xa,0xe,0x14,0,0,0x1a,0,0,0,1,0,0] (restValid_cons v33 (restValid_cons v42 (restValid_cons v21 (restValid_cons v9 restValid_nil)))) (bAndR (bAndL (bAndR (bAndL (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v117 : RestValid r117 := packD_raw r117 0 [r74,r77,r78,r37,r45,r35,r27,r12] [0,5,0,0,0,0,2,9,0,0,7,7,0,0,0,0,0xe,0xd,0xb,0,7,0,0xd,0,0,0,0xd,0xd,7,0,7,7,0x228801,0x228801,0xc,0xd,0x16,0xd,7,0x228801,0x228801,0x228801,7,7,0x228801,7,0xd,1,1,1,1,7,0,0,0x18,1,1,0,0,7,0,0x64280b,0,0x62480d,0,0x62480d,0x624801,0x624801,0x646805,4,0x646809,0x10,0x62480d,0x64280b,0x1a,0x62480d,0x62480d,7,7,7,7,0x62480d,7,0x624801,0x624801,0x624801,0x624801,0x624801,0x624801,0,0x2a,2,0x646809,0xe,7,0x624801,1,1,0,0xf,0xd,0,0xd,1,0,5,6,9,0x12,0xd,0xb,0x1c,0xd,0xd,7,7,7,7,1,1,0x2e,7,1,1] (restValid_cons v74 (restValid_cons v77 (restValid_cons v78 (restValid_cons v37 (restValid_cons v45 (restValid_cons v35 (restValid_cons v27 (restValid_cons v12 restValid_nil)))))))) (bAndL (bAndR (bAndR (bAndL (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v118 : RestValid r118 := packD_raw r118 0 [r74,r77,r76,r35,r21,r27] [0,9,9,9,9,0,9,0,1,0,0,0x68807,0,9,0xb,7,0,0x248801,0x248801,0x248801,0,0x248801,0x248801,1,1,1,5,0,9,0x246807,0xc,1,1,0,0x624801,0x624801,0x646809,0x646809,0x646809,0x646809,2,0x624801,8,0x646809,0x62480b,0x624801,0x624801,0x624801,0x624801,0x624801,0x624801,0x624801,1,1,1,1] (restValid_cons v74 (restValid_cons v77 (restValid_cons v76 (restValid_cons v35 (restValid_cons v21 (restValid_cons v27 restValid_nil)))))) (bAndR (bAndR (bAndR (bAndL (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v119 : RestValid r119 := packD_raw r119 0 [r74,r77,r45,r47,r35,r34,r27] [0,7,0xb,0,0,7,5,1,1,1,9,0,0x248801,0x248801,0x248801,0x248801,0xd,0xd,1,1,1,1,1,0,0,1,1,0,0x624801,0,0,0x624801,0x646807,0x64680b,2,0x646807,0x646805,0x624801,0x624801,0x624801,0x624801,0x624801,0x624801,0x624801,0x624801,8] (restValid_cons v74 (restValid_cons v77 (restValid_cons v45 (restValid_cons v47 (restValid_cons v35 (restValid_cons v34 (restValid_cons v27 restValid_nil))))))) (bAndL (bAndL (bAndL (bAndR (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v120 : RestValid r120 := packD_raw r120 1 [r95,r31,r29] [0,3,3,3,1,3,0,0,0,3,3,0,5,5,5,0,0,0,0,0,0xc,0x426805,0,0x626805,0x68a803,0x68a801,0x68a803,2,5,0,0x1a2e8b001,5,5,5,0,0,0,0,0x426805,0,0,0x626805,5,0,0,0x1c,0,0x1e,0,0x426805,0x426805,0,0,0x626805,0x20,0,0x626805,0x626805,5,0,0x668801,0x14,5,0,5,0x448803,0x448801,5,5,0x28,0x2e,0,0,0x448803,4,0,5,5,5,5,0,0x1c,0,0x662805,5,0,0x16,0x22,0x34,0,0,0,0x626801,5,5] (restValid_cons v95 (restValid_cons v31 (restValid_cons v29 restValid_nil))) (bAndR (bAndL (bAndL (bAndR (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v121 : RestValid r121 := packD_raw r121 0 [r110,r83,r51,r36,r35,r30,r10,r17] [0,9,0xb,0,0x4ac803,5,1,1,0,0,0,0x248809,0x668805,9,9,0x668805,9,0x668805,0x646803,0x668805,0,0,0,5,0xf,0,0,0x228805,0,3,0x628805,0,0,0xf,0,7,0,7,9,9,9,0,0x424803,0,0,5,0x624803,0,5,5,9,5,5,3,5,0,9,8,0x624809,0x624809,0x1e,0x22] (restValid_cons v110 (restValid_cons v83 (restValid_cons v51 (restValid_cons v36 (restValid_cons v35 (restValid_cons v30 (restValid_cons v10 (restValid_cons v17 restValid_nil)))))))) (bAndL (bAndR (bAndL (bAndR (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v122 : RestValid r122 := packD_raw r122 0 [r97,r113,r91,r112,r73,r81,r37,r54,r49,r8,r12,r18,r19] [0,0,0,0,0,0x46a80d,0,0,0,0x13,0x1866b00d,0,0x66a80d,0,0xc,1,1,9,9,5,0xb,7,0xf,0x11,0,0x11,0x11,0xd,0,0x242801,0xb,0x22880b,0xd,0xd,8,0x10,0x242801,0x628809,0x226805,0x22880b,0x248807,0xf,0xd,0x228803,0xd,0xd,0,9,0xd,0x648807,0xd,0,0xd,0xd,0,0x446809,0,0x646809,0,0x626809,0x11,0xd,0xd,0,0x15,0x626809,0xf,0xd,0x18,3,0,0x624809,0x62480b,0xd,0xd,0xd,0xd] (restValid_cons v97 (restValid_cons v113 (restValid_cons v91 (restValid_cons v112 (restValid_cons v73 (restValid_cons v81 (restValid_cons v37 (restValid_cons v54 (restValid_cons v49 (restValid_cons v8 (restValid_cons v12 (restValid_cons v18 (restValid_cons v19 restValid_nil))))))))))))) (bAndR (bAndR (bAndL (bAndR (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v123 : RestValid r123 := packD_raw r123 4 [r88,r75,r69,r84,r63,r54,r21,r22,r23,r9,r19] [0,5,5,5,0,0,0x66880b,0x66880b,0x66880b,0,0x62880b,0x62880b,0x66c807,0,0xb,0xb,0xb,0x66c807,0,0xb,0xb,5,5,1,1,0,0x68a805,9,9,9,9,9,3,9,3,0x68a805,0x68a805,0x68a805,2,0,0x66880b,0x66880b,0,0x642803,0x66880b,0x66880b,0x66880b,0,0x66880b,0x66880b,0,0x646809,0x19a68b005,0x646809,0x646803,0x646809,0x646803,0x19a68b005,0x19a68b005,0x19a68b005,0x66880b,0x66880b,0x66880b,0x66880b,0x66880b,0,0x66880b,0x66880b,0,0x66880b,0x66880b,0x66880b,0,9,1,1,0,0x62a805,9,9,9,9,0x62a805,4,0x11,0x62880b,0,0x19a62b005,0x646809,0x646809,0x19a62b005,0x62880b,0x62880b,0x62880b,0xd,0,0x62880b,0x62880b,0xd,9,0xf,0,9,0,0,0,0x646809,0,7,0,6,0,0,0xb,0,0,0,0xb,0,9,0xc,0x2c,0xb,0,0xb,0xb,0,0,0,0,0xb,0xe,0x24,0xb,0x642803,0xb,0xb,3,3,3,0,0xb,0x10,0x11,0xb,0xb,0,0,0x646809,0xb,0,0,0x64680d,0,0x64680d,0,0,0x64680d,0,0,0x646805,0x646805,0x646805,0xb,0x646805,0x646805,0x668801,0x668801,0x12,0x646809,0x668801,0x668801,0x1c,0x646809,0x64280f,0x26,0x662807,0x662807,0x2e,0x30,0xb,0xb,0xb,0xb,0x646803,0x646803,0x646803,0x64680d,0x662807,0x662807,0x64680d,0,0x13,0xb,0xb,0xb,0xb,0xd,7,0xd,0,0x52,8,0x56,0x13,7,0xd,0,0xb,0,0xd,0xd,0xd,0xb,0x14,0x446807,0x34,0xb,0xb,0xb,0xd,0,3,0xb,0x624803,0x11,0,0x646807,0,0xb,0xb,0x16,0xf,0x28,0xb,0x38,0xb,0xb,0,0x11,0x52,0x624805,0xb,0x626801,0x18,0x626801,0x1e,0xd,0x624803,0x624803,0xb,0xb,0xd,0x646807,0xd,0x5a,0xb] (restValid_cons v88 (restValid_cons v75 (restValid_cons v69 (restValid_cons v84 (restValid_cons v63 (restValid_cons v54 (restValid_cons v21 (restValid_cons v22 (restValid_cons v23 (restValid_cons v9 (restValid_cons v19 restValid_nil))))))))))) (bAndL (bAndL (bAndR (bAndR (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v124 : RestValid r124 := packD_raw r124 2 [r101,r70,r85,r46,r52,r108,r50,r58,r64,r10,r20] [0,0,0,0xb,7,0x6a803,9,0,7,7,0,0x668807,0x26a803,0x28c801,0,0x26a811,0x26a811,0x26a811,0,0,0x26a811,0x26a811,0,8,0x11aa6b011,0,0,0,6,0,0,0,0xa,0x26c805,0,0xb,7,0x26a803,9,7,0,7,0x1c,7,7,7,0xd,7,0x68c801,0,0x66880d,0x15,0,0,0,0,0,0x13166900d,0,0x15,0x15,0,0,0x13,9,0,0x4a6803,0x66a803,0x66c80b,0x66c80b,0x668807,0x4a480d,0x11ae8d001,0x26,0,0x4a480d,9,0,0,0x4a280d,0x28,0x66c805,7,0,0,3,3,1,0,0x11,0x11,0x11,0x11,0x11,0xc,0x2a,0,0x448811,8,0x15,0x68a80f,0,0,0,0x20,0,0x22,0x24,0x426811,0,0x426811,0x426811,0x26,0,0,0xa,0x28,0x11,0x11,0x11,0x11,0,0xe,0x2c,0x40,0x448811,0,0,0x10,0x15,0,0,0x12,0x30,0,5,0x14,0x13,0,0xf,0,0xb,5,0,0,0,0xb,9,0xa6803,9,0,0,0xb,0,0xb,0xb,0xb,9,0xb,0,0x48,6,0x668807,0x32,0x668807,0x34,0x4a6803,0x4a6803,0x448801,0x4a,0x426811,0x52,0x56,0x626809,0xb,0,0x6a6803,7,9,0xb,0xb,5,5,9,0x16,9,0x18,9,0x6a6803,0x6a6803,0x648801,0x4c,0xb,0,0xb,0,0x1a,0x38,0x4e,0x5c,0x60,5] (restValid_cons v101 (restValid_cons v70 (restValid_cons v85 (restValid_cons v46 (restValid_cons v52 (restValid_cons v108 (restValid_cons v50 (restValid_cons v58 (restValid_cons v64 (restValid_cons v10 (restValid_cons v20 restValid_nil))))))))))) (bAndR (bAndL (bAndR (bAndR (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem v125 : RestValid r125 := packD_raw r125 0 [r107,r106,r116,r111,r110,r97,r101,r99,r88,r89,r98,r100,r65,r77,r74,r78,r76,r73,r46,r39,r45,r38,r36,r35,r33,r30,r40,r34,r21,r27,r10,r28,r12] [0,0x19,0x19,0,0,0,9,0xd,7,0x17,0,0x25,0x1f,0x25,0x1f,0x1f,0x19,0x19,0,0x25,0x19,0x17,0x17,0x25,0x19,0x25,0,0,0,0x48c803,0x39,0x48c801,0,0x446817,0xc,0,0x25,0x19,0x1f,0x2d,0x25,0xd,0x25,0x25,0x17,0x17,0x11,0x19,0x25,0x19,0x25,0x19,0x68c80d,0x19,0x68c817,0x19,0x25,0,0x62882d,0x29,0x68c803,0x39,0x68c801,0,0,0x15,0x2d,0x446817,0x11a68d017,0x646825,0x646829,0x19,0x19,0,0x44c803,0x39,0x25,0x44c803,0x2d,0xd,0x19,0x19,0x1b,0x17,0x19,0x19,0x1b,0,0x37,0x25,0x33,0,0x646825,5,5,0,0x19,0x1f,3,0x13,0x3b,0x3b,0x3b,0x3b,5,9,0,0x13,7,0,0,0x2b,0x3b,0,0x3b,0,0x2d,0,0x13,0,0x13,0x13,0x46a801,0x15,0x23,0x468805,0x3b,0x13,0x3b,0x3b,0x2d,0x2d,0x3b,0x3b,0x13,7,0,9,0,0x3b,0,0x27,0x22881b,0x27,0,0x2d,0x22881b,0x22881b,0x22881b,0x26a813,0x35,0x22881b,0x22881b,0,0x2b,0x3b,1,0x44a801,0xf,0x2b,0x23,0x3b,0x2b,0x3b,0x3b,0x44a801,0,0x2b,0x62483b,0x2b,0x31,0x2b,0x2b,0x3b,0x2b,0,0x2b,7,0x15,0x3b,0x23,0x28,0x66a813,0x62a807,0x2b,0x3b,0x3b,0x64a801,0,0x2b,0x62483b,0,0x2b,0x624823,0x2b,0x62483b,0x2b,0x62483b,0x31,0x3b,0x2b,0x3b,0x3b,0,0x23,0x62a801,1,0x62a801,0x23,0x23,0x23,0x23,0x23,0x23,0x23,0x23,0xa,0x14,0x3b,0x62a813,0x3b,0x3b,0x62a801,0,0x624823,0x19a62b001,0x624823,0x624823,0x624823,0x624823,0,0x1f,0x23,0x23,0x23,0x23,0x23,0x23,0x62a813,0x23,0x23,0x23,0x23,0x62a801,1,0x62a801,0xe,0x29,0x62a80b,0x23,0x62a801,0x62a801,0,0x624823,0x624823,0x624823,0x624823,0x624823,0xc,0x646829,0x1b,0x1b,0x1b,0x1b,0,0x1f,0x11,0x2d,0x23,0x13,0x23,0x23,0x2b,0x23,0,0x9064b007,0x22881b,0x15,0xa062b015,0,0x22881b,0x27,0x98629005,0x3b,0x2a,0xa062b013,0x9064b007,0x23,0x22881b,0x9862b001,0,0x22881b,0x23,0x23,0x23,0x1f,0x33,0x628805,0x3b,0x64a809,0x2c,0x3b,0x62a813,0x64a807,0x35,0x3b,0x3b,0x62a801,0,0,0x15,0x62483b,0x2862501b,0x682835,0x2b,0x4e,0x624823,0x624823,0x62483b,0x62882b,0x62483b,0x62483b,0x62481b,0x624827,0x62481b,0x682835,0x1b,0x31,0x1b,0x27,0x1b,0x35,3,3,3,0,0x19,0xd,5,0x13,0,0x39,0x39,0x2d,0x44880d,0xb,0,0x17,0x17,0,0x23,0x248801,0x21,0,0x17,0x17,0,0x446817,0x446817,0x1b,0,0x1b,0x11,1,1,1,0,0x13,0x646801,1,0x646801,0x62481b,0,0x15,0,0x10,0x18,0x62481b,0x446817,0x62481b,0x1e,0x3a,0x2b,0x3e,0x40,0x44,0x48,0x54,0x624821,0x60,0x62481b,0x668811,0x646801,0x646801,0x646801,0x62481b,0,0x2d,0x62481b,0x2b,0x62481b,0,0x2b,0x624823,0x2b,0x62483b,0x682835,0x62481b,0x1b,0,0x23,0x13,0x226801,1,0x226801,0x15,0x2d,0x2d,0x2d,0x624813,0x624813,0x31,0x31,0x31,0x1b,0x226801,0x6a,0x2d,0x13,0,0x1b,0x1b,0x1b,0,0x23,0x3b,1,0x224801,0xf,0x2b,0x2b,0x1b,0x3b,0x3b,0x226813,0x2b,0x2b,0x3b,0x2b,0x27,0x1b,0x224801,0x2b,0x2b,0x1b,0,0x3b,0x23,0x15,0x2b,0x1b,0x3b,0x3b,0x626813,0x3b,0x2b,0x3b,0x3b,0x35,0x1b,0x624801,0x6c,0x1b,0x2b] (restValid_cons v107 (restValid_cons v106 (restValid_cons v116 (restValid_cons v111 (restValid_cons v110 (restValid_cons v97 (restValid_cons v101 (restValid_cons v99 (restValid_cons v88 (restValid_cons v89 (restValid_cons v98 (restValid_cons v100 (restValid_cons v65 (restValid_cons v77 (restValid_cons v74 (restValid_cons v78 (restValid_cons v76 (restValid_cons v73 (restValid_cons v46 (restValid_cons v39 (restValid_cons v45 (restValid_cons v38 (restValid_cons v36 (restValid_cons v35 (restValid_cons v33 (restValid_cons v30 (restValid_cons v40 (restValid_cons v34 (restValid_cons v21 (restValid_cons v27 (restValid_cons v10 (restValid_cons v28 (restValid_cons v12 restValid_nil))))))))))))))))))))))))))))))))) (bAndL (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR hAllFacts))))))) (by decide +kernel)
theorem hf126 : factsN r126 0 = true := (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR hAllFacts)))))))
theorem hds126 : ∀ c ∈ ds126, RestValid c := (restValid_cons v125 (restValid_cons v119 (restValid_cons v118 (restValid_cons v107 (restValid_cons v122 (restValid_cons v121 (restValid_cons v106 (restValid_cons v116 (restValid_cons v117 (restValid_cons v123 (restValid_cons v124 (restValid_cons v111 (restValid_cons v110 (restValid_cons v113 (restValid_cons v91 (restValid_cons v112 (restValid_cons v93 (restValid_cons v102 (restValid_cons v89 (restValid_cons v92 (restValid_cons v87 (restValid_cons v114 (restValid_cons v98 (restValid_cons v105 (restValid_cons v86 (restValid_cons v104 (restValid_cons v90 (restValid_cons v103 (restValid_cons v115 (restValid_cons v100 (restValid_cons v94 (restValid_cons v65 (restValid_cons v74 (restValid_cons v77 (restValid_cons v67 (restValid_cons v96 (restValid_cons v69 (restValid_cons v109 (restValid_cons v78 (restValid_cons v79 (restValid_cons v72 (restValid_cons v76 (restValid_cons v81 (restValid_cons v80 (restValid_cons v82 (restValid_cons v66 (restValid_cons v68 (restValid_cons v85 (restValid_cons v120 (restValid_cons v56 (restValid_cons v37 (restValid_cons v61 (restValid_cons v51 (restValid_cons v45 (restValid_cons v55 (restValid_cons v108 (restValid_cons v44 (restValid_cons v36 (restValid_cons v60 (restValid_cons v48 (restValid_cons v50 (restValid_cons v59 (restValid_cons v57 (restValid_cons v53 (restValid_cons v54 (restValid_cons v49 (restValid_cons v58 (restValid_cons v33 (restValid_cons v41 (restValid_cons v95 (restValid_cons v62 (restValid_cons v30 (restValid_cons v34 (restValid_cons v23 (restValid_cons v22 (restValid_cons v21 (restValid_cons v31 (restValid_cons v27 (restValid_cons v24 (restValid_cons v26 (restValid_cons v7 (restValid_cons v8 (restValid_cons v9 (restValid_cons v10 (restValid_cons v12 (restValid_cons v17 (restValid_cons v18 (restValid_cons v19 (restValid_cons v5 (restValid_cons v20 restValid_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem ok126_0 : ValidTree r126 tr126_0 := fun _ _ _ h => by cases h
theorem ok126_1 : ValidTree r126 tr126_1 := extendValidTree_raw r126 0 ds126 0 tr126_0 b126_0 hds126 hf126 ok126_0 cb126_0
theorem ok126_2 : ValidTree r126 tr126_2 := extendValidTree_raw r126 0 ds126 25 tr126_1 b126_1 hds126 hf126 ok126_1 cb126_1
theorem ok126_3 : ValidTree r126 tr126_3 := extendValidTree_raw r126 0 ds126 50 tr126_2 b126_2 hds126 hf126 ok126_2 cb126_2
theorem ok126_4 : ValidTree r126 tr126_4 := extendValidTree_raw r126 0 ds126 75 tr126_3 b126_3 hds126 hf126 ok126_3 cb126_3
theorem ok126_5 : ValidTree r126 tr126_5 := extendValidTree_raw r126 0 ds126 100 tr126_4 b126_4 hds126 hf126 ok126_4 cb126_4
theorem ok126_6 : ValidTree r126 tr126_6 := extendValidTree_raw r126 0 ds126 125 tr126_5 b126_5 hds126 hf126 ok126_5 cb126_5
theorem ok126_7 : ValidTree r126 tr126_7 := extendValidTree_raw r126 0 ds126 150 tr126_6 b126_6 hds126 hf126 ok126_6 cb126_6
theorem ok126_8 : ValidTree r126 tr126_8 := extendValidTree_raw r126 0 ds126 175 tr126_7 b126_7 hds126 hf126 ok126_7 cb126_7
theorem ok126_9 : ValidTree r126 tr126_9 := extendValidTree_raw r126 0 ds126 200 tr126_8 b126_8 hds126 hf126 ok126_8 cb126_8
theorem ok126_10 : ValidTree r126 tr126_10 := extendValidTree_raw r126 0 ds126 225 tr126_9 b126_9 hds126 hf126 ok126_9 cb126_9
theorem ok126_11 : ValidTree r126 tr126_11 := extendValidTree_raw r126 0 ds126 250 tr126_10 b126_10 hds126 hf126 ok126_10 cb126_10
theorem ok126_12 : ValidTree r126 tr126_12 := extendValidTree_raw r126 0 ds126 275 tr126_11 b126_11 hds126 hf126 ok126_11 cb126_11
theorem ok126_13 : ValidTree r126 tr126_13 := extendValidTree_raw r126 0 ds126 300 tr126_12 b126_12 hds126 hf126 ok126_12 cb126_12
theorem ok126_14 : ValidTree r126 tr126_14 := extendValidTree_raw r126 0 ds126 325 tr126_13 b126_13 hds126 hf126 ok126_13 cb126_13
theorem ok126_15 : ValidTree r126 tr126_15 := extendValidTree_raw r126 0 ds126 350 tr126_14 b126_14 hds126 hf126 ok126_14 cb126_14
theorem ok126_16 : ValidTree r126 tr126_16 := extendValidTree_raw r126 0 ds126 375 tr126_15 b126_15 hds126 hf126 ok126_15 cb126_15
theorem ok126_17 : ValidTree r126 tr126_17 := extendValidTree_raw r126 0 ds126 400 tr126_16 b126_16 hds126 hf126 ok126_16 cb126_16
theorem ok126_18 : ValidTree r126 tr126_18 := extendValidTree_raw r126 0 ds126 425 tr126_17 b126_17 hds126 hf126 ok126_17 cb126_17
theorem ok126_19 : ValidTree r126 tr126_19 := extendValidTree_raw r126 0 ds126 450 tr126_18 b126_18 hds126 hf126 ok126_18 cb126_18
theorem ok126_20 : ValidTree r126 tr126_20 := extendValidTree_raw r126 0 ds126 475 tr126_19 b126_19 hds126 hf126 ok126_19 cb126_19
theorem ok126_21 : ValidTree r126 tr126_21 := extendValidTree_raw r126 0 ds126 500 tr126_20 b126_20 hds126 hf126 ok126_20 cb126_20
theorem ok126_22 : ValidTree r126 tr126_22 := extendValidTree_raw r126 0 ds126 525 tr126_21 b126_21 hds126 hf126 ok126_21 cb126_21
theorem ok126_23 : ValidTree r126 tr126_23 := extendValidTree_raw r126 0 ds126 550 tr126_22 b126_22 hds126 hf126 ok126_22 cb126_22
theorem ok126_24 : ValidTree r126 tr126_24 := extendValidTree_raw r126 0 ds126 575 tr126_23 b126_23 hds126 hf126 ok126_23 cb126_23
theorem v126 : RestValid r126 := packTopo_raw r126 0 ds126 tr126_24 [0x498] hds126 hf126 ok126_24 croot126
end PEqualNP.Outside.L_meta_98956

open PEqualNP.Outside.L_meta_98956 in
theorem PEqualNP.Outside.L_meta_98956 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1230346034297640255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374403540093173418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  apply rowFromExclusion
  intro k bound plan
  have subset : raw.toFinset ⊆ (0 :: toWList r126.base).toFinset := by decide
  exact v126.2.2.2.2.2.2.2 k (by change k < 12; omega) (supplyLarger subset (planSupply plan))
