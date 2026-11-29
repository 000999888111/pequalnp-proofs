import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64133_aux.Core

abbrev B := BitVec 20
abbrev Sig := B × B
def top : B := BitVec.allOnes 20
def zero : Sig := (0,0)
def one : Sig := (top,top)
def target : Sig := (top,0)
def neg (a : Sig) : Sig := (~~~a.1,~~~a.2)
def bin (isOr : Bool) (a b : Sig) : Sig :=
  if isOr then (a.1 ||| b.1,a.2 ||| b.2) else (a.1 &&& b.1,a.2 &&& b.2)
def sep (d : Bool) (a : Sig) : B :=
  if d then a.1 ^^^ a.2 else a.1 &&& ~~~a.2
def unionSep (d : Bool) : List Sig → B
  | [] => 0
  | a::l => sep d a ||| unionSep d l

def dropped (del v : List Sig) : List Sig := v.filter (fun x => !(del.contains x))

abbrev Cov := B × B × B

def addCov (z : B) (c : Cov) : Cov :=
  (z ||| c.1, (z &&& ~~~c.1) ||| (c.2.1 &&& ~~~z),
   (z &&& c.2.1) ||| (c.2.2 &&& ~~~z))

def coverage (d : Bool) (v : List Sig) : Cov :=
  v.foldr (fun a c => addCov (sep d a) c) (0,0,0)

def takeOne (c : Cov) (a : B) : B := c.1 &&& ~~~(c.2.1 &&& a)
def takeTwo (c : Cov) (a b : B) : B :=
  c.1 &&& ~~~((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b)))

private theorem cov_one (c : Cov) (a : B) : takeOne (addCov a c) a=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeOne,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases c.1.getLsbD i <;> cases c.2.1.getLsbD i <;> rfl

private theorem cov_two (c : Cov) (a b : B) : takeTwo (addCov a (addCov b c)) a b=c.1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [takeTwo,addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
    cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem add_swap (c : Cov) (a b : B) : addCov a (addCov b c)=addCov b (addCov a c) := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [addCov,BitVec.getLsbD_or]
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl
  · apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [addCov,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and] <;>
      cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.1.getLsbD i <;>
      cases c.2.1.getLsbD i <;> cases c.2.2.getLsbD i <;> rfl

private theorem cov_perm (d : Bool) {l r : List Sig} (h : l.Perm r) : coverage d l=coverage d r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (sep d a)) ih
  | swap a b t => exact add_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem cov_union (d : Bool) (v : List Sig) : (coverage d v).1=unionSep d v := by
  induction v with
  | nil => rfl
  | cons a v ih => change sep d a ||| (coverage d v).1 = (sep d a ||| unionSep d v); rw [ih]

private lemma bin_comm (d : Bool) (a b : Sig) : bin d a b = bin d b a := by
  cases d <;> simp [bin,BitVec.and_comm,BitVec.or_comm]

def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one

def Live : Nat → Nat → Finset Sig → Prop
  | 0, t, S => t = 0 ∧ S = {target}
  | k+1, t, S =>
    (∃ u U a, t = u+1 ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧ Live k u (insert (neg a) U)) ∨
    (∃ U a b d, S = insert a (insert b U) ∧ proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live k t (insert (bin d a b) U))

lemma Live.stop : Live 0 0 {target} := ⟨rfl,rfl⟩

lemma Live.unary {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)) :
      Live (k+1) (t+1) (insert a U) := Or.inl ⟨_,_,_,rfl,rfl,ha,hfresh,tail⟩

lemma Live.binary {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)) :
      Live (k+1) t (insert a (insert b U)) := Or.inr ⟨_,_,_,_,rfl,ha,hb,hab,hfresh,tail⟩

lemma liveInd {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)), P k t (insert (neg a) U) tail → P (k+1) (t+1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)), P k t (insert (bin d a b) U) tail → P (k+1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact stop
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

lemma liveCases {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)), P (k+1) (t+1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)), P (k+1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact stop
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail
    · exact binary ha hb hab hf tail

private lemma target_proper : proper target := by unfold proper target zero one top; decide
private lemma live_proper {k t S} (h : Live k t S) : ∀ a ∈ S, proper a := by
  induction h using liveInd with
  | stop => simpa using target_proper
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {k t S} (h : Live k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using liveInd with
  | stop => simp
  | @unary k t U a ha hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

private lemma sep_unary (t : Nat) (a : Sig) (i : Nat)
    (h : (sep (decide (0<t)) (neg a)).getLsbD i = true) :
    (sep true a).getLsbD i = true := by
  by_cases hi : i < 20
  · cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases ht : decide (0<t) <;>
      simp only [sep,neg,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 20 ≤ i)] at h

private lemma sep_binary (t d : Bool) (a b : Sig) (i : Nat)
    (h : (sep t (bin d a b)).getLsbD i = true) :
    (sep t a).getLsbD i = true ∨ (sep t b).getLsbD i = true := by
  by_cases hi : i < 20
  · cases t <;> cases d <;>
      cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases hu : b.1.getLsbD i <;> cases hv : b.2.getLsbD i <;>
      simp only [sep,bin,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,hu,hv] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 20 ≤ i)] at h

private lemma sep_weaken (t : Nat) (a : Sig) (i : Nat) (hi : i < 20)
    (h : (sep (decide (0<t)) a).getLsbD i = true) : (sep true a).getLsbD i = true := by
  cases ht : decide (0<t) <;> cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
    simp only [sep,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h

private lemma live_sep {k t S} (h : Live k t S) (i : Nat) (hi : i < 20) :
    ∃ a ∈ S, (sep (decide (0<t)) a).getLsbD i = true := by
  induction h using liveInd with
  | stop =>
    refine ⟨target,by simp,?_⟩
    change (BitVec.allOnes 20 &&& ~~~(0 : B)).getLsbD i = true
    rw [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_allOnes (v := 20)] <;> simp [hi]
  | unary ha hf _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    simp only [Finset.mem_insert] at hx
    simp only [Nat.zero_lt_succ,decide_true]
    rcases hx with rfl | hU
    · exact ⟨_,Finset.mem_insert_self _ _,sep_unary _ _ _ h⟩
    · exact ⟨x,Finset.mem_insert_of_mem hU,sep_weaken _ _ _ hi h⟩
  | binary ha hb hab hf _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    rcases Finset.mem_insert.mp hx with rfl | hU
    · rcases sep_binary _ _ _ _ _ h with h | h
      · exact ⟨_,Finset.mem_insert_self _ _,h⟩
      · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),h⟩
    · exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),h⟩
private lemma mem_unionSep (d : Bool) (v : List Sig) (i : Nat) :
    (unionSep d v).getLsbD i = true ↔ ∃ a ∈ v, (sep d a).getLsbD i = true := by
  induction v with
  | nil => simp [unionSep]
  | cons a v ih => simp only [unionSep,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp] <;> aesop

private lemma live_cover {k t S} {v : List Sig} (h : Live k t S) (he : v.toFinset=S) :
    unionSep (decide (0<t)) v = top := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨a,hm,ha⟩ := live_sep h i hi
  have hmem : a ∈ v := List.mem_toFinset.mp (he.symm ▸ hm)
  simpa only [top,BitVec.getLsbD_allOnes,hi,decide_true] using (mem_unionSep _ _ _).2 ⟨a,hmem,ha⟩

private lemma union_append (d : Bool) (l r : List Sig) :
    unionSep d (l++r) = unionSep d l ||| unionSep d r := by
  induction l with
  | nil => simp [unionSep]
  | cons a l ih => simp [unionSep,ih,BitVec.or_assoc]

def keepOf (U : Finset Sig) (del : List Sig) : List Sig := del.filter (fun a => decide (a ∈ U))

private lemma edit_list {v del : List Sig} {U : Finset Sig}
    (hv : v.Nodup) (hd : del.Nodup) (he : v.toFinset = del.toFinset ∪ U) :
    (keepOf U del ++ dropped del v).Nodup ∧ (keepOf U del ++ dropped del v).toFinset = U := by
  have memv (x : Sig) : x ∈ v ↔ x ∈ del ∨ x ∈ U := by
    change x ∈ v ↔ _
    rw [← List.mem_toFinset,he]
    simp
  constructor
  · rw [List.nodup_append]
    refine ⟨hd.filter _,hv.filter _,?_⟩
    intro a ha b hb eq
    subst b
    simp [keepOf] at ha
    simp [dropped] at hb
    exact hb.2 ha.1
  · ext x
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,keepOf,dropped,decide_eq_true_eq,
      Bool.not_eq_true',List.contains_eq_mem,memv]
    by_cases h : x ∈ del <;> simp_all

private lemma recover_perm (del v : List Sig) (hv : v.Nodup) (hd : del.Nodup)
    (hs : ∀ x ∈ del, x ∈ v) : v.Perm (del ++ dropped del v) := by
  apply List.perm_of_nodup_nodup_toFinset_eq hv
  · rw [List.nodup_append]
    refine ⟨hd,hv.filter _,?_⟩
    intro a ha b hb e
    subst b
    simp [dropped] at hb
    exact hb.2 ha
  · ext x
    simp only [List.mem_toFinset,List.mem_append,dropped,List.mem_filter,Bool.not_eq_true',
      List.contains_eq_mem,decide_eq_false_iff_not]
    by_cases h : x ∈ del <;> simp_all

private lemma one_rest (d : Bool) {v : List Sig} {a : Sig} (hv : v.Nodup) (ha : a ∈ v) :
    v.length-1=(dropped [a] v).length ∧
      takeOne (coverage d v) (sep d a)=unionSep d (dropped [a] v) := by
  have p := recover_perm [a] v hv (by simp) (by simpa using ha)
  constructor
  · have l := p.length_eq; simp at l; omega
  · rw [cov_perm d p]
    exact (cov_one _ _).trans (cov_union _ _)

private lemma two_rest (d : Bool) {v : List Sig} {a b : Sig} (hv : v.Nodup)
    (ha : a ∈ v) (hb : b ∈ v) (hab : a ≠ b) :
    v.length-2=(dropped [a,b] v).length ∧
      takeTwo (coverage d v) (sep d a) (sep d b)=unionSep d (dropped [a,b] v) := by
  have p := recover_perm [a,b] v hv (by simp [hab]) (by simp [ha,hb])
  constructor
  · have l := p.length_eq; simp at l; omega
  · rw [cov_perm d p]
    exact (cov_two _ _ _).trans (cov_union _ _)

open PEqualNP.CircuitLowerBounds

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin false) one
  | .or => xs.foldr (bin true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v

private lemma get_rep (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun h => h.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)

private lemma bin_laws (a : Sig) :
    bin false a one = a ∧ bin true a zero = a ∧
    bin false a zero = zero ∧ bin true a one = one ∧
    bin false a a = a ∧ bin true a a = a := by
  obtain ⟨p,n⟩ := a
  simp only [bin,one,zero,top,reduceCtorEq,ite_true,ite_false,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.and_zero,BitVec.or_zero,BitVec.and_self,BitVec.or_self,Prod.mk.injEq,and_self] <;> simp

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one,top]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def isNot (op : GateOp) : Bool := match op with | .not => true | _ => false

lemma isNot_iff (op : GateOp) : isNot op = true ↔ op = .not := by cases op <;> simp [isNot]

def witness (allow : Bool) (w : List Sig) (z : Sig) : Prop :=
  (allow = true ∧ ∃ a ∈ w, proper a ∧ z = neg a) ∨
  (∃ d a b, a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)

private lemma bin_rep {w a b} (d : Bool) (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witness false w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a0,az,ao,aa,aa'⟩ := bin_laws a
  obtain ⟨b1,b0,bz,bo,bb,bb'⟩ := bin_laws b
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · rw [bin_comm]; cases d <;> simp_all
  · rw [bin_comm]; cases d <;> simp_all
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · cases d <;> simp_all
  · cases d <;> simp_all
  by_cases he : a=b
  · subst b; cases d <;> simp_all
  exact Or.inr (Or.inr ⟨d,a,b,ham,hbm,hap,hbp,he,rfl⟩)

private lemma gate_rep (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2) :
    represented w (gv w g) ∨ witness (isNot g.op) w (gv w g) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  have nx (a : Sig) (ha : represented w a) : represented w (neg a) ∨ witness true w (neg a) := by
    rcases operand_cases ha with rfl | rfl | ⟨hm,hp⟩
    · exact Or.inl (neg_laws.1 ▸ ro)
    · exact Or.inl (neg_laws.2 ▸ rz)
    · exact Or.inr (Or.inl ⟨rfl,a,hm,hp,rfl⟩)
  cases l with
  | nil =>
    rcases ho with rfl | rfl | rfl
    · exact Or.inl ro
    · exact Or.inl rz
    · exact nx _ rz
  | cons i l =>
    cases l with
    | nil =>
      rcases ho with rfl | rfl | rfl
      · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).2.1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · exact nx _ (get_rep w i)
    | cons j l =>
      cases l with
      | cons a l => simp at hl
      | nil =>
        rcases ho with rfl | rfl | rfl
        · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).1] using bin_rep false (get_rep w i) (get_rep w j)
        · simpa only [gv,isNot,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,(bin_laws _).2.1] using bin_rep true (get_rep w i) (get_rep w j)
        · exact nx _ (get_rep w i)

private lemma pull_gate {flag : Bool} {w : List Sig} {z : Sig} {k t S} (h : Live k t S)
    (hz : represented w z ∨ witness flag w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ t' ≤ t+flag.toNat ∧ Live k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | (⟨flagOn,a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (neg a)
        have ht : Live k t (insert (neg a) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : neg a ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,by simp [flagOn],Live.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live k t (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,by omega,Live.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ t ≤ gs.countP (fun g => isNot g.op) ∧ Live k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0,0,{target},by simp,by simp,Live.stop,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,t,S,hk,hcount,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha])) hout
    obtain ⟨l,u,T,hl,hcnt,hu,hT⟩ := pull_gate ht (gate_rep w g (legal g (by simp))) hs
    refine ⟨l,u,T,by simp; omega,?_,hu,hT⟩
    cases hf : isNot g.op <;> simp [List.countP_cons,hf] at hcnt ⊢ <;> omega

def raw : List Sig := [(31,101475),(32736,135300),(1015808,811800),(1023,270600),(31744,575025),(1015808,202950)]

def pickBits : List Sig → Nat → List Sig
  | [], _ => []
  | a :: l, m => if m % 2 = 1 then a :: pickBits l (m / 2) else pickBits l (m / 2)

private lemma filter_eq_pickBits (p : Sig → Bool) (l : List Sig) :
    ∃ m < 2 ^ l.length, l.filter p = pickBits l m := by
  induction l with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨m, hm, heq⟩ := ih
    cases hp : p a
    · refine ⟨2 * m, by simp [Nat.pow_succ]; omega, ?_⟩
      simp [List.filter_cons, hp, pickBits, heq]
    · refine ⟨2 * m + 1, by simp [Nat.pow_succ]; omega, ?_⟩
      simp [List.filter_cons, hp, pickBits, heq, Nat.mul_add_div]

def special : List Sig := []
def gateAvailable (v : List Sig) (g : Sig) : Bool :=
  !(v.contains g) && g != zero && g != one

def tryGate (k t : Nat) (r : List Sig → Bool) (v rest : List Sig) (n : Nat) (c : B) (g : Sig)
    (keep : List (List Sig)) : Bool :=
  let d := decide (0<t)
  let base := sep d g ||| c
  if n = k-t then
    base == top && gateAvailable v g && r (g::rest)
  else keep.any (fun h => decide (n+h.length+1 ≤ k-t+1) &&
    (base ||| unionSep d h == top) && gateAvailable v g && r (g::(h++rest)))

def unaryAt (k t : Nat) (r : List Sig → Bool) (v : List Sig) (c : Cov) (a : Sig) : Bool :=
  !(special.contains a) &&
    tryGate k t r v (dropped [a] v) (v.length-1) (takeOne c (sep (decide (0<t)) a)) (neg a) [[],[a]]

def unaryMoves (k t : Nat) (r : List Sig → Bool) (v : List Sig) : Bool :=
  let c := coverage (decide (0<t)) v
  v.any (unaryAt k t r v c)

def allowedKeeps (a b : Sig) : List (List Sig) :=
  [[],[a],[b],[a,b]].filter (fun w => w.all fun x => !(special.contains x))

def fastBinary (r : List Sig → Bool) (v : List Sig) (a b : Sig) (ua ub : B) : Bool :=
  let rest := dropped [a,b] v
  let use := fun (g : Sig) => gateAvailable v g && r (g::rest)
  ((ua &&& ~~~b.1) == 0 && (ub &&& ~~~a.1) == 0 &&
    !(special.contains a) && !(special.contains b) && use (bin false a b)) ||
    ((ua &&& b.2) == 0 && (ub &&& a.2) == 0 && use (bin true a b))

def slowBinary (k t : Nat) (r : List Sig → Bool) (v : List Sig) (c : Cov) (a b : Sig) : Bool :=
  let rest := dropped [a,b] v
  let mask := takeTwo c (sep (decide (0<t)) a) (sep (decide (0<t)) b)
  ((!(special.contains a) && !(special.contains b)) &&
    tryGate k t r v rest (v.length-2) mask (bin false a b) [[],[a],[b],[a,b]]) ||
    tryGate k t r v rest (v.length-2) mask (bin true a b) (allowedKeeps a b)

def scanPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => false
  | a :: t => t.any (p a) || scanPairs p t

lemma scanPairs_complete {α : Type} (p : α → α → Bool) {a b : α} {v : List α}
    (ha : a ∈ v) (hb : b ∈ v) (hne : a ≠ b)
    (hab : p a b = true) (hba : p b a = true) : scanPairs p v = true := by
  induction v with
  | nil => simp at ha
  | cons h v ih =>
    simp only [scanPairs, Bool.or_eq_true]
    by_cases eqA : a = h
    · subst h
      exact Or.inl (List.any_eq_true.mpr ⟨b, (List.mem_cons.mp hb).resolve_left (Ne.symm hne), hab⟩)
    · have ha' := (List.mem_cons.mp ha).resolve_left eqA
      by_cases eqB : b = h
      · subst h
        exact Or.inl (List.any_eq_true.mpr ⟨a, ha', hba⟩)
      · exact Or.inr (ih ha' ((List.mem_cons.mp hb).resolve_left eqB))

def binaryMoves (k t : Nat) (r : List Sig → Bool) (v : List Sig) : Bool :=
  let d := decide (0<t)
  let c := coverage d v
  if t == 0 && v.length == k+2 then
    let acts := v.map (fun a => (a, c.2.1 &&& sep false a))
    scanPairs (fun a b => fastBinary r v a.1 b.1 a.2 b.2) acts
  else scanPairs (slowBinary k t r v c) v

def stepTest (k t : Nat) (v : List Sig) (u b : List Sig → Bool) : Bool :=
  if t>k+1 ∨ v.length>k+1-t+1 then false else
    v == [target] || (decide (0<t) && unaryMoves k (t-1) u v) || binaryMoves k t b v

def search : Nat → Nat → List Sig → Bool
  | 0, _, v => v == [target]
  | k+1,t,v => stepTest k t v (search k (t-1)) (search k t)

private lemma gate_found {k t m : Nat} {v rest h : List Sig} {g : Sig} {opts : List (List Sig)}
    {S : Finset Sig} {r : List Sig → Bool} (l : Live m t S)
    (hle : m ≤ k) (hp : proper g) (ha : g ∉ v) (hh : h ∈ opts)
    (hn : (g::(h++rest)).Nodup) (he : (g::(h++rest)).toFinset=S)
    (hr : r (g::(h++rest)) = true) : tryGate k t r v rest rest.length (unionSep (decide (0<t)) rest) g opts = true := by
  obtain ⟨ht,hc⟩ := live_size l
  rw [←he,List.toFinset_card_of_nodup hn] at hc
  simp only [List.length_cons,List.length_append] at hc
  have hl : rest.length+h.length+1 ≤ k-t+1 := by omega
  have cv := live_cover l he
  rw [unionSep,union_append] at cv
  have cov : (sep (decide (0<t)) g ||| unionSep (decide (0<t)) rest) ||| unionSep (decide (0<t)) h = top := by
    rw [← cv]; ac_rfl
  by_cases tight : rest.length=k-t
  · have hz : h.length=0 := by omega
    have hem : h=[] := List.length_eq_zero_iff.mp hz
    subst h
    have ok : sep (decide (0<t)) g ||| unionSep (decide (0<t)) rest = top := by
      simpa [unionSep] using cov
    simp [tryGate,tight,ok,gateAvailable,ha,hp.1,hp.2,hr] at *
  · have hav : gateAvailable v g = true := by simp [gateAvailable, ha, hp.1, hp.2]
    simp only [tryGate, ite_eq_right tight, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, hav, and_true]
    exact ⟨h,hh,⟨hl,cov⟩,hr⟩

private lemma unique_needed (c : Cov) (a b : Sig) (op : Bool)
    (h : sep false (bin op a b) ||| takeTwo c (sep false a) (sep false b)=top) :
    ((c.2.1 &&& sep false a) &&& (if op then b.2 else ~~~b.1)) |||
    ((c.2.1 &&& sep false b) &&& (if op then a.2 else ~~~a.1))=0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hh := congrArg (fun z : B => z.getLsbD i) h
  clear h
  cases op <;> simp only [sep,bin,ite_false,ite_true,takeTwo,top,BitVec.getLsbD_allOnes,
    BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,BitVec.getLsbD_zero,
    reduceCtorEq,hi,decide_true,Bool.true_and] at hh ⊢ <;>
    cases ax : a.1.getLsbD i <;> cases ay : a.2.getLsbD i <;>
    cases bx : b.1.getLsbD i <;> cases byy : b.2.getLsbD i <;>
    cases um : c.2.1.getLsbD i <;> simp [ax,ay,bx,byy,um] at hh ⊢

private lemma fast_ok {k r v c a b}
    (hlen : v.length-2=k) (h : slowBinary k 0 r v c a b = true) :
    fastBinary r v a b (c.2.1 &&& sep false a) (c.2.1 &&& sep false b) = true := by
  simp only [slowBinary,tryGate,Nat.sub_zero,hlen,ite_true,decide_false,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq] at h
  simp only [fastBinary, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases h with ⟨⟨ha,hb⟩,⟨hc,hav⟩,hr⟩ | ⟨⟨hc,hav⟩,hr⟩
  · obtain ⟨h1,h2⟩ := BitVec.or_eq_zero_iff.mp (unique_needed c a b false hc)
    exact Or.inl ⟨⟨⟨⟨h1,h2⟩,ha⟩,hb⟩,hav,hr⟩
  · obtain ⟨h1,h2⟩ := BitVec.or_eq_zero_iff.mp (unique_needed c a b true hc)
    exact Or.inr ⟨⟨h1,h2⟩,hav,hr⟩

private lemma unary_found {m t k : Nat} {U : Finset Sig} {a : Sig} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a U) (hle : m ≤ k)
    (fresh : neg a ∉ insert a U) (ha : a ∉ special) (l : Live m t (insert (neg a) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (neg a) U → r v = true) :
    unaryMoves k t r v = true := by
  let h := keepOf U [a]
  let rest := dropped [a] v
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨hn,eq⟩ := edit_list (del := [a]) (U := U) hv (by simp) (by simpa using he)
  change (h++rest).Nodup at hn
  change (h++rest).toFinset=U at eq
  have nn : neg a ∉ v := fun hm => fresh (he ▸ List.mem_toFinset.mpr hm)
  have nz : neg a ∉ U := fun hm => fresh (Finset.mem_insert_of_mem hm)
  have hnd : (neg a::(h++rest)).Nodup := List.nodup_cons.mpr ⟨fun hm => nz (eq ▸ List.mem_toFinset.mpr hm),hn⟩
  have e : (neg a::(h++rest)).toFinset=insert (neg a) U := by rw [List.toFinset_cons,eq]
  have opts : h ∈ [[],[a]] := by by_cases hm : a ∈ U <;> simp [h,keepOf,hm]
  apply List.any_eq_true.mpr
  refine ⟨a,ah,?_⟩
  unfold unaryAt
  obtain ⟨hlen,hmask⟩ := one_rest (decide (0<t)) hv ah
  rw [hlen,hmask]
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by simp [ha], gate_found l hle (live_proper l _ (Finset.mem_insert_self _ _)) nn opts hnd e (ih _ hnd e)⟩

private lemma slow_found {m t k : Nat} {U : Finset Sig} {a b : Sig} {d : Bool} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a (insert b U)) (hle : m ≤ k)
    (hab : a≠b) (fresh : bin d a b ∉ insert a (insert b U))
    (hra : a ∈ special → d = true ∧ a ∉ U)
    (hrb : b ∈ special → d = true ∧ b ∉ U)
    (l : Live m t (insert (bin d a b) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (bin d a b) U → r v = true) :
    slowBinary k t r v (coverage (decide (0<t)) v) a b = true := by
  let g := bin d a b
  let h := keepOf U [a,b]
  let rest := dropped [a,b] v
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  have bh : b ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨hn,eq⟩ := edit_list (del := [a,b]) (U := U) hv (by simp [hab]) (by simpa using he)
  change (h++rest).Nodup at hn
  change (h++rest).toFinset=U at eq
  have nn : g ∉ v := fun hm => fresh (he ▸ List.mem_toFinset.mpr hm)
  have nz : g ∉ U := fun hm => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hnd : (g::(h++rest)).Nodup := List.nodup_cons.mpr ⟨fun hm => nz (eq ▸ List.mem_toFinset.mpr hm),hn⟩
  have e : (g::(h++rest)).toFinset=insert g U := by rw [List.toFinset_cons,eq]
  have opts : h ∈ [[],[a],[b],[a,b]] := by
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [h,keepOf,ha,hb]
  have allow : h ∈ allowedKeeps a b := by
    apply List.mem_filter.mpr
    refine ⟨opts,List.all_eq_true.mpr (fun x hx => ?_)⟩
    have hm : x ∈ U := (List.mem_filter.mp hx).2 |> of_decide_eq_true
    rcases List.mem_cons.mp (List.mem_filter.mp hx).1 with rfl | hx
    · simpa using fun ha : x ∈ special => (hra ha).2 hm
    · obtain rfl := List.mem_singleton.mp hx
      simpa using fun hb : x ∈ special => (hrb hb).2 hm
  obtain ⟨hlen,hmask⟩ := two_rest (decide (0<t)) hv ah bh hab
  unfold slowBinary
  dsimp only
  rw [hlen,hmask]
  cases d with
  | false =>
    have na : a ∉ special := fun ha => Bool.false_ne_true (hra ha).1
    have nb : b ∉ special := fun hb => Bool.false_ne_true (hrb hb).1
    apply Bool.or_eq_true_iff.mpr
    left
    exact Bool.and_eq_true_iff.mpr ⟨by simp [na,nb],
      gate_found l hle (live_proper l _ (Finset.mem_insert_self _ _)) nn opts hnd e (ih _ hnd e)⟩
  | true =>
    apply Bool.or_eq_true_iff.mpr
    right
    exact gate_found l hle (live_proper l _ (Finset.mem_insert_self _ _)) nn allow hnd e (ih _ hnd e)

private lemma binary_found {m t k : Nat} {U : Finset Sig} {a b : Sig} {d : Bool} {v : List Sig}
    {r : List Sig → Bool}
    (hv : v.Nodup) (he : v.toFinset = insert a (insert b U)) (hle : m ≤ k)
    (hab : a≠b) (fresh : bin d a b ∉ insert a (insert b U))
    (hra : a ∈ special → d = true ∧ a ∉ U)
    (hrb : b ∈ special → d = true ∧ b ∉ U)
    (l : Live m t (insert (bin d a b) U))
    (ih : ∀ v : List Sig, v.Nodup → v.toFinset = insert (bin d a b) U → r v = true) :
    binaryMoves k t r v = true := by
  have ah : a ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  have bh : b ∈ v := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h1 := slow_found hv he hle hab fresh hra hrb l ih
  have e' : v.toFinset = insert b (insert a U) := by rwa [Finset.insert_comm b a]
  have hf : bin d b a ∉ insert b (insert a U) := by rwa [bin_comm d b a, Finset.insert_comm b a]
  have ht : Live m t (insert (bin d b a) U) := by rwa [bin_comm d b a]
  have h2 := slow_found hv e' hle hab.symm hf hrb hra ht (by simpa only [bin_comm d b a] using ih)
  unfold binaryMoves
  split
  · rename_i cut
    simp only [Bool.and_eq_true, beq_iff_eq] at cut
    obtain ⟨rfl,hvlen⟩ := cut
    have hlen : v.length - 2 = k := by omega
    let f := fun x => (x, (coverage false v).2.1 &&& sep false x)
    have na : f a ∈ v.map f := List.mem_map_of_mem ah
    have nb : f b ∈ v.map f := List.mem_map_of_mem bh
    exact scanPairs_complete _ na nb (fun e => hab (congrArg Prod.fst e))
      (fast_ok hlen h1) (fast_ok hlen h2)
  · exact scanPairs_complete _ ah bh hab h1 h2

private lemma reduced_step {m t S : Nat} {s : Finset Sig} {v : List Sig} {u b : List Sig → Bool}
    (h : Live m t s) (hb : m ≤ S+1) (hv : v.Nodup) (he : v.toFinset = s)
    (hu : ∀ w, w.Nodup → ∀ l ≤ S, Live l (t-1) w.toFinset → u w = true)
    (hb' : ∀ w, w.Nodup → ∀ l ≤ S, Live l t w.toFinset → b w = true) :
    stepTest S t v u b = true := by
  have size := live_size h
  rw [← he, List.toFinset_card_of_nodup hv] at size
  rw [stepTest, if_neg (by omega)]
  induction h using liveCases with
  | stop =>
    have p : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hv (by simp) (by simp [he])
    have eq := List.perm_singleton.mp p
    simp [eq]
  | @unary m t U a ha hf tail =>
    apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.or_eq_true_iff.mpr
    right
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simp, unary_found hv he (by omega) hf (by simp [special]) tail ?_⟩
    intro w hn hs
    exact hu w hn m (by omega) (hs.symm ▸ tail)
  | @binary m t U a b d ha hc hab hf tail =>
    apply Bool.or_eq_true_iff.mpr
    right
    apply binary_found hv he (by omega) hab hf (by simp [special]) (by simp [special]) tail
    intro w hn hs
    exact hb' w hn m (by omega) (hs.symm ▸ tail)

lemma search_complete {m t : Nat} {S : Finset Sig} (h : Live m t S) (k : Nat) (hk : m ≤ k)
    (v : List Sig) (hv : v.Nodup) (hs : v.toFinset = S) : search k t v = true := by
  induction k generalizing m t S v with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    obtain ⟨rfl,rfl⟩ := h
    have p : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hv (by simp) (by simp [hs])
    simp [search, List.perm_singleton.mp p]
  | succ k ih =>
    rw [search]
    apply reduced_step h hk hv hs <;>
      exact fun w hn l hl hh => ih hh hl w hn rfl

private lemma raw_nodup : raw.Nodup := by decide +kernel

abbrev W25 := BitVec 25
def zero25 : W25 := 0
def one25 : W25 := BitVec.allOnes 25
def target25 : W25 := BitVec.ofNat 25 17318375
def bin25 (d : Bool) (a b : W25) : W25 := if d then a ||| b else a &&& b
def proper25 (a : W25) : Prop := a ≠ zero25 ∧ a ≠ one25

def raw25 : List W25 := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]

def Live25 : Nat → Finset W25 → Prop
  | 0, S => S = {target25}
  | k+1, S =>
    ∃ U a b d, S = insert a (insert b U) ∧ proper25 a ∧ proper25 b ∧ a ≠ b ∧
      bin25 d a b ∉ insert a (insert b U) ∧ Live25 k (insert (bin25 d a b) U)

private lemma target25_proper : proper25 target25 := by unfold proper25 target25 zero25 one25; decide

private lemma live25_proper {k S} (h : Live25 k S) : ∀ a ∈ S, proper25 a := by
  induction k generalizing S with
  | zero => subst h; simpa using target25_proper
  | succ k ih =>
    obtain ⟨U, a, b, d, rfl, ha, hb, _, _, tail⟩ := h
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun x hx => ih tail x (Finset.mem_insert_of_mem hx)⟩

private lemma bin25_comm (d : Bool) (a b : W25) : bin25 d a b = bin25 d b a := by
  cases d <;> simp [bin25, BitVec.and_comm, BitVec.or_comm]

private lemma bin25_laws (a : W25) :
    bin25 false a one25 = a ∧ bin25 true a zero25 = a ∧
    bin25 false a zero25 = zero25 ∧ bin25 true a one25 = one25 ∧
    bin25 false a a = a ∧ bin25 true a a = a := by
  simp only [bin25, one25, zero25, reduceCtorEq, ite_true, ite_false,
    BitVec.and_allOnes, BitVec.or_allOnes, BitVec.and_self, BitVec.or_self, and_self]
  simp

def gv25 (w : List W25) (g : Gate) : W25 :=
  let xs := g.inputs.map (fun i => w.getD i zero25)
  match g.op with
  | .and => xs.foldr (bin25 false) one25
  | .or => xs.foldr (bin25 true) zero25
  | _ => zero25

def exec25 (gs : List Gate) (w : List W25) : List W25 :=
  gs.foldl (fun l g => l ++ [gv25 l g]) w

def rep25 (w : List W25) (v : W25) : Prop := v ∈ w ∨ ¬proper25 v

private lemma get_rep25 (w : List W25) (i : Nat) : rep25 w (w.getD i zero25) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun hp => hp.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)

private lemma op25_cases {w : List W25} {a : W25} (h : rep25 w a) :
    a = zero25 ∨ a = one25 ∨ a ∈ w ∧ proper25 a := by
  by_cases hz : a = zero25
  · exact Or.inl hz
  by_cases ho : a = one25
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

def wit25 (w : List W25) (z : W25) : Prop :=
  ∃ d a b, a ∈ w ∧ b ∈ w ∧ proper25 a ∧ proper25 b ∧ a ≠ b ∧ z = bin25 d a b

private lemma bin25_rep {w a b} (d : Bool) (ha : rep25 w a) (hb : rep25 w b) :
    rep25 w (bin25 d a b) ∨ wit25 w (bin25 d a b) := by
  have rz : rep25 w zero25 := Or.inr (fun h => h.1 rfl)
  have ro : rep25 w one25 := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a0, az, ao, aa, aa'⟩ := bin25_laws a
  obtain ⟨b1, b0, bz, bo, bb, bb'⟩ := bin25_laws b
  rcases op25_cases ha with rfl | rfl | ⟨ham, hap⟩
  · rw [bin25_comm]; cases d <;> simp_all
  · rw [bin25_comm]; cases d <;> simp_all
  rcases op25_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · cases d <;> simp_all
  · cases d <;> simp_all
  by_cases he : a = b
  · subst b; cases d <;> simp_all
  exact Or.inr ⟨d, a, b, ham, hbm, hap, hbp, he, rfl⟩

private lemma gate25_rep (w : List W25) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    rep25 w (gv25 w g) ∨ wit25 w (gv25 w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have rz : rep25 w zero25 := Or.inr (fun h => h.1 rfl)
  have ro : rep25 w one25 := Or.inr (fun h => h.2 rfl)
  cases l with
  | nil =>
    rcases ho with rfl | rfl
    · exact Or.inl ro
    · exact Or.inl rz
  | cons i l =>
    cases l with
    | nil =>
      rcases ho with rfl | rfl
      · simpa only [gv25, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, (bin25_laws _).1] using
          Or.inl (b := wit25 w (w.getD i zero25)) (get_rep25 w i)
      · simpa only [gv25, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, (bin25_laws _).2.1] using
          Or.inl (b := wit25 w (w.getD i zero25)) (get_rep25 w i)
    | cons j l =>
      cases l with
      | cons _ _ => simp at hl
      | nil =>
        rcases ho with rfl | rfl
        · simpa only [gv25, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, (bin25_laws _).1] using
            bin25_rep false (get_rep25 w i) (get_rep25 w j)
        · simpa only [gv25, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, (bin25_laws _).2.1] using
            bin25_rep true (get_rep25 w i) (get_rep25 w j)

private lemma pull25 {w : List W25} {z : W25} {k S} (h : Live25 k S)
    (hz : rep25 w z ∨ wit25 w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ Live25 k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      rcases (by simpa using sub a ha : a ∈ w ∨ a = z) with hu | rfl
      · exact hu
      · exact hw
    · have hp := live25_proper h z hm
      rcases hz with hr | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin25 d a b)
        have ht : Live25 k (insert (bin25 d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hmv⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hmv
        have hf : bin25 d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨k + 1, insert a (insert b U), Nat.le_refl _,
          ⟨U, a, b, d, rfl, pa, pb, hab, hf, ht⟩, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract25 (gs : List Gate) (w : List W25)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hout : target25 ∈ exec25 gs w) :
    ∃ k S, k ≤ gs.length ∧ Live25 k S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target25}, by simp, rfl, by simpa [exec25] using hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv25 w g]) (fun a ha => legal a (by simp [ha])) hout
    obtain ⟨l, T, hl, hu, hT⟩ := pull25 ht (gate25_rep w g (legal g (by simp))) hs
    exact ⟨l, T, by simp; omega, hu, hT⟩

private lemma b25_read (i : Fin 25) (w : List W25) (j : Nat) :
    (w.map fun a => a.getLsbD i.val).getD j false = (w.getD j zero25).getLsbD i.val := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => simp [zero25]
  | some a => rfl

private lemma run25_bit (i : Fin 25) (g : Gate) (w : List W25)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    (gv25 w g).getLsbD i.val = g.op.eval (g.inputs.map fun j => (w.map fun a => a.getLsbD i.val).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [b25_read]
  rcases hg with rfl | rfl
  · induction l with
    | nil =>
      change one25.getLsbD i.val = true
      rw [one25, BitVec.getLsbD_allOnes]; simp [i.isLt]
    | cons a l ih =>
      change (bin25 false (w.getD a zero25) _).getLsbD i.val = ((w.getD a zero25).getLsbD i.val && _)
      simp only [bin25, reduceCtorEq, ite_false, BitVec.getLsbD_and]
      exact congrArg (fun x => (w.getD a zero25).getLsbD i.val && x) ih
  · induction l with
    | nil =>
      change zero25.getLsbD i.val = false
      simp [zero25]
    | cons a l ih =>
      change (bin25 true (w.getD a zero25) _).getLsbD i.val = ((w.getD a zero25).getLsbD i.val || _)
      simp only [bin25, ite_true, BitVec.getLsbD_or]
      exact congrArg (fun x => (w.getD a zero25).getLsbD i.val || x) ih

private lemma exec25_bits (gs : List Gate) (i : Fin 25) (w : List W25)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    (exec25 gs w).map (fun a => a.getLsbD i.val) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)])
      (w.map fun a => a.getLsbD i.val) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (exec25 gs (w ++ [gv25 w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run25_bit i g w (hg g (by simp))]

private lemma raw25_oneEach (u v : Fin 5) :
    raw25.map (fun a => a.getLsbD (5 * u.val + v.val)) = PEqualNP.Represents.oneEach u v := by
  revert u v; decide +kernel

private lemma circuit_target25 (C : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hrep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17318375 (5 * i.val + j.val)) C) :
    target25 ∈ exec25 C.gates raw25 := by
  let w := exec25 C.gates raw25
  have hbit (i : Fin 25) : (w.getD C.output zero25).getLsbD i.val = target25.getLsbD i.val := by
    let u : Fin 5 := ⟨i.val / 5, by omega⟩
    let v : Fin 5 := ⟨i.val % 5, by omega⟩
    have huv : 5 * u.val + v.val = i.val := by dsimp [u, v]; omega
    rw [← b25_read i w C.output]
    change ((exec25 C.gates raw25).map (fun a => a.getLsbD i.val)).getD C.output false = _
    rw [exec25_bits _ _ _ (fun g hg => (hm g hg).1)]
    have hmap : raw25.map (fun a => a.getLsbD i.val) = PEqualNP.Represents.oneEach u v := by
      have h1 := raw25_oneEach u v
      rwa [huv] at h1
    rw [hmap]
    have hev := hrep u v
    change (C.gates.foldl _ (PEqualNP.Represents.oneEach u v)).getD C.output false = _ at hev
    rw [hev]
    dsimp only
    rw [huv, target25, BitVec.getLsbD_ofNat]
    simp [i.isLt]
  have et : w.getD C.output zero25 = target25 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact hbit ⟨i, hi⟩
  have rep := get_rep25 w C.output
  rw [et] at rep
  exact rep.resolve_right (fun hn => hn target25_proper)

private lemma live25_sep {k S} (h : Live25 k S) (y n : Nat)
    (hy : target25.getLsbD y = true) (hn : target25.getLsbD n = false) :
    ∃ a ∈ S, a.getLsbD y = true ∧ a.getLsbD n = false := by
  induction k generalizing S with
  | zero => subst h; exact ⟨target25, by simp, hy, hn⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, rfl, _, _, _, _, tail⟩ := h
    obtain ⟨x, hx, hxy, hxn⟩ := ih tail
    rcases Finset.mem_insert.mp hx with rfl | hU
    · cases d with
      | false =>
        simp only [bin25, reduceCtorEq, ite_false, BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hxy hxn
        rcases hxn with ha | hb
        · exact ⟨a, Finset.mem_insert_self _ _, hxy.1, ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hxy.2, hb⟩
      | true =>
        simp only [bin25, ite_true, BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hxy hxn
        rcases hxy with ha | hb
        · exact ⟨a, Finset.mem_insert_self _ _, ha, hxn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hb, hxn.2⟩
    · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), hxy, hxn⟩

def pairYes : List Nat := [0,0,0,0,0,5,5,5,5,5,8,8,8,8,8,14,14,14,14,14]
def pairNo  : List Nat := [3,4,9,10,13,3,4,9,10,13,3,4,9,10,13,3,4,9,10,13]

def gatherNat (a : W25) : List Nat → Nat
  | [] => 0
  | idx :: rest => 2 * gatherNat a rest + (if a.getLsbD idx then 1 else 0)

def gather (idxs : List Nat) (a : W25) : B := BitVec.ofNat 20 (gatherNat a idxs)

def proj (a : W25) : Sig := (gather pairYes a, gather pairNo a)

private lemma gatherNat_testBit (a : W25) (idxs : List Nat) (i : Nat) (hi : i < idxs.length) :
    (gatherNat a idxs).testBit i = a.getLsbD (idxs.getD i 0) := by
  induction idxs generalizing i with
  | nil => simp at hi
  | cons idx rest ih =>
    cases i with
    | zero =>
      simp only [gatherNat, List.getD_cons_zero]
      cases h : a.getLsbD idx <;> simp [Nat.testBit_zero]
    | succ i =>
      simp only [gatherNat, List.getD_cons_succ, List.length_cons] at hi ⊢
      have hdiv : (2 * gatherNat a rest + if a.getLsbD idx then 1 else 0) / 2 = gatherNat a rest := by
        cases a.getLsbD idx <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv]
      exact ih i (by omega)

private lemma gather_bit_len (idxs : List Nat) (hlen : idxs.length = 20) (a : W25) (i : Nat) (hi : i < 20) :
    (gather idxs a).getLsbD i = a.getLsbD (idxs.getD i 0) := by
  simp only [gather, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  exact gatherNat_testBit a idxs i (by omega)

private lemma pairYes_len : pairYes.length = 20 := rfl
private lemma pairNo_len : pairNo.length = 20 := rfl

private lemma proj_bin (d : Bool) (a b : W25) : proj (bin25 d a b) = bin d (proj a) (proj b) := by
  cases d <;> apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp [proj, bin, bin25, gather_bit_len pairYes pairYes_len _ i hi, gather_bit_len pairNo pairNo_len _ i hi]

private lemma proj_target : proj target25 = target := by decide +kernel

private lemma live_project_drop {k S} (h : Live25 k S) :
    ∃ k' P, k' + (S.filter fun x => proj x = zero).card ≤ k ∧
      Live k' 0 P ∧ ∀ x ∈ P, ∃ y ∈ S, proj y = x := by
  induction k generalizing S with
  | zero =>
    subst h
    have hnz : proj target25 ≠ zero := by rw [proj_target]; exact target_proper.1
    refine ⟨0, {target}, ?_, Live.stop, ?_⟩
    · simp [hnz]
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact ⟨target25, Finset.mem_singleton_self _, proj_target⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, rfl, _, _, _, hfresh, tail⟩ := h
    obtain ⟨k', P, hcard, hliveP, hmemP⟩ := ih tail
    let g := bin25 d a b
    let Scur := insert a (insert b U)
    let Snext := insert g U
    let Z := Scur.filter fun x => proj x = zero
    let Z' := Snext.filter fun x => proj x = zero
    have hZ_step : Z.card ≤ Z'.card + 1 := by
      let Zu := U.filter fun x => proj x = zero
      have hZ_eq : Z ⊆ insert a (insert b Zu) := by
        intro x hx
        simp only [Z, Scur, Finset.mem_filter, Finset.mem_insert] at hx
        rcases hx.1 with rfl | rfl | hxU
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxU, hx.2⟩))
      have hZu_sub : Zu ⊆ Z' := by
        intro x hx
        simp only [Zu, Finset.mem_filter] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx.1, hx.2⟩
      by_cases ha : proj a = zero
      · by_cases hb : proj b = zero
        · have hg0 : proj g = zero := by
            show proj (bin25 d a b) = zero
            rw [proj_bin, ha, hb]; cases d <;> simp [bin, zero]
          have hgZ' : g ∈ Z' := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hg0⟩
          have hgZu : g ∉ Zu := fun hm => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mp hm).1))
          have hcard' : Zu.card + 1 ≤ Z'.card := by
            have hsub : insert g Zu ⊆ Z' := Finset.insert_subset hgZ' hZu_sub
            have hc := Finset.card_le_card hsub
            rwa [Finset.card_insert_of_notMem hgZu] at hc
          have h1 := Finset.card_le_card hZ_eq
          have h2 := Finset.card_insert_le a (insert b Zu)
          have h3 := Finset.card_insert_le b Zu
          omega
        · have hZ_sub : Z ⊆ insert a Zu := by
            intro x hx
            simp only [Z, Scur, Finset.mem_filter, Finset.mem_insert] at hx
            rcases hx.1 with rfl | rfl | hxU
            · exact Finset.mem_insert_self _ _
            · exact False.elim (hb hx.2)
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxU, hx.2⟩)
          have h1 := Finset.card_le_card hZ_sub
          have h2 := Finset.card_insert_le a Zu
          have h3 := Finset.card_le_card hZu_sub
          omega
      · by_cases hb : proj b = zero
        · have hZ_sub : Z ⊆ insert b Zu := by
            intro x hx
            simp only [Z, Scur, Finset.mem_filter, Finset.mem_insert] at hx
            rcases hx.1 with rfl | rfl | hxU
            · exact False.elim (ha hx.2)
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxU, hx.2⟩)
          have h1 := Finset.card_le_card hZ_sub
          have h2 := Finset.card_insert_le b Zu
          have h3 := Finset.card_le_card hZu_sub
          omega
        · have hZ_sub : Z ⊆ Zu := by
            intro x hx
            simp only [Z, Scur, Finset.mem_filter, Finset.mem_insert] at hx
            rcases hx.1 with rfl | rfl | hxU
            · exact False.elim (ha hx.2)
            · exact False.elim (hb hx.2)
            · exact Finset.mem_filter.mpr ⟨hxU, hx.2⟩
          have h1 := Finset.card_le_card hZ_sub
          have h3 := Finset.card_le_card hZu_sub
          omega

    have hcard' : k' + Z'.card ≤ k := hcard
    by_cases hcov : ∀ x ∈ P, ∃ y ∈ Scur, proj y = x
    · exact ⟨k', P, show k' + Z.card ≤ k + 1 by omega, hliveP, hcov⟩
    ·
      have hpgP : proj g ∈ P := by
        by_contra hnot
        apply hcov
        intro x hx
        obtain ⟨y, hyS', hyx⟩ := hmemP x hx
        rcases Finset.mem_insert.mp hyS' with rfl | hyU
        · exact False.elim (hnot (hyx ▸ hx))
        · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyU), hyx⟩
      have hpg_fresh : ∀ y ∈ Scur, proj y ≠ proj g := by
        intro y hy heq
        apply hcov
        intro x hx
        obtain ⟨z, hzS', hzx⟩ := hmemP x hx
        rcases Finset.mem_insert.mp hzS' with rfl | hzU
        · exact ⟨y, hy, heq.trans hzx⟩
        · exact ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzU), hzx⟩
      have hpg_prop : proper (proj g) := live_proper hliveP (proj g) hpgP
      have hpg_eq : proj g = bin d (proj a) (proj b) := proj_bin d a b
      have ha_prop : proper (proj a) := by
        constructor
        · intro ha0
          rw [ha0] at hpg_eq
          cases d
          · rw [bin_comm, (bin_laws _).2.2.1] at hpg_eq; exact hpg_prop.1 hpg_eq
          · rw [bin_comm, (bin_laws _).2.1] at hpg_eq
            exact hpg_fresh b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hpg_eq.symm
        · intro ha1
          rw [ha1] at hpg_eq
          cases d
          · rw [bin_comm, (bin_laws _).1] at hpg_eq
            exact hpg_fresh b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hpg_eq.symm
          · rw [bin_comm, (bin_laws _).2.2.2.1] at hpg_eq; exact hpg_prop.2 hpg_eq
      have hb_prop : proper (proj b) := by
        constructor
        · intro hb0
          rw [hb0] at hpg_eq
          cases d
          · rw [(bin_laws _).2.2.1] at hpg_eq; exact hpg_prop.1 hpg_eq
          · rw [(bin_laws _).2.1] at hpg_eq
            exact hpg_fresh a (Finset.mem_insert_self _ _) hpg_eq.symm
        · intro hb1
          rw [hb1] at hpg_eq
          cases d
          · rw [(bin_laws _).1] at hpg_eq
            exact hpg_fresh a (Finset.mem_insert_self _ _) hpg_eq.symm
          · rw [(bin_laws _).2.2.2.1] at hpg_eq; exact hpg_prop.2 hpg_eq
      have hab_ne : proj a ≠ proj b := by
        intro heq
        rw [heq] at hpg_eq
        cases d
        · rw [(bin_laws _).2.2.2.2.1] at hpg_eq
          exact hpg_fresh b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hpg_eq.symm
        · rw [(bin_laws _).2.2.2.2.2] at hpg_eq
          exact hpg_fresh b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hpg_eq.symm

      have hZ_le : Z.card ≤ Z'.card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Z, Scur, Finset.mem_filter, Finset.mem_insert] at hx
        rcases hx.1 with rfl | rfl | hxU
        · exact False.elim (ha_prop.1 hx.2)
        · exact False.elim (hb_prop.1 hx.2)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hxU, hx.2⟩
      let Up := P.erase (proj g)
      have hUp_sub : ∀ x ∈ Up, ∃ y ∈ Scur, proj y = x := by
        intro x hx
        obtain ⟨hne, hxP⟩ := Finset.mem_erase.mp hx
        obtain ⟨y, hyS', hyx⟩ := hmemP x hxP
        rcases Finset.mem_insert.mp hyS' with rfl | hyU
        · exact False.elim (hne hyx.symm)
        · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyU), hyx⟩
      have hfreshP : bin d (proj a) (proj b) ∉ insert (proj a) (insert (proj b) Up) := by
        rw [← hpg_eq]
        intro hh
        rcases Finset.mem_insert.mp hh with eq | hh
        · exact hpg_fresh a (Finset.mem_insert_self _ _) eq.symm
        rcases Finset.mem_insert.mp hh with eq | hUp
        · exact hpg_fresh b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) eq.symm
        · exact (Finset.mem_erase.mp hUp).1 rfl
      have htailP : Live k' 0 (insert (bin d (proj a) (proj b)) Up) := by
        rw [← hpg_eq]
        simpa [Up, Finset.insert_erase hpgP] using hliveP
      refine ⟨k' + 1, insert (proj a) (insert (proj b) Up), show k' + 1 + Z.card ≤ k + 1 by omega,
        Live.binary ha_prop hb_prop hab_ne hfreshP htailP, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨a, Finset.mem_insert_self _ _, rfl⟩
      rcases Finset.mem_insert.mp hx with rfl | hUp
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
      · exact hUp_sub x hUp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem excluded_sub :
    (List.range 64).all (fun m =>
      let v := pickBits raw m
      !(unionSep false v == top && decide (v.length ≤ 5 + 1)) || !search 5 0 v) = true := by
  decide +kernel

private lemma proj_raw25_mem : ∀ x ∈ raw25, proj x = zero ∨ proj x ∈ raw := by
  intro x hx
  simp only [raw25, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma dropped_nodup : ([raw25[3], raw25[4], raw25[6], raw25[7]] : List W25).Nodup := by decide

private lemma dropped_proj_zero : ∀ x ∈ ([raw25[3], raw25[4], raw25[6], raw25[7]] : List W25), proj x = zero := by
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

theorem refute_17318375 (C : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hsize : C.size ≤ 9)
    (hrep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17318375 (5 * i.val + j.val)) C) :
    False := by
  obtain ⟨k, S, hk, hlive, hsub⟩ := extract25 C.gates raw25 hm (circuit_target25 C hm hrep)
  have hleK : k ≤ 9 := hk.trans hsize
  have hmem_w3 : raw25[3] ∈ S := by
    obtain ⟨a, haS, hy, hn⟩ := live25_sep hlive 19 4 (by decide) (by decide)
    have haraw := hsub a haS
    have heq : a = raw25[3] := by
      simp only [raw25, List.mem_cons, List.mem_nil_iff, or_false] at haraw
      rcases haraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · rfl
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
    exact heq ▸ haS
  have hmem_w4 : raw25[4] ∈ S := by
    obtain ⟨a, haS, hy, hn⟩ := live25_sep hlive 24 4 (by decide) (by decide)
    have haraw := hsub a haS
    have heq : a = raw25[4] := by
      simp only [raw25, List.mem_cons, List.mem_nil_iff, or_false] at haraw
      rcases haraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · rfl
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
    exact heq ▸ haS
  have hmem_w6 : raw25[6] ∈ S := by
    obtain ⟨a, haS, hy, hn⟩ := live25_sep hlive 1 3 (by decide) (by decide)
    have haraw := hsub a haS
    have heq : a = raw25[6] := by
      simp only [raw25, List.mem_cons, List.mem_nil_iff, or_false] at haraw
      rcases haraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · rfl
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
    exact heq ▸ haS
  have hmem_w7 : raw25[7] ∈ S := by
    obtain ⟨a, haS, hy, hn⟩ := live25_sep hlive 2 3 (by decide) (by decide)
    have haraw := hsub a haS
    have heq : a = raw25[7] := by
      simp only [raw25, List.mem_cons, List.mem_nil_iff, or_false] at haraw
      rcases haraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
      · rfl
      · exfalso; revert hy hn; decide
      · exfalso; revert hy hn; decide
    exact heq ▸ haS
  have hdrop_sub : ([raw25[3], raw25[4], raw25[6], raw25[7]] : List W25).toFinset ⊆ S.filter (fun x => proj x = zero) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have h0 := dropped_proj_zero x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    refine Finset.mem_filter.mpr ⟨?_, h0⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact hmem_w3
    · exact hmem_w4
    · exact hmem_w6
    · exact hmem_w7
  have hdrop_card : 4 ≤ (S.filter (fun x => proj x = zero)).card := by
    have h1 := Finset.card_le_card hdrop_sub
    rw [List.toFinset_card_of_nodup dropped_nodup] at h1
    simpa using h1
  obtain ⟨ksub, P, hcard, hliveP, hmemP⟩ := live_project_drop hlive
  have hksub : ksub ≤ 5 := by omega
  have hP_sub : ∀ x ∈ P, x ∈ raw := by
    intro x hx
    obtain ⟨y, hyS, rfl⟩ := hmemP x hx
    have hp := live_proper hliveP (proj y) hx
    exact (proj_raw25_mem y (hsub y hyS)).resolve_left hp.1
  let v := raw.filter (fun a => decide (a ∈ P))
  have hv : v.Nodup := raw_nodup.filter _
  have eq : v.toFinset = P := by
    ext a
    simp only [v, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hP_sub a h, h⟩⟩
  obtain ⟨b, hb, cover⟩ := filter_eq_pickBits (fun a => decide (a ∈ P)) raw
  have bound : b < 64 := by simpa [raw] using hb
  have hit := search_complete hliveP 5 hksub v hv eq
  have hc : unionSep false v = top := by simpa using live_cover hliveP eq
  have sz := live_size hliveP
  rw [← eq, List.toFinset_card_of_nodup hv] at sz
  have len : v.length ≤ 5 + 1 := by omega
  have h := List.all_eq_true.mp excluded_sub b (List.mem_range.mpr bound)
  dsimp only at h
  rw [← cover] at h
  change (!(unionSep false v == top && decide (v.length ≤ 5 + 1)) || !search 5 0 v) = true at h
  simp [hc, len, hit] at h

end PEqualNP.Outside.L_meta_64133_aux.Core

theorem PEqualNP.Outside.L_meta_64133 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17318375 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, hm, _hreads, hsize, hrep⟩
  exact PEqualNP.Outside.L_meta_64133_aux.Core.refute_17318375 C hm hsize hrep
