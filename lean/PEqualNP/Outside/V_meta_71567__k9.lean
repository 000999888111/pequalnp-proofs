import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_71567__k9

abbrev B := BitVec 256
abbrev Sig := B × B
def top : B := BitVec.allOnes 256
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
  by_cases hi : i < 256
  · cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases ht : decide (0<t) <;>
      simp only [sep,neg,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 256 ≤ i)] at h

private lemma sep_binary (t d : Bool) (a b : Sig) (i : Nat)
    (h : (sep t (bin d a b)).getLsbD i = true) :
    (sep t a).getLsbD i = true ∨ (sep t b).getLsbD i = true := by
  by_cases hi : i < 256
  · cases t <;> cases d <;>
      cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases hu : b.1.getLsbD i <;> cases hv : b.2.getLsbD i <;>
      simp only [sep,bin,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,hu,hv] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 256 ≤ i)] at h

private lemma sep_weaken (t : Nat) (a : Sig) (i : Nat) (hi : i < 256)
    (h : (sep (decide (0<t)) a).getLsbD i = true) : (sep true a).getLsbD i = true := by
  cases ht : decide (0<t) <;> cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
    simp only [sep,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h

private lemma live_sep {k t S} (h : Live k t S) (i : Nat) (hi : i < 256) :
    ∃ a ∈ S, (sep (decide (0<t)) a).getLsbD i = true := by
  induction h using liveInd with
  | stop =>
    refine ⟨target,by simp,?_⟩
    change (BitVec.allOnes 256 &&& ~~~(0 : B)).getLsbD i = true
    rw [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_allOnes (v := 256)] <;> simp [hi]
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

def bit (side : Bool) (i : Fin 256) (a : Sig) : Bool :=
  (if side then a.1 else a.2).getLsbD i.val

private lemma bit_zero (s i) : bit s i zero = false := by cases s <;> simp [bit,zero]
private lemma bit_one (s i) : bit s i one = true := by
  cases s <;> change (BitVec.allOnes 256).getLsbD i.val = true <;> rw [BitVec.getLsbD_allOnes] <;> simp
private lemma bit_neg (s i) (a : Sig) : bit s i (neg a) = !(bit s i a) := by
  cases s <;> simp only [bit,neg,reduceCtorEq,ite_true,ite_false,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (s i d) (a b : Sig) : bit s i (bin d a b) =
    (if d then bit s i a || bit s i b else bit s i a && bit s i b) := by
  cases s <;> cases d <;> simp only [bit,bin,reduceCtorEq,ite_true,ite_false,BitVec.getLsbD_and,BitVec.getLsbD_or]

private lemma b_read (s i) (w : List Sig) (j : Nat) :
    (w.map (bit s i)).getD j false = bit s i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _ _).symm
  | some a => rfl

private lemma run_bit (s i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit s i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit s i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _ _
    | cons a l ih =>
      change bit s i (bin false _ _) = (_ && _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _ _
    | cons a l ih =>
      change bit s i (bin true _ _) = (_ || _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit s i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _ _

private lemma execute_bits (gs : List Gate) (s i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit s i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit s i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit s i g w (hg g (by simp))]

def evalT (T : ℕ) (x : Fin 6 → Bool) := Nat.testBit T (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def sample (raw : List Sig) (s : Bool) (i : Fin 256) (j : Fin 6) := bit s i (raw.getD j.val zero)
private lemma sample_list (raw : List Sig) (raw_id : List.ofFn (fun j : Fin 6 => raw.getD j.val zero) = raw) (s i) : List.ofFn (sample raw s i) = raw.map (bit s i) := by
  calc
    _ = (List.ofFn (fun j : Fin 6 => raw.getD j.val zero)).map (bit s i) := by rw [List.map_ofFn]; rfl
    _ = _ := by rw [raw_id]

private lemma circuit_target (T : ℕ) (raw : List Sig) (raw_id : List.ofFn (fun j : Fin 6 => raw.getD j.val zero) = raw)
    (sample_ok : ∀ s i, evalT T (sample raw s i) = s) (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (he : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = evalT T x) : target ∈ execute C.gates raw := by
  let w := execute C.gates raw
  have project (s i) : bit s i (w.getD C.output zero) = s := by
    rw [←b_read]
    change ((execute C.gates raw).map _).getD C.output false = _
    rw [execute_bits _ _ _ _ (fun g hg => (h g hg).1)]
    have eq := he (sample raw s i)
    rw [sample_list raw raw_id,sample_ok] at eq
    exact eq
  have et : w.getD C.output zero = target := by
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have p := project true ⟨i,hi⟩
      change (w.getD C.output zero).1.getLsbD i = true at p
      change _ = (BitVec.allOnes _).getLsbD _
      simpa only [BitVec.getLsbD_allOnes,hi,decide_true] using p
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have p := project false ⟨i,hi⟩
      change (w.getD C.output zero).2.getLsbD i = false at p
      have hz : (0 : B).getLsbD i=false := by simp
      exact p.trans hz.symm
  have rep := get_rep w C.output
  rw [et] at rep
  exact rep.resolve_right (fun hn => hn target_proper)

private lemma necessary (raw : List Sig) (every_input : raw.all (fun a => unionSep true (raw.erase a) != top) = true) {k t S} (l : Live k t S) (hs : ∀ a ∈ S, a ∈ raw) : raw.toFinset=S := by
  ext a
  rw [List.mem_toFinset]
  refine ⟨fun hr => ?_,hs a⟩
  by_contra hn
  have fail := List.all_eq_true.mp every_input a hr
  have cov : unionSep true (raw.erase a) = top := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain ⟨b,hb,h⟩ := live_sep l i hi
    have ba : b ≠ a := fun he => hn (he ▸ hb)
    have hm := (List.mem_erase_of_ne ba).mpr (hs _ hb)
    have eq := (mem_unionSep true _ _).mpr ⟨b,hm,sep_weaken _ _ _ hi h⟩
    simpa only [top,BitVec.getLsbD_allOnes,hi,decide_true] using eq
  simp [cov] at fail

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

def Impossible (k t : Nat) (v : List Sig) : Prop :=
  ∀ m ≤ k, ¬ Live m t v.toFinset

lemma exclude_search {k t : Nat} {v : List Sig} (hv : v.Nodup) (hc : search k t v = false) :
    Impossible k t v := by
  intro m hm h
  exact Bool.false_ne_true (hc.symm.trans (search_complete h k hm v hv rfl))

def inputs : List Sig := [(0xdf5fd4ffeffffbfdfdff6fffd7dcffffffffffffe57ff66f6ffad6ffbfef7fed, 0x771b44c04903c2c58c2965331690ffed062fd7ec3aeb4468080242dbbaa73da8),
    (0xbcf52fbbdffefff6a3fdffe3fbbf7f630ff5c99a7fd93fdf9d7ff9feedd3bafb, 0xfa810932d678351681e45fc3c82d63424bd9e915d1b53af89054992ee553b2e3),
    (0xffbffbe7b7b9dfffdebafbdf7cebf99ef48b3665bfa6dfbfffb7effdf37dd537, 0xc8acb1c7a680dde102923885704ba112f4d4346b4cd4df72211865fdc168d517),
    (0xffafff47f5df345ffff3b55d7eefbe9ef02b3f659aa6c9b3faffef2172fdf7de, 0x27056e0715dc001effd3944c02c218bff12beb16f72fb19cc2602e2072dde2dc),
    (0x68e97fffffffaf8abf4ffc35ab3fcf618ff4cbda5ad929d1d57ffd57dc96aedf, 0x8d6876a9a1bf2e0a304aa810a93c0c39adf60efbaf5aef870380fd551c940e5f),
    (0x71e7ea38a4c5ebfc8c77f96b1f7afe06012441c2500160e2ef1809b477d0abf, 0x1cd61a238a4c1ab8c805631431a78e26feb35fdfff7fff9ffc000093477d0abf)]

lemma exclude_step {k t : Nat} {v : List Sig} {u b : List Sig → Bool} (hv : v.Nodup)
    (hu : ∀ w, u w = false → Impossible k (t-1) w)
    (hb : ∀ w, b w = false → Impossible k t w)
    (hc : stepTest k t v u b = false) : Impossible (k+1) t v := by
  intro m hm h
  have hu' : ∀ w, w.Nodup → ∀ j ≤ k, Live j (t-1) w.toFinset → u w = true := by
    intro w _ j hj r
    cases e : u w
    · exact (hu _ e j hj r).elim
    · rfl
  have hb' : ∀ w, w.Nodup → ∀ j ≤ k, Live j t w.toFinset → b w = true := by
    intro w _ j hj r
    cases e : b w
    · exact (hb _ e j hj r).elim
    · rfl
  exact Bool.false_ne_true (hc.symm.trans (reduced_step h hm hv rfl hu' hb'))

def col0 : Sig := inputs.getD 0 zero

def col1 : Sig := inputs.getD 1 zero

def col2 : Sig := inputs.getD 2 zero

def col3 : Sig := inputs.getD 3 zero

def col4 : Sig := inputs.getD 4 zero

def col5 : Sig := inputs.getD 5 zero

def wires0 : List Sig := [neg col0, col1, col2, col3, col4, col5]

def wires1 : List Sig := [neg col0, col0, col1, col2, col3, col4, col5]

def wires2 : List Sig := [neg col1, col0, col2, col3, col4, col5]

def wires3 : List Sig := [neg col1, col1, col0, col2, col3, col4, col5]

def wires4 : List Sig := [neg col2, col0, col1, col3, col4, col5]

def wires5 : List Sig := [neg col2, col2, col0, col1, col3, col4, col5]

def wires6 : List Sig := [neg col3, col0, col1, col2, col4, col5]

def wires7 : List Sig := [neg col3, col3, col0, col1, col2, col4, col5]

def wires8 : List Sig := [neg col4, col0, col1, col2, col3, col5]

def wires9 : List Sig := [neg col4, col4, col0, col1, col2, col3, col5]

def wires10 : List Sig := [neg col5, col0, col1, col2, col3, col4]

def wires11 : List Sig := [neg col5, col5, col0, col1, col2, col3, col4]

def wires12 : List Sig := [bin false col0 col1, col2, col3, col4, col5]

def wires13 : List Sig := [bin false col0 col1, col0, col2, col3, col4, col5]

def wires14 : List Sig := [bin false col0 col1, col1, col2, col3, col4, col5]

def wires15 : List Sig := [bin false col0 col1, col0, col1, col2, col3, col4, col5]

def wires16 : List Sig := [bin true col0 col1, col2, col3, col4, col5]

def wires17 : List Sig := [bin true col0 col1, col0, col2, col3, col4, col5]

def wires18 : List Sig := [bin true col0 col1, col1, col2, col3, col4, col5]

def wires19 : List Sig := [bin true col0 col1, col0, col1, col2, col3, col4, col5]

def wires20 : List Sig := [bin false col0 col2, col1, col3, col4, col5]

def wires21 : List Sig := [bin false col0 col2, col0, col1, col3, col4, col5]

def wires22 : List Sig := [bin false col0 col2, col2, col1, col3, col4, col5]

def wires23 : List Sig := [bin false col0 col2, col0, col2, col1, col3, col4, col5]

def wires24 : List Sig := [bin true col0 col2, col1, col3, col4, col5]

def wires25 : List Sig := [bin true col0 col2, col0, col1, col3, col4, col5]

def wires26 : List Sig := [bin true col0 col2, col2, col1, col3, col4, col5]

def wires27 : List Sig := [bin true col0 col2, col0, col2, col1, col3, col4, col5]

def wires28 : List Sig := [bin false col0 col3, col1, col2, col4, col5]

def wires29 : List Sig := [bin false col0 col3, col0, col1, col2, col4, col5]

def wires30 : List Sig := [bin false col0 col3, col3, col1, col2, col4, col5]

def wires31 : List Sig := [bin false col0 col3, col0, col3, col1, col2, col4, col5]

def wires32 : List Sig := [bin true col0 col3, col1, col2, col4, col5]

def wires33 : List Sig := [bin true col0 col3, col0, col1, col2, col4, col5]

def wires34 : List Sig := [bin true col0 col3, col3, col1, col2, col4, col5]

def wires35 : List Sig := [bin true col0 col3, col0, col3, col1, col2, col4, col5]

def wires36 : List Sig := [bin false col0 col4, col1, col2, col3, col5]

def wires37 : List Sig := [bin false col0 col4, col0, col1, col2, col3, col5]

def wires38 : List Sig := [bin false col0 col4, col4, col1, col2, col3, col5]

def wires39 : List Sig := [bin false col0 col4, col0, col4, col1, col2, col3, col5]

def wires40 : List Sig := [bin true col0 col4, col1, col2, col3, col5]

def wires41 : List Sig := [bin true col0 col4, col0, col1, col2, col3, col5]

def wires42 : List Sig := [bin true col0 col4, col4, col1, col2, col3, col5]

def wires43 : List Sig := [bin true col0 col4, col0, col4, col1, col2, col3, col5]

def wires44 : List Sig := [bin false col0 col5, col1, col2, col3, col4]

def wires45 : List Sig := [bin false col0 col5, col0, col1, col2, col3, col4]

def wires46 : List Sig := [bin false col0 col5, col5, col1, col2, col3, col4]

def wires47 : List Sig := [bin false col0 col5, col0, col5, col1, col2, col3, col4]

def wires48 : List Sig := [bin true col0 col5, col1, col2, col3, col4]

def wires49 : List Sig := [bin true col0 col5, col0, col1, col2, col3, col4]

def wires50 : List Sig := [bin true col0 col5, col5, col1, col2, col3, col4]

def wires51 : List Sig := [bin true col0 col5, col0, col5, col1, col2, col3, col4]

def wires52 : List Sig := [bin false col1 col2, col0, col3, col4, col5]

def wires53 : List Sig := [bin false col1 col2, col1, col0, col3, col4, col5]

def wires54 : List Sig := [bin false col1 col2, col2, col0, col3, col4, col5]

def wires55 : List Sig := [bin false col1 col2, col1, col2, col0, col3, col4, col5]

def wires56 : List Sig := [bin true col1 col2, col0, col3, col4, col5]

def wires57 : List Sig := [bin true col1 col2, col1, col0, col3, col4, col5]

def wires58 : List Sig := [bin true col1 col2, col2, col0, col3, col4, col5]

def wires59 : List Sig := [bin true col1 col2, col1, col2, col0, col3, col4, col5]

def wires60 : List Sig := [bin false col1 col3, col0, col2, col4, col5]

def wires61 : List Sig := [bin false col1 col3, col1, col0, col2, col4, col5]

def wires62 : List Sig := [bin false col1 col3, col3, col0, col2, col4, col5]

def wires63 : List Sig := [bin false col1 col3, col1, col3, col0, col2, col4, col5]

def wires64 : List Sig := [bin true col1 col3, col0, col2, col4, col5]

def wires65 : List Sig := [bin true col1 col3, col1, col0, col2, col4, col5]

def wires66 : List Sig := [bin true col1 col3, col3, col0, col2, col4, col5]

def wires67 : List Sig := [bin true col1 col3, col1, col3, col0, col2, col4, col5]

def wires68 : List Sig := [bin false col1 col4, col0, col2, col3, col5]

def wires69 : List Sig := [bin false col1 col4, col1, col0, col2, col3, col5]

def wires70 : List Sig := [bin false col1 col4, col4, col0, col2, col3, col5]

def wires71 : List Sig := [bin false col1 col4, col1, col4, col0, col2, col3, col5]

def wires72 : List Sig := [bin true col1 col4, col0, col2, col3, col5]

def wires73 : List Sig := [bin true col1 col4, col1, col0, col2, col3, col5]

def wires74 : List Sig := [bin true col1 col4, col4, col0, col2, col3, col5]

def wires75 : List Sig := [bin true col1 col4, col1, col4, col0, col2, col3, col5]

def wires76 : List Sig := [bin false col1 col5, col0, col2, col3, col4]

def wires77 : List Sig := [bin false col1 col5, col1, col0, col2, col3, col4]

def wires78 : List Sig := [bin false col1 col5, col5, col0, col2, col3, col4]

def wires79 : List Sig := [bin false col1 col5, col1, col5, col0, col2, col3, col4]

def wires80 : List Sig := [bin true col1 col5, col0, col2, col3, col4]

def wires81 : List Sig := [bin true col1 col5, col1, col0, col2, col3, col4]

def wires82 : List Sig := [bin true col1 col5, col5, col0, col2, col3, col4]

def wires83 : List Sig := [bin true col1 col5, col1, col5, col0, col2, col3, col4]

def wires84 : List Sig := [bin false col2 col3, col0, col1, col4, col5]

def wires85 : List Sig := [bin false col2 col3, col2, col0, col1, col4, col5]

def wires86 : List Sig := [bin false col2 col3, col3, col0, col1, col4, col5]

def wires87 : List Sig := [bin false col2 col3, col2, col3, col0, col1, col4, col5]

def wires88 : List Sig := [bin true col2 col3, col0, col1, col4, col5]

def wires89 : List Sig := [bin true col2 col3, col2, col0, col1, col4, col5]

def wires90 : List Sig := [bin true col2 col3, col3, col0, col1, col4, col5]

def wires91 : List Sig := [bin true col2 col3, col2, col3, col0, col1, col4, col5]

def wires92 : List Sig := [bin false col2 col4, col0, col1, col3, col5]

def wires93 : List Sig := [bin false col2 col4, col2, col0, col1, col3, col5]

def wires94 : List Sig := [bin false col2 col4, col4, col0, col1, col3, col5]

def wires95 : List Sig := [bin false col2 col4, col2, col4, col0, col1, col3, col5]

def wires96 : List Sig := [bin true col2 col4, col0, col1, col3, col5]

def wires97 : List Sig := [bin true col2 col4, col2, col0, col1, col3, col5]

def wires98 : List Sig := [bin true col2 col4, col4, col0, col1, col3, col5]

def wires99 : List Sig := [bin true col2 col4, col2, col4, col0, col1, col3, col5]

def wires100 : List Sig := [bin false col2 col5, col0, col1, col3, col4]

def wires101 : List Sig := [bin false col2 col5, col2, col0, col1, col3, col4]

def wires102 : List Sig := [bin false col2 col5, col5, col0, col1, col3, col4]

def wires103 : List Sig := [bin false col2 col5, col2, col5, col0, col1, col3, col4]

def wires104 : List Sig := [bin true col2 col5, col0, col1, col3, col4]

def wires105 : List Sig := [bin true col2 col5, col2, col0, col1, col3, col4]

def wires106 : List Sig := [bin true col2 col5, col5, col0, col1, col3, col4]

def wires107 : List Sig := [bin true col2 col5, col2, col5, col0, col1, col3, col4]

def wires108 : List Sig := [bin false col3 col4, col0, col1, col2, col5]

def wires109 : List Sig := [bin false col3 col4, col3, col0, col1, col2, col5]

def wires110 : List Sig := [bin false col3 col4, col4, col0, col1, col2, col5]

def wires111 : List Sig := [bin false col3 col4, col3, col4, col0, col1, col2, col5]

def wires112 : List Sig := [bin true col3 col4, col0, col1, col2, col5]

def wires113 : List Sig := [bin true col3 col4, col3, col0, col1, col2, col5]

def wires114 : List Sig := [bin true col3 col4, col4, col0, col1, col2, col5]

def wires115 : List Sig := [bin true col3 col4, col3, col4, col0, col1, col2, col5]

def wires116 : List Sig := [bin false col3 col5, col0, col1, col2, col4]

def wires117 : List Sig := [bin false col3 col5, col3, col0, col1, col2, col4]

def wires118 : List Sig := [bin false col3 col5, col5, col0, col1, col2, col4]

def wires119 : List Sig := [bin false col3 col5, col3, col5, col0, col1, col2, col4]

def wires120 : List Sig := [bin true col3 col5, col0, col1, col2, col4]

def wires121 : List Sig := [bin true col3 col5, col3, col0, col1, col2, col4]

def wires122 : List Sig := [bin true col3 col5, col5, col0, col1, col2, col4]

def wires123 : List Sig := [bin true col3 col5, col3, col5, col0, col1, col2, col4]

def wires124 : List Sig := [bin false col4 col5, col0, col1, col2, col3]

def wires125 : List Sig := [bin false col4 col5, col4, col0, col1, col2, col3]

def wires126 : List Sig := [bin false col4 col5, col5, col0, col1, col2, col3]

def wires127 : List Sig := [bin false col4 col5, col4, col5, col0, col1, col2, col3]

def wires128 : List Sig := [bin true col4 col5, col0, col1, col2, col3]

def wires129 : List Sig := [bin true col4 col5, col4, col0, col1, col2, col3]

def wires130 : List Sig := [bin true col4 col5, col5, col0, col1, col2, col3]

def wires131 : List Sig := [bin true col4 col5, col4, col5, col0, col1, col2, col3]

def outsideTable (vs : List (List Sig)) (w : List Sig) : Bool := decide (w ∉ vs)

lemma tableBound {g r : ℕ} {vs : List (List Sig)}
    (h : ∀ w ∈ vs, Impossible g r w) (w : List Sig) (hw : outsideTable vs w = false) :
    Impossible g r w := h w (by simpa [outsideTable] using hw)

def collectionUnused : List (List Sig) := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma membersUnused : ∀ w ∈ collectionUnused, Impossible 7 8 w := by
  intro w hw
  simp [collectionUnused] at hw

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires15R0 : Impossible 7 0 wires15 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires19R0 : Impossible 7 0 wires19 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires23R0 : Impossible 7 0 wires23 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires27R0 : Impossible 7 0 wires27 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires31R0 : Impossible 7 0 wires31 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires35R0 : Impossible 7 0 wires35 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires39R0 : Impossible 7 0 wires39 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires43R0 : Impossible 7 0 wires43 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires45R0 : Impossible 7 0 wires45 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires47R0 : Impossible 7 0 wires47 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires51R0 : Impossible 7 0 wires51 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires55R0 : Impossible 7 0 wires55 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires59R0 : Impossible 7 0 wires59 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires63R0 : Impossible 7 0 wires63 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires67R0 : Impossible 7 0 wires67 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires69R0 : Impossible 7 0 wires69 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires71R0 : Impossible 7 0 wires71 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires75R0 : Impossible 7 0 wires75 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires77R0 : Impossible 7 0 wires77 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires79R0 : Impossible 7 0 wires79 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires83R0 : Impossible 7 0 wires83 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires85R0 : Impossible 7 0 wires85 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires87R0 : Impossible 7 0 wires87 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires91R0 : Impossible 7 0 wires91 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires95R0 : Impossible 7 0 wires95 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires99R0 : Impossible 7 0 wires99 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires101R0 : Impossible 7 0 wires101 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires103R0 : Impossible 7 0 wires103 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires107R0 : Impossible 7 0 wires107 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires111R0 : Impossible 7 0 wires111 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires115R0 : Impossible 7 0 wires115 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires119R0 : Impossible 7 0 wires119 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires121R0 : Impossible 7 0 wires121 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires123R0 : Impossible 7 0 wires123 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires127R0 : Impossible 7 0 wires127 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires129R0 : Impossible 7 0 wires129 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires131R0 : Impossible 7 0 wires131 :=
  exclude_search (by decide +kernel) (by decide +kernel)

def collectionBinary0 : List (List Sig) := [wires15, wires19, wires23, wires27, wires31, wires35, wires39, wires43, wires45, wires47, wires51, wires55, wires59, wires63, wires67, wires69, wires71, wires75, wires77, wires79, wires83, wires85, wires87, wires91, wires95, wires99, wires101, wires103, wires107, wires111, wires115, wires119, wires121, wires123, wires127, wires129, wires131]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma membersBinary0 : ∀ w ∈ collectionBinary0, Impossible 7 0 w := by
  intro w hw
  simp only [collectionBinary0, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wires15R0
  · exact wires19R0
  · exact wires23R0
  · exact wires27R0
  · exact wires31R0
  · exact wires35R0
  · exact wires39R0
  · exact wires43R0
  · exact wires45R0
  · exact wires47R0
  · exact wires51R0
  · exact wires55R0
  · exact wires59R0
  · exact wires63R0
  · exact wires67R0
  · exact wires69R0
  · exact wires71R0
  · exact wires75R0
  · exact wires77R0
  · exact wires79R0
  · exact wires83R0
  · exact wires85R0
  · exact wires87R0
  · exact wires91R0
  · exact wires95R0
  · exact wires99R0
  · exact wires101R0
  · exact wires103R0
  · exact wires107R0
  · exact wires111R0
  · exact wires115R0
  · exact wires119R0
  · exact wires121R0
  · exact wires123R0
  · exact wires127R0
  · exact wires129R0
  · exact wires131R0

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma excludes0 : Impossible 8 0 inputs :=
  exclude_step (u := (fun _ => true)) (b := outsideTable collectionBinary0) (by decide +kernel)
    (by intro w h; contradiction) (tableBound membersBinary0) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires1R0 : Impossible 7 0 wires1 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires3R0 : Impossible 7 0 wires3 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires5R0 : Impossible 7 0 wires5 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires7R0 : Impossible 7 0 wires7 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires9R0 : Impossible 7 0 wires9 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires11R0 : Impossible 7 0 wires11 :=
  exclude_search (by decide +kernel) (by decide +kernel)

def collectionUnary1 : List (List Sig) := [wires1, wires3, wires5, wires7, wires9, wires11]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma membersUnary1 : ∀ w ∈ collectionUnary1, Impossible 7 0 w := by
  intro w hw
  simp only [collectionUnary1, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact wires1R0
  · exact wires3R0
  · exact wires5R0
  · exact wires7R0
  · exact wires9R0
  · exact wires11R0

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires15R1 : Impossible 7 1 wires15 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires19R1 : Impossible 7 1 wires19 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires23R1 : Impossible 7 1 wires23 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires27R1 : Impossible 7 1 wires27 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires31R1 : Impossible 7 1 wires31 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires35R1 : Impossible 7 1 wires35 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires39R1 : Impossible 7 1 wires39 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires43R1 : Impossible 7 1 wires43 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires45R1 : Impossible 7 1 wires45 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires47R1 : Impossible 7 1 wires47 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires51R1 : Impossible 7 1 wires51 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires55R1 : Impossible 7 1 wires55 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires59R1 : Impossible 7 1 wires59 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires63R1 : Impossible 7 1 wires63 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires67R1 : Impossible 7 1 wires67 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires69R1 : Impossible 7 1 wires69 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires71R1 : Impossible 7 1 wires71 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires75R1 : Impossible 7 1 wires75 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires77R1 : Impossible 7 1 wires77 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires79R1 : Impossible 7 1 wires79 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires83R1 : Impossible 7 1 wires83 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires85R1 : Impossible 7 1 wires85 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires87R1 : Impossible 7 1 wires87 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires91R1 : Impossible 7 1 wires91 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires95R1 : Impossible 7 1 wires95 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires99R1 : Impossible 7 1 wires99 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires101R1 : Impossible 7 1 wires101 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires103R1 : Impossible 7 1 wires103 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires107R1 : Impossible 7 1 wires107 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires111R1 : Impossible 7 1 wires111 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires115R1 : Impossible 7 1 wires115 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires119R1 : Impossible 7 1 wires119 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires121R1 : Impossible 7 1 wires121 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires123R1 : Impossible 7 1 wires123 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires127R1 : Impossible 7 1 wires127 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires129R1 : Impossible 7 1 wires129 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires131R1 : Impossible 7 1 wires131 :=
  exclude_search (by decide +kernel) (by decide +kernel)

def collectionBinary1 : List (List Sig) := [wires15, wires19, wires23, wires27, wires31, wires35, wires39, wires43, wires45, wires47, wires51, wires55, wires59, wires63, wires67, wires69, wires71, wires75, wires77, wires79, wires83, wires85, wires87, wires91, wires95, wires99, wires101, wires103, wires107, wires111, wires115, wires119, wires121, wires123, wires127, wires129, wires131]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma membersBinary1 : ∀ w ∈ collectionBinary1, Impossible 7 1 w := by
  intro w hw
  simp only [collectionBinary1, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wires15R1
  · exact wires19R1
  · exact wires23R1
  · exact wires27R1
  · exact wires31R1
  · exact wires35R1
  · exact wires39R1
  · exact wires43R1
  · exact wires45R1
  · exact wires47R1
  · exact wires51R1
  · exact wires55R1
  · exact wires59R1
  · exact wires63R1
  · exact wires67R1
  · exact wires69R1
  · exact wires71R1
  · exact wires75R1
  · exact wires77R1
  · exact wires79R1
  · exact wires83R1
  · exact wires85R1
  · exact wires87R1
  · exact wires91R1
  · exact wires95R1
  · exact wires99R1
  · exact wires101R1
  · exact wires103R1
  · exact wires107R1
  · exact wires111R1
  · exact wires115R1
  · exact wires119R1
  · exact wires121R1
  · exact wires123R1
  · exact wires127R1
  · exact wires129R1
  · exact wires131R1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma excludes1 : Impossible 8 1 inputs :=
  exclude_step (u := (outsideTable collectionUnary1)) (b := outsideTable collectionBinary1) (by decide +kernel)
    (tableBound membersUnary1) (tableBound membersBinary1) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires0R1 : Impossible 7 1 wires0 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires1R1 : Impossible 7 1 wires1 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires2R1 : Impossible 7 1 wires2 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires3R1 : Impossible 7 1 wires3 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires4R1 : Impossible 7 1 wires4 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires5R1 : Impossible 7 1 wires5 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires6R1 : Impossible 7 1 wires6 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires7R1 : Impossible 7 1 wires7 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires8R1 : Impossible 7 1 wires8 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires9R1 : Impossible 7 1 wires9 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires10R1 : Impossible 7 1 wires10 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires11R1 : Impossible 7 1 wires11 :=
  exclude_search (by decide +kernel) (by decide +kernel)

def collectionUnary2 : List (List Sig) := [wires0, wires1, wires2, wires3, wires4, wires5, wires6, wires7, wires8, wires9, wires10, wires11]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma membersUnary2 : ∀ w ∈ collectionUnary2, Impossible 7 1 w := by
  intro w hw
  simp only [collectionUnary2, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wires0R1
  · exact wires1R1
  · exact wires2R1
  · exact wires3R1
  · exact wires4R1
  · exact wires5R1
  · exact wires6R1
  · exact wires7R1
  · exact wires8R1
  · exact wires9R1
  · exact wires10R1
  · exact wires11R1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires45R2 : Impossible 7 2 wires45 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires69R2 : Impossible 7 2 wires69 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires77R2 : Impossible 7 2 wires77 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires85R2 : Impossible 7 2 wires85 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires101R2 : Impossible 7 2 wires101 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires121R2 : Impossible 7 2 wires121 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires129R2 : Impossible 7 2 wires129 :=
  exclude_search (by decide +kernel) (by decide +kernel)

def collectionBinary2 : List (List Sig) := [wires45, wires69, wires77, wires85, wires101, wires121, wires129]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma membersBinary2 : ∀ w ∈ collectionBinary2, Impossible 7 2 w := by
  intro w hw
  simp only [collectionBinary2, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wires45R2
  · exact wires69R2
  · exact wires77R2
  · exact wires85R2
  · exact wires101R2
  · exact wires121R2
  · exact wires129R2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma excludes2 : Impossible 8 2 inputs :=
  exclude_step (u := (outsideTable collectionUnary2)) (b := outsideTable collectionBinary2) (by decide +kernel)
    (tableBound membersUnary2) (tableBound membersBinary2) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires0R2 : Impossible 7 2 wires0 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires2R2 : Impossible 7 2 wires2 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires4R2 : Impossible 7 2 wires4 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires6R2 : Impossible 7 2 wires6 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires8R2 : Impossible 7 2 wires8 :=
  exclude_search (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma wires10R2 : Impossible 7 2 wires10 :=
  exclude_search (by decide +kernel) (by decide +kernel)

def collectionUnary3 : List (List Sig) := [wires0, wires2, wires4, wires6, wires8, wires10]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma membersUnary3 : ∀ w ∈ collectionUnary3, Impossible 7 2 w := by
  intro w hw
  simp only [collectionUnary3, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact wires0R2
  · exact wires2R2
  · exact wires4R2
  · exact wires6R2
  · exact wires8R2
  · exact wires10R2

def collectionBinary3 : List (List Sig) := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma membersBinary3 : ∀ w ∈ collectionBinary3, Impossible 7 3 w := by
  intro w hw
  simp [collectionBinary3] at hw

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma excludes3 : Impossible 8 3 inputs :=
  exclude_step (u := (outsideTable collectionUnary3)) (b := outsideTable collectionBinary3) (by decide +kernel)
    (tableBound membersUnary3) (tableBound membersBinary3) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem minimum (b : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (evalT 16755818889149456384) b) : 9 ≤ b := by
  by_contra! short
  obtain ⟨C, legal, size, correct⟩ := h
  have hlen : C.gates.length ≤ b := size
  have hit := circuit_target 16755818889149456384 inputs (by rfl) (by decide +kernel) C legal correct
  obtain ⟨l, t, S, hl, _, hrun, hs⟩ := extract C.gates inputs legal hit
  have eq := necessary inputs (by decide +kernel) hrun hs
  have bounds := live_size hrun
  have hcard : inputs.toFinset.card = 6 := by decide +kernel
  rw [← eq, hcard] at bounds
  have small : l ≤ 8 := by omega
  have possibilities : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases possibilities with rfl | rfl | rfl | rfl
  · exact excludes0 l small (eq ▸ hrun)
  · exact excludes1 l small (eq ▸ hrun)
  · exact excludes2 l small (eq ▸ hrun)
  · exact excludes3 l small (eq ▸ hrun)

end PEqualNP.Outside.V_meta_71567__k9

namespace PEqualNP.Outside.V_meta_71567__k9

def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [6, 10]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [12, 13]⟩], 14⟩

end PEqualNP.Outside.V_meta_71567__k9

theorem PEqualNP.Outside.V_meta_71567__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755818889149456384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755818889149456384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_71567__k9.upperCircuit, ?_, by decide, by decide +kernel⟩, PEqualNP.Outside.V_meta_71567__k9.minimum⟩
  simp [PEqualNP.Outside.V_meta_71567__k9.upperCircuit, PEqualNP.MetaComplexity.FanInTwo]
