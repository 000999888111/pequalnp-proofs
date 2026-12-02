import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Dedup
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125178__k11
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev B := BitVec 63
abbrev Sig := B × B
def top : B := BitVec.allOnes 63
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
  by_cases hi : i < 63
  · cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases ht : decide (0<t) <;>
      simp only [sep,neg,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 63 ≤ i)] at h

private lemma sep_binary (t d : Bool) (a b : Sig) (i : Nat)
    (h : (sep t (bin d a b)).getLsbD i = true) :
    (sep t a).getLsbD i = true ∨ (sep t b).getLsbD i = true := by
  by_cases hi : i < 63
  · cases t <;> cases d <;>
      cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases hu : b.1.getLsbD i <;> cases hv : b.2.getLsbD i <;>
      simp only [sep,bin,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,hu,hv] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 63 ≤ i)] at h

private lemma sep_weaken (t : Nat) (a : Sig) (i : Nat) (hi : i < 63)
    (h : (sep (decide (0<t)) a).getLsbD i = true) : (sep true a).getLsbD i = true := by
  cases ht : decide (0<t) <;> cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
    simp only [sep,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h

private lemma live_sep {k t S} (h : Live k t S) (i : Nat) (hi : i < 63) :
    ∃ a ∈ S, (sep (decide (0<t)) a).getLsbD i = true := by
  induction h using liveInd with
  | stop =>
    refine ⟨target,by simp,?_⟩
    change (BitVec.allOnes 63 &&& ~~~(0 : B)).getLsbD i = true
    rw [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_allOnes (v := 63)] <;> simp [hi]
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

def bit (side : Bool) (i : Fin 63) (a : Sig) : Bool :=
  (if side then a.1 else a.2).getLsbD i.val

private lemma bit_zero (s i) : bit s i zero = false := by cases s <;> simp [bit,zero]
private lemma bit_one (s i) : bit s i one = true := by
  cases s <;> change (BitVec.allOnes 63).getLsbD i.val = true <;> rw [BitVec.getLsbD_allOnes] <;> simp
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

def evalT {n : Nat} (T : ℕ) (x : Fin n → Bool) := Nat.testBit T (∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0)
def sample {n : Nat} (raw : List Sig) (s : Bool) (i : Fin 63) (j : Fin n) := bit s i (raw.getD j.val zero)
private lemma sample_list {n : Nat} (raw : List Sig) (raw_id : List.ofFn (fun j : Fin n => raw.getD j.val zero) = raw) (s i) : List.ofFn (sample (n := n) raw s i) = raw.map (bit s i) := by
  calc
    _ = (List.ofFn (fun j : Fin n => raw.getD j.val zero)).map (bit s i) := by rw [List.map_ofFn]; rfl
    _ = _ := by rw [raw_id]

private lemma necessaryMonotone (raw : List Sig) (every_input : raw.all (fun a => unionSep false (raw.erase a) != top) = true) {k S} (l : Live k 0 S) (hs : ∀ a ∈ S, a ∈ raw) : raw.toFinset=S := by
  ext a
  rw [List.mem_toFinset]
  refine ⟨fun hr => ?_,hs a⟩
  by_contra hn
  have fail := List.all_eq_true.mp every_input a hr
  have cov : unionSep false (raw.erase a) = top := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain ⟨b,hb,h⟩ := live_sep l i hi
    have ba : b ≠ a := fun he => hn (he ▸ hb)
    have hm := (List.mem_erase_of_ne ba).mpr (hs _ hb)
    have eq := (mem_unionSep false _ _).mpr ⟨b,hm,by simpa using h⟩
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
  let c := coverage (decide (0<t)) v
  scanPairs (slowBinary k t r v c) v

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
  exact scanPairs_complete _ ah bh hab h1 h2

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




def raw : List Sig := [((0 : B), ((0x3f01e28080001f : B))), (((0x7fffff00007fffff : B)), ((0x1e01e0 : B))), (((0x7f800000 : B)), ((0x1c0060873000200 : B))), (((0x180000000 : B)), ((0x1e00180004201c00 : B))), (((0x7e00000000 : B)), ((0x6000201100002000 : B))), (((0x8000000000 : B)), ((0xc0040841c000 : B))), ((0 : B), ((0x2241227021024421 : B))), (((0x60f800000 : B)), ((0x40249060c840040 : B))), (((0xff818001ffff : B)), ((0x4084008190002202 : B))), (((0x1800000000 : B)), ((0x908040842088884 : B))), (((0x7fff0020107e0000 : B)), ((0x10900000600008 : B))), (((0x4060000000 : B)), ((0x1020000000111110 : B)))]

def rowIndex (s : Bool) (i : Fin 63) : ℕ :=
  if s then ([8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10, 13, 13, 13, 13, 13, 16, 17, 17, 20, 20, 25, 25, 27, 27, 28, 29, 32, 8, 8, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10] : List ℕ).getD i.val 0
  else ([0, 2, 3, 4, 5, 6, 7, 9, 11, 14, 18, 21, 23, 26, 30, 33, 35, 6, 7, 9, 11, 22, 34, 1, 12, 15, 19, 31, 14, 12, 15, 2, 26, 1, 31, 15, 24, 0, 0, 2, 1, 12, 15, 19, 22, 24, 31, 34, 0, 1, 2, 3, 4, 5, 12, 14, 15, 18, 19, 21, 23, 24, 26] : List ℕ).getD i.val 0

def rowLeft (s : Bool) (i : Fin 63) : Fin 6 := Fin.ofNat 6 (rowIndex s i / 6)
def rowRight (s : Bool) (i : Fin 63) : Fin 6 := Fin.ofNat 6 (rowIndex s i % 6)
def truth (i j : Fin 6) : Bool := Nat.testBit 5269300480 (6 * i.val + j.val)

theorem raw_id : List.ofFn (fun j : Fin 12 => raw.getD j.val zero) = raw := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sample_agrees : ∀ s i, List.ofFn (sample (n := 12) raw s i) =
    PEqualNP.Represents.oneEach (rowLeft s i) (rowRight s i) ∧
    truth (rowLeft s i) (rowRight s i) = s := by
  decide +kernel

private lemma circuit_target (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (he : PEqualNP.Represents.Represents truth C) : target ∈ execute C.gates raw := by
  let w := execute C.gates raw
  have project (s i) : bit s i (w.getD C.output zero) = s := by
    rw [←b_read]
    change ((execute C.gates raw).map _).getD C.output false = _
    rw [execute_bits _ _ _ _ (fun g hg => (h g hg).1)]
    have eq := he (rowLeft s i) (rowRight s i)
    rw [← (sample_agrees s i).1] at eq
    rw [sample_list raw raw_id, (sample_agrees s i).2] at eq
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




def zeros (τ : Sig → Sig) (S : Finset Sig) : ℕ :=
  (S.filter fun a => τ a = zero).card

private lemma zeros_insert_le (τ : Sig → Sig) (a : Sig) (U : Finset Sig) :
    zeros τ (insert a U) ≤ zeros τ U + 1 := by
  unfold zeros
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_le _ _
  · omega

private lemma projected_zeros {τ : Sig → Sig} (τbin : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    (d : Bool) (a b : Sig) (U : Finset Sig) (hf : bin d a b ∉ U) :
    zeros τ (insert a (insert b U)) ≤ zeros τ (insert (bin d a b) U) +
      if τ a = zero ∨ τ b = zero then 1 else 0 := by
  have rise : zeros τ U ≤ zeros τ (insert (bin d a b) U) := by
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.subset_insert _ _)
  have za : zeros τ (insert a (insert b U)) ≤ zeros τ (insert b U) + 1 :=
    zeros_insert_le _ _ _
  have zb : zeros τ (insert b U) ≤ zeros τ U + 1 := zeros_insert_le _ _ _
  by_cases ha : τ a = zero <;> by_cases hb : τ b = zero
  · have hz : τ (bin d a b) = zero := by
      rw [τbin, ha, hb]
      cases d <;> simp [bin, zero]
    have count : zeros τ (insert (bin d a b) U) = zeros τ U + 1 := by
      unfold zeros
      rw [Finset.filter_insert, if_pos hz, Finset.card_insert_of_notMem]
      exact fun h => hf (Finset.mem_filter.mp h).1
    rw [if_pos (Or.inl ha), count]
    omega
  · have eq : zeros τ (insert b U) = zeros τ U := by
      unfold zeros
      rw [Finset.filter_insert, if_neg hb]
    rw [if_pos (Or.inl ha)]
    omega
  · have eq : zeros τ (insert a (insert b U)) = zeros τ (insert b U) := by
      unfold zeros
      rw [Finset.filter_insert, if_neg ha]
    rw [if_pos (Or.inr hb)]
    omega
  · have eq : zeros τ (insert a (insert b U)) = zeros τ U := by
      unfold zeros
      rw [Finset.filter_insert, if_neg ha, Finset.filter_insert, if_neg hb]
    rw [if_neg (not_or.mpr ⟨ha, hb⟩), eq, Nat.add_zero]
    exact rise


def pickBit (pick : Fin 63 → Fin 63) (a : B) : B :=
  (BitVec.ofBoolListLE (List.ofFn fun i => a.getLsbD (pick i).val)).cast List.length_ofFn

private theorem pickBit_lsb (pick : Fin 63 → Fin 63) (a : B) (i : ℕ) (hi : i < 63) :
    (pickBit pick a).getLsbD i = a.getLsbD (pick ⟨i,hi⟩).val := by
  simp only [pickBit, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some]

def project (pick : Bool → Fin 63 → Fin 63) (a : Sig) : Sig :=
  (pickBit (pick true) a.1, pickBit (pick false) a.2)

theorem project_target (pick : Bool → Fin 63 → Fin 63) : project pick target = target := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · change (pickBit (pick true) top).getLsbD i = top.getLsbD i
    rw [pickBit_lsb _ _ i hi]
    simp only [top, BitVec.getLsbD_allOnes, hi, (pick true ⟨i,hi⟩).isLt, decide_true]
  · change (pickBit (pick false) 0).getLsbD i = (0 : B).getLsbD i
    rw [pickBit_lsb _ _ i hi]
    change (0#63).getLsbD _ = (0#63).getLsbD _
    rw [BitVec.getLsbD_zero, BitVec.getLsbD_zero]

theorem project_bin (pick : Bool → Fin 63 → Fin 63) (d : Bool) (a b : Sig) :
    project pick (bin d a b) = bin d (project pick a) (project pick b) := by
  cases d <;> apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [bin, project, reduceCtorEq, ite_true, ite_false, pickBit_lsb, hi,
      BitVec.getLsbD_and, BitVec.getLsbD_or]




def sigLE (a b : Sig) : Bool :=
  a.1.toNat < b.1.toNat || (a.1 == b.1 && a.2.toNat <= b.2.toNat)

def mergeBy {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, as, bs => as ++ bs
  | _+1, [], bs => bs
  | _+1, as, [] => as
  | k+1, a::as, b::bs =>
    if le a b then a :: mergeBy le k as (b::bs) else b :: mergeBy le k (a::as) bs

def sortBy {α : Type} (le : α → α → Bool) : ℕ → List α → List α
  | 0, v => v
  | k+1, v =>
    if v.length ≤ 1 then v
    else
      let n := v.length / 2
      mergeBy le v.length (sortBy le k (v.take n)) (sortBy le k (v.drop n))

def ordered (v : List Sig) : List Sig := sortBy sigLE v.length v

def stateLE (a b : List Sig) : Bool :=
  match a, b with
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys => if x == y then stateLE xs ys else sigLE x y


def flatPairs {α β : Type} (f : α → α → List β) : List α → List β
  | [] => []
  | a::l => l.flatMap (f a) ++ flatPairs f l


private theorem allMoves {α β : Type} (p : α → Bool) (f : α → β)
    (r : β → Bool) (l : List α) :
    (l.filterMap (fun x => if p x then some (f x) else none)).any r =
      l.any (fun x => p x && r (f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h, ih]


private theorem flatPairs_any {α β : Type} (f : α → α → List β) (r : β → Bool) (v : List α) :
    (flatPairs f v).any r = scanPairs (fun a b => (f a b).any r) v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [flatPairs, scanPairs, List.any_flatMap, ih]


private theorem mem_reps_loop {α : Type} [BEq α] [LawfulBEq α]
    (x a : α) (l acc : List α) :
    x ∈ List.eraseRepsBy.loop (· == ·) a l acc ↔ x ∈ a :: (l ++ acc) := by
  induction l generalizing a acc with
  | nil => simp [List.eraseRepsBy.loop, or_comm]
  | cons b l ih =>
    by_cases h : a = b
    · subst b
      simp [List.eraseRepsBy.loop, ih]
    · have hFalse : (a == b) = false := by cases hBool : a == b <;> simp_all
      simp [List.eraseRepsBy.loop, hFalse, ih, or_comm, or_left_comm, or_assoc]

private theorem mem_reps {α : Type} [BEq α] [LawfulBEq α] (x : α) (l : List α) :
    x ∈ l.eraseReps ↔ x ∈ l := by
  cases l
  · rfl
  · simpa [List.eraseReps, List.eraseRepsBy] using mem_reps_loop x _ _ []

private theorem mergeBy_perm {α : Type} (le : α → α → Bool) (k : ℕ) (a b : List α) :
    (mergeBy le k a b).Perm (a++b) := by
  induction k generalizing a b with
  | zero => simp [mergeBy]
  | succ k ih =>
    cases a with
    | nil => simp [mergeBy]
    | cons h a =>
      cases b with
      | nil => simp [mergeBy]
      | cons j b =>
        by_cases hd : le h j
        · simpa [mergeBy, hd] using (ih a (j::b)).cons h
        · simp only [mergeBy, ite_eq_right hd]
          exact ((ih (h::a) b).cons j).trans List.perm_middle.symm

private theorem sortBy_perm {α : Type} (le : α → α → Bool) (n : ℕ) (l : List α) :
    (sortBy le n l).Perm l := by
  induction n generalizing l with
  | zero => simp [sortBy]
  | succ k ih =>
    unfold sortBy
    split
    · rfl
    · have hSplit := (ih (l.take (l.length / 2))).append (ih (l.drop (l.length / 2)))
      exact (mergeBy_perm _ _ _ _).trans (by simpa only [List.take_append_drop] using hSplit)



def gateChildren (k t : ℕ) (v rest : List Sig) (n : ℕ) (c : B) (g : Sig)
    (opts : List (List Sig)) : List (List Sig) :=
  let d := decide (0<t)
  let base := sep d g ||| c
  if !gateAvailable v g then []
  else if n = k-t then
    if base == top then [g::rest] else []
  else opts.filterMap fun h =>
    if decide (n + h.length + 1 ≤ k-t+1) && (base ||| unionSep d h == top)
    then some (g::(h ++ rest)) else none

private theorem gateChildren_any (k t : ℕ) (v rest : List Sig) (n : ℕ) (c : B)
    (g : Sig) (opts : List (List Sig)) (r : List Sig → Bool) :
    (gateChildren k t v rest n c g opts).any r = tryGate k t r v rest n c g opts := by
  unfold gateChildren tryGate
  cases h : gateAvailable v g <;> by_cases ht : n = k-t
  · simp [ht]
  · simp [ht]
  · by_cases hc : sep (decide (0<t)) g ||| c == top <;> simp [ht, hc]
  · simp only [h, Bool.not_true, Bool.false_eq_true, ite_false, ht, allMoves,
      Bool.true_and, Bool.and_true, Bool.and_assoc]

def binaryChildrenAt (k t : ℕ) (v : List Sig) (c : Cov) (a b : Sig) : List (List Sig) :=
  let d := decide (0<t)
  let mask := takeTwo c (sep d a) (sep d b)
  let rest := dropped [a,b] v
  gateChildren k t v rest (v.length-2) mask (bin false a b) [[],[a],[b],[a,b]] ++
    gateChildren k t v rest (v.length-2) mask (bin true a b) [[],[a],[b],[a,b]]

private theorem binaryChildrenAt_any (k t : ℕ) (v : List Sig) (c : Cov) (a b : Sig)
    (r : List Sig → Bool) :
    (binaryChildrenAt k t v c a b).any r = slowBinary k t r v c a b := by
  simp [binaryChildrenAt, gateChildren_any, slowBinary, allowedKeeps, special, List.filter_cons]

def binaryChildren (k t : ℕ) (v : List Sig) : List (List Sig) :=
  flatPairs (binaryChildrenAt k t v (coverage (decide (0<t)) v)) v

private theorem binaryChildren_any (k t : ℕ) (v : List Sig) (r : List Sig → Bool) :
    (binaryChildren k t v).any r = binaryMoves k t r v := by
  simp [binaryChildren, flatPairs_any, binaryChildrenAt_any, binaryMoves]

def unaryChildrenAt (k t : ℕ) (v : List Sig) (c : Cov) (a : Sig) : List (List Sig) :=
  let mask := takeOne c (sep (decide (0<t)) a)
  gateChildren k t v (dropped [a] v) (v.length-1) mask (neg a) [[],[a]]

def unaryChildren (k t : ℕ) (v : List Sig) : List (List Sig) :=
  v.flatMap (unaryChildrenAt k t v (coverage (decide (0<t)) v))

private theorem unaryChildren_any (k t : ℕ) (v : List Sig) (r : List Sig → Bool) :
    (unaryChildren k t v).any r = unaryMoves k t r v := by
  simp only [unaryChildren, unaryChildrenAt, gateChildren_any, unaryMoves, List.any_flatMap]
  congr 1

abbrev MixedState := ℕ × List Sig

def mixedChildren (k : ℕ) (q : MixedState) : List MixedState :=
  let (t,v) := q
  if t > k+1 ∨ v.length + t > k+2 then []
  else (if 0 < t then (unaryChildren k (t-1) v).map (fun w => (t-1,w)) else []) ++
    (if t ≤ k then (binaryChildren k t v).map (fun w => (t,w)) else [])

def mixedLE (a b : MixedState) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && stateLE a.2 b.2)

def mixedNext (k : ℕ) (l : List MixedState) : List MixedState :=
  let n := (l.flatMap (mixedChildren k)).map (fun (t,w) => (t,ordered w))
  (sortBy mixedLE n.length n).eraseReps

def solveMixed : ℕ → List MixedState → Bool
  | 0, l => l.contains (0,[target])
  | k+1, l => l.contains (0,[target]) || solveMixed k (mixedNext k l)

private theorem mem_mixedNext {l : List MixedState} {k t t' : ℕ} {v w : List Sig}
    (hv : (t,v) ∈ l) (hw : (t',w) ∈ mixedChildren k (t,v)) :
    (t',ordered w) ∈ mixedNext k l := by
  let n := (l.flatMap (mixedChildren k)).map (fun (t,w) => (t,ordered w))
  have hit : (t',ordered w) ∈ n := List.mem_map_of_mem (List.mem_flatMap.mpr ⟨(t,v),hv,hw⟩)
  exact (mem_reps _ _).mpr ((sortBy_perm mixedLE n.length n).mem_iff.mpr hit)

theorem mixedChildOfLive {k m t : ℕ} {v : List Sig} (hn : v.Nodup)
    (h : Live (m+1) t v.toFinset) (hle : m ≤ k) :
    ∃ q ∈ mixedChildren k (t,v), q.2.Nodup ∧ Live m q.1 q.2.toFinset := by
  have hs := live_size h
  rw [List.toFinset_card_of_nodup hn] at hs
  have guard : ¬(t > k+1 ∨ v.length + t > k+2) := by omega
  rcases h with ⟨u,U,a,rfl,he,ha,fresh,tail⟩ | ⟨U,a,b,d,he,ha,hb,hab,fresh,tail⟩
  · let r := fun w : List Sig => decide (w.Nodup ∧ w.toFinset = insert (neg a) U)
    have hit := unary_found hn he hle (he ▸ fresh) (by simp [special]) tail
      (r := r) (fun w hN hE => by simp [r,hN,hE])
    rw [← unaryChildren_any] at hit
    obtain ⟨w,hw,hR⟩ := List.any_eq_true.mp hit
    obtain ⟨hN,hE⟩ := of_decide_eq_true hR
    refine ⟨(u,w),?_,hN,hE.symm ▸ tail⟩
    unfold mixedChildren
    dsimp only
    rw [if_neg guard, if_pos (by omega : 0 < u+1), Nat.succ_sub_one]
    exact List.mem_append_left _ (List.mem_map_of_mem hw)
  · let r := fun w : List Sig => decide (w.Nodup ∧ w.toFinset = insert (bin d a b) U)
    have hit := binary_found hn he hle hab (he ▸ fresh) (by simp [special]) (by simp [special]) tail
      (r := r) (fun w hN hE => by simp [r,hN,hE])
    rw [← binaryChildren_any] at hit
    obtain ⟨w,hw,hR⟩ := List.any_eq_true.mp hit
    obtain ⟨hN,hE⟩ := of_decide_eq_true hR
    refine ⟨(t,w),?_,hN,hE.symm ▸ tail⟩
    unfold mixedChildren
    dsimp only
    rw [if_neg guard, if_pos ((live_size tail).1.trans hle)]
    exact List.mem_append_right _ (List.mem_map_of_mem hw)

theorem mixed_complete {k m t : ℕ} {states : List MixedState} {v : List Sig}
    (hv : (t,v) ∈ states) (hn : v.Nodup) (h : Live m t v.toFinset) (hle : m ≤ k) :
    solveMixed k states = true := by
  induction k generalizing m t states v with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    obtain ⟨rfl,he⟩ := h
    have hp : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hn (by simp) (by simpa using he)
    simpa [solveMixed,List.perm_singleton.mp hp] using hv
  | succ k ih =>
    cases m with
    | zero =>
      obtain ⟨rfl,he⟩ := h
      have hp : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hn (by simp) (by simpa using he)
      have hgood : (0,[target]) ∈ states := List.perm_singleton.mp hp ▸ hv
      simp [solveMixed,hgood]
    | succ m =>
      obtain ⟨⟨t',w⟩,hw,hN,hLive⟩ := mixedChildOfLive (k := k) hn h (by omega)
      have hp : (ordered w).Perm w := sortBy_perm _ _ _
      have hEq : (ordered w).toFinset = w.toFinset := by
        ext a
        simp only [List.mem_toFinset,hp.mem_iff]
      have hh := ih (mem_mixedNext hv hw) (hp.nodup_iff.mpr hN) (hEq.symm ▸ hLive) (by omega)
      simp [solveMixed,hh]


private theorem projected_neg (pick : Bool → Fin 63 → Fin 63) (a : Sig) :
    project pick (neg a) = neg (project pick a) := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [project, neg, pickBit_lsb, hi, BitVec.getLsbD_not,
      (pick true ⟨i,hi⟩).isLt, (pick false ⟨i,hi⟩).isLt, decide_true, Bool.true_and]

private lemma neg_rep {w : List Sig} {a : Sig} (ha : represented w a) :
    represented w (neg a) ∨ witness true w (neg a) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  rcases operand_cases ha with rfl | rfl | ⟨hm,hp⟩
  · exact Or.inl (neg_laws.1 ▸ ro)
  · exact Or.inl (neg_laws.2 ▸ rz)
  · exact Or.inr (Or.inl ⟨rfl,a,hm,hp,rfl⟩)

theorem mixed_project_live (τ : Sig → Sig) (τtarget : τ target = target)
    (τbin : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    (τneg : ∀ a, τ (neg a) = neg (τ a)) {k t S} (h : Live k t S) :
    ∃ l u T, l + zeros τ S ≤ k ∧ u ≤ t ∧ Live l u T ∧ T ⊆ S.image τ := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨0,0,{target},?_,le_rfl,Live.stop,?_⟩
    · simp [zeros, τtarget, target_proper.1]
    · simp [τtarget]
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,fresh,tail⟩ | ⟨U,a,b,d,rfl,pa,pb,diff,fresh,tail⟩
    · obtain ⟨l,v,T,hL,hU,hLive,hSub⟩ := ih tail
      let w := ((insert a U).image τ).toList
      have hm : τ a ∈ w := Finset.mem_toList.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      have hs : ∀ z ∈ T, z ∈ w ++ [τ (neg a)] := by
        intro z hz
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (hSub hz)
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (Finset.mem_toList.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hy)))
      have rise : zeros τ U ≤ zeros τ (insert (neg a) U) := Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
      by_cases hz : τ a = zero
      · have ho : τ (neg a) = one := by rw [τneg,hz,neg_laws.1]
        have count := zeros_insert_le τ a U
        refine ⟨l,v,T,by omega,by omega,hLive,?_⟩
        intro z hz'
        rcases List.mem_append.mp (hs z hz') with hw | hw
        · exact Finset.mem_toList.mp hw
        · obtain rfl := List.mem_singleton.mp hw
          exact False.elim ((live_proper hLive _ hz').2 ho)
      · have same : zeros τ (insert a U) = zeros τ U := by
          unfold zeros
          rw [Finset.filter_insert,if_neg hz]
        have rep : represented w (τ (neg a)) ∨ witness true w (τ (neg a)) := by
          rw [τneg]
          exact neg_rep (Or.inl hm)
        obtain ⟨l',v',V,hk,ht,hLive',hV⟩ := pull_gate hLive rep hs
        change v' ≤ v+1 at ht
        refine ⟨l',v',V,by omega,by omega,hLive',?_⟩
        exact fun z hz => Finset.mem_toList.mp (hV z hz)
    · let z := bin d a b
      let w := ((insert a (insert b U)).image τ).toList
      obtain ⟨l,u,T,hcount,hu,live,hsub⟩ := ih tail
      have ha : τ a ∈ w := Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      have hb : τ b ∈ w := Finset.mem_toList.mpr (Finset.mem_image_of_mem _
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have sub : ∀ v ∈ T, v ∈ w ++ [τ z] := by
        intro v hv
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hsub hv)
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (Finset.mem_toList.mpr (Finset.mem_image_of_mem _
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))))
      have count := projected_zeros τbin d a b U
        (fun hh => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh)))
      by_cases hz : τ a = zero ∨ τ b = zero
      · have resolved : represented w (τ z) := by
          change represented w (τ (bin d a b))
          rw [τbin]
          rcases hz with hh | hh
          · rw [hh, bin_comm]
            cases d
            · rw [(bin_laws (τ b)).2.2.1]
              exact Or.inr (fun p => p.1 rfl)
            · rw [(bin_laws (τ b)).2.1]
              exact Or.inl hb
          · rw [hh]
            cases d
            · rw [(bin_laws (τ a)).2.2.1]
              exact Or.inr (fun p => p.1 rfl)
            · rw [(bin_laws (τ a)).2.1]
              exact Or.inl ha
        refine ⟨l,u,T,?_,hu,live,?_⟩
        · rw [if_pos hz] at count
          omega
        · intro v hv
          have hmem : v ∈ w := by
            rcases List.mem_append.mp (sub v hv) with hm | hm
            · exact hm
            · obtain rfl := List.mem_singleton.mp hm
              exact resolved.resolve_right (fun nh => nh (live_proper live _ hv))
          exact Finset.mem_toList.mp hmem
      · have rep : represented w (τ z) ∨ witness false w (τ z) := by
          change represented w (τ (bin d a b)) ∨ witness false w (τ (bin d a b))
          rw [τbin]
          exact bin_rep d (Or.inl ha) (Or.inl hb)
        obtain ⟨l',t',V,hl',ht',live',hV⟩ := pull_gate live rep sub
        change t' ≤ u at ht'
        refine ⟨l',t',V,?_,ht'.trans hu,live',fun v hv => Finset.mem_toList.mp (hV v hv)⟩
        rw [if_neg hz, Nat.add_zero] at count
        omega


def mixedRoots (raw : List Sig) (k : ℕ) : List MixedState :=
  raw.sublists.flatMap fun w =>
    (List.range (k+1)).filterMap fun t =>
      if decide (w.length+t ≤ k+1) && (unionSep (decide (0<t)) w == top)
      then some (t,w) else none

theorem mixedRoots_complete {raw : List Sig} {k m t : ℕ} {S : Finset Sig}
    (hr : raw.Nodup) (sub : ∀ a ∈ S, a ∈ raw) (h : Live m t S) (hle : m ≤ k) :
    ∃ v : List Sig, (t,v) ∈ mixedRoots raw k ∧ v.Nodup ∧ v.toFinset = S := by
  let v := raw.filter fun a => decide (a ∈ S)
  have hv : v.Nodup := hr.filter _
  have he : v.toFinset = S := by
    ext a
    simp only [v,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨sub _ h,h⟩⟩
  have card := (live_size h).2
  rw [← he,List.toFinset_card_of_nodup hv] at card
  have hsize : v.length+t ≤ k+1 := by omega
  have ht := (live_size h).1.trans hle
  have hv' : v ∈ raw.sublists := List.mem_sublists.mpr List.filter_sublist
  refine ⟨v,?_,hv,he⟩
  apply List.mem_flatMap.mpr
  refine ⟨v,hv',List.mem_filterMap.mpr ⟨t,List.mem_range.mpr (by omega),?_⟩⟩
  simp [hsize, live_cover h he]

theorem rejectMixedRoot {raw : List Sig} {k m t : ℕ} {S : Finset Sig}
    (hn : raw.Nodup) (check : solveMixed k (mixedRoots raw k) = false)
    (sub : ∀ a ∈ S, a ∈ raw) (h : Live m t S) (hle : m ≤ k) : False := by
  obtain ⟨v,hv,hvN,rfl⟩ := mixedRoots_complete hn sub h hle
  have hit := mixed_complete hv hvN h hle
  rw [check] at hit
  contradiction

def projectData (p : Bool → Fin 63 → Fin 63) (v : List Sig) : List Sig :=
  ((v.map (project p)).filter (· != zero)).eraseDups

def zerosCount (p : Bool → Fin 63 → Fin 63) (v : List Sig) : ℕ :=
  (v.filter fun a => project p a == zero).length

theorem zerosCount_correct {p : Bool → Fin 63 → Fin 63} {v : List Sig} (hn : v.Nodup) :
    zerosCount p v = zeros (project p) v.toFinset := by
  have eq : (v.filter fun a => project p a == zero).toFinset =
      v.toFinset.filter (fun a => project p a = zero) := by
    ext a
    simp
  unfold zerosCount zeros
  rw [← eq, List.toFinset_card_of_nodup (hn.filter _)]

theorem rejectProjected {raw v : List Sig} {p : Bool → Fin 63 → Fin 63} {limit m t total : ℕ}
    (hN : (projectData p raw).Nodup)
    (hData : solveMixed limit (mixedRoots (projectData p raw) limit) = false)
    (hn : v.Nodup) (sub : ∀ a ∈ v, a ∈ raw) (h : Live m t v.toFinset)
    (hm : m ≤ total) (cost : total ≤ limit + zerosCount p v) : False := by
  obtain ⟨l,u,T,hl,_,hL,hS⟩ := mixed_project_live (project p) (project_target p)
    (project_bin p) (projected_neg p) h
  rw [← zerosCount_correct hn] at hl
  have hsub : ∀ a ∈ T, a ∈ projectData p raw := by
    intro a ha
    obtain ⟨prior,hPrior,rfl⟩ := Finset.mem_image.mp (hS ha)
    have nz := (live_proper hL _ ha).1
    have yes : project p prior ∈ raw.map (project p) := List.mem_map.mpr ⟨prior,sub prior (List.mem_toFinset.mp hPrior),rfl⟩
    simp [projectData,nz,yes]
  exact rejectMixedRoot hN hData hsub hL (by omega)


private theorem all_bits {a b : Sig} (h : ∀ s i, bit s i a = bit s i b) : a = b := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · exact h true ⟨i,hi⟩
  · exact h false ⟨i,hi⟩

private theorem project_bit (p : Bool → Fin 63 → Fin 63) (s : Bool)
    (i : Fin 63) (a : Sig) : bit s i (project p a) = bit s (p s i) a := by
  cases s <;> simp only [bit, project, Bool.false_eq_true, ite_false, ite_true, pickBit_lsb, i.isLt]

private theorem project_zero (p : Bool → Fin 63 → Fin 63) : project p zero = zero := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [project, zero, pickBit_lsb, hi, show (0 : B) = 0#63 from rfl, BitVec.getLsbD_zero]

private theorem project_one (p : Bool → Fin 63 → Fin 63) : project p one = one := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [project, one, pickBit_lsb, hi, top, BitVec.getLsbD_allOnes,
      (p true ⟨i,hi⟩).isLt, (p false ⟨i,hi⟩).isLt, decide_true]

def crop (mask a : Sig) : Sig := (a.1 &&& mask.1,a.2 &&& mask.2)

private theorem crop_bit (mask a : Sig) (s : Bool) (i : Fin 63) :
    bit s i (crop mask a) = (bit s i a && bit s i mask) := by
  cases s <;> simp only [bit, crop, Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_and]

theorem projection_eq_crop {mask : Sig} {p : Bool → Fin 63 → Fin 63}
    (sel : ∀ s i, bit s (p s i) mask = true)
    (inv : ∀ s i, bit s i mask = true → ∃ j, p s j = i)
    (a b : Sig) : project p a = project p b ↔ crop mask a = crop mask b := by
  constructor
  · intro equality
    apply all_bits
    intro s i
    rw [crop_bit,crop_bit]
    cases hs : bit s i mask
    · simp
    · obtain ⟨j,hj⟩ := inv s i hs
      have h := congrArg (bit s j) equality
      rw [project_bit,project_bit,hj] at h
      simpa using h
  · intro equality
    apply all_bits
    intro s i
    have h := congrArg (bit s (p s i)) equality
    rw [crop_bit,crop_bit,sel] at h
    simpa only [project_bit,Bool.and_true] using h

def closesRegion (mask : Sig) (base : List Sig) (limit k : ℕ) (v : List Sig) : Bool :=
  let visible := v.map (crop mask)
  decide (k ≤ limit + (visible.filter (· == crop mask zero)).length) &&
    visible.all fun z => z == crop mask zero || z == crop mask one || base.contains z

theorem closesRegion_sound {mask : Sig} {p : Bool → Fin 63 → Fin 63} {raw v : List Sig} {limit k m t : ℕ}
    (sel : ∀ s i, bit s (p s i) mask = true)
    (inv : ∀ s i, bit s i mask = true → ∃ j, p s j = i)
    (hN : (projectData p raw).Nodup)
    (solved : solveMixed limit (mixedRoots (projectData p raw) limit) = false)
    (closed : closesRegion mask (raw.map (crop mask)) limit k v = true)
    (hn : v.Nodup) (live : Live m t v.toFinset) (hm : m ≤ k) : False := by
  unfold closesRegion at closed
  obtain ⟨count,covered⟩ := Bool.and_eq_true_iff.mp closed
  have eq := projection_eq_crop sel inv
  have countFor : ∀ l : List Sig,
      ((l.map (crop mask)).filter (· == crop mask zero)).length = zerosCount p l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have same : (crop mask a == crop mask zero) = (project p a == zero) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, ← eq, project_zero]
      unfold zerosCount at ih ⊢
      by_cases hz : project p a = zero <;> simp [List.filter_cons,same,hz,ih]
  have hk := of_decide_eq_true count
  rw [countFor v, zerosCount_correct hn] at hk
  obtain ⟨l,u,S,hl,_,hL,hS⟩ := mixed_project_live (project p) (project_target p)
    (project_bin p) (projected_neg p) live
  have sub : ∀ a ∈ S, a ∈ projectData p raw := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hS ha)
    have hm : crop mask x ∈ v.map (crop mask) := List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩
    have hh := List.all_eq_true.mp covered _ hm
    have nz := (live_proper hL _ ha).1
    have no := (live_proper hL _ ha).2
    have h := (Bool.or_eq_true_iff.mp hh).resolve_left (fun bad => by
      rcases Bool.or_eq_true_iff.mp bad with hz | ho
      · exact nz (by simpa only [project_zero] using (eq _ _).mpr (beq_iff_eq.mp hz))
      · exact no (by simpa only [project_one] using (eq _ _).mpr (beq_iff_eq.mp ho)))
    obtain ⟨y,hy,hyx⟩ := List.mem_map.mp (by simpa using h : crop mask x ∈ raw.map (crop mask))
    have hy' : project p y = project p x := (eq _ _).mpr hyx
    have hin : project p x ∈ raw.map (project p) := List.mem_map.mpr ⟨y,hy,hy'⟩
    simp [projectData,nz,hin]
  exact rejectMixedRoot hN solved sub hL (by omega)

def pruneStates (close : ℕ → List Sig → Bool) (k : ℕ) (l : List MixedState) : List MixedState :=
  l.filter fun q => !(close k q.2)

def solvePruned (close : ℕ → List Sig → Bool) : ℕ → List MixedState → Bool
  | 0,l => (pruneStates close 0 l).contains (0,[target])
  | k+1,l =>
    let remaining := pruneStates close (k+1) l
    remaining.contains (0,[target]) || solvePruned close k (mixedNext k remaining)

theorem pruned_complete {close : ℕ → List Sig → Bool}
    (sound : ∀ k m t v, v.Nodup → m ≤ k → Live m t v.toFinset → close k v = false)
    {k m t : ℕ} {l : List MixedState} {v : List Sig}
    (hv : (t,v) ∈ l) (hn : v.Nodup) (h : Live m t v.toFinset) (hle : m ≤ k) :
    solvePruned close k l = true := by
  induction k generalizing m t l v with
  | zero =>
    have pass : (t,v) ∈ pruneStates close 0 l := by simp [pruneStates,hv,sound _ _ _ _ hn hle h]
    have hm : m = 0 := by omega
    subst m
    obtain ⟨rfl,he⟩ := h
    have hp : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hn (by simp) (by simpa using he)
    simpa [solvePruned,List.perm_singleton.mp hp] using pass
  | succ k ih =>
    have pass : (t,v) ∈ pruneStates close (k+1) l := by simp [pruneStates,hv,sound _ _ _ _ hn hle h]
    cases m with
    | zero =>
      obtain ⟨rfl,he⟩ := h
      have hp : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hn (by simp) (by simpa using he)
      have yes : (0,[target]) ∈ pruneStates close (k+1) l := List.perm_singleton.mp hp ▸ pass
      simp [solvePruned,yes]
    | succ m =>
      obtain ⟨⟨t',w⟩,hw,hN,hLive⟩ := mixedChildOfLive (k := k) hn h (by omega)
      have hp : (ordered w).Perm w := sortBy_perm _ _ _
      have hEq : (ordered w).toFinset = w.toFinset := by
        ext a
        simp only [List.mem_toFinset,hp.mem_iff]
      have hchild := mem_mixedNext pass hw
      have hnodup := hp.nodup_iff.mpr hN
      have hl := hEq.symm ▸ hLive
      have hh := ih hchild hnodup hl (by omega)
      simp [solvePruned,hh]


def constant (z : Sig) : Prop := z = zero ∨ z = one

private theorem not_proper_iff (z : Sig) : ¬proper z ↔ constant z := by
  constructor
  · intro hn
    by_cases hz : z = zero
    · exact Or.inl hz
    · exact Or.inr (by by_contra ho; exact hn ⟨hz,ho⟩)
  · intro hc hp
    exact hc.elim hp.1 hp.2

def constCount (τ : Sig → Sig) (S : Finset Sig) : ℕ :=
  (S.filter fun a => τ a = zero ∨ τ a = one).card

def collapse (S : Finset Sig) (z : Sig) : Prop := z ∈ S ∨ constant z

def saves (S : Finset Sig) (z : Sig) : ℕ :=
  @ite ℕ (collapse S z) (by unfold collapse constant; infer_instance) 1 0

private lemma constCount_subset (τ : Sig → Sig) {A B : Finset Sig} (h : A ⊆ B) :
    constCount τ A ≤ constCount τ B :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

private lemma constCount_insert (τ : Sig → Sig) (a : Sig) (U : Finset Sig) :
    constCount τ (insert a U) ≤ constCount τ U + 1 := by
  unfold constCount
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_le _ _
  · omega

private lemma constCount_insert_eq (τ : Sig → Sig) (a : Sig) (U : Finset Sig)
    (h : ¬constant (τ a)) : constCount τ (insert a U) = constCount τ U := by
  unfold constant at h
  unfold constCount
  rw [Finset.filter_insert, if_neg h]

private lemma constCount_insert_pos (τ : Sig → Sig) (a : Sig) (U : Finset Sig)
    (h : constant (τ a)) (fresh : a ∉ U) : constCount τ (insert a U) = constCount τ U + 1 := by
  unfold constant at h
  unfold constCount
  rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem]
  exact fun q => fresh (Finset.mem_filter.mp q).1

private lemma constant_neg {a : Sig} (ha : constant a) : constant (neg a) := by
  rcases ha with h | h <;> rw [h] <;> simp [constant,neg_laws.1,neg_laws.2]

private lemma constant_bin_left (d : Bool) {a b : Sig} (ha : constant a) :
    bin d a b = b ∨ constant (bin d a b) := by
  rw [bin_comm]
  rcases ha with h | h <;> cases d <;> simp [h,constant,(bin_laws b).1,(bin_laws b).2.1,
    (bin_laws b).2.2.1,(bin_laws b).2.2.2.1]

private lemma constant_bin (d : Bool) {a b : Sig} (ha : constant a) (hb : constant b) :
    constant (bin d a b) := by
  rcases constant_bin_left d (b := b) ha with e | e
  · rwa [e]
  · exact e

private lemma liftBack {A : Finset Sig} {z : Sig} {l u T} {flag : Bool}
    (live : Live l u T) (rule : represented A.toList z ∨ witness flag A.toList z)
    (sub : ∀ a ∈ T, a ∈ A.toList ++ [z]) :
    ∃ m v R, m + saves A z ≤ l+1 ∧ v ≤ u+flag.toNat ∧ Live m v R ∧ R ⊆ A := by
  by_cases h : collapse A z
  · refine ⟨l,u,T,?_,by omega,live,?_⟩
    · simp [saves,h]
    · intro a ha
      rcases List.mem_append.mp (sub a ha) with hh | hh
      · exact Finset.mem_toList.mp hh
      · obtain rfl := List.mem_singleton.mp hh
        exact h.resolve_right (fun hc => ((not_proper_iff _).mpr hc) (live_proper live _ ha))
  · obtain ⟨m,v,R,hm,hv,hL,hR⟩ := pull_gate live rule sub
    refine ⟨m,v,R,?_,hv,hL,fun a ha => Finset.mem_toList.mp (hR a ha)⟩
    simpa [saves,h] using hm

theorem projectedUnaryStep (τ : Sig → Sig) (τneg : ∀ a, τ (neg a) = neg (τ a))
    (a : Sig) (U : Finset Sig) (fresh : neg a ∉ U) {l u T}
    (live : Live l u T) (sub : T ⊆ (insert (neg a) U).image τ) :
    (constCount τ (insert a U) ≤ constCount τ (insert (neg a) U) + saves ((insert a U).image τ) (τ (neg a))) ∧
    ∃ m v R, m + saves ((insert a U).image τ) (τ (neg a)) ≤ l+1 ∧ v ≤ u+1 ∧
      Live m v R ∧ R ⊆ (insert a U).image τ := by
  let A := (insert a U).image τ
  have rise : constCount τ U ≤ constCount τ (insert (neg a) U) := constCount_subset _ (Finset.subset_insert _ _)
  constructor
  · by_cases ha : constant (τ a)
    · have hq : constant (τ (neg a)) := by rw [τneg]; exact constant_neg ha
      rw [constCount_insert_pos τ _ _ hq fresh]
      have h := constCount_insert τ a U
      omega
    · rw [constCount_insert_eq τ a U ha]
      omega
  · have hm : τ a ∈ A.toList := Finset.mem_toList.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
    have rule : represented A.toList (τ (neg a)) ∨ witness true A.toList (τ (neg a)) := by
      rw [τneg]
      exact neg_rep (Or.inl hm)
    have hsub : ∀ z ∈ T, z ∈ A.toList ++ [τ (neg a)] := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (sub hz)
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ (Finset.mem_toList.mpr (Finset.mem_image_of_mem _
          (Finset.mem_insert_of_mem hx)))
    exact liftBack live rule hsub

theorem projectedBinaryStep (τ : Sig → Sig) (τbin : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    (d : Bool) (a b : Sig) (U : Finset Sig) (fresh : bin d a b ∉ U) {l u T}
    (live : Live l u T) (sub : T ⊆ (insert (bin d a b) U).image τ) :
    (constCount τ (insert a (insert b U)) ≤ constCount τ (insert (bin d a b) U) +
      saves ((insert a (insert b U)).image τ) (τ (bin d a b))) ∧
    ∃ m v R, m + saves ((insert a (insert b U)).image τ) (τ (bin d a b)) ≤ l+1 ∧ v ≤ u ∧
      Live m v R ∧ R ⊆ (insert a (insert b U)).image τ := by
  let A := (insert a (insert b U)).image τ
  let q := τ (bin d a b)
  have ha : τ a ∈ A := Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  have hb : τ b ∈ A := Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have rise : constCount τ U ≤ constCount τ (insert (bin d a b) U) := constCount_subset _ (Finset.subset_insert _ _)
  have hA := constCount_insert τ a (insert b U)
  have hB := constCount_insert τ b U
  constructor
  · change constCount τ (insert a (insert b U)) ≤ constCount τ (insert (bin d a b) U) + saves A q
    by_cases pa : constant (τ a) <;> by_cases pb : constant (τ b)
    · have eq : constant q := by dsimp [q]; rw [τbin]; exact constant_bin d pa pb
      have hs : saves A q = 1 := by simp [saves,collapse,eq]
      rw [constCount_insert_pos τ _ _ eq fresh, hs]
      omega
    · have qc : collapse A q := by
        change τ (bin d a b) ∈ A ∨ constant (τ (bin d a b))
        rw [τbin]
        rcases constant_bin_left d (b := τ b) pa with hh | hh
        · exact Or.inl (hh.symm ▸ hb)
        · exact Or.inr hh
      rw [show saves A q = 1 by simp [saves,qc]]
      rw [constCount_insert_eq τ b U pb] at hA
      omega
    · have qc : collapse A q := by
        change τ (bin d a b) ∈ A ∨ constant (τ (bin d a b))
        rw [τbin,bin_comm]
        rcases constant_bin_left d (b := τ a) pb with hh | hh
        · exact Or.inl (hh.symm ▸ ha)
        · exact Or.inr hh
      rw [show saves A q = 1 by simp [saves,qc],constCount_insert_eq τ a _ pa]
      omega
    · rw [constCount_insert_eq τ a _ pa,constCount_insert_eq τ b _ pb]
      omega
  · have rule : represented A.toList q ∨ witness false A.toList q := by
      change represented A.toList (τ (bin d a b)) ∨ witness false A.toList (τ (bin d a b))
      rw [τbin]
      exact bin_rep d (Or.inl (Finset.mem_toList.mpr ha)) (Or.inl (Finset.mem_toList.mpr hb))
    have hsub : ∀ z ∈ T, z ∈ A.toList ++ [q] := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (sub hz)
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact List.mem_append_left _ (Finset.mem_toList.mpr (Finset.mem_image_of_mem _
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))))
    obtain ⟨m,v,R,hc,hv,hL,hR⟩ := liftBack live rule hsub
    exact ⟨m,v,R,hc,by simpa using hv,hL,hR⟩

theorem const_project_live (τ : Sig → Sig) (τtarget : τ target = target)
    (τbin : ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    (τneg : ∀ a, τ (neg a) = neg (τ a)) {k t S} (h : Live k t S) :
    ∃ l u T, l + constCount τ S ≤ k ∧ u ≤ t ∧ Live l u T ∧ T ⊆ S.image τ := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨0,0,{target},?_,le_rfl,Live.stop,by simp [τtarget]⟩
    simpa [constCount,τtarget,proper] using target_proper
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,fresh,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,fresh,tail⟩
    · obtain ⟨l,v,T,hL,hU,hLive,hSub⟩ := ih tail
      have fn : neg a ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      obtain ⟨count,m,w,R,hl,hw,hR,sub⟩ := projectedUnaryStep τ τneg a U fn hLive hSub
      exact ⟨m,w,R,by omega,by omega,hR,sub⟩
    · obtain ⟨l,v,T,hL,hU,hLive,hSub⟩ := ih tail
      have fn : bin d a b ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      obtain ⟨count,m,w,R,hl,hw,hR,sub⟩ := projectedBinaryStep τ τbin d a b U fn hLive hSub
      exact ⟨m,w,R,by omega,hw.trans hU,hR,sub⟩

def TightMixed (ps : List (Sig → Sig)) : ℕ → ℕ → Finset Sig → Prop
  | 0,t,S => t = 0 ∧ S = {target}
  | k+1,t,S =>
    (∃ u U a, t = u+1 ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
      (∀ τ ∈ ps, constCount τ (insert (neg a) U) + saves (S.image τ) (τ (neg a)) ≤ constCount τ S) ∧
      TightMixed ps k u (insert (neg a) U)) ∨
    (∃ U a b d, S = insert a (insert b U) ∧ proper a ∧ proper b ∧ a ≠ b ∧ bin d a b ∉ S ∧
      (∀ τ ∈ ps, constCount τ (insert (bin d a b) U) + saves (S.image τ) (τ (bin d a b)) ≤ constCount τ S) ∧
      TightMixed ps k t (insert (bin d a b) U))

theorem tight_live {ps k t S} (h : TightMixed ps k t S) : Live k t S := by
  induction k generalizing t S with
  | zero => exact h
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,_,hl⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,_,hl⟩
    · exact Live.unary ha hf (ih hl)
    · exact Live.binary ha hb hab hf (ih hl)

theorem tight_or_short (ps : List (Sig → Sig))
    (targetEq : ∀ τ ∈ ps, τ target = target)
    (binEq : ∀ τ ∈ ps, ∀ d a b, τ (bin d a b) = bin d (τ a) (τ b))
    (negEq : ∀ τ ∈ ps, ∀ a, τ (neg a) = neg (τ a))
    {k t S} (live : Live k t S) : TightMixed ps k t S ∨
      ∃ τ ∈ ps, ∃ l v R, l + constCount τ S + 1 ≤ k ∧ v ≤ t ∧ Live l v R ∧ R ⊆ S.image τ := by
  induction k generalizing t S with
  | zero => exact Or.inl live
  | succ k ih =>
    rcases live with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · have fresh : neg a ∉ U := fun h => hf (Finset.mem_insert_of_mem h)
      rcases ih tail with tight | ⟨τ,hτ,l,v,R,hcost,hv,hR,hsub⟩
      · by_cases pass : ∀ τ ∈ ps, constCount τ (insert (neg a) U) +
            saves ((insert a U).image τ) (τ (neg a)) ≤ constCount τ (insert a U)
        · exact Or.inl (Or.inl ⟨u,U,a,rfl,rfl,ha,hf,pass,tight⟩)
        · push_neg at pass
          obtain ⟨τ,hτ,hbad⟩ := pass
          obtain ⟨l,v,R,hcost,hv,hR,hsub⟩ := const_project_live τ (targetEq τ hτ) (binEq τ hτ) (negEq τ hτ) tail
          obtain ⟨count,m,w,T,hm,hw,hT,hST⟩ := projectedUnaryStep τ (negEq τ hτ) a U fresh hR hsub
          exact Or.inr ⟨τ,hτ,m,w,T,by omega,by omega,hT,hST⟩
      · obtain ⟨count,m,w,T,hm,hw,hT,hST⟩ := projectedUnaryStep τ (negEq τ hτ) a U fresh hR hsub
        exact Or.inr ⟨τ,hτ,m,w,T,by omega,by omega,hT,hST⟩
    · have fresh : bin d a b ∉ U := fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      rcases ih tail with tight | ⟨τ,hτ,l,v,R,hcost,hv,hR,hsub⟩
      · by_cases pass : ∀ τ ∈ ps, constCount τ (insert (bin d a b) U) +
            saves ((insert a (insert b U)).image τ) (τ (bin d a b)) ≤ constCount τ (insert a (insert b U))
        · exact Or.inl (Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hf,pass,tight⟩)
        · push_neg at pass
          obtain ⟨τ,hτ,hbad⟩ := pass
          obtain ⟨l,v,R,hcost,hv,hR,hsub⟩ := const_project_live τ (targetEq τ hτ) (binEq τ hτ) (negEq τ hτ) tail
          obtain ⟨count,m,w,T,hm,hw,hT,hST⟩ := projectedBinaryStep τ (binEq τ hτ) d a b U fresh hR hsub
          exact Or.inr ⟨τ,hτ,m,w,T,by omega,hw.trans hv,hT,hST⟩
      · obtain ⟨count,m,w,T,hm,hw,hT,hST⟩ := projectedBinaryStep τ (binEq τ hτ) d a b U fresh hR hsub
        exact Or.inr ⟨τ,hτ,m,w,T,by omega,hw.trans hv,hT,hST⟩

def rootsAtMost (inputs : List Sig) (k t : ℕ) : List MixedState :=
  (mixedRoots inputs k).filter fun q => decide (q.1 ≤ t)

theorem rejectLimited {raw : List Sig} {k cap m t : ℕ} {S : Finset Sig}
    (hn : raw.Nodup) (check : solveMixed k (rootsAtMost raw k cap) = false)
    (sub : ∀ a ∈ S, a ∈ raw) (live : Live m t S) (hle : m ≤ k) (ht : t ≤ cap) : False := by
  obtain ⟨v,hv,hvN,rfl⟩ := mixedRoots_complete hn sub live hle
  have hr : (t,v) ∈ rootsAtMost raw k cap := by simp [rootsAtMost,hv,ht]
  have hit := mixed_complete hr hvN live hle
  rw [check] at hit
  contradiction

private theorem retainRule {raw extra : List Sig} {z : Sig}
    (rule : represented raw z ∨ witness false raw z) :
    represented (raw++extra) z ∨ witness false (raw++extra) z := by
  rcases rule with r | ⟨impossible,_⟩ | ⟨d,a,b,ha,hb,hA,hB,ne,e⟩
  · rcases r with h | h
    · exact Or.inl (Or.inl (List.mem_append_left _ h))
    · exact Or.inl (Or.inr h)
  · contradiction
  · exact Or.inr (Or.inr ⟨d,a,b,List.mem_append_left _ ha,List.mem_append_left _ hb,hA,hB,ne,e⟩)

private theorem prepare {raw extra : List Sig} {l t S}
    (valid : ∀ a ∈ extra, represented raw a ∨ witness false raw a)
    (live : Live l t S) (sub : ∀ a ∈ S, a ∈ raw ++ extra) :
    ∃ k u T, k ≤ l+extra.length ∧ u ≤ t ∧ Live k u T ∧ ∀ a ∈ T, a ∈ raw := by
  induction extra generalizing raw l t S with
  | nil => exact ⟨l,t,S,by simp,le_rfl,live,by simpa using sub⟩
  | cons a xs ih =>
    have v : ∀ b ∈ xs, represented (raw++[a]) b ∨ witness false (raw++[a]) b :=
      fun b hb => retainRule (valid b (List.mem_cons_of_mem _ hb))
    have s : ∀ b ∈ S, b ∈ (raw++[a])++xs := by simpa [List.append_assoc] using sub
    obtain ⟨k,u,T,hk,hu,hL,hSub⟩ := ih v live s
    obtain ⟨m,w,R,hm,hw,hR,hRsub⟩ := pull_gate hL (valid a (by simp)) hSub
    refine ⟨m,w,R,?_,?_,hR,hRsub⟩
    · simp only [List.length_cons]; omega
    · change w ≤ u at hw
      exact hw.trans hu

private theorem projected_crop {p : Bool → Fin 63 → Fin 63} {mask : Sig}
    (sel : ∀ s j, bit s (p s j) mask = true) (a : Sig) : project p (crop mask a) = project p a := by
  apply all_bits
  intro s j
  rw [project_bit,project_bit,crop_bit,sel,Bool.and_true]

def binaryBuilt (mask : Sig) (raw : List Sig) : List Sig :=
  let base := raw.map (crop mask)
  base.flatMap fun a => base.flatMap fun b => [bin false a b,bin true a b]

private theorem binaryBuilt_correct {p : Bool → Fin 63 → Fin 63} {mask : Sig} {raw : List Sig} {z : Sig}
    (sel : ∀ s j, bit s (p s j) mask = true) (hz : z ∈ binaryBuilt mask raw) :
    represented (projectData p raw) (project p z) ∨ witness false (projectData p raw) (project p z) := by
  unfold binaryBuilt at hz
  obtain ⟨ca,hA,hit⟩ := List.mem_flatMap.mp hz
  obtain ⟨cb,hB,hbin⟩ := List.mem_flatMap.mp hit
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hB
  have repr (x : Sig) (hx : x ∈ raw) : represented (projectData p raw) (project p x) := by
    by_cases zeroed : project p x = zero
    · exact Or.inr (fun h => h.1 zeroed)
    · exact Or.inl (by
        have hmem : project p x ∈ raw.map (project p) := List.mem_map.mpr ⟨x,hx,rfl⟩
        simp [projectData,zeroed,hmem])
  have hc : z = bin false (crop mask a) (crop mask b) ∨ z = bin true (crop mask a) (crop mask b) := by simpa using hbin
  rcases hc with rfl | rfl <;> rw [project_bin,projected_crop sel,projected_crop sel]
  · exact bin_rep false (repr a ha) (repr b hb)
  · exact bin_rep true (repr a ha) (repr b hb)

def isConstCrop (mask z : Sig) : Bool := z == crop mask zero || z == crop mask one

def constCropCount (mask : Sig) (v : List Sig) : ℕ :=
  ((v.map (crop mask)).filter (isConstCrop mask)).length

theorem constCrop_correct {p : Bool → Fin 63 → Fin 63} {mask : Sig} {v : List Sig}
    (sel : ∀ s j, bit s (p s j) mask = true) (inv : ∀ s j, bit s j mask = true → ∃ h, p s h = j)
    (hn : v.Nodup) : constCropCount mask v = constCount (project p) v.toFinset := by
  have eq := projection_eq_crop sel inv
  let test := fun a => decide (project p a = zero ∨ project p a = one)
  have same (a : Sig) : isConstCrop mask (crop mask a) = test a := by
    apply Bool.eq_iff_iff.mpr
    simp only [isConstCrop,Bool.or_eq_true,beq_iff_eq,← eq,project_zero,project_one,test,decide_eq_true_eq]
  have hi : ∀ l : List Sig, constCropCount mask l = (l.filter test).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      unfold constCropCount at ih ⊢
      cases ht : test a <;> simp [same,ih,ht]
  rw [hi]
  have diff : (v.filter test).toFinset = v.toFinset.filter fun a => project p a = zero ∨ project p a = one := by
    ext a
    simp [test]
  rw [← List.toFinset_card_of_nodup (hn.filter test),diff]
  rfl

def present (mask : Sig) (base : List Sig) (z : Sig) : Bool := isConstCrop mask z || base.contains z

def missing (mask : Sig) (base : List Sig) (v : List Sig) : List Sig :=
  ((v.map (crop mask)).filter fun z => !(present mask base z)).eraseDups

def closesPrepared (mask : Sig) (base extra : List Sig) (limit cap k t : ℕ) (v : List Sig) : Bool :=
  let need := missing mask base v
  decide (t ≤ cap) && decide (k + need.length ≤ limit + constCropCount mask v) && need.all extra.contains

theorem closesPrepared_sound {mask : Sig} {p : Bool → Fin 63 → Fin 63} {raw v extra : List Sig}
    {limit cap k m t : ℕ}
    (sel : ∀ s j, bit s (p s j) mask = true) (inv : ∀ s j, bit s j mask = true → ∃ h, p s h = j)
    (extraGood : ∀ z ∈ extra, z ∈ binaryBuilt mask raw)
    (hN : (projectData p raw).Nodup)
    (check : solveMixed limit (rootsAtMost (ordered (projectData p raw)) limit cap) = false)
    (hit : closesPrepared mask (raw.map (crop mask)) extra limit cap k t v = true)
    (hn : v.Nodup) (live : Live m t v.toFinset) (hle : m ≤ k) : False := by
  unfold closesPrepared at hit
  obtain ⟨cond,good⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨hCap,cost⟩ := Bool.and_eq_true_iff.mp cond
  let base := raw.map (crop mask)
  let more := missing mask base v
  have hc : k+more.length ≤ limit+constCount (project p) v.toFinset := by
    have hh := of_decide_eq_true cost
    rwa [constCrop_correct sel inv hn] at hh
  obtain ⟨l,u,S,hl,hu,hL,hSub⟩ := const_project_live (project p) (project_target p)
    (project_bin p) (projected_neg p) live
  have prepared : ∀ a ∈ more.map (project p), represented (projectData p raw) a ∨ witness false (projectData p raw) a := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    have e : extra.contains z = true := List.all_eq_true.mp good z hz
    exact binaryBuilt_correct sel (extraGood z (by simpa using e))
  have sub : ∀ a ∈ S, a ∈ projectData p raw ++ more.map (project p) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hSub ha)
    have hp := live_proper hL _ ha
    have eq := projection_eq_crop sel inv
    by_cases isBase : crop mask x ∈ base
    · obtain ⟨y,hy,hyx⟩ := List.mem_map.mp isBase
      have hxy := (eq _ _).mpr hyx
      have hmem : project p x ∈ raw.map (project p) := List.mem_map.mpr ⟨y,hy,hxy⟩
      exact List.mem_append_left _ (by simp [projectData,hp.1,hmem])
    · have hz : crop mask x ≠ crop mask zero := by simpa [← eq,project_zero] using hp.1
      have ho : crop mask x ≠ crop mask one := by simpa [← eq,project_one] using hp.2
      have hpresent : present mask base (crop mask x) = false := by simp [present,isConstCrop,hz,ho,isBase]
      have hmem : crop mask x ∈ more := by
        have hx' : crop mask x ∈ v.map (crop mask) := List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩
        simp [more,missing,hx',hpresent]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hmem,projected_crop sel x⟩)
  obtain ⟨m',u',T,hm',hu',hLive',hData⟩ := prepare prepared hL sub
  rw [List.length_map] at hm'
  have hp : (ordered (projectData p raw)).Perm (projectData p raw) := sortBy_perm _ _ _
  exact rejectLimited (hp.nodup_iff.mpr hN) check (fun a ha => hp.mem_iff.mpr (hData a ha)) hLive'
    (by omega) (hu'.trans (hu.trans (of_decide_eq_true hCap)))


def survives (close : ℕ → ℕ → List Sig → Bool) (k : ℕ) (l : List MixedState) : List MixedState :=
  l.filter fun q => !(close k q.1 q.2)



private theorem mixedSubset {k : ℕ} {l r : List MixedState} (sub : l ⊆ r) :
    mixedNext k l ⊆ mixedNext k r := by
  intro q hq
  let lane (a : List MixedState) := (a.flatMap (mixedChildren k)).map (fun (t,w) => (t,ordered w))
  have hit : q ∈ sortBy mixedLE (lane l).length (lane l) := (mem_reps _ _).mp hq
  obtain ⟨⟨t,w⟩,hw,rfl⟩ := List.mem_map.mp ((sortBy_perm mixedLE _ _).mem_iff.mp hit)
  obtain ⟨u,hu,child⟩ := List.mem_flatMap.mp hw
  obtain ⟨va,vs⟩ := u
  exact mem_mixedNext (sub hu) child

private theorem mixedFromGroup {k : ℕ} {l : List MixedState} {groups : List (List MixedState)}
    (cover : l ⊆ groups.flatten) (hit : solveMixed k l = true) :
    ∃ group ∈ groups, solveMixed k group = true := by
  induction k generalizing l groups with
  | zero =>
    have h : (0,[target]) ∈ l := by simpa [solveMixed] using hit
    obtain ⟨group,hGroup,hMem⟩ := List.mem_flatten.mp (cover h)
    exact ⟨group,hGroup,by simpa [solveMixed] using hMem⟩
  | succ k ih =>
    rw [solveMixed,Bool.or_eq_true] at hit
    rcases hit with direct | tail
    · have h : (0,[target]) ∈ l := by simpa using direct
      obtain ⟨group,hGroup,hMem⟩ := List.mem_flatten.mp (cover h)
      exact ⟨group,hGroup,by simp [solveMixed,hMem]⟩
    · have cover' : mixedNext k l ⊆ (groups.map (mixedNext k)).flatten := by
        intro q hq
        have h : q ∈ mixedNext k groups.flatten := mixedSubset cover hq
        let lane := (groups.flatten.flatMap (mixedChildren k)).map (fun (t,w) => (t,ordered w))
        have h' : q ∈ sortBy mixedLE lane.length lane := (mem_reps _ _).mp h
        obtain ⟨⟨t,w⟩,hw,rfl⟩ := List.mem_map.mp ((sortBy_perm mixedLE _ _).mem_iff.mp h')
        obtain ⟨⟨u,us⟩,hu,child⟩ := List.mem_flatMap.mp hw
        obtain ⟨group,hGroup,hMem⟩ := List.mem_flatten.mp hu
        exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hGroup,mem_mixedNext hMem child⟩
      obtain ⟨part,hPart,hCheck⟩ := ih cover' tail
      obtain ⟨group,hGroup,rfl⟩ := List.mem_map.mp hPart
      exact ⟨group,hGroup,by simp [solveMixed,hCheck]⟩

theorem mixedBySlices {k : ℕ} {l : List MixedState} {groups : List (List MixedState)}
    (targetAbsent : (0,[target]) ∉ l) (first : mixedNext k l ⊆ groups.flatten)
    (checks : ∀ group ∈ groups, solveMixed k group = false) : solveMixed (k+1) l = false := by
  rw [solveMixed, Bool.or_eq_false_iff]
  refine ⟨by simpa using targetAbsent,?_⟩
  cases h : solveMixed k (mixedNext k l)
  · rfl
  · obtain ⟨group,hGroup,hCheck⟩ := mixedFromGroup first h
    rw [checks group hGroup] at hCheck
    contradiction

theorem mixedSplit (k n : ℕ) (l : List MixedState)
    (left : solveMixed k (l.take n) = false)
    (right : solveMixed k (l.drop n) = false) : solveMixed k l = false := by
  cases h : solveMixed k l
  · rfl
  · have cover : l ⊆ ([l.take n, l.drop n] : List (List MixedState)).flatten := by
      intro a ha
      simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.take_append_drop] using ha
    obtain ⟨g, hg, hit⟩ := mixedFromGroup cover h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · rw [left] at hit
      contradiction
    · rw [right] at hit
      contradiction

theorem mixedSorted (k : ℕ) (l : List MixedState)
    (h : solveMixed k (sortBy mixedLE l.length l) = false) : solveMixed k l = false := by
  cases e : solveMixed k l
  · rfl
  · have hs : l ⊆ ([sortBy mixedLE l.length l] : List (List MixedState)).flatten := by
      intro a ha
      simpa using (sortBy_perm mixedLE l.length l).mem_iff.mpr ha
    obtain ⟨g, hg, hit⟩ := mixedFromGroup hs e
    obtain rfl := List.mem_singleton.mp hg
    rw [h] at hit
    contradiction

theorem mixedStep (k : ℕ) (l : List MixedState)
    (noTarget : l.contains (0,[target]) = false)
    (h : solveMixed k (mixedNext k l) = false) : solveMixed (k+1) l = false := by
  rw [solveMixed, Bool.or_eq_false_iff]
  exact ⟨noTarget, h⟩


def sector0 : List Sig := [(((0xf0000f0002070 : B)), ((0x555555555556d255 : B))), (((0xf0f00f0f01d88c : B)), ((0x888888888892408 : B))), (((0xff000ff001e0f0 : B)), ((0x22222222222009a2 : B))), (((0xf0000f0000e0100 : B)), ((0x4ccccccccccdb648 : B))), (((0x7000ff000ff01e0f : B)), ((0x1111111111124015 : B))), (((0x7f000ff000fe0703 : B)), ((0x22222222222009a2 : B)))]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked0 : solveMixed 5 (rootsAtMost sector0 5 1) = false := by decide +kernel

def sector1 : List Sig := [(((0x3e0003e001838 : B)), ((0x25294a5294a2a52a : B))), (((0x7fe007fe01f878 : B)), ((0x4210842108444210 : B))), (((0xf8000f8000e0180 : B)), ((0xc6318c631899524 : B))), (((0xf8000f8000e0180 : B)), ((0x5294a5294a544ad1 : B))), (((0x70001f0001f00607 : B)), ((0x318c6318c63228cb : B))), (((0x707c1f07c1f1e647 : B)), ((0x842108421091004 : B)))]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked1 : solveMixed 5 (rootsAtMost sector1 5 1) = false := by decide +kernel

def sector2 : List Sig := [(((0xf0000f0002070 : B)), ((0x555555555556d255 : B))), (((0xf0f00f0f01d88c : B)), ((0x888888888892408 : B))), (((0xff000ff001e0f0 : B)), ((0x22222222222009a2 : B))), (((0xf0000f0000e0100 : B)), ((0x4ccccccccccdb648 : B))), (((0x7000ff000ff01e0f : B)), ((0x1111111111124015 : B))), (((0x7f000ff000fe0703 : B)), ((0x22222222222009a2 : B)))]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked2 : solveMixed 5 (rootsAtMost sector2 5 2) = false := by decide +kernel

def sector3 : List Sig := [(((0x3e0003e001838 : B)), ((0x25294a5294a2a52a : B))), (((0x7fe007fe01f878 : B)), ((0x4210842108444210 : B))), (((0xf8000f8000e0180 : B)), ((0xc6318c631899524 : B))), (((0xf8000f8000e0180 : B)), ((0x5294a5294a544ad1 : B))), (((0x70001f0001f00607 : B)), ((0x318c6318c63228cb : B))), (((0x707c1f07c1f1e647 : B)), ((0x842108421091004 : B)))]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked3 : solveMixed 5 (rootsAtMost sector3 5 2) = false := by decide +kernel

def sector4 : List Sig := [(((0xf0000f0002070 : B)), ((0x555555555556d255 : B))), (((0xf0f00f0f01d88c : B)), ((0x888888888892408 : B))), (((0xff000ff001e0f0 : B)), ((0x22222222222009a2 : B))), (((0xf0000f0000e0100 : B)), ((0x4ccccccccccdb648 : B))), (((0x7000ff000ff01e0f : B)), ((0x1111111111124015 : B))), (((0x7f000ff000fe0703 : B)), ((0x22222222222009a2 : B)))]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked4 : solveMixed 6 (rootsAtMost sector4 6 0) = false := by decide +kernel

def sector5 : List Sig := [((0 : B), ((0x152a54a9a6aa9119 : B))), (((0x7e0000800 : B)), ((0x70e1c3871c666248 : B))), (((0x3ffe000780f : B)), ((0x810204000110c04 : B))), (((0x1fff80007f07f : B)), ((0x3060c18618800b3 : B))), (((0xfe000000780380 : B)), ((0x22448912490422a2 : B))), (((0x7f01fc001f878470 : B)), ((0x4081020410404040 : B))), (((0x7ffe00001ff80780 : B)), ((0xc18306082119d04 : B)))]

def splitSeed5 : List MixedState := rootsAtMost sector5 6 1

def split5 : List MixedState := sortBy mixedLE splitSeed5.length splitSeed5

def split5a : List MixedState := split5.take 10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split5aOK : solveMixed 6 split5a = false := by decide +kernel

def split5b : List MixedState := split5.drop 10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split5bOK : solveMixed 6 split5b = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split5OK : solveMixed 6 split5 = false := by exact mixedSplit 6 10 split5 split5aOK split5bOK

theorem checked5 : solveMixed 6 (rootsAtMost sector5 6 1) = false := by exact mixedSorted 6 splitSeed5 split5OK

def sector6 : List Sig := [(((0x7e0000800 : B)), ((0x60c1830618464208 : B))), (((0x3f80000700f : B)), ((0x3060c1820888c93 : B))), (((0x1fc0000078070 : B)), ((0xc183060c3311024 : B))), (((0x1fc07e0078870 : B)), ((0x1122448904082d51 : B))), (((0xfe000000780380 : B)), ((0x264c99326992d2a2 : B))), (((0x7f0003f81f80740f : B)), ((0x489122449265000c : B))), (((0x7ffe00001ff80780 : B)), ((0x1020408104002140 : B)))]

def splitSeed6 : List MixedState := rootsAtMost sector6 6 2

def split6 : List MixedState := sortBy mixedLE splitSeed6.length splitSeed6

def split6a : List MixedState := split6.take 20

def split6aa : List MixedState := split6a.take 10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split6aaOK : solveMixed 6 split6aa = false := by decide +kernel

def split6ab : List MixedState := split6a.drop 10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split6abOK : solveMixed 6 split6ab = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split6aOK : solveMixed 6 split6a = false := by exact mixedSplit 6 10 split6a split6aaOK split6abOK

def split6b : List MixedState := split6.drop 20

def split6ba : List MixedState := split6b.take 10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split6baOK : solveMixed 6 split6ba = false := by decide +kernel

def split6bb : List MixedState := split6b.drop 10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split6bbOK : solveMixed 6 split6bb = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split6bOK : solveMixed 6 split6b = false := by exact mixedSplit 6 10 split6b split6baOK split6bbOK

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split6OK : solveMixed 6 split6 = false := by exact mixedSplit 6 20 split6 split6aOK split6bOK

theorem checked6 : solveMixed 6 (rootsAtMost sector6 6 2) = false := by exact mixedSorted 6 splitSeed6 split6OK

def sector7 : List Sig := [((0 : B), ((0x70e1c386399cc43 : B))), (((0x7e0000400 : B)), ((0x60c1830618443120 : B))), (((0x3ffe0003c0f : B)), ((0x12244891010a8689 : B))), (((0x1fff80007f83f : B)), ((0x810204084200014 : B))), (((0xfe0000007801c0 : B)), ((0x2952a54aaca45954 : B))), (((0x7f01fc001f87c230 : B)), ((0x4489122452512022 : B))), (((0x7ffe00001ff803c0 : B)), ((0x1020408100020288 : B)))]

def splitSeed7 : List MixedState := rootsAtMost sector7 6 1

def split7 : List MixedState := sortBy mixedLE splitSeed7.length splitSeed7

def split7a : List MixedState := split7.take 10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split7aOK : solveMixed 6 split7a = false := by decide +kernel

def split7b : List MixedState := split7.drop 10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split7bOK : solveMixed 6 split7b = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split7OK : solveMixed 6 split7 = false := by exact mixedSplit 6 10 split7 split7aOK split7bOK

theorem checked7 : solveMixed 6 (rootsAtMost sector7 6 1) = false := by exact mixedSorted 6 splitSeed7 split7OK

def sector8 : List Sig := [((0 : B), ((0x70e1c386399cc43 : B))), (((0x7e0000400 : B)), ((0x60c1830618443120 : B))), (((0x3ffe0003c0f : B)), ((0x12244891010a8689 : B))), (((0x1fff80007f83f : B)), ((0x810204084200014 : B))), (((0xfe0000007801c0 : B)), ((0x2952a54aaca45954 : B))), (((0x7f01fc001f87c230 : B)), ((0x4489122452512022 : B))), (((0x7ffe00001ff803c0 : B)), ((0x1020408100020288 : B)))]

def splitSeed8 : List MixedState := rootsAtMost sector8 6 2

def split8 : List MixedState := sortBy mixedLE splitSeed8.length splitSeed8

def split8a : List MixedState := split8.take 16

def split8aa : List MixedState := split8a.take 8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split8aaOK : solveMixed 6 split8aa = false := by decide +kernel

def split8ab : List MixedState := split8a.drop 8

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split8abOK : solveMixed 6 split8ab = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split8aOK : solveMixed 6 split8a = false := by exact mixedSplit 6 8 split8a split8aaOK split8abOK

def split8b : List MixedState := split8.drop 16

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split8bOK : solveMixed 6 split8b = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split8OK : solveMixed 6 split8 = false := by exact mixedSplit 6 16 split8 split8aOK split8bOK

theorem checked8 : solveMixed 6 (rootsAtMost sector8 6 2) = false := by exact mixedSorted 6 splitSeed8 split8OK

def sector9 : List Sig := [(((0x7e0002000 : B)), ((0x60c1830618860418 : B))), (((0x3f80000c01f : B)), ((0x3060c1821192823 : B))), (((0x1fc00000701e0 : B)), ((0xc183060c62042c4 : B))), (((0x1fc07e00721e0 : B)), ((0x112244890148b121 : B))), (((0xfe03f800f8c61f : B)), ((0x244891224a02064c : B))), (((0x7f0000001f001800 : B)), ((0x4a952a54b4b54892 : B))), (((0x7ffe00001ff81e00 : B)), ((0x1020408100409100 : B)))]

def splitSeed9 : List MixedState := rootsAtMost sector9 6 1

def split9 : List MixedState := sortBy mixedLE splitSeed9.length splitSeed9

def split9a : List MixedState := split9.take 12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split9aOK : solveMixed 6 split9a = false := by decide +kernel

def split9b : List MixedState := split9.drop 12

def split9ba : List MixedState := split9b.take 6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split9baOK : solveMixed 6 split9ba = false := by decide +kernel

def split9bb : List MixedState := split9b.drop 6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split9bbOK : solveMixed 6 split9bb = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split9bOK : solveMixed 6 split9b = false := by exact mixedSplit 6 6 split9b split9baOK split9bbOK

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split9OK : solveMixed 6 split9 = false := by exact mixedSplit 6 12 split9 split9aOK split9bOK

theorem checked9 : solveMixed 6 (rootsAtMost sector9 6 1) = false := by exact mixedSorted 6 splitSeed9 split9OK

def sector10 : List Sig := [(((0x7e0000800 : B)), ((0x60c1830618464208 : B))), (((0x3f80000700f : B)), ((0x3060c1820888c93 : B))), (((0x1fc0000078070 : B)), ((0xc183060c3311024 : B))), (((0x1fc07e0078870 : B)), ((0x1122448904082d51 : B))), (((0xfe000000780380 : B)), ((0x264c99326992d2a2 : B))), (((0x7f0003f81f80740f : B)), ((0x489122449265000c : B))), (((0x7ffe00001ff80780 : B)), ((0x1020408104002140 : B)))]

def splitSeed10 : List MixedState := rootsAtMost sector10 6 3

def split10 : List MixedState := sortBy mixedLE splitSeed10.length splitSeed10

def split10a : List MixedState := split10.take 21

def split10aa : List MixedState := split10a.take 10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split10aaOK : solveMixed 6 split10aa = false := by decide +kernel

def split10ab : List MixedState := split10a.drop 10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split10abOK : solveMixed 6 split10ab = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split10aOK : solveMixed 6 split10a = false := by exact mixedSplit 6 10 split10a split10aaOK split10abOK

def split10b : List MixedState := split10.drop 21

def split10ba : List MixedState := split10b.take 11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split10baOK : solveMixed 6 split10ba = false := by decide +kernel

def split10bb : List MixedState := split10b.drop 11

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split10bbOK : solveMixed 6 split10bb = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split10bOK : solveMixed 6 split10b = false := by exact mixedSplit 6 11 split10b split10baOK split10bbOK

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split10OK : solveMixed 6 split10 = false := by exact mixedSplit 6 21 split10 split10aOK split10bOK

theorem checked10 : solveMixed 6 (rootsAtMost sector10 6 3) = false := by exact mixedSorted 6 splitSeed10 split10OK

def regionPick0 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 17, 17, 23, 23, 23, 28, 31, 0, 0, 17, 17, 23, 28, 28, 28, 31, 31, 31, 0, 0, 0, 0, 17, 17, 17, 17, 23, 23, 23, 23, 28, 28, 28, 28, 31, 31, 31, 31, 0, 0, 0, 0, 17, 17, 17, 17, 23, 23, 23, 23, 28, 28, 28, 28, 31, 31, 31, 31, 0, 0, 0] else [6, 9, 6, 21, 6, 9, 26, 9, 9, 26, 21, 9, 26, 21, 6, 26, 21, 6, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26] : List ℕ).getD j.val 0))
def regionPre0 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 7, 0, 0, 8]
    else [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 6] : List ℕ).getD j.val 0))
def regionMask0 : Sig := (((0x90820001 : B)), ((0x4200240 : B)))
def regionRaw0 : List Sig := raw
def regionBasis0 : List Sig := [((0 : B), (0 : B)), (((0x20001 : B)), ((0x40 : B))), (((0x10800000 : B)), ((0x200 : B))), (((0x80000000 : B)), ((0x4200000 : B))), ((0 : B), (0 : B)), ((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x800000 : B)), ((0x4000040 : B))), (((0x80000001 : B)), ((0x200 : B))), ((0 : B), (0 : B)), (((0x10020000 : B)), ((0x200000 : B))), ((0 : B), (0 : B))]
def regionExtras0 : List Sig := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem data0 : ordered (projectData regionPick0 regionRaw0) = sector0 := by decide +kernel

def regionPick1 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [29, 29, 29, 35, 35, 35, 38, 39, 39, 29, 29, 35, 35, 38, 38, 38, 38, 39, 39, 39, 29, 29, 29, 29, 29, 35, 35, 35, 35, 35, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 29, 29, 29, 29, 29, 35, 35, 35, 35, 35, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 29, 29, 29] else [9, 25, 16, 25, 13, 15, 9, 9, 15, 13, 15, 9, 16, 25, 13, 15, 16, 25, 13, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13] : List ℕ).getD j.val 0))
def regionPre1 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 7]
    else [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List ℕ).getD j.val 0))
def regionMask1 : Sig := (((0xc820000000 : B)), ((0x201a200 : B)))
def regionRaw1 : List Sig := raw
def regionBasis1 : List Sig := [((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x20000000 : B)), ((0x2000200 : B))), ((0 : B), (0 : B)), (((0x4800000000 : B)), ((0x2000 : B))), (((0x8000000000 : B)), ((0x18000 : B))), ((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x8000000000 : B)), ((0x2200 : B))), (((0x800000000 : B)), ((0x2008000 : B))), ((0 : B), (0 : B)), (((0x4020000000 : B)), ((0x10000 : B)))]
def regionExtras1 : List Sig := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem data1 : ordered (projectData regionPick1 regionRaw1) = sector1 := by decide +kernel

def regionPick2 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 17, 17, 23, 23, 23, 28, 31, 0, 0, 17, 17, 23, 28, 28, 28, 31, 31, 31, 0, 0, 0, 0, 17, 17, 17, 17, 23, 23, 23, 23, 28, 28, 28, 28, 31, 31, 31, 31, 0, 0, 0, 0, 17, 17, 17, 17, 23, 23, 23, 23, 28, 28, 28, 28, 31, 31, 31, 31, 0, 0, 0] else [6, 9, 6, 21, 6, 9, 26, 9, 9, 26, 21, 9, 26, 21, 6, 26, 21, 6, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26] : List ℕ).getD j.val 0))
def regionPre2 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 7, 0, 0, 8]
    else [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 6] : List ℕ).getD j.val 0))
def regionMask2 : Sig := (((0x90820001 : B)), ((0x4200240 : B)))
def regionRaw2 : List Sig := raw
def regionBasis2 : List Sig := [((0 : B), (0 : B)), (((0x20001 : B)), ((0x40 : B))), (((0x10800000 : B)), ((0x200 : B))), (((0x80000000 : B)), ((0x4200000 : B))), ((0 : B), (0 : B)), ((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x800000 : B)), ((0x4000040 : B))), (((0x80000001 : B)), ((0x200 : B))), ((0 : B), (0 : B)), (((0x10020000 : B)), ((0x200000 : B))), ((0 : B), (0 : B))]
def regionExtras2 : List Sig := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem data2 : ordered (projectData regionPick2 regionRaw2) = sector2 := by decide +kernel

def regionPick3 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [29, 29, 29, 35, 35, 35, 38, 39, 39, 29, 29, 35, 35, 38, 38, 38, 38, 39, 39, 39, 29, 29, 29, 29, 29, 35, 35, 35, 35, 35, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 29, 29, 29, 29, 29, 35, 35, 35, 35, 35, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 29, 29, 29] else [9, 25, 16, 25, 13, 15, 9, 9, 15, 13, 15, 9, 16, 25, 13, 15, 16, 25, 13, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13, 15, 16, 9, 25, 13] : List ℕ).getD j.val 0))
def regionPre3 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 6, 7]
    else [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List ℕ).getD j.val 0))
def regionMask3 : Sig := (((0xc820000000 : B)), ((0x201a200 : B)))
def regionRaw3 : List Sig := raw
def regionBasis3 : List Sig := [((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x20000000 : B)), ((0x2000200 : B))), ((0 : B), (0 : B)), (((0x4800000000 : B)), ((0x2000 : B))), (((0x8000000000 : B)), ((0x18000 : B))), ((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x8000000000 : B)), ((0x2200 : B))), (((0x800000000 : B)), ((0x2008000 : B))), ((0 : B), (0 : B)), (((0x4020000000 : B)), ((0x10000 : B)))]
def regionExtras3 : List Sig := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem data3 : ordered (projectData regionPick3 regionRaw3) = sector3 := by decide +kernel

def regionPick4 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 17, 17, 23, 23, 23, 28, 31, 0, 0, 17, 17, 23, 28, 28, 28, 31, 31, 31, 0, 0, 0, 0, 17, 17, 17, 17, 23, 23, 23, 23, 28, 28, 28, 28, 31, 31, 31, 31, 0, 0, 0, 0, 17, 17, 17, 17, 23, 23, 23, 23, 28, 28, 28, 28, 31, 31, 31, 31, 0, 0, 0] else [6, 9, 6, 21, 6, 9, 26, 9, 9, 26, 21, 9, 26, 21, 6, 26, 21, 6, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26, 21, 6, 9, 26] : List ℕ).getD j.val 0))
def regionPre4 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 7, 0, 0, 8]
    else [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 6] : List ℕ).getD j.val 0))
def regionMask4 : Sig := (((0x90820001 : B)), ((0x4200240 : B)))
def regionRaw4 : List Sig := raw
def regionBasis4 : List Sig := [((0 : B), (0 : B)), (((0x20001 : B)), ((0x40 : B))), (((0x10800000 : B)), ((0x200 : B))), (((0x80000000 : B)), ((0x4200000 : B))), ((0 : B), (0 : B)), ((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x800000 : B)), ((0x4000040 : B))), (((0x80000001 : B)), ((0x200 : B))), ((0 : B), (0 : B)), (((0x10020000 : B)), ((0x200000 : B))), ((0 : B), (0 : B))]
def regionExtras4 : List Sig := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem data4 : ordered (projectData regionPick4 regionRaw4) = sector4 := by decide +kernel

def regionPick5 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 17, 17, 17, 23, 23, 23, 28, 31, 0, 0, 0, 17, 17, 17, 17, 23, 23, 23, 23, 28, 28, 28, 28, 28, 28, 31, 31, 31, 31, 31, 31, 0, 0, 0, 0, 0, 0, 0, 17, 17, 17, 17, 17, 17, 17, 23, 23, 23, 23, 23, 23, 23, 28, 28, 28, 28, 28, 28, 28] else [5, 6, 9, 10, 5, 6, 21, 6, 24, 26, 9, 9, 24, 26, 21, 24, 9, 10, 26, 5, 9, 10, 21, 5, 6, 24, 10, 26, 21, 5, 6, 24, 10, 26, 21, 5, 6, 24, 9, 10, 26, 21, 5, 6, 24, 9, 10, 26, 21, 5, 6, 24, 9, 10, 26, 21, 5, 6, 24, 9, 10, 26, 21] : List ℕ).getD j.val 0))
def regionPre5 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 10, 0, 0, 11]
    else [0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 8, 0, 9] : List ℕ).getD j.val 0))
def regionMask5 : Sig := (((0x90820001 : B)), ((0x5200660 : B)))
def regionRaw5 : List Sig := raw
def regionBasis5 : List Sig := [((0 : B), (0 : B)), (((0x20001 : B)), ((0x60 : B))), (((0x10800000 : B)), ((0x1000200 : B))), (((0x80000000 : B)), ((0x4200400 : B))), ((0 : B), (0 : B)), ((0 : B), (0 : B)), ((0 : B), ((0x1000420 : B))), (((0x800000 : B)), ((0x4000040 : B))), (((0x80000001 : B)), ((0x200 : B))), ((0 : B), (0 : B)), (((0x10020000 : B)), ((0x200000 : B))), ((0 : B), (0 : B))]
def regionExtras5 : List Sig := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem data5 : ordered (projectData regionPick5 regionRaw5) = sector5 := by decide +kernel

def regionPick6 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [29, 29, 29, 29, 31, 31, 31, 35, 35, 35, 38, 39, 29, 29, 29, 31, 31, 31, 31, 35, 35, 35, 35, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 29, 29, 29, 29, 29, 29, 29, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 38, 38, 38, 38, 38, 38, 38] else [9, 25, 12, 16, 9, 11, 13, 25, 13, 15, 9, 9, 11, 13, 15, 25, 12, 15, 16, 9, 11, 12, 16, 25, 11, 12, 13, 15, 16, 25, 11, 12, 13, 15, 16, 9, 25, 11, 12, 13, 15, 16, 9, 25, 11, 12, 13, 15, 16, 9, 25, 11, 12, 13, 15, 16, 9, 25, 11, 12, 13, 15, 16] : List ℕ).getD j.val 0))
def regionPre6 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 7, 0, 0, 10, 11]
    else [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 6, 0, 9, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List ℕ).getD j.val 0))
def regionMask6 : Sig := (((0xc8a0000000 : B)), ((0x201ba00 : B)))
def regionRaw6 : List Sig := raw
def regionBasis6 : List Sig := [((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x20000000 : B)), ((0x2000200 : B))), (((0x80000000 : B)), ((0x1800 : B))), (((0x4800000000 : B)), ((0x2000 : B))), (((0x8000000000 : B)), ((0x18000 : B))), ((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x8080000000 : B)), ((0x2200 : B))), (((0x800000000 : B)), ((0x2008800 : B))), ((0 : B), (0 : B)), (((0x4020000000 : B)), ((0x11000 : B)))]
def regionExtras6 : List Sig := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem data6 : ordered (projectData regionPick6 regionRaw6) = sector6 := by decide +kernel

def regionPick7 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 17, 17, 23, 23, 23, 28, 31, 0, 0, 0, 17, 17, 17, 17, 17, 23, 23, 23, 23, 28, 28, 28, 28, 28, 28, 31, 31, 31, 31, 31, 31, 0, 0, 0, 0, 0, 0, 0, 17, 17, 17, 17, 17, 17, 17, 23, 23, 23, 23, 23, 23, 23, 28, 28, 28, 28, 28, 28, 28] else [1, 3, 6, 9, 6, 21, 23, 9, 26, 9, 1, 23, 26, 21, 23, 1, 3, 9, 26, 1, 3, 6, 21, 23, 1, 3, 6, 26, 21, 23, 3, 6, 9, 26, 21, 23, 1, 3, 6, 9, 26, 21, 23, 1, 3, 6, 9, 26, 21, 23, 1, 3, 6, 9, 26, 21, 23, 1, 3, 6, 9, 26, 21] : List ℕ).getD j.val 0))
def regionPre7 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 10]
    else [0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 6, 0, 0, 8] : List ℕ).getD j.val 0))
def regionMask7 : Sig := (((0x90820001 : B)), ((0x4a0024a : B)))
def regionRaw7 : List Sig := raw
def regionBasis7 : List Sig := [((0 : B), ((0x80000a : B))), (((0x20001 : B)), ((0x40 : B))), (((0x10800000 : B)), ((0x200 : B))), (((0x80000000 : B)), ((0x4200000 : B))), ((0 : B), (0 : B)), ((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x800000 : B)), ((0x4800040 : B))), (((0x80000001 : B)), ((0x202 : B))), ((0 : B), (0 : B)), (((0x10020000 : B)), ((0x200008 : B))), ((0 : B), (0 : B))]
def regionExtras7 : List Sig := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem data7 : ordered (projectData regionPick7 regionRaw7) = sector7 := by decide +kernel

def regionPick8 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 17, 17, 23, 23, 23, 28, 31, 0, 0, 0, 17, 17, 17, 17, 17, 23, 23, 23, 23, 28, 28, 28, 28, 28, 28, 31, 31, 31, 31, 31, 31, 0, 0, 0, 0, 0, 0, 0, 17, 17, 17, 17, 17, 17, 17, 23, 23, 23, 23, 23, 23, 23, 28, 28, 28, 28, 28, 28, 28] else [1, 3, 6, 9, 6, 21, 23, 9, 26, 9, 1, 23, 26, 21, 23, 1, 3, 9, 26, 1, 3, 6, 21, 23, 1, 3, 6, 26, 21, 23, 3, 6, 9, 26, 21, 23, 1, 3, 6, 9, 26, 21, 23, 1, 3, 6, 9, 26, 21, 23, 1, 3, 6, 9, 26, 21, 23, 1, 3, 6, 9, 26, 21] : List ℕ).getD j.val 0))
def regionPre8 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 9, 0, 0, 10]
    else [0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 6, 0, 0, 8] : List ℕ).getD j.val 0))
def regionMask8 : Sig := (((0x90820001 : B)), ((0x4a0024a : B)))
def regionRaw8 : List Sig := raw
def regionBasis8 : List Sig := [((0 : B), ((0x80000a : B))), (((0x20001 : B)), ((0x40 : B))), (((0x10800000 : B)), ((0x200 : B))), (((0x80000000 : B)), ((0x4200000 : B))), ((0 : B), (0 : B)), ((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x800000 : B)), ((0x4800040 : B))), (((0x80000001 : B)), ((0x202 : B))), ((0 : B), (0 : B)), (((0x10020000 : B)), ((0x200008 : B))), ((0 : B), (0 : B))]
def regionExtras8 : List Sig := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem data8 : ordered (projectData regionPick8 regionRaw8) = sector8 := by decide +kernel

def regionPick9 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [23, 23, 23, 23, 23, 31, 31, 31, 31, 33, 33, 35, 35, 39, 23, 23, 31, 31, 31, 33, 33, 33, 33, 33, 35, 35, 35, 35, 35, 39, 39, 39, 39, 39, 39, 23, 23, 23, 23, 23, 23, 23, 31, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 33, 35, 35, 35, 35, 35, 35, 35] else [9, 25, 26, 27, 15, 9, 26, 11, 13, 26, 27, 25, 13, 9, 11, 13, 25, 27, 15, 9, 25, 11, 13, 15, 9, 26, 11, 27, 15, 25, 26, 11, 13, 27, 15, 9, 25, 26, 11, 13, 27, 15, 9, 25, 26, 11, 13, 27, 15, 9, 25, 26, 11, 13, 27, 15, 9, 25, 26, 11, 13, 27, 15] : List ℕ).getD j.val 0))
def regionPre9 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 9, 0, 11, 0, 0, 0, 13]
    else [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 8, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3] : List ℕ).getD j.val 0))
def regionMask9 : Sig := (((0x8a80800000 : B)), ((0xe00aa00 : B)))
def regionRaw9 : List Sig := raw
def regionBasis9 : List Sig := [((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x800000 : B)), ((0x2000200 : B))), (((0x80000000 : B)), ((0x4000800 : B))), (((0xa00000000 : B)), ((0x2000 : B))), (((0x8000000000 : B)), ((0x8008000 : B))), ((0 : B), (0 : B)), (((0x200800000 : B)), ((0xc000000 : B))), (((0x8080000000 : B)), ((0x2200 : B))), (((0x800000000 : B)), ((0x2008800 : B))), ((0 : B), (0 : B)), ((0 : B), (0 : B))]
def regionExtras9 : List Sig := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem data9 : ordered (projectData regionPick9 regionRaw9) = sector9 := by decide +kernel

def regionPick10 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [29, 29, 29, 29, 31, 31, 31, 35, 35, 35, 38, 39, 29, 29, 29, 31, 31, 31, 31, 35, 35, 35, 35, 38, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 29, 29, 29, 29, 29, 29, 29, 31, 31, 31, 31, 31, 31, 31, 35, 35, 35, 35, 35, 35, 35, 38, 38, 38, 38, 38, 38, 38] else [9, 25, 12, 16, 9, 11, 13, 25, 13, 15, 9, 9, 11, 13, 15, 25, 12, 15, 16, 9, 11, 12, 16, 25, 11, 12, 13, 15, 16, 25, 11, 12, 13, 15, 16, 9, 25, 11, 12, 13, 15, 16, 9, 25, 11, 12, 13, 15, 16, 9, 25, 11, 12, 13, 15, 16, 9, 25, 11, 12, 13, 15, 16] : List ℕ).getD j.val 0))
def regionPre10 (side : Bool) (j : Fin 63) : Fin 63 :=
  Fin.ofNat 63 (((if side then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 7, 0, 0, 10, 11]
    else [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 6, 0, 9, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1] : List ℕ).getD j.val 0))
def regionMask10 : Sig := (((0xc8a0000000 : B)), ((0x201ba00 : B)))
def regionRaw10 : List Sig := raw
def regionBasis10 : List Sig := [((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x20000000 : B)), ((0x2000200 : B))), (((0x80000000 : B)), ((0x1800 : B))), (((0x4800000000 : B)), ((0x2000 : B))), (((0x8000000000 : B)), ((0x18000 : B))), ((0 : B), (0 : B)), ((0 : B), (0 : B)), (((0x8080000000 : B)), ((0x2200 : B))), (((0x800000000 : B)), ((0x2008800 : B))), ((0 : B), (0 : B)), (((0x4020000000 : B)), ((0x11000 : B)))]
def regionExtras10 : List Sig := []

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem data10 : ordered (projectData regionPick10 regionRaw10) = sector10 := by decide +kernel

def regionPick (i : Fin 11) : Bool → Fin 63 → Fin 63 := [regionPick0, regionPick1, regionPick2, regionPick3, regionPick4, regionPick5, regionPick6, regionPick7, regionPick8, regionPick9, regionPick10].getD i.val regionPick0

def regionPre (i : Fin 11) : Bool → Fin 63 → Fin 63 := [regionPre0, regionPre1, regionPre2, regionPre3, regionPre4, regionPre5, regionPre6, regionPre7, regionPre8, regionPre9, regionPre10].getD i.val regionPre0

def regionMask (i : Fin 11) : Sig := [regionMask0, regionMask1, regionMask2, regionMask3, regionMask4, regionMask5, regionMask6, regionMask7, regionMask8, regionMask9, regionMask10].getD i.val regionMask0

def regionRaw (i : Fin 11) : List Sig := [regionRaw0, regionRaw1, regionRaw2, regionRaw3, regionRaw4, regionRaw5, regionRaw6, regionRaw7, regionRaw8, regionRaw9, regionRaw10].getD i.val []

def regionBasis (i : Fin 11) : List Sig := [regionBasis0, regionBasis1, regionBasis2, regionBasis3, regionBasis4, regionBasis5, regionBasis6, regionBasis7, regionBasis8, regionBasis9, regionBasis10].getD i.val []

def regionExtras (i : Fin 11) : List Sig := [regionExtras0, regionExtras1, regionExtras2, regionExtras3, regionExtras4, regionExtras5, regionExtras6, regionExtras7, regionExtras8, regionExtras9, regionExtras10].getD i.val []

def regionLimit (i : Fin 11) : ℕ := [5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6].getD i.val 0
def regionNotes (i : Fin 11) : ℕ := [1, 1, 2, 2, 0, 1, 2, 1, 2, 1, 3].getD i.val 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem regionBasis_match (i : Fin 11) : regionBasis i = (regionRaw i).map (crop (regionMask i)) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem regionSelected (i : Fin 11) : ∀ s j, bit s (regionPick i s j) (regionMask i) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem regionInverse_eq (i : Fin 11) : ∀ s j, bit s j (regionMask i) = true →
    regionPick i s (regionPre i s j) = j := by
  fin_cases i <;> decide +kernel

theorem regionInverse (i : Fin 11) (s j) (h : bit s j (regionMask i) = true) :
    ∃ k, regionPick i s k = j := ⟨regionPre i s j, regionInverse_eq i s j h⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem regionNodup (i : Fin 11) : (projectData (regionPick i) (regionRaw i)).Nodup := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem regionExtraAll (i : Fin 11) :
    (regionExtras i).all (binaryBuilt (regionMask i) (regionRaw i)).contains = true := by
  fin_cases i <;> decide +kernel

theorem regionExtraGood (i : Fin 11) (z) (hz : z ∈ regionExtras i) : z ∈ binaryBuilt (regionMask i) (regionRaw i) := by
  simpa using List.all_eq_true.mp (regionExtraAll i) z hz

theorem regionChecked (i : Fin 11) :
    solveMixed (regionLimit i) (rootsAtMost (ordered (projectData (regionPick i) (regionRaw i))) (regionLimit i) (regionNotes i)) = false := by
  fin_cases i
  · change solveMixed 5 (rootsAtMost (ordered (projectData regionPick0 regionRaw0)) 5 1) = false
    rw [data0]
    exact checked0
  · change solveMixed 5 (rootsAtMost (ordered (projectData regionPick1 regionRaw1)) 5 1) = false
    rw [data1]
    exact checked1
  · change solveMixed 5 (rootsAtMost (ordered (projectData regionPick2 regionRaw2)) 5 2) = false
    rw [data2]
    exact checked2
  · change solveMixed 5 (rootsAtMost (ordered (projectData regionPick3 regionRaw3)) 5 2) = false
    rw [data3]
    exact checked3
  · change solveMixed 6 (rootsAtMost (ordered (projectData regionPick4 regionRaw4)) 6 0) = false
    rw [data4]
    exact checked4
  · change solveMixed 6 (rootsAtMost (ordered (projectData regionPick5 regionRaw5)) 6 1) = false
    rw [data5]
    exact checked5
  · change solveMixed 6 (rootsAtMost (ordered (projectData regionPick6 regionRaw6)) 6 2) = false
    rw [data6]
    exact checked6
  · change solveMixed 6 (rootsAtMost (ordered (projectData regionPick7 regionRaw7)) 6 1) = false
    rw [data7]
    exact checked7
  · change solveMixed 6 (rootsAtMost (ordered (projectData regionPick8 regionRaw8)) 6 2) = false
    rw [data8]
    exact checked8
  · change solveMixed 6 (rootsAtMost (ordered (projectData regionPick9 regionRaw9)) 6 1) = false
    rw [data9]
    exact checked9
  · change solveMixed 6 (rootsAtMost (ordered (projectData regionPick10 regionRaw10)) 6 3) = false
    rw [data10]
    exact checked10

def close (k t : ℕ) (v : List Sig) : Bool :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).any fun i =>
    closesPrepared (regionMask i) (regionBasis i) (regionExtras i) (regionLimit i) (regionNotes i) k t v


theorem close_sound (k m t : ℕ) (v : List Sig) (hn : v.Nodup) (hle : m ≤ k)
    (h : Live m t v.toFinset) : close k t v = false := by
  cases he : close k t v
  · rfl
  · obtain ⟨i,_,hit⟩ := List.any_eq_true.mp he
    rw [regionBasis_match] at hit
    exact False.elim (closesPrepared_sound (regionSelected i) (regionInverse i) (regionExtraGood i)
      (regionNodup i) (regionChecked i) hit hn h hle)





set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem allClosed : survives close 10 (rootsAtMost raw 10 10) = [] := by decide +kernel

def ckt : Circuit := ⟨[⟨.or, [7, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [13, 2]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [17, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [5, 19]⟩, ⟨.and, [20, 14]⟩, ⟨.or, [21, 18]⟩], 22⟩

theorem cktLegal : PEqualNP.MetaComplexity.FanInTwo ckt := by
  intro g h
  simp only [ckt,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem cktReads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 ckt := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem cktRepresents : PEqualNP.Represents.Represents truth ckt := by decide +kernel

theorem minimum (C : Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : PEqualNP.Represents.Represents truth C) : 11 ≤ C.size := by
  by_contra! hsmall
  obtain ⟨m,t,S,hm,ht,hl,hSub⟩ := extract C.gates raw fan (circuit_target C fan correct)
  have limit : m ≤ 10 := by change C.gates.length < 11 at hsmall; omega
  have nb : t ≤ 10 := (live_size hl).1.trans limit
  obtain ⟨v,hv,hn,rfl⟩ := mixedRoots_complete (by decide +kernel) hSub hl limit
  have good : (t,v) ∈ survives close 10 (rootsAtMost raw 10 10) := by
    simp [survives,rootsAtMost,hv,nb,close_sound 10 m t v hn limit hl]
  rw [allClosed] at good
  simp at good

end PEqualNP.Outside.V_meta_125178__k11


theorem PEqualNP.Outside.V_meta_125178__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5269300480 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5269300480 (6 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  exact ⟨⟨PEqualNP.Outside.V_meta_125178__k11.ckt,PEqualNP.Outside.V_meta_125178__k11.cktLegal,PEqualNP.Outside.V_meta_125178__k11.cktReads,by decide,PEqualNP.Outside.V_meta_125178__k11.cktRepresents⟩,
    fun C fan _ correct => PEqualNP.Outside.V_meta_125178__k11.minimum C fan correct⟩
