import PEqualNP.Defs
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.V_meta_107764__k10.Core

abbrev B := BitVec 188
abbrev Sig := B × B
def top : B := BitVec.allOnes 188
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
  by_cases hi : i < 188
  · cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases ht : decide (0<t) <;>
      simp only [sep,neg,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 188 ≤ i)] at h

private lemma sep_binary (t d : Bool) (a b : Sig) (i : Nat)
    (h : (sep t (bin d a b)).getLsbD i = true) :
    (sep t a).getLsbD i = true ∨ (sep t b).getLsbD i = true := by
  by_cases hi : i < 188
  · cases t <;> cases d <;>
      cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
      cases hu : b.1.getLsbD i <;> cases hv : b.2.getLsbD i <;>
      simp only [sep,bin,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,hu,hv] at h ⊢ <;> first | contradiction | decide | exact h
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : 188 ≤ i)] at h

private lemma sep_weaken (t : Nat) (a : Sig) (i : Nat) (hi : i < 188)
    (h : (sep (decide (0<t)) a).getLsbD i = true) : (sep true a).getLsbD i = true := by
  cases ht : decide (0<t) <;> cases hx : a.1.getLsbD i <;> cases hy : a.2.getLsbD i <;>
    simp only [sep,ite_true,ite_false,reduceCtorEq,decide_true,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,hx,hy,ht] at h ⊢ <;> first | contradiction | decide | exact h

private lemma live_sep {k t S} (h : Live k t S) (i : Nat) (hi : i < 188) :
    ∃ a ∈ S, (sep (decide (0<t)) a).getLsbD i = true := by
  induction h using liveInd with
  | stop =>
    refine ⟨target,by simp,?_⟩
    change (BitVec.allOnes 188 &&& ~~~(0 : B)).getLsbD i = true
    rw [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_allOnes (v := 188)] <;> simp [hi]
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

def bit (side : Bool) (i : Fin 188) (a : Sig) : Bool :=
  (if side then a.1 else a.2).getLsbD i.val

private lemma bit_zero (s i) : bit s i zero = false := by cases s <;> simp [bit,zero]
private lemma bit_one (s i) : bit s i one = true := by
  cases s <;> change (BitVec.allOnes 188).getLsbD i.val = true <;> rw [BitVec.getLsbD_allOnes] <;> simp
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

open PEqualNP.MetaComplexity

def truth (x : Fin 7 → Bool) : Bool :=
  (18446725308996430336 * 2 ^ 64 + 18226291992340463616 : ℕ).testBit (tableIndex x)

def samples : List (Nat × Nat) :=
  [(42, 31), (42, 39), (42, 45), (42, 51), (42, 57), (42, 71), (42, 78), (42, 83), (42, 108), (52, 31), (52, 39), (52, 45), (52, 51), (52, 57), (52, 71), (52, 78), (52, 83), (52, 108), (73, 31), (73, 39), (73, 45), (73, 51), (73, 57), (73, 71), (73, 78), (73, 83), (73, 108), (84, 31), (84, 39), (84, 45), (84, 51), (84, 57), (84, 71), (84, 78), (84, 83), (84, 108), (88, 31), (88, 39), (88, 45), (88, 51), (88, 57), (88, 71), (88, 78), (88, 83), (88, 108), (97, 31), (97, 39), (97, 45), (97, 51), (97, 57), (97, 71), (97, 78), (97, 83), (97, 108), (98, 31), (98, 39), (98, 45), (98, 51), (98, 57), (98, 71), (98, 78), (98, 83), (98, 108), (112, 31), (112, 39), (112, 45), (112, 51), (112, 57), (112, 71), (112, 78), (112, 83), (112, 108), (42, 40), (42, 34), (42, 10), (43, 41), (43, 35), (43, 11), (46, 44), (46, 38), (46, 14), (47, 45), (47, 39), (47, 15), (52, 48), (52, 36), (52, 20), (53, 49), (53, 37), (53, 21), (54, 50), (54, 38), (54, 22), (55, 51), (55, 39), (55, 23), (58, 56), (58, 50), (58, 26), (59, 57), (59, 51), (59, 27), (60, 56), (60, 44), (60, 28), (61, 57), (61, 45), (61, 29), (62, 30), (63, 31), (73, 72), (73, 65), (73, 9), (75, 74), (75, 67), (75, 11), (77, 76), (77, 69), (77, 13), (79, 78), (79, 71), (79, 15), (84, 80), (84, 68), (84, 20), (85, 81), (85, 69), (85, 21), (86, 82), (86, 70), (86, 22), (87, 83), (87, 71), (87, 23), (88, 80), (88, 72), (88, 24), (89, 81), (89, 25), (90, 82), (90, 74), (90, 26), (91, 83), (91, 27), (92, 76), (92, 28), (93, 29), (94, 78), (94, 30), (95, 31), (97, 96), (97, 65), (97, 33), (98, 96), (98, 66), (98, 34), (99, 67), (99, 35), (101, 100), (101, 69), (101, 37), (102, 100), (102, 70), (102, 38), (103, 71), (103, 39), (105, 104), (105, 41), (106, 104), (106, 74), (109, 108), (109, 45), (110, 108), (110, 78), (112, 96), (112, 80), (112, 48), (113, 81), (113, 49), (114, 82), (114, 50), (115, 83), (115, 51), (116, 100), (120, 104), (120, 56), (121, 57), (124, 108)]

def sample (s : Bool) (i : Fin 188) (j : Fin 7) : Bool :=
  let pair := samples.getD i.val (0, 0)
  (if s then pair.1 else pair.2).testBit j.val

def raw : List Sig :=
  [(107854217024330018953637646824191684878544453160232812544, 107852626543745945905071578367553478638519795673588399807), (11512888890200568033790525366246840039940423983399174655, 11506525500653647740836986760962682537834103058075604715), (208441935395044635976116968307462604484267133915409677824, 208441935395044632865723412524022311319177616038171692903), (367822781515961792261579759497471597188951070606897185279, 367822781515955324172830578041924201008849563905252830037), (392294913220268765913715335750293845510173883949794983424, 159331645765625479649542977231923538995610431848769204889), (392318858460240300047032177143635498743854817582329888767, 388235416191746078502618080562830513506812158042021969182), (392318858461667547739735540876264522021856565524564803584, 237054663593274972349247501325870725308361852305627398624)]

private lemma sample_inputs (s : Bool) (i : Fin 188) :
    raw.map (bit s i) = List.ofFn (sample s i) := by
  revert s i
  decide +kernel

set_option maxHeartbeats 0 in
private lemma sample_val (s : Bool) (i : Fin 188) : truth (sample s i) = s := by
  revert s i
  decide +kernel

private lemma circuit_target (C : Circuit) (h : FanInTwo C)
    (hrep : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = truth x) :
    target ∈ execute C.gates raw := by
  let w := execute C.gates raw
  have project (s : Bool) (i : Fin 188) : bit s i (w.getD C.output zero) = s := by
    rw [← b_read]
    change ((execute C.gates raw).map _).getD C.output false = _
    rw [execute_bits _ _ _ _ (fun g hg => (h g hg).1), sample_inputs s i]
    exact (hrep (sample s i)).trans (sample_val s i)
  have et : w.getD C.output zero = target := by
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have p := project true ⟨i, hi⟩
      change (w.getD C.output zero).1.getLsbD i = true at p
      change _ = (BitVec.allOnes _).getLsbD _
      simpa only [BitVec.getLsbD_allOnes, hi, decide_true] using p
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have p := project false ⟨i, hi⟩
      change (w.getD C.output zero).2.getLsbD i = false at p
      have hz : (0 : B).getLsbD i = false := by simp
      exact p.trans hz.symm
  have rep := get_rep w C.output
  rw [et] at rep
  exact rep.resolve_right (fun hn => hn target_proper)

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

private lemma full_inputs : ∀ m : Fin 128,
    (unionSep true (pickBits raw m.val) == top) = true → m.val = 127 := by
  decide +kernel

private def after0 : List Sig :=
  [(bin false (raw.getD 0 zero) (raw.getD 1 zero)), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead0 : search 8 0 after0 = false := by decide +kernel

private def after1 : List Sig :=
  [(bin true (raw.getD 0 zero) (raw.getD 1 zero)), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead1 : search 8 0 after1 = false := by decide +kernel

private def after2 : List Sig :=
  [(bin false (raw.getD 0 zero) (raw.getD 2 zero)), (raw.getD 0 zero), (raw.getD 2 zero), (raw.getD 1 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead2 : search 8 0 after2 = false := by decide +kernel

private def after3 : List Sig :=
  [(bin true (raw.getD 0 zero) (raw.getD 2 zero)), (raw.getD 0 zero), (raw.getD 2 zero), (raw.getD 1 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead3 : search 8 0 after3 = false := by decide +kernel

private def after4 : List Sig :=
  [(bin false (raw.getD 0 zero) (raw.getD 3 zero)), (raw.getD 0 zero), (raw.getD 3 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead4 : search 8 0 after4 = false := by decide +kernel

private def after5 : List Sig :=
  [(bin true (raw.getD 0 zero) (raw.getD 3 zero)), (raw.getD 0 zero), (raw.getD 3 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead5 : search 8 0 after5 = false := by decide +kernel

private def after6 : List Sig :=
  [(bin false (raw.getD 0 zero) (raw.getD 4 zero)), (raw.getD 0 zero), (raw.getD 4 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead6 : search 8 0 after6 = false := by decide +kernel

private def after7 : List Sig :=
  [(bin true (raw.getD 0 zero) (raw.getD 4 zero)), (raw.getD 4 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead7 : search 8 0 after7 = false := by decide +kernel

private def after8 : List Sig :=
  [(bin true (raw.getD 0 zero) (raw.getD 4 zero)), (raw.getD 0 zero), (raw.getD 4 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead8 : search 8 0 after8 = false := by decide +kernel

private def after9 : List Sig :=
  [(bin false (raw.getD 0 zero) (raw.getD 5 zero)), (raw.getD 0 zero), (raw.getD 5 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead9 : search 8 0 after9 = false := by decide +kernel

private def after10 : List Sig :=
  [(bin true (raw.getD 0 zero) (raw.getD 5 zero)), (raw.getD 0 zero), (raw.getD 5 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead10 : search 8 0 after10 = false := by decide +kernel

private def after11 : List Sig :=
  [(bin false (raw.getD 0 zero) (raw.getD 6 zero)), (raw.getD 6 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead11 : search 8 0 after11 = false := by decide +kernel

private def after12 : List Sig :=
  [(bin false (raw.getD 0 zero) (raw.getD 6 zero)), (raw.getD 0 zero), (raw.getD 6 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead12 : search 8 0 after12 = false := by decide +kernel

private def after13 : List Sig :=
  [(bin true (raw.getD 0 zero) (raw.getD 6 zero)), (raw.getD 0 zero), (raw.getD 6 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead13 : search 8 0 after13 = false := by decide +kernel

private def after14 : List Sig :=
  [(bin false (raw.getD 1 zero) (raw.getD 2 zero)), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 0 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead14 : search 8 0 after14 = false := by decide +kernel

private def after15 : List Sig :=
  [(bin true (raw.getD 1 zero) (raw.getD 2 zero)), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 0 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead15 : search 8 0 after15 = false := by decide +kernel

private def after16 : List Sig :=
  [(bin false (raw.getD 1 zero) (raw.getD 3 zero)), (raw.getD 1 zero), (raw.getD 3 zero), (raw.getD 0 zero), (raw.getD 2 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead16 : search 8 0 after16 = false := by decide +kernel

private def after17 : List Sig :=
  [(bin true (raw.getD 1 zero) (raw.getD 3 zero)), (raw.getD 1 zero), (raw.getD 3 zero), (raw.getD 0 zero), (raw.getD 2 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead17 : search 8 0 after17 = false := by decide +kernel

private def after18 : List Sig :=
  [(bin false (raw.getD 1 zero) (raw.getD 4 zero)), (raw.getD 1 zero), (raw.getD 4 zero), (raw.getD 0 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead18 : search 8 0 after18 = false := by decide +kernel

private def after19 : List Sig :=
  [(bin true (raw.getD 1 zero) (raw.getD 4 zero)), (raw.getD 1 zero), (raw.getD 4 zero), (raw.getD 0 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead19 : search 8 0 after19 = false := by decide +kernel

private def after20 : List Sig :=
  [(bin false (raw.getD 1 zero) (raw.getD 5 zero)), (raw.getD 5 zero), (raw.getD 0 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead20 : search 8 0 after20 = false := by decide +kernel

private def after21 : List Sig :=
  [(bin false (raw.getD 1 zero) (raw.getD 5 zero)), (raw.getD 1 zero), (raw.getD 5 zero), (raw.getD 0 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead21 : search 8 0 after21 = false := by decide +kernel

private def after22 : List Sig :=
  [(bin true (raw.getD 1 zero) (raw.getD 5 zero)), (raw.getD 1 zero), (raw.getD 5 zero), (raw.getD 0 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead22 : search 8 0 after22 = false := by decide +kernel

private def after23 : List Sig :=
  [(bin false (raw.getD 1 zero) (raw.getD 6 zero)), (raw.getD 1 zero), (raw.getD 6 zero), (raw.getD 0 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead23 : search 8 0 after23 = false := by decide +kernel

private def after24 : List Sig :=
  [(bin true (raw.getD 1 zero) (raw.getD 6 zero)), (raw.getD 1 zero), (raw.getD 6 zero), (raw.getD 0 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead24 : search 8 0 after24 = false := by decide +kernel

private def after25 : List Sig :=
  [(bin false (raw.getD 2 zero) (raw.getD 3 zero)), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead25 : search 8 0 after25 = false := by decide +kernel

private def after26 : List Sig :=
  [(bin true (raw.getD 2 zero) (raw.getD 3 zero)), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead26 : search 8 0 after26 = false := by decide +kernel

private def after27 : List Sig :=
  [(bin false (raw.getD 2 zero) (raw.getD 4 zero)), (raw.getD 4 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 3 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead27 : search 8 0 after27 = false := by decide +kernel

private def after28 : List Sig :=
  [(bin false (raw.getD 2 zero) (raw.getD 4 zero)), (raw.getD 2 zero), (raw.getD 4 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 3 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead28 : search 8 0 after28 = false := by decide +kernel

private def after29 : List Sig :=
  [(bin true (raw.getD 2 zero) (raw.getD 4 zero)), (raw.getD 2 zero), (raw.getD 4 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 3 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead29 : search 8 0 after29 = false := by decide +kernel

private def after30 : List Sig :=
  [(bin false (raw.getD 2 zero) (raw.getD 5 zero)), (raw.getD 2 zero), (raw.getD 5 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead30 : search 8 0 after30 = false := by decide +kernel

private def after31 : List Sig :=
  [(bin true (raw.getD 2 zero) (raw.getD 5 zero)), (raw.getD 2 zero), (raw.getD 5 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead31 : search 8 0 after31 = false := by decide +kernel

private def after32 : List Sig :=
  [(bin false (raw.getD 2 zero) (raw.getD 6 zero)), (raw.getD 2 zero), (raw.getD 6 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead32 : search 8 0 after32 = false := by decide +kernel

private def after33 : List Sig :=
  [(bin true (raw.getD 2 zero) (raw.getD 6 zero)), (raw.getD 2 zero), (raw.getD 6 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 5 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead33 : search 8 0 after33 = false := by decide +kernel

private def after34 : List Sig :=
  [(bin false (raw.getD 3 zero) (raw.getD 4 zero)), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead34 : search 8 0 after34 = false := by decide +kernel

private def after35 : List Sig :=
  [(bin true (raw.getD 3 zero) (raw.getD 4 zero)), (raw.getD 3 zero), (raw.getD 4 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 5 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead35 : search 8 0 after35 = false := by decide +kernel

private def after36 : List Sig :=
  [(bin false (raw.getD 3 zero) (raw.getD 5 zero)), (raw.getD 3 zero), (raw.getD 5 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 4 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead36 : search 8 0 after36 = false := by decide +kernel

private def after37 : List Sig :=
  [(bin true (raw.getD 3 zero) (raw.getD 5 zero)), (raw.getD 3 zero), (raw.getD 5 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 4 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead37 : search 8 0 after37 = false := by decide +kernel

private def after38 : List Sig :=
  [(bin false (raw.getD 3 zero) (raw.getD 6 zero)), (raw.getD 3 zero), (raw.getD 6 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 4 zero), (raw.getD 5 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead38 : search 8 0 after38 = false := by decide +kernel

private def after39 : List Sig :=
  [(bin true (raw.getD 3 zero) (raw.getD 6 zero)), (raw.getD 3 zero), (raw.getD 6 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 4 zero), (raw.getD 5 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead39 : search 8 0 after39 = false := by decide +kernel

private def after40 : List Sig :=
  [(bin false (raw.getD 4 zero) (raw.getD 5 zero)), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead40 : search 8 0 after40 = false := by decide +kernel

private def after41 : List Sig :=
  [(bin true (raw.getD 4 zero) (raw.getD 5 zero)), (raw.getD 4 zero), (raw.getD 5 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 6 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead41 : search 8 0 after41 = false := by decide +kernel

private def after42 : List Sig :=
  [(bin false (raw.getD 4 zero) (raw.getD 6 zero)), (raw.getD 4 zero), (raw.getD 6 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 5 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead42 : search 8 0 after42 = false := by decide +kernel

private def after43 : List Sig :=
  [(bin true (raw.getD 4 zero) (raw.getD 6 zero)), (raw.getD 4 zero), (raw.getD 6 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 5 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead43 : search 8 0 after43 = false := by decide +kernel

private def after44 : List Sig :=
  [(bin false (raw.getD 5 zero) (raw.getD 6 zero)), (raw.getD 5 zero), (raw.getD 6 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead44 : search 8 0 after44 = false := by decide +kernel

private def after45 : List Sig :=
  [(bin true (raw.getD 5 zero) (raw.getD 6 zero)), (raw.getD 5 zero), (raw.getD 6 zero), (raw.getD 0 zero), (raw.getD 1 zero), (raw.getD 2 zero), (raw.getD 3 zero), (raw.getD 4 zero)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma dead45 : search 8 0 after45 = false := by decide +kernel

private def firstStates : List (List Sig) :=
  [after0, after1, after2, after3, after4, after5, after6, after7, after8, after9, after10, after11, after12, after13, after14, after15, after16, after17, after18, after19, after20, after21, after22, after23, after24, after25, after26, after27, after28, after29, after30, after31, after32, after33, after34, after35, after36, after37, after38, after39, after40, after41, after42, after43, after44, after45]

private lemma none_of_first {w : List Sig} (mem : w ∈ firstStates) : search 8 0 w = false := by
  simp only [firstStates, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead0
  · exact dead1
  · exact dead2
  · exact dead3
  · exact dead4
  · exact dead5
  · exact dead6
  · exact dead7
  · exact dead8
  · exact dead9
  · exact dead10
  · exact dead11
  · exact dead12
  · exact dead13
  · exact dead14
  · exact dead15
  · exact dead16
  · exact dead17
  · exact dead18
  · exact dead19
  · exact dead20
  · exact dead21
  · exact dead22
  · exact dead23
  · exact dead24
  · exact dead25
  · exact dead26
  · exact dead27
  · exact dead28
  · exact dead29
  · exact dead30
  · exact dead31
  · exact dead32
  · exact dead33
  · exact dead34
  · exact dead35
  · exact dead36
  · exact dead37
  · exact dead38
  · exact dead39
  · exact dead40
  · exact dead41
  · exact dead42
  · exact dead43
  · exact dead44
  · exact dead45

private lemma outside_first (w : List Sig) (hn : w.Nodup) (l : Nat) (hl : l ≤ 8)
    (live : Live l 0 w.toFinset) : (!firstStates.contains w) = true := by
  have h : w ∉ firstStates := by
    intro hm
    exact Bool.false_ne_true ((none_of_first hm).symm.trans (search_complete live 8 hl w hn rfl))
  simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma first_covers : stepTest 8 0 raw (fun _ => true)
    (fun w => !firstStates.contains w) = false := by decide +kernel

private lemma no_zero {m : Nat} {S : Finset Sig} (live : Live m 0 S) (hk : m ≤ 9)
    (hs : raw.toFinset = S) : False := by
  have pos := reduced_step (S := 8) (v := raw) (u := fun _ => true)
    (b := fun w => !firstStates.contains w) live hk raw_nodup hs
    (fun _ _ _ _ _ => rfl) outside_first
  exact Bool.false_ne_true (first_covers.symm.trans pos)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma reject1 : search 9 1 raw = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma reject2 : search 9 2 raw = false := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma reject3 : search 9 3 raw = false := by decide +kernel

theorem lower (s : ℕ) (h : HasCircuitSize 7 truth s) : 10 ≤ s := by
  by_contra! small
  obtain ⟨C, legal, size, computes⟩ := h
  obtain ⟨k, t, S, hk, _, live, hsub⟩ := extract C.gates raw legal (circuit_target C legal computes)
  have hle : k ≤ 9 := by change C.gates.length ≤ s at size; omega
  let v := raw.filter (fun a => decide (a ∈ S))
  have hv_nd : v.Nodup := raw_nodup.filter _
  have hv_eq : v.toFinset = S := by
    ext a
    simp only [v, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
  obtain ⟨m, hm, hvm⟩ := filter_eq_pickBits (fun a => decide (a ∈ S)) raw
  have hm128 : m < 128 := by simpa [raw] using hm
  have hcov : unionSep true v = top := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain ⟨a, ha, hsep⟩ := live_sep live i hi
    have ham : a ∈ v := List.mem_toFinset.mp (hv_eq.symm ▸ ha)
    simpa only [top, BitVec.getLsbD_allOnes, hi, decide_true] using
      (mem_unionSep true v i).2 ⟨a, ham, sep_weaken t a i hi hsep⟩
  have hmfull := full_inputs ⟨m, hm128⟩ (by rw [← hvm, hcov]; rfl)
  change m = 127 at hmfull
  have hvr : v = raw := hvm.trans (hmfull ▸ (by decide +kernel : pickBits raw 127 = raw))
  have hvlen : v.length = 7 := by rw [hvr]; rfl
  have hsz := live_size live
  rw [← hv_eq, List.toFinset_card_of_nodup hv_nd] at hsz
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  have found := search_complete live 9 hle v hv_nd hv_eq
  rw [hvr] at found
  rcases ht with rfl | rfl | rfl | rfl
  · exact no_zero live hle (by rw [← hvr]; exact hv_eq)
  · exact Bool.false_ne_true (reject1.symm.trans found)
  · exact Bool.false_ne_true (reject2.symm.trans found)
  · exact Bool.false_ne_true (reject3.symm.trans found)

end PEqualNP.Outside.V_meta_107764__k10.Core

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_107764__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282020773077898649898207003480686592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282020773077898649898207003480686592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  constructor
  · let c : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩
    exact ⟨c, by simp [c, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
  · exact PEqualNP.Outside.V_meta_107764__k10.Core.lower
