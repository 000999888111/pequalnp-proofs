import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_lib_7605
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

variable {α : Type} {k : ℕ}
abbrev Sig (α : Type) := α → Bool
def run (gs : List Gate) (x : List Bool) : List Bool := (Circuit.mk gs 0).wires x
def val (g : Gate) (w : List Bool) : Bool := g.op.eval (g.inputs.map fun i => w.getD i false)
lemma radd (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [val g (run gs x)] := by
  simp [run, Circuit.wires, List.foldl_append, val]
lemma rlen (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run, Circuit.wires]
  | append_singleton gs g ih => simp [radd, ih, Nat.add_assoc]
lemma miss {l : List Bool} {i : ℕ} (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
lemma keep {l : List Bool} {i : ℕ} (h : i < l.length) (b : Bool) :
    (l ++ [b]).getD i false = l.getD i false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
lemma lastD (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]
def Good (gs : List Gate) := Monotone2 ⟨gs, 0⟩
def Has (I : α → List Bool) (gs : List Gate) (f : Sig α) :=
  ∃ i : ℕ, ∀ x, (run gs (I x)).getD i false = f x
structure More (I : α → List Bool) (gs hs : List Gate) : Prop where
  good : Good hs
  lift : ∀ {f}, Has I gs f → Has I hs f
variable {I : α → List Bool} {gs hs ts : List Gate} {N : ℕ} {a b : Sig α}
lemma More.trans (u : More I gs hs) (v : More I hs ts) : More I gs ts :=
  ⟨v.good, fun h => v.lift (u.lift h)⟩
lemma same (h : Good gs) : More I gs gs := ⟨h,fun h => h⟩
def neg (a : Sig α) : Sig α := fun x => !a x
def bor (a b : Sig α) : Sig α := fun x => a x || b x
def band (a b : Sig α) : Sig α := fun x => a x && b x
lemma add (len : ∀ x, (I x).length = N) (hg : Good gs) (g : Gate)
    (hok : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    More I gs (gs ++ [g]) ∧ Has I (gs ++ [g]) (fun x => val g (run gs (I x))) := by
  have e : ∀ x, (run gs (I x)).length = N + gs.length := fun x => by rw [rlen,len]
  refine ⟨⟨?_,?_⟩, N + gs.length, ?_⟩
  · intro u hu
    change u ∈ gs ++ [g] at hu
    rcases List.mem_append.mp hu with h | h
    · exact hg u h
    · obtain rfl := List.mem_singleton.mp h
      exact hok
  · rintro f ⟨i,hi⟩
    by_cases h : i < N + gs.length
    · refine ⟨i,fun x => ?_⟩
      rw [radd, keep (by rw [e]; exact h), hi]
    · refine ⟨N + gs.length + 1,fun x => ?_⟩
      rw [← hi x, miss (by rw [rlen,len,List.length_append]; simp; omega), miss (by rw [e]; omega)]
  · intro x
    rw [radd, ← e x, lastD]
lemma orStep (len : ∀ x, (I x).length = N) (hg : Good gs) (ha : Has I gs a) (hb : Has I gs b) :
    ∃ hs, More I gs hs ∧ hs.length = gs.length + 1 ∧ Has I hs (bor a b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨hm,o,ho⟩ := add len hg ⟨.or,[i,j]⟩ (by simp)
  refine ⟨_,hm,by simp,o,fun x => ?_⟩
  rw [ho]; simp [val,GateOp.eval,← hi x,← hj x,bor]
lemma andStep (len : ∀ x, (I x).length = N) (hg : Good gs) (ha : Has I gs a) (hb : Has I gs b) :
    ∃ hs, More I gs hs ∧ hs.length = gs.length + 1 ∧ Has I hs (band a b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨hm,o,ho⟩ := add len hg ⟨.and,[i,j]⟩ (by simp)
  refine ⟨_,hm,by simp,o,fun x => ?_⟩
  rw [ho]; simp [val,GateOp.eval,← hi x,← hj x,band]


def sel (f : α → Fin k) (i : Fin k) : Sig α := fun x => decide (i = f x)
lemma complement (len : ∀ x, (I x).length = N) (s : Finset (Fin k)) (f : α → Fin k)
    (hg : Good gs) (n : 2 ≤ s.card) (hf : ∀ x, f x ∈ s) (hsig : ∀ i ∈ s, Has I gs (sel f i)) :
    ∃ hs, More I gs hs ∧ hs.length = gs.length + (3*s.card-6) ∧
      ∀ i ∈ s, Has I hs (neg (sel f i)) := by
  induction s using Finset.strongInductionOn generalizing gs f with
  | _ s ih =>
    by_cases h : s.card = 2
    · refine ⟨gs,same hg,by omega,?_⟩
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · have e : neg (sel f i) = sel f b := by
          funext x
          have m := hf x
          simp only [Finset.mem_insert, Finset.mem_singleton] at m
          rcases m with m|m <;> simp [neg,sel,m,hab,Ne.symm hab]
        rw [e]; exact hsig _ (by simp)
      · have e : neg (sel f i) = sel f a := by
          funext x
          have m := hf x
          simp only [Finset.mem_insert, Finset.mem_singleton] at m
          rcases m with m|m <;> simp [neg,sel,m,hab,Ne.symm hab]
        rw [e]; exact hsig _ (by simp)
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
    let F : α → Fin k := fun x => if f x = a then b else f x
    have hF : ∀ x, F x ∈ s.erase a := by
      intro x
      by_cases h : f x = a
      · simp [F,h,hb,Ne.symm hab]
      · simp [F,h,hf x]
    have eqB : sel F b = bor (sel f a) (sel f b) := by
      funext x
      by_cases h : f x = a
      · simp [F,sel,bor,h]
      · simp [F,sel,bor,h,Ne.symm h]
    have eqC (i : Fin k) (ia : i ≠ a) (ib : i ≠ b) : sel F i = sel f i := by
      funext x
      by_cases h : f x = a <;> simp [F,sel,h,ia,ib]
    obtain ⟨g₁,h₁,l₁,o₁⟩ := orStep len hg (hsig a ha) (hsig b hb)
    have card := Finset.card_erase_of_mem ha
    have sig : ∀ i ∈ s.erase a, Has I g₁ (sel F i) := by
      intro i hi
      obtain ⟨ia,is⟩ := Finset.mem_erase.mp hi
      by_cases ib : i = b
      · rw [ib,eqB]; exact o₁
      · rw [eqC i ia ib];exact h₁.lift (hsig i is)
    obtain ⟨g₂,h₂,l₂,o₂⟩ := ih (s.erase a) (Finset.erase_ssubset ha) F h₁.good (by omega) hF sig
    have bn := o₂ b (Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩)
    obtain ⟨g₃,h₃,l₃,o₃⟩ := orStep len h₂.good bn (h₂.lift (h₁.lift (hsig b hb)))
    obtain ⟨g₄,h₄,l₄,o₄⟩ := orStep len h₃.good (h₃.lift bn) (h₃.lift (h₂.lift (h₁.lift (hsig a ha))))
    refine ⟨g₄,((h₁.trans h₂).trans h₃).trans h₄,by omega,?_⟩
    intro i hi
    by_cases ia : i = a
    · have e : neg (sel f a) = bor (neg (sel F b)) (sel f b) := by
        funext x
        by_cases h : f x = a
        · simp [neg,sel,F,bor,h,Ne.symm hab]
        · by_cases q : b = f x <;> simp [neg,sel,F,bor,h,Ne.symm h,q]
      rw [ia,e]; exact h₄.lift o₃
    by_cases ib : i = b
    · have e : neg (sel f b) = bor (neg (sel F b)) (sel f a) := by
        funext x
        by_cases h : f x = a
        · simp [neg,sel,F,bor,h,Ne.symm hab]
        · by_cases q : b = f x <;> simp [neg,sel,F,bor,h,Ne.symm h,q]
      rw [ib,e];exact o₄
    rw [← eqC i ia ib]
    exact h₄.lift (h₃.lift (o₂ i (Finset.mem_erase.mpr ⟨ia,hi⟩)))

def Both (I : α → List Bool) (gs : List Gate) (f : Sig α) := Has I gs f ∧ Has I gs (neg f)
lemma More.both (h : More I gs hs) (ha : Both I gs a) : Both I hs a := ⟨h.lift ha.1,h.lift ha.2⟩
lemma flip (ha : Both I gs a) : Both I gs (neg a) := by
  have e : neg (neg a) = a := by funext x; simp [neg]
  exact ⟨ha.2,e.symm ▸ ha.1⟩
lemma combine (len : ∀ x, (I x).length = N) (hg : Good gs) (ha : Both I gs a) (hb : Both I gs b) :
    ∃ hs, More I gs hs ∧ hs.length = gs.length + 2 ∧ Both I hs (band a b) := by
  obtain ⟨us,hu,lu,au⟩ := andStep len hg ha.1 hb.1
  obtain ⟨vs,hv,lv,av⟩ := orStep len hu.good (hu.lift ha.2) (hu.lift hb.2)
  have e : neg (band a b) = bor (neg a) (neg b) := by
    funext x; simp [neg,band,bor]
  refine ⟨_,hu.trans hv,by omega,hv.lift au,?_⟩
  rw [e];exact av
local instance decOp : DecidableEq GateOp := lineDegreeGateOpDecEq
def cost (g : Gate) := if g.op = GateOp.not then 0 else 2
def read (J : α → List Bool) (i : ℕ) : Sig α := fun x => (J x).getD i false
lemma simulateGate (len : ∀ x, (I x).length = N) (hg : Good gs) (J : α → List Bool)
    (hw : ∀ i, Both I gs (read J i)) (hc : Both I gs (fun _ => false)) (g : Gate)
    (ho : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ hs, More I gs hs ∧ hs.length ≤ gs.length + cost g ∧ Both I hs (fun x => val g (J x)) := by
  obtain ⟨op,l⟩ := g
  change op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ l.length ≤ 2 at ho
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ho
  rcases ho with ⟨(rfl|rfl|rfl),hl⟩
  · match l with
    | [] => exact ⟨_,same hg,Nat.le_add_right _ _,flip hc⟩
    | [i] =>
      refine ⟨_,same hg,Nat.le_add_right _ _,?_⟩
      convert hw i using 1; funext x; simp [read,val,GateOp.eval]
    | [i,j] =>
      obtain ⟨us,hu,lu,au⟩ := combine len hg (hw i) (hw j)
      refine ⟨_,hu,by simp [cost,lu],?_⟩
      convert au using 1; funext x; simp [band,read,val,GateOp.eval]
    | _::_::_::_ => simp at hl
  · match l with
    | [] => exact ⟨_,same hg,Nat.le_add_right _ _,hc⟩
    | [i] =>
      refine ⟨_,same hg,Nat.le_add_right _ _,?_⟩
      convert hw i using 1; funext x; simp [read,val,GateOp.eval]
    | [i,j] =>
      obtain ⟨us,hu,lu,au⟩ := combine len hg (flip (hw i)) (flip (hw j))
      refine ⟨_,hu,by simp [cost,lu],?_⟩
      convert flip au using 1; funext x; simp [band,read,neg,val,GateOp.eval]
    | _::_::_::_ => simp at hl
  · cases l with
    | nil => exact ⟨_,same hg,Nat.le_add_right _ _,flip hc⟩
    | cons i l => exact ⟨_,same hg,Nat.le_add_right _ _,flip (hw i)⟩


def charge (l : List Gate) := 2 * (l.length - (l.filter fun g => decide (g.op = GateOp.not)).length)
lemma charge_add (l : List Gate) (g : Gate) : charge (l ++ [g]) = charge l + cost g := by
  have h := List.length_filter_le (fun g : Gate => decide (g.op = GateOp.not)) l
  by_cases e : g.op = GateOp.not <;> simp [charge,List.filter_append,cost,e] <;> try omega
lemma simulate (len : ∀ x, (I x).length = N) (hg : Good gs)
    (hw : ∀ i, Both I gs (read I i)) (hc : Both I gs (fun _ => false)) (l : List Gate)
    (ho : FanInTwo ⟨l,0⟩) :
    ∃ hs, More I gs hs ∧ hs.length ≤ gs.length + charge l ∧
      ∀ i, Both I hs (read (fun x => run l (I x)) i) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨_,same hg,Nat.le_add_right _ _,hw⟩
  | append_singleton l g ih =>
    obtain ⟨u,hu,lu,wu⟩ := ih (fun a ha => ho a (List.mem_append_left _ ha))
    obtain ⟨v,hv,lv,wv⟩ := simulateGate len hu.good _ wu (hu.both hc) g (ho g (List.mem_append_right _ (by simp)))
    refine ⟨_,hu.trans hv,by rw [charge_add];omega,fun i => ?_⟩
    have e : ∀ x, (run l (I x)).length = N + l.length := fun x => by rw [rlen,len]
    by_cases h : i < N + l.length
    · convert hv.both (wu i) using 1
      funext x;dsimp only [read];rw [radd,keep (by rw [e];exact h)]
    by_cases q : i = N + l.length
    · convert wv using 1
      funext x;dsimp only [read];rw [radd,q,← e x,lastD]
    convert hv.both (hu.both hc) using 1
    funext x;unfold read;rw [miss (by rw [rlen,len,List.length_append];simp;omega)]

abbrev inp (k : ℕ) (x : Fin k × Fin k) := oneEach x.1 x.2
lemma inputs (k : ℕ) : ∀ x, (inp k x).length = k+k := by simp [inp,oneEach]
lemma left (i : Fin k) : read (inp k) i.val = sel Prod.fst i := by
  funext x
  simp [read,inp,oneEach,List.getD_eq_getElem?_getD,List.getElem?_append_left,sel,i.isLt]
lemma right (i : Fin k) : read (inp k) (k+i.val) = sel Prod.snd i := by
  funext x
  simp [read,inp,oneEach,List.getD_eq_getElem?_getD,sel,i.isLt]

lemma init (hk : 3 ≤ k) : ∃ gs, Good gs ∧ gs.length = 6*k-11 ∧
    (∀ i, Both (inp k) gs (read (inp k) i)) ∧ Both (inp k) gs (fun _ => false) := by
  have g : Good [] := by simp [Good,Monotone2]
  obtain ⟨g₁,h₁,l₁,a⟩ := complement (inputs k) Finset.univ Prod.fst g
    (by simp; omega) (fun x => Finset.mem_univ _) (by
      intro i _
      rw [← left i]
      exact ⟨i.val,fun _ => rfl⟩)
  obtain ⟨g₂,h₂,l₂,b⟩ := complement (inputs k) Finset.univ Prod.snd h₁.good
    (by simp; omega) (fun x => Finset.mem_univ _) (by
      intro i _
      rw [← right i]
      exact h₁.lift ⟨k+i.val,fun _ => rfl⟩)
  obtain ⟨h₃,t⟩ := add (inputs k) h₂.good ⟨.and,[]⟩ (by simp)
  have ht := (h₁.trans h₂).trans h₃
  have c : Both (inp k) (g₂ ++ [⟨.and,[]⟩]) (fun _ => false) :=
    ⟨ht.lift ⟨k+k,fun x => miss (by change (inp k x).length ≤ _;rw [inputs])⟩,t⟩
  refine ⟨_,h₃.good,?_,?_,c⟩
  · simp at l₁ l₂ ⊢;omega
  intro i
  by_cases il : i < k
  · refine ⟨ht.lift ⟨i,fun _ => rfl⟩,?_⟩
    rw [left ⟨i,il⟩]
    exact h₃.lift (h₂.lift (a _ (Finset.mem_univ _)))
  by_cases ir : i < k + k
  · refine ⟨ht.lift ⟨i,fun _ => rfl⟩,?_⟩
    let j : Fin k := ⟨i-k,by omega⟩
    have e : i = k + j.val := by dsimp [j];omega
    rw [e,right j]
    exact h₃.lift (b _ (Finset.mem_univ _))
  convert c using 1
  funext x;unfold read;rw [miss (by rw [inputs]; omega)]
end PEqualNP.Outside.L_lib_7605

theorem PEqualNP.Outside.L_lib_7605 : ∀ (k : ℕ) (A : Fin k → Fin k → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  3 ≤ k →
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.Represents.Represents A C →
  PEqualNP.Represents.RepSizeAtMost A (2 * (C.size - PEqualNP.NotBracket.notCount C) + 6 * k - 11) := by
  intro k A C hk hfit hC
  obtain ⟨gs,hg,lg,hw,hc⟩ := PEqualNP.Outside.L_lib_7605.init hk
  obtain ⟨hs,hm,lm,o⟩ := PEqualNP.Outside.L_lib_7605.simulate (PEqualNP.Outside.L_lib_7605.inputs k) hg hw hc C.gates hfit
  obtain ⟨j,hj⟩ := (o C.output).1
  refine ⟨⟨hs,j⟩,hm.good,?_,?_⟩
  · change hs.length ≤ _
    unfold PEqualNP.Outside.L_lib_7605.charge at lm
    unfold PEqualNP.CircuitLowerBounds.Circuit.size PEqualNP.NotBracket.notCount
    omega
  · intro u v
    exact (hj (u,v)).trans (hC u v)
