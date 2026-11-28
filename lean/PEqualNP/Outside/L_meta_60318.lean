import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60318.Aux

abbrev Idx (n m : Nat) := Sum (Fin m × Bool) (Option (Fin n))
abbrev Cls (n m : Nat) := Sum (Fin m) (Option (Fin n))
abbrev Row (n m : Nat) := Finset (Idx n m × Bool)

def cls {n m} : Idx n m → Cls n m
  | .inl (j, _) => .inl j
  | .inr v => .inr v

def repr {n m} : Cls n m → Idx n m
  | .inl j => .inl (j,false)
  | .inr v => .inr v

theorem cls_repr {n m} (c : Cls n m) : cls (repr c) = c := by
  cases c <;> rfl

def oriented {n m} (p : Idx n m → Bool) : Row n m :=
  Finset.univ.filter fun v => v.2 = p v.1

theorem mem_oriented {n m} (p : Idx n m → Bool) (i : Idx n m) (b : Bool) :
    (i,b) ∈ oriented p ↔ b = p i := by simp [oriented]

theorem ori_inj {n m} : Function.Injective (@oriented n m) := by
  intro f g h
  funext i
  have t : (i,f i) ∈ oriented f := (mem_oriented _ _ _).2 rfl
  rw [h] at t
  exact (mem_oriented _ _ _).1 t

def flat {n m} (o : Option (Idx n m)) : Row n m :=
  Finset.univ.filter fun v => some v.1 = o

theorem flat_inj {n m} : Function.Injective (@flat n m) := by
  intro o p eq
  have mem (j : Idx n m) : some j = o ↔ some j = p := by
    simpa [flat] using (show (j,false) ∈ flat o ↔ (j,false) ∈ flat p by rw [eq])
  cases o with
  | none =>
    cases p with
    | none => rfl
    | some j => simpa using (mem j).2 rfl
  | some j => exact (mem j).1 rfl

theorem flat_ne {n m} (o : Option (Idx n m)) (f : Idx n m → Bool) : flat o ≠ oriented f := by
  intro h
  let j : Idx n m := .inr none
  have same : (j,false) ∈ oriented f ↔ (j,true) ∈ oriented f := by rw [← h]; simp [flat]
  simp only [mem_oriented] at same
  cases q : f j <;> simp [q] at same

def sig {n m} : Sum (Cls n m) Bool → Idx n m → Bool
  | .inl c, j => decide (cls j = c)
  | .inr b, _ => b

theorem axis_nonconstant {n m} (hn : 0 < n) (c : Cls n m) (b : Bool) :
    sig (Sum.inl c) ≠ sig (Sum.inr b) := by
  intro h
  have yes := congrFun h (repr c)
  have hb : b = true := by simpa [sig,cls_repr] using yes.symm
  let a : Cls n m := .inr none
  let d : Cls n m := .inr (some ⟨0,hn⟩)
  have ad : a ≠ d := by simp [a,d]
  have ha := congrFun h (repr a)
  have hd := congrFun h (repr d)
  simp only [sig,cls_repr,hb,decide_eq_true_eq] at ha hd
  exact ad (ha.trans hd.symm)

theorem sig_inj {n m} (hn : 0 < n) : Function.Injective (@sig n m) := by
  intro a b h
  cases a with
  | inl c =>
    cases b with
    | inl e =>
      have t := congrFun h (repr c)
      simp [sig,cls_repr] at t
      exact congrArg Sum.inl t
    | inr v => exact (axis_nonconstant hn c v h).elim
  | inr v =>
    cases b with
    | inl c => exact (axis_nonconstant hn c v h.symm).elim
    | inr w => exact congrArg Sum.inr (congrFun h (.inr none))

def guard {n m} : Option (Idx n m) ⊕ (Cls n m ⊕ Bool) → Row n m
  | .inl o => flat o
  | .inr t => oriented (sig t)

theorem guard_inj {n m} (hn : 0 < n) : Function.Injective (@guard n m) := by
  intro a b h
  cases a with
  | inl o =>
    cases b with
    | inl p => exact congrArg Sum.inl (flat_inj h)
    | inr t => exact (flat_ne o (sig t) h).elim
  | inr t =>
    cases b with
    | inl o => exact (flat_ne o (sig t) h.symm).elim
    | inr u => exact congrArg Sum.inr (sig_inj hn (ori_inj h))

def tag {n m} (H : Fin m → Finset (Fin n)) (v : Fin n) : Idx n m → Bool
  | .inl (_,false) => false
  | .inl (j,true) => decide (v ∈ H j)
  | .inr none => true
  | .inr (some u) => decide (v = u)

def data {n m} (H : Fin m → Finset (Fin n)) (v : Fin n) : Row n m := oriented (tag H v)

theorem data_inj {n m} (H : Fin m → Finset (Fin n)) : Function.Injective (data H) := by
  intro v w h
  have t := congrFun (ori_inj h) (.inr (some w))
  simpa [tag] using t

theorem guard_ne_data {n m} (hm : 0 < m) (H : Fin m → Finset (Fin n)) (p) (v : Fin n) :
    guard p ≠ data H v := by
  cases p with
  | inl o => exact flat_ne o _
  | inr t =>
    intro e
    have h := ori_inj e
    cases t with
    | inl c =>
      have a := congrFun h (.inr none)
      have b := congrFun h (.inr (some v))
      cases c with
      | inl j => simp [sig,cls,tag] at a
      | inr o =>
        cases o with
        | none => simp [sig,cls,tag] at b
        | some u => simp [sig,cls,tag] at a
    | inr b =>
      have x := congrFun h (.inr none)
      have y := congrFun h (.inl (⟨0,hm⟩, false))
      simp only [sig,tag] at x y
      simp_all

def guards (n m : Nat) : Finset (Row n m) := Finset.univ.image guard

theorem guards_card {n m} (hn : 0 < n) : (guards n m).card = 3*m+2*n+5 := by
  rw [guards, Finset.card_image_of_injective _ (guard_inj hn)]
  simp [Idx,Cls,Fintype.card_option,Fintype.card_sum,Fintype.card_prod]
  omega

theorem disjoint_guards {n m} (hm : 0 < m) (H : Fin m → Finset (Fin n)) :
    Disjoint (guards n m) (Finset.univ.image (data H)) := by
  classical
  rw [Finset.disjoint_left]
  intro x hg hd
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨v,_,e⟩ := Finset.mem_image.mp hd
  exact guard_ne_data hm H p v e.symm

end PEqualNP.Outside.L_meta_60318.Aux

namespace PEqualNP.Outside.L_meta_60318.Aux

variable {X : Type} [Fintype X] [DecidableEq X]

theorem total_on {s : Finset X} {f : X → Nat} (h : ∀ x, x ∉ s → f x = 0) :
    ∑ x ∈ s, f x = ∑ x, f x :=
  Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => h x hx)

def unitMass (D : Finset X) (x : X) : Nat := if x ∈ D then 1 else 0

theorem unitTotal (D : Finset X) : (∑ x, unitMass D x) = D.card := by
  classical
  simp [unitMass]

def fiber (G D : Finset X) (b : Nat) : Finset (X → Fin (b+1)) :=
  Finset.univ.filter (fun e =>
    (∀ x, x ∉ G ∪ D → (e x).val = 0) ∧
    (∑ x, (e x).val) = b ∧ ∀ x ∈ D, 0 < (e x).val)

theorem countFiber (G D : Finset X) (b : Nat) (le : D.card ≤ b) (dis : Disjoint G D) :
    (fiber G D b).card = (b + G.card - 1).choose (b-D.card) := by
  classical
  let S := G ∪ D
  let R := S.piAntidiag (b - D.card)
  have sumAdd (f : X → Nat) (hf : f ∈ R) :
      (∑ x, (f x + unitMass D x)) = b := by
    have hv := Finset.mem_piAntidiag.mp hf
    have hz : ∀ x, x ∉ S → f x = 0 := by
      intro x hx
      by_contra hh
      exact hx (hv.2 x hh)
    rw [Finset.sum_add_distrib,unitTotal,← total_on hz,hv.1]
    omega
  let encode (f : X → Nat) (hf : f ∈ R) (x : X) : Fin (b+1) :=
    ⟨f x + unitMass D x, by
      have hi := Finset.single_le_sum (f := fun j => f j + unitMass D j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ x)
      rw [sumAdd f hf] at hi
      omega⟩
  have eq : R.card = (fiber G D b).card := by
    apply Finset.card_bij (fun f hf => encode f hf)
    · intro f hf
      simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨?_,sumAdd f hf,?_⟩
      · intro x hx
        have hz : f x = 0 := by
          by_contra h; exact hx ((Finset.mem_piAntidiag.mp hf).2 x h)
        have hd : x ∉ D := fun h => hx (Finset.mem_union_right G h)
        simp [encode,hz,unitMass,hd]
      · intro x hx; simp [encode,unitMass,hx]
    · intro f hf g hg e
      funext x
      have val := congrArg Fin.val (congrFun e x)
      exact Nat.add_right_cancel val
    · intro e he
      simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and] at he
      let f := fun x => (e x).val - unitMass D x
      have dec (x : X) : f x + unitMass D x = (e x).val := by
        by_cases hx : x ∈ D
        · have h := he.2.2 x hx
          simp only [f,unitMass,if_pos hx]
          omega
        · simp [f,unitMass,hx]
      have hz : ∀ x, x ∉ S → f x = 0 := by
        intro x hx
        simp [f,he.1 x hx]
      have tot : (∑ x, f x) + D.card = b := by
        rw [← unitTotal D,← Finset.sum_add_distrib]
        simpa only [dec] using he.2.1
      have hf : f ∈ R := by
        apply Finset.mem_piAntidiag.mpr
        refine ⟨?_,fun x h => ?_⟩
        · rw [total_on hz]
          omega
        · by_contra hs
          exact h (hz x hs)
      refine ⟨f,hf,?_⟩
      funext x
      exact Fin.ext (dec x)
  have N := Finset.card_finsuppAntidiag_nat_eq_choose (s := S) (b-D.card)
  have sc : S.card = G.card + D.card := Finset.card_union_of_disjoint dis
  have shift : S.card + (b-D.card)-1 = b+G.card-1 := by omega
  rw [← eq,← shift]
  simpa [R,Finset.finsuppAntidiag] using N

end PEqualNP.Outside.L_meta_60318.Aux

namespace PEqualNP.Outside.L_meta_60318.Aux

variable {X U : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]

def positiveSet (data : U → X) {b : Nat} (e : X → Fin (b+1)) : Finset U :=
  Finset.univ.filter fun v => 0 < (e (data v)).val

theorem positive_le (data : U → X) (hi : Function.Injective data) {b : Nat}
    (e : X → Fin (b+1)) (h : (∑ x, (e x).val) = b) : (positiveSet data e).card ≤ b := by
  classical
  let T := positiveSet data e
  let D := T.image data
  have hl (x : X) : unitMass D x ≤ (e x).val := by
    by_cases hx : x ∈ D
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      have pos : 0 < (e (data v)).val := (Finset.mem_filter.mp hv).2
      simp only [unitMass,if_pos hx]
      omega
    · simp [unitMass,hx]
  have z := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hl x)
  rw [unitTotal,h] at z
  simpa [D,T,Finset.card_image_of_injective _ hi] using z

theorem allFibers (G : Finset X) (data : U → X) (hi : Function.Injective data)
    (hd : Disjoint G (Finset.univ.image data)) (b : Nat) (P : Finset U → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (X → Fin (b+1))).filter (fun e =>
      (∀ x, x ∉ G ∪ Finset.univ.image data → (e x).val = 0) ∧
      (∑ x, (e x).val) = b ∧ P (positiveSet data e))).card =
      ((Finset.univ : Finset (Finset U)).filter (fun T => T.card ≤ b ∧ P T)).sum
        (fun T => (b+G.card-1).choose (b-T.card)) := by
  classical
  let S := G ∪ Finset.univ.image data
  let A := (Finset.univ : Finset (X → Fin (b+1))).filter fun e =>
    (∀ x, x ∉ S → (e x).val = 0) ∧ (∑ x, (e x).val) = b ∧ P (positiveSet data e)
  let B := (Finset.univ : Finset (Finset U)).filter fun T => T.card ≤ b ∧ P T
  change A.card = B.sum _
  have maps : ∀ e ∈ A, positiveSet data e ∈ B := by
    intro e he
    have v := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,positive_le data hi e v.2.1,v.2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_congr rfl
  intro T hT
  have tt := (Finset.mem_filter.mp hT).2
  let D := T.image data
  have hdsub : D ⊆ Finset.univ.image data := Finset.image_subset_image (Finset.subset_univ _)
  have hdis : Disjoint G D := hd.mono_right hdsub
  have dc : D.card = T.card := Finset.card_image_of_injective _ hi
  have sub : G ∪ D ⊆ S := Finset.union_subset_union (Finset.Subset.rfl) hdsub
  have equal : (A.filter (fun e => positiveSet data e = T)) = fiber G D b := by
    ext e
    simp only [A,fiber,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨outside,total,ph⟩,hs⟩
      refine ⟨?_,total,?_⟩
      · intro x hx
        by_cases hS : x ∈ S
        · rcases Finset.mem_union.mp hS with hG | hI
          · exact (hx (Finset.mem_union_left _ hG)).elim
          · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hI
            by_contra hz
            have hu : u ∈ positiveSet data e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hz⟩
            rw [hs] at hu
            exact hx (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
        · exact outside x hS
      · intro x hx
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
        rw [← hs] at hu
        exact (Finset.mem_filter.mp hu).2
    · rintro ⟨outside,total,pos⟩
      have hs : positiveSet data e = T := by
        ext u
        simp only [positiveSet,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · intro h
          by_contra hu
          have hm : data u ∉ G ∪ D := by
            intro hh
            rcases Finset.mem_union.mp hh with hg | hd'
            · exact (Finset.disjoint_left.mp hd hg) (Finset.mem_image_of_mem _ (Finset.mem_univ u))
            · obtain ⟨v,hv,hvu⟩ := Finset.mem_image.mp hd'
              exact hu (hi hvu ▸ hv)
          have z := outside _ hm
          omega
        · intro hu;exact pos _ (Finset.mem_image_of_mem _ hu)
      exact ⟨⟨fun x hx => outside x (fun h => hx (sub h)),total,hs.symm ▸ tt.2⟩,hs⟩
  rw [equal,countFiber G D b (dc ▸ tt.1) hdis,dc]

end PEqualNP.Outside.L_meta_60318.Aux

namespace PEqualNP.Outside.L_meta_60318.Aux

def nval (t : Fin 5) (a b : Bool) : Bool := ![!a,!b,!a && !b,a && !b,!a && b] t
def rval (t : Fin 6) (a b : Bool) : Bool := ![false,true,a,b,a == b,!(a == b)] t

def bitv {n m} (v : Idx n m × Bool) (x : Row n m) : Bool := decide (v ∈ x)

def atEdge {n m} (f : Bool → Bool → Bool) (j : Idx n m) (x : Row n m) : Bool :=
  f (bitv (j,false) x) (bitv (j,true) x)

abbrev Ncol {n m} (j : Idx n m) (t : Fin 5) := atEdge (nval t) j
abbrev Rcol {n m} (j : Idx n m) (t : Fin 6) := atEdge (rval t) j

def eqOn {X : Type} (A : Finset X) (f g : X → Bool) := ∀ x ∈ A, f x = g x

def apart {n m} (A : Finset (Row n m)) := ∀ j l : Idx n m, j ≠ l →
  ∃ p : Idx n m → Bool, oriented p ∈ A ∧ p j ≠ p l

theorem guard_mem {n m} (u) : @guard n m u ∈ guards n m := Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem probe_flat {n m} (f : Bool → Bool → Bool) (j : Idx n m) (o) :
    atEdge f j (flat o) = f (decide (some j = o)) (decide (some j = o)) := by
  simp [atEdge,bitv,flat]

theorem probe_ori {n m} (f : Bool → Bool → Bool) (j : Idx n m) (p : Idx n m → Bool) :
    atEdge f j (oriented p) = f (!(p j)) (p j) := by
  simp [atEdge,bitv,mem_oriented]

theorem classifySame : ∀ t u : Fin 5,
    nval t false false = nval u false false → nval t true true = nval u true true →
    nval t true false = nval u true false → nval t false true = nval u false true → t=u := by decide

theorem classifyDiff : ∀ (t u : Fin 5) (a b : Bool), a ≠ b →
    nval t false false = nval u false false → nval t true true = nval u false false →
    nval t false false = nval u true true → nval t true false = nval u true false →
    nval t false true = nval u false true → nval t (!a) a = nval u (!b) b → False := by decide

theorem classifyRaw : ∀ (t : Fin 5) (u : Fin 6) (same : Bool),
    nval t false false = rval u false false → nval t true true = rval u same same →
    nval t same same = rval u true true → nval t true false = rval u true false →
    nval t false true = rval u false true → False := by decide

theorem need_injective {n m} {A : Finset (Row n m)} (ga : guards n m ⊆ A) (sep : apart A)
    {j l : Idx n m} {t u : Fin 5} (eq : eqOn A (Ncol j t) (Ncol l u)) : j=l ∧ t=u := by
  have ff := eq _ (ga (guard_mem (.inl none)))
  have jj := eq _ (ga (guard_mem (.inl (some j))))
  have ll := eq _ (ga (guard_mem (.inl (some l))))
  have ct := eq _ (ga (guard_mem (.inr (.inr true))))
  have cf := eq _ (ga (guard_mem (.inr (.inr false))))
  simp only [guard,Ncol,probe_flat,probe_ori,sig] at ff jj ll ct cf
  by_cases e : j=l
  · subst l
    exact ⟨rfl,classifySame t u (by simpa using ff) (by simpa using jj) (by simpa using cf) (by simpa using ct)⟩
  · obtain ⟨p,mem,diff⟩ := sep j l e
    have hv := eq _ mem
    simp only [Ncol,probe_ori] at hv
    exact (classifyDiff t u _ _ diff (by simpa using ff) (by simpa [e,Ne.symm e] using jj)
      (by simpa [e,Ne.symm e] using ll) (by simpa using cf) (by simpa using ct) hv).elim

theorem need_raw {n m} {A : Finset (Row n m)} (ga : guards n m ⊆ A) (j l : Idx n m)
    (t : Fin 5) (u : Fin 6) : ¬ eqOn A (Ncol j t) (Rcol l u) := by
  intro eq
  have ff := eq _ (ga (guard_mem (.inl none)))
  have jj := eq _ (ga (guard_mem (.inl (some j))))
  have ll := eq _ (ga (guard_mem (.inl (some l))))
  have ct := eq _ (ga (guard_mem (.inr (.inr true))))
  have cf := eq _ (ga (guard_mem (.inr (.inr false))))
  simp only [guard,Ncol,Rcol,probe_flat,probe_ori,sig] at ff jj ll ct cf
  by_cases e : j=l
  · subst l
    exact classifyRaw t u true (by simpa using ff) (by simpa using jj) (by simpa using ll)
      (by simpa using cf) (by simpa using ct)
  · exact classifyRaw t u false (by simpa using ff) (by simpa [e,Ne.symm e] using jj)
      (by simpa [e,Ne.symm e] using ll) (by simpa using cf) (by simpa using ct)

theorem apart_univ {n m} : apart (Finset.univ : Finset (Row n m)) := by
  intro j l h
  exact ⟨fun x => decide (x=j),Finset.mem_univ _,by simp [h.symm]⟩

theorem apart_of_hits {n m} (H : Fin m → Finset (Fin n)) {A : Finset (Row n m)}
    (ga : guards n m ⊆ A) (hits : ∀ h : Fin m, ∃ v ∈ H h, data H v ∈ A) : apart A := by
  intro j l diff
  by_cases hc : cls j = cls l
  · cases j with
    | inl p =>
      obtain ⟨h,b⟩ := p
      cases l with
      | inl q =>
        obtain ⟨h',b'⟩ := q
        have e : h=h' := Sum.inl.inj hc
        subst h'
        obtain ⟨v,hv,mem⟩ := hits h
        refine ⟨tag H v,mem,?_⟩
        cases b <;> cases b' <;> simp_all [tag]
      | inr q => simp [cls] at hc
    | inr p =>
      cases l with
      | inl q => obtain ⟨h,b⟩ := q; simp [cls] at hc
      | inr q => exact (diff (congrArg Sum.inr (Sum.inr.inj hc))).elim
  · refine ⟨sig (.inl (cls j)), ga (guard_mem (.inr (.inl (cls j)))), ?_⟩
    simp [sig,Ne.symm hc]

end PEqualNP.Outside.L_meta_60318.Aux

namespace PEqualNP.Outside.L_meta_60318.Aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GraphInversionSeeds
open Classical
noncomputable section

variable {n m : Nat}
abbrev Col (n m : Nat) := Row n m → Bool

def demands (n m : Nat) : Finset (Col n m) :=
  Finset.univ.image fun p : Idx n m × Fin 5 => Ncol p.1 p.2

def raws (n m : Nat) : Finset (Col n m) :=
  Finset.univ.image fun p : Idx n m × Fin 6 => Rcol p.1 p.2

def seedCol (v : Idx n m × Bool) : Col n m := Ncol v.1 (if v.2 then 1 else 0)
def bank (S : Finset (Idx n m × Bool)) := raws n m ∪ S.image seedCol

def project (A : Finset (Row n m)) (f : Col n m) : A → Bool := fun x => f x.val
def list0 (S : Finset (Idx n m × Bool)) := (bank S).toList
def projected (A : Finset (Row n m)) (S : Finset (Idx n m × Bool)) :=
  (list0 S).map (project A)
def price0 (A : Finset (Row n m)) (S : Finset (Idx n m × Bool)) :=
  (((demands n m).image (project A)) \ ((bank S).image (project A))).card

def fits0 (A : Finset (Row n m)) (S : Finset (Idx n m × Bool)) (g : Nat) :=
  let L := list0 S
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
    C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ demands n m,
    ∃ t < L.length+C.size, ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x

theorem proj_list (A : Finset (Row n m)) (S) :
    (projected A S).toFinset = (bank S).image (project A) := by
  ext f
  simp [projected,list0,Finset.mem_image]

theorem fits_bridge (A : Finset (Row n m)) (S) (g) :
    fits0 A S g ↔ sampleFits (projected A S) ((demands n m).image (project A)) g := by
  constructor
  · rintro ⟨C,hm,hr,ho,sz,all⟩
    refine ⟨C,hm,by simpa [projected] using hr,by simpa [projected] using ho,sz,?_⟩
    intro f hf
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨t,lt,ev⟩ := all z hz
    refine ⟨t,by simpa [projected] using lt,?_⟩
    intro x
    simpa [projected,project,sampleRow,List.map_map,Function.comp_def] using ev x.val x.prop
  · rintro ⟨C,hm,hr,ho,sz,all⟩
    refine ⟨C,hm,by simpa [projected] using hr,by simpa [projected] using ho,sz,?_⟩
    intro f hf
    obtain ⟨t,lt,ev⟩ := all (project A f) (Finset.mem_image_of_mem _ hf)
    refine ⟨t,by simpa [projected] using lt,?_⟩
    intro x hx
    simpa [projected,project,sampleRow,List.map_map,Function.comp_def] using ev ⟨x,hx⟩

theorem nMem (j : Idx n m) (t : Fin 5) : Ncol j t ∈ demands n m :=
  Finset.mem_image_of_mem (fun p : Idx n m × Fin 5 => Ncol p.1 p.2) (Finset.mem_univ (j,t))
theorem rMem (j : Idx n m) (t : Fin 6) : Rcol j t ∈ raws n m :=
  Finset.mem_image_of_mem (fun p : Idx n m × Fin 6 => Rcol p.1 p.2) (Finset.mem_univ (j,t))

def serves0 (S : Finset (Idx n m × Bool)) := ∀ j : Idx n m, ∃ b, (j,b) ∈ S

theorem upper (A : Finset (Row n m)) {S : Finset (Idx n m × Bool)} (hS : serves0 S) :
    fits0 A S (price0 A S) := by
  rw [fits_bridge]
  unfold price0
  rw [← proj_list]
  apply tightBuild
  · have mem : project A (Rcol (.inr none : Idx n m) 0) ∈ (projected A S).toFinset := by
      rw [proj_list]
      exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (rMem _ _))
    exact List.length_pos_of_mem (List.mem_toFinset.mp mem)
  · intro U base stable f hf
    rw [proj_list] at base
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨⟨j,t⟩,_,rfl⟩ := Finset.mem_image.mp hz
    let N := fun t : Fin 5 => project A (Ncol j t)
    let R := fun u : Fin 6 => project A (Rcol j u)
    have nr (u) : R u ∈ U := base (Finset.mem_image_of_mem _ (Finset.mem_union_left _ (rMem j u)))
    have add (t : Fin 5) : sampleStep U (N t) → N t ∈ U :=
      stable _ (Finset.mem_image_of_mem _ (nMem j t))
    obtain ⟨b,hb⟩ := hS j
    have seed : N (if b then 1 else 0) ∈ U :=
      base (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem seedCol hb)))
    have p3 : N 3 ∈ U := by
      apply add
      refine ⟨R 2,nr _,R 5,nr _,Or.inl ?_⟩
      funext x
      exact (show ∀ a b, nval 3 a b = (rval 2 a b && rval 5 a b) by decide) _ _
    have p4 : N 4 ∈ U := by
      apply add
      refine ⟨R 3,nr _,R 5,nr _,Or.inl ?_⟩
      funext x
      exact (show ∀ a b, nval 4 a b = (rval 3 a b && rval 5 a b) by decide) _ _
    have p2 : N 2 ∈ U := by
      apply add
      refine ⟨N (if b then 1 else 0),seed,R 4,nr _,Or.inl ?_⟩
      funext x
      exact (show ∀ d a c : Bool, nval 2 a c = (nval (if d then 1 else 0) a c && rval 4 a c) by decide) b _ _
    have p0 : N 0 ∈ U := by
      apply add
      refine ⟨N 2,p2,N 4,p4,Or.inr ?_⟩
      funext x
      exact (show ∀ a b, nval 0 a b = (nval 2 a b || nval 4 a b) by decide) _ _
    have p1 : N 1 ∈ U := by
      apply add
      refine ⟨N 2,p2,N 3,p3,Or.inr ?_⟩
      funext x
      exact (show ∀ a b, nval 1 a b = (nval 2 a b || nval 3 a b) by decide) _ _
    change N t ∈ U
    fin_cases t <;> assumption

theorem lower (A : Finset (Row n m)) (S) {g} (h : fits0 A S g) : price0 A S ≤ g := by
  simpa only [price0,←proj_list] using countMissing _ _ ((fits_bridge _ _ _).mp h)

end
end PEqualNP.Outside.L_meta_60318.Aux

namespace PEqualNP.Outside.L_meta_60318.Aux

theorem image_gap_subset {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (T B : Finset X) : T.image f \ B.image f ⊆ (T \ B).image f := by
  intro y hy
  obtain ⟨ht,hb⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx,fun h => hb (Finset.mem_image_of_mem _ h)⟩)

theorem image_gap_card {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (T R S : Finset X) (sT : S ⊆ T) (inj : Set.InjOn f ↑T)
    (sep : ∀ x∈T, ∀ y∈R, f x ≠ f y) :
    (T.image f \ (R ∪ S).image f).card = (T \ (R ∪ S)).card := by
  have eq : T.image f \ (R ∪ S).image f = (T \ (R ∪ S)).image f := by
    apply Finset.Subset.antisymm (image_gap_subset _ _ _)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨xt,xb⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ xt,?_⟩
    intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    rcases Finset.mem_union.mp hz with hr | hs
    · exact sep x xt z hr he.symm
    · have same : x = z := inj xt (sT hs) he.symm
      exact xb (same ▸ Finset.mem_union_right _ hs)
  rw [eq]
  exact Finset.card_image_of_injOn (fun x hx y hy eq => inj (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 eq)

theorem image_gap_lt {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (T B : Finset X) {x y : X} (hx : x ∈ T \ B) (hy : y ∈ T \ B) (neq : x ≠ y)
    (eq : f x = f y) : (T.image f \ B.image f).card < (T \ B).card := by
  apply lt_of_le_of_lt (Finset.card_le_card (image_gap_subset f T B))
  apply lt_of_le_of_ne Finset.card_image_le
  intro h
  exact neq ((Finset.injOn_of_card_image_eq h) hx hy eq)

end PEqualNP.Outside.L_meta_60318.Aux

namespace PEqualNP.Outside.L_meta_60318.Aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Classical
noncomputable section
variable {n m : Nat}

theorem project_eq {A : Finset (Row n m)} {f g : Col n m} :
    project A f = project A g ↔ eqOn A f g := by
  constructor
  · intro h x hx; exact congrFun h ⟨x,hx⟩
  · intro h; funext x; exact h _ x.prop

theorem price_exact {A : Finset (Row n m)} (ga : guards n m ⊆ A) (sp : apart A) (S) :
    price0 A S = (demands n m \ bank S).card := by
  apply image_gap_card
  · intro f hf
    obtain ⟨⟨j,b⟩,_,rfl⟩ := Finset.mem_image.mp hf
    exact nMem _ _
  · rintro f hf g hg eq
    obtain ⟨⟨j,t⟩,_,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨⟨l,u⟩,_,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨rfl,rfl⟩ := need_injective ga sp (project_eq.mp eq)
    rfl
  · intro f hf g hg eq
    obtain ⟨⟨j,t⟩,_,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨⟨l,u⟩,_,rfl⟩ := Finset.mem_image.mp hg
    exact need_raw ga j l t u (project_eq.mp eq)

theorem fresh (j : Idx n m) (S) : Ncol j 3 ∈ demands n m \ bank S := by
  refine Finset.mem_sdiff.mpr ⟨nMem _ _,?_⟩
  intro h
  rcases Finset.mem_union.mp h with hr|hs
  · obtain ⟨⟨l,u⟩,_,eq⟩ := Finset.mem_image.mp hr
    apply need_raw (A := Finset.univ) (Finset.subset_univ _) j l 3 u
    intro x _;exact congrFun eq.symm x
  · obtain ⟨⟨l,b⟩,_,eq⟩ := Finset.mem_image.mp hs
    have hq : eqOn Finset.univ (Ncol j 3) (Ncol l (if b then 1 else 0)) := fun x _ => congrFun eq.symm x
    have neq := (need_injective (Finset.subset_univ _) apart_univ hq).2
    cases b <;> contradiction

theorem collision_price {A : Finset (Row n m)} {j l : Idx n m} (ne : j ≠ l)
    (e : eqOn A (Ncol j 3) (Ncol l 3)) (S) : price0 A S < (demands n m \ bank S).card := by
  apply image_gap_lt (project A) (demands n m) (bank S) (fresh j S) (fresh l S) _ (project_eq.mpr e)
  intro he
  exact ne (need_injective (Finset.subset_univ _) apart_univ (fun x _ => congrFun he x)).1

theorem budget_mono {A : Finset (Row n m)} {S g g'} (h : fits0 A S g) (le : g ≤ g') :
    fits0 A S g' := by
  obtain ⟨C,hm,hr,ho,sz,w⟩ := h
  exact ⟨C,hm,hr,ho,sz.trans le,w⟩

theorem service_needed {A : Finset (Row n m)} (ga : guards n m ⊆ A) {S g} (h : fits0 A S g) :
    serves0 S := by
  intro j
  by_contra! missed
  let a : Row n m := flat none
  let b : Row n m := flat (some j)
  have ha : a ∈ A := ga (guard_mem (.inl none))
  have hb : b ∈ A := ga (guard_mem (.inl (some j)))
  have bankOrd (f) (hf : f ∈ bank S) : f a = true → f b = true := by
    rcases Finset.mem_union.mp hf with h | h
    · obtain ⟨⟨l,t⟩,_,rfl⟩ := Finset.mem_image.mp h
      simp only [a,b,Rcol,probe_flat]
      simpa using (show ∀ (t : Fin 6) (z : Bool), rval t false false = true → rval t z z = true by decide) t (decide (some l = some j))
    · obtain ⟨⟨l,d⟩,hs,rfl⟩ := Finset.mem_image.mp h
      have e : l ≠ j := by intro he; subst l; exact missed d hs
      simp [a,b,seedCol,Ncol,probe_flat,e]
  let L := list0 S
  have ord : LowMergeProof.LeL (L.map (fun f => f a)) (L.map (fun f => f b)) := by
    intro i
    by_cases hi : i < L.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi : i < (L.map (fun f => f a)).length),
        List.getD_eq_getElem _ _ (by simpa using hi : i < (L.map (fun f => f b)).length)]
      simp only [List.getElem_map]
      exact bankOrd _ (Finset.mem_toList.mp (List.getElem_mem hi))
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi)]
  obtain ⟨C,mono,_,_,_,all⟩ := h
  obtain ⟨i,_,w⟩ := all (Ncol j 0) (nMem _ _)
  have inc := LowMergeProof.wires_mono C (fun t ht => (mono t ht).1) _ _ (by simp) ord i
  change (C.wires ((list0 S).map (fun f => f a))).getD i false = true →
    (C.wires ((list0 S).map (fun f => f b))).getD i false = true at inc
  rw [w a ha,w b hb] at inc
  simpa [a,b,Ncol,probe_flat,nval] using inc

theorem fits_iff {A : Finset (Row n m)} (ga : guards n m ⊆ A) (S g) :
    fits0 A S g ↔ serves0 S ∧ price0 A S ≤ g :=
  ⟨fun h => ⟨service_needed ga h,lower _ _ h⟩,fun ⟨hs,le⟩ => budget_mono (upper _ hs) le⟩

theorem same_fits {A : Finset (Row n m)} (ga : guards n m ⊆ A) (sep : apart A) (S g) :
    fits0 A S g ↔ fits0 Finset.univ S g := by
  rw [fits_iff ga,fits_iff (Finset.subset_univ _),price_exact ga sep,price_exact (Finset.subset_univ _) apart_univ]

theorem fails_fits {A : Finset (Row n m)} {j l : Idx n m} (ne : j ≠ l)
    (e : eqOn A (Ncol j 3) (Ncol l 3)) : ∃ S g, fits0 A S g ∧ ¬ fits0 Finset.univ S g := by
  let S : Finset (Idx n m × Bool) := Finset.univ
  refine ⟨S,price0 A S,upper _ (fun j => ⟨false,Finset.mem_univ _⟩),?_⟩
  intro h
  have le := lower _ _ h
  rw [price_exact (Finset.subset_univ _) apart_univ] at le
  exact (Nat.not_le_of_gt (collision_price ne e S)) le

end
end PEqualNP.Outside.L_meta_60318.Aux

namespace PEqualNP.Outside.L_meta_60318.Aux
open Classical
noncomputable section
variable {n m : Nat}

def ground (H : Fin m → Finset (Fin n)) := guards n m ∪ Finset.univ.image (data H)
def base0 (H : Fin m → Finset (Fin n)) (k : Nat) (x : Row n m) :=
  if x ∈ guards n m then k+1 else if x ∈ ground H then 1 else 0
def valid0 (D : Nat) (w : Row n m → Nat) :=
  ∀ loss : Row n m → Nat, (∑ x, loss x) < D → ∀ S g,
    (fits0 (Finset.univ.filter (fun x => loss x < w x)) S g ↔ fits0 Finset.univ S g)

theorem data_mass {H : Fin m → Finset (Fin n)} (hm : 0 < m) (k) (v) : base0 H k (data H v) = 1 := by
  have mem := Finset.mem_image_of_mem (data H) (Finset.mem_univ v)
  have no : data H v ∉ guards n m := fun z => Finset.disjoint_left.mp (disjoint_guards hm H) z mem
  simp [base0,no,ground,mem]

theorem twin_guard (h : Fin m) (x : Row n m) (hg : x ∈ guards n m) :
    Ncol (.inl (h,false)) 3 x = Ncol (.inl (h,true)) 3 x := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hg
  cases p with
  | inl o =>
    simp only [guard,Ncol,probe_flat]
    have z : ∀ b : Bool, nval 3 b b = false := by decide
    rw [z,z]
  | inr t =>
    simp only [guard,Ncol,probe_ori]
    cases t <;> rfl

theorem twin_data (H : Fin m → Finset (Fin n)) (h : Fin m) (v : Fin n) (out : v ∉ H h) :
    Ncol (.inl (h,false)) 3 (data H v) = Ncol (.inl (h,true)) 3 (data H v) := by
  simp [data,Ncol,probe_ori,tag,out]

theorem valid_hit {H : Fin m → Finset (Fin n)} (hm : 0 < m) {k : Nat}
    (uniform : ∀ j, (H j).card = k) {b : Nat} (e : Row n m → Fin (b+1))
    (outside : ∀ x, x ∉ ground H → (e x).val = 0) :
    valid0 (k+1) (fun x => base0 H k x + (e x).val) ↔
      ∀ j, ((positiveSet (data H) e) ∩ H j).Nonempty := by
  constructor
  · intro valid j
    by_contra missed
    let D := (H j).image (data H)
    let loss := unitMass D
    have mass : (∑ x, loss x) < k+1 := by
      rw [show (∑ x, loss x) = D.card from unitTotal _, Finset.card_image_of_injective _ (data_inj H),uniform]
      omega
    let A := Finset.univ.filter (fun x : Row n m => loss x < base0 H k x + (e x).val)
    have equal : eqOn A (Ncol (.inl (j,false)) 3) (Ncol (.inl (j,true)) 3) := by
      intro x hx
      have surv := (Finset.mem_filter.mp hx).2
      by_cases hg : x ∈ guards n m
      · exact twin_guard _ _ hg
      by_cases hs : x ∈ ground H
      · obtain hg' | hd := Finset.mem_union.mp hs
        · exact (hg hg').elim
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hd
        apply twin_data
        intro hv
        have ze : (e (data H v)).val = 0 := by
          by_contra hne
          apply missed
          exact ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.pos_of_ne_zero hne⟩,hv⟩⟩
        have hdv : data H v ∈ D := Finset.mem_image_of_mem _ hv
        simp [loss,unitMass,hdv,data_mass hm,ze] at surv
      · have z := outside x hs
        simp [base0,hg,hs,z] at surv
    have ne : (Sum.inl (j,false) : Idx n m) ≠ .inl (j,true) := by simp
    obtain ⟨S,g,ha,hf⟩ := fails_fits ne equal
    exact hf ((valid loss mass S g).mp ha)
  · intro hit loss bound
    let A := Finset.univ.filter (fun x : Row n m => loss x < base0 H k x + (e x).val)
    have ga : guards n m ⊆ A := by
      intro x hx
      have one := Finset.single_le_sum (f := loss) (fun y _ => Nat.zero_le _) (Finset.mem_univ x)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [base0,hx,ite_true]
      omega
    apply same_fits ga
    apply apart_of_hits H ga
    intro j
    obtain ⟨v,hv⟩ := hit j
    obtain ⟨pos,vin⟩ := Finset.mem_inter.mp hv
    have positive := (Finset.mem_filter.mp pos).2
    by_contra! gone
    have each (u) (hu : u ∈ H j) : 1 + (e (data H u)).val ≤ loss (data H u) := by
      have no := gone u hu
      simpa [A,data_mass hm] using no
    have upper : (∑ u ∈ H j, loss (data H u)) ≤ ∑ x, loss x := by
      calc
        _ = ∑ x ∈ (H j).image (data H), loss x :=
          (Finset.sum_image (fun u _ t _ eq => data_inj H eq)).symm
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have extra := Finset.single_le_sum (f := fun u => (e (data H u)).val)
       (fun _ _ => Nat.zero_le _) vin
    have tot := Finset.sum_le_sum each
    rw [Finset.sum_add_distrib] at tot
    simp only [Finset.sum_const,smul_eq_mul,mul_one,uniform] at tot
    omega

end
end PEqualNP.Outside.L_meta_60318.Aux

namespace PEqualNP.Outside.L_meta_60318.Aux
open Classical
noncomputable section
variable {n m : Nat}

def litNeg (v : Idx n m × Bool) (x : Row n m) := !(bitv v x)
def litSame (j : Idx n m) (x : Row n m) := bitv (j,false) x == bitv (j,true) x

def rawLiteral (n m : Nat) : Finset (Col n m) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image bitv ∪
    Finset.univ.image litSame ∪ Finset.univ.image (fun j x => !(litSame j x))

def needLiteral (n m : Nat) : Finset (Col n m) :=
  Finset.univ.image litNeg ∪
  Finset.univ.image (fun j x => litNeg (j,false) x && litNeg (j,true) x) ∪
  Finset.univ.image (fun j x => bitv (j,false) x && litNeg (j,true) x) ∪
  Finset.univ.image (fun j x => litNeg (j,false) x && bitv (j,true) x)

theorem neg_eq : @litNeg n m = seedCol := by
  funext ⟨j,b⟩; cases b <;> rfl

theorem raw_eq : rawLiteral n m = raws n m := by
  ext f
  simp only [rawLiteral,raws,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ((((h|h)|⟨⟨j,b⟩,rfl⟩)|⟨j,rfl⟩)|⟨j,rfl⟩)
    · subst f;exact ⟨(.inr none,0),rfl⟩
    · subst f;exact ⟨(.inr none,1),rfl⟩
    · cases b
      · exact ⟨(j,2),rfl⟩
      · exact ⟨(j,3),rfl⟩
    · exact ⟨(j,4),rfl⟩
    · exact ⟨(j,5),rfl⟩
  · rintro ⟨⟨j,t⟩,rfl⟩
    fin_cases t
    · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    · exact Or.inl (Or.inl (Or.inr ⟨(j,false),rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(j,true),rfl⟩))
    · exact Or.inl (Or.inr ⟨j,rfl⟩)
    · exact Or.inr ⟨j,rfl⟩

theorem need_eq : needLiteral n m = demands n m := by
  ext f
  simp only [needLiteral,demands,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro (((⟨⟨j,b⟩,rfl⟩|⟨j,rfl⟩)|⟨j,rfl⟩)|⟨j,rfl⟩)
    · cases b
      · exact ⟨(j,0),rfl⟩
      · exact ⟨(j,1),rfl⟩
    · exact ⟨(j,2),rfl⟩
    · exact ⟨(j,3),rfl⟩
    · exact ⟨(j,4),rfl⟩
  · rintro ⟨⟨j,t⟩,rfl⟩
    fin_cases t
    · exact Or.inl (Or.inl (Or.inl ⟨(j,false),rfl⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨(j,true),rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j,rfl⟩))
    · exact Or.inl (Or.inr ⟨j,rfl⟩)
    · exact Or.inr ⟨j,rfl⟩

set_option maxHeartbeats 800000 in
theorem counted (H : Fin m → Finset (Fin n)) (hm : 0 < m)
    (k : Nat) (hu : ∀ j, (H j).card = k) (b) :
    ((Finset.univ : Finset (Row n m → Fin (b+1))).filter (fun e =>
      (∀ x, x ∉ ground H → (e x).val = 0) ∧ (∑ x, (e x).val) = b ∧
      valid0 (k+1) (fun x => base0 H k x + (e x).val))).card =
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun T =>
      T.card ≤ b ∧ ∀ j, (T ∩ H j).Nonempty)).sum
      (fun T => (b+(guards n m).card-1).choose (b-T.card)) := by
  rw [← allFibers (guards n m) (data H) (data_inj H) (disjoint_guards hm H) b
    (fun T => ∀ j, (T ∩ H j).Nonempty)]
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨out,tot,v⟩;exact ⟨out,tot,(valid_hit hm hu e out).mp v⟩
  · rintro ⟨out,tot,h⟩;exact ⟨out,tot,(valid_hit hm hu e out).mpr h⟩

end
end PEqualNP.Outside.L_meta_60318.Aux

open PEqualNP.Outside.L_meta_60318.Aux in
set_option maxHeartbeats 1600000 in
theorem PEqualNP.Outside.L_meta_60318 : (∀ (n m k : Nat) (H : Fin m → Finset (Fin n)), 0 < n → 0 < m →
  (∀ j, (H j).card = k) →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let I := Sum (Fin m × Bool) (Option (Fin n))
  let V := I × Bool
  let X := Finset V
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : I) (x : X) => bit (j,false) x == bit (j,true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  let valid := fun (D : Nat) (w : X → Nat) =>
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < w x)) seeds gates ↔
        fits Finset.univ seeds gates)
  ∃ (G : Finset X) (data : Fin n → X),
    G.card = 3*m+2*n+5 ∧ Function.Injective data ∧
    Disjoint G (Finset.univ.image data) ∧
    (∀ v (j : I), (j,false) ∈ data v ↔ (j,true) ∉ data v) ∧
    let S := G ∪ Finset.univ.image data
    let base := fun x : X => if x ∈ G then k+1 else if x ∈ S then 1 else 0
    ∀ b : Nat,
      let repairs := (Finset.univ : Finset (X → Fin (b+1))).filter (fun e =>
        (∀ x, x ∉ S → (e x).val = 0) ∧ (∑ x, (e x).val) = b ∧
        valid (k+1) (fun x => base x + (e x).val))
      let hits := (Finset.univ : Finset (Finset (Fin n))).filter (fun T =>
        T.card ≤ b ∧ ∀ j : Fin m, (T ∩ H j).Nonempty)
      repairs.card = hits.sum (fun T => Nat.choose (b + G.card - 1) (b-T.card))) := by
  intro n m k H hn hm hu
  classical
  dsimp only
  refine ⟨guards n m,data H,guards_card hn,data_inj H,?_,?_,?_⟩
  · convert! disjoint_guards hm H using 0 <;> congr! 8
  · intro v j
    simp only [data,mem_oriented]
    cases tag H v j <;> decide
  · intro b
    have q := counted H hm k hu b
    unfold valid0 fits0 list0 bank at q
    rw [← raw_eq,← need_eq,← neg_eq] at q
    unfold base0 ground rawLiteral needLiteral litNeg litSame bitv at q
    convert! q using 0 <;> congr! 100
