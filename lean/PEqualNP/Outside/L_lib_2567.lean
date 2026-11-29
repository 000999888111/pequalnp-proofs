import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_2567.Proof

open Finset
open scoped BigOperators

variable {k c l r : ℕ}

abbrev Word (k : ℕ) := Finset (Fin k)

def Fits (G : Finset (Fin l × Fin r)) (p : Fin k → Fin r) (X : Word k)
    (A : Finset (Fin l)) (B : Finset (Fin r)) : Prop :=
  (∀ e ∈ G, e.1 ∈ A ∨ e.2 ∈ B) ∧ (∀ i, p i ∈ B ↔ i ∈ X)

def Host (x : Fin k → ℕ) (l r : ℕ) (f : Word k → ℕ) : Prop :=
  ∃ (G : Finset (Fin l × Fin r)) (u : Fin l → ℕ) (v : Fin r → ℕ) (p : Fin k → Fin r),
    Function.Injective p ∧ (∀ i, v (p i) = x i) ∧ ∀ X : Word k,
      (∃ A B, Fits G p X A B ∧ A.sum u + B.sum v = f X) ∧
        ∀ A B, Fits G p X A B → f X ≤ A.sum u + B.sum v

def price (f : Word k → ℕ) (w : Fin k → ℕ) (t : ℚ) (X : Word k) : ℚ :=
  (f X : ℚ) + t * (X.sum w : ℕ)

def Menu (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (t : ℚ) (X : Word k) : Prop :=
  (∀ i, t < β i → i ∈ X) ∧ (∀ i, β i < t → i ∉ X) ∧
    (∀ i j, R i j → i ∈ X → j ∈ X)

def Agrees (c : ℕ) (w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop)
    (f : Word k → ℕ) : Prop :=
  ∀ t X, ((∀ Y, price f w t X ≤ price f w t Y) ↔ Menu β R t X) ∧
    (Menu β R t X → price f w t X = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t - β i))

def h (x w : Fin k → ℕ) (β : Fin k → ℚ) (i : Fin k) : ℚ :=
  (x i : ℚ) + β i * (w i : ℚ)

def mass (x w : Fin k → ℕ) (β : Fin k → ℚ) (X : Word k) : ℚ := X.sum (h x w β)

noncomputable def inside (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (X : Word k) : Word k :=
  by classical exact X.filter (fun i => ∀ j, β i < β j ∨ R i j → j ∈ X)

def resid (x : Fin k → ℕ) (f : Word k → ℕ) (X : Word k) : ℚ :=
  (f X : ℚ) - (X.sum x : ℕ)

noncomputable def upper (c : ℕ) (x w : Fin k → ℕ) (β : Fin k → ℚ)
    (R : Fin k → Fin k → Prop) (X : Word k) : ℚ :=
  (c : ℚ) + (X.sum x : ℕ) - mass x w β (inside β R X)

private theorem fit_uncross {G : Finset (Fin l × Fin r)} {p : Fin k → Fin r}
    {X Y : Word k} {A C : Finset (Fin l)} {B D : Finset (Fin r)}
    (hX : Fits G p X A B) (hY : Fits G p Y C D) :
    Fits G p (X ∩ Y) (A ∪ C) (B ∩ D) ∧ Fits G p (X ∪ Y) (A ∩ C) (B ∪ D) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro e he
    have hx := hX.1 e he
    have hy := hY.1 e he
    simp only [mem_union, mem_inter]
    tauto
  · simp [mem_inter, hX.2, hY.2]
  · intro e he
    have hx := hX.1 e he
    have hy := hY.1 e he
    simp only [mem_union, mem_inter]
    tauto
  · simp [mem_union, hX.2, hY.2]

theorem host_submodular {x : Fin k → ℕ} {f : Word k → ℕ} (hf : Host x l r f) (X Y : Word k) :
    f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y := by
  obtain ⟨G,u,v,p,_,_,opt⟩ := hf
  obtain ⟨A,B,hX,cX⟩ := (opt X).1
  obtain ⟨C,D,hY,cY⟩ := (opt Y).1
  obtain ⟨hI,hU⟩ := fit_uncross hX hY
  have iLo := (opt (X ∩ Y)).2 _ _ hI
  have uLo := (opt (X ∪ Y)).2 _ _ hU
  have left : (A ∪ C).sum u + (A ∩ C).sum u = A.sum u + C.sum u :=
    sum_union_inter (s₁ := A) (s₂ := C) (f := u)
  have right : (B ∪ D).sum v + (B ∩ D).sum v = B.sum v + D.sum v :=
    sum_union_inter (s₁ := B) (s₂ := D) (f := v)
  omega

private def ports (p : Fin k → Fin r) : Finset (Fin r) := univ.image p

private theorem mem_ports (p : Fin k → Fin r) (i : Fin k) : p i ∈ ports p :=
  mem_image_of_mem p (mem_univ i)

private theorem pinned_image {p : Fin k → Fin r} (hp : Function.Injective p)
    (X : Word k) (i : Fin k) : p i ∈ X.image p ↔ i ∈ X := by
  constructor
  · rintro hpi
    obtain ⟨j,hj,h⟩ := mem_image.mp hpi
    rwa [hp h] at hj
  · exact mem_image_of_mem p

private theorem sum_split {G : Finset (Fin l × Fin r)} {p : Fin k → Fin r}
    {v : Fin r → ℕ} {x : Fin k → ℕ} {X : Word k} {A : Finset (Fin l)} {B : Finset (Fin r)}
    (hp : Function.Injective p) (hx : ∀ i, v (p i) = x i) (fit : Fits G p X A B) :
    B.sum v = X.sum x + (B \ ports p).sum v := by
  have cap_eq : B ∩ ports p = X.image p := by
    ext b
    constructor
    · intro hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hb).2
      exact mem_image_of_mem p ((fit.2 i).mp (mem_inter.mp hb).1)
    · intro hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_inter.mpr ⟨(fit.2 i).mpr hi, mem_ports p i⟩
  have pinSum : (B ∩ ports p).sum v = X.sum x := by
    rw [cap_eq, sum_image (fun i _ j _ eq => hp eq)]
    simp_rw [hx]
  have compl : B \ (B ∩ ports p) = B \ ports p := by
    ext j
    simp only [mem_sdiff, mem_inter]
    tauto
  have hh := sum_sdiff (inter_subset_left : B ∩ ports p ⊆ B) (f := v)
  rw [compl,pinSum] at hh
  change (B \ ports p).sum v + X.sum x = B.sum v at hh
  omega

theorem host_pins_cost {x : Fin k → ℕ} {f : Word k → ℕ} (hf : Host x l r f) (X : Word k) :
    X.sum x ≤ f X := by
  obtain ⟨G,u,v,p,hp,hx,opt⟩ := hf
  obtain ⟨A,B,hB,cost⟩ := (opt X).1
  rw [sum_split hp hx hB] at cost
  omega

private theorem repin {G : Finset (Fin l × Fin r)} {p : Fin k → Fin r} {x : Fin k → ℕ}
    {v : Fin r → ℕ} {X Y : Word k} {A : Finset (Fin l)} {B D : Finset (Fin r)}
    (hp : Function.Injective p) (hx : ∀ i, v (p i) = x i)
    (hX : Fits G p X A B) (hY : Fits G p Y A D) :
    ∃ E, Fits G p X A E ∧ E.sum v = X.sum x + (D \ ports p).sum v := by
  let E := (D \ ports p) ∪ X.image p
  have hE : Fits G p X A E := by
    constructor
    · rintro ⟨a,b⟩ he
      by_cases hb : b ∈ ports p
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hb
        rcases hX.1 (a,p i) he with hh | hh
        · exact Or.inl hh
        · exact Or.inr (mem_union_right _ (mem_image_of_mem p ((hX.2 i).mp hh)))
      · rcases hY.1 (a,b) he with hh | hh
        · exact Or.inl hh
        · exact Or.inr (mem_union_left _ (mem_sdiff.mpr ⟨hh,hb⟩))
    · intro i
      change p i ∈ (D \ ports p) ∪ X.image p ↔ i ∈ X
      simp [mem_ports, pinned_image hp]
  refine ⟨E,hE,?_⟩
  rw [sum_split hp hx hE]
  have ee : E \ ports p = D \ ports p := by
    ext j
    have hj : j ∈ X.image p → j ∈ ports p := fun hh =>
      image_subset_image (f := p) (subset_univ X) hh
    simp only [E,mem_sdiff,mem_union]
    tauto
  rw [ee]

theorem host_resid_antitone {x : Fin k → ℕ} {f : Word k → ℕ} (hf : Host x l r f)
    {X Y : Word k} (sub : X ⊆ Y) : resid x f Y ≤ resid x f X := by
  obtain ⟨G,u,v,p,hp,hx,opt⟩ := hf
  obtain ⟨A,B,fit,cost⟩ := (opt X).1
  let D := B ∪ Y.image p
  have hD : Fits G p Y A D := by
    constructor
    · intro e he
      exact (fit.1 e he).imp_right (mem_union_left _)
    · intro i
      change p i ∈ B ∪ Y.image p ↔ i ∈ Y
      rw [mem_union,fit.2,pinned_image hp]
      exact or_iff_right_of_imp (fun hi => sub hi)
  obtain ⟨E,hE,sumE⟩ := repin hp hx hD fit
  have leY := (opt Y).2 _ _ hE
  rw [sum_split hp hx fit] at cost
  have hnat : f Y + X.sum x ≤ f X + Y.sum x := by omega
  have hrat : (f Y : ℚ) + (X.sum x : ℕ) ≤ (f X : ℚ) + (Y.sum x : ℕ) := by exact_mod_cast hnat
  dsimp [resid]
  linarith

theorem host_base_positive {x : Fin k → ℕ} {f : Word k → ℕ} (hf : Host x l r f)
    (hb : 0 < f univ - univ.sum x) : 0 < l ∧ k < r := by
  obtain ⟨G,u,v,p,hp,hx,opt⟩ := hf
  have fullFit : Fits G p univ ∅ (ports p) = (∀ e ∈ G, e.2 ∈ ports p) := by
    apply propext
    simp [Fits, mem_ports]
  have hcost : (ports p).sum v = univ.sum x := by
    rw [ports, sum_image (fun i _ j _ eq => hp eq)]
    simp_rw [hx]
  have nofull (hc : ∀ e ∈ G, e.2 ∈ ports p) : False := by
    have ff : Fits G p univ ∅ (ports p) := by rw [fullFit]; exact hc
    have ffle := (opt univ).2 _ _ ff
    rw [sum_empty,hcost] at ffle
    omega
  have kl : k ≤ r := by simpa using Fintype.card_le_of_injective p hp
  constructor
  · by_contra! hh
    have hz : l = 0 := by omega
    subst l
    apply nofull
    intro e _
    exact Fin.elim0 e.1
  · by_contra! hh
    have hr : k = r := by omega
    subst r
    have sur : Function.Surjective p := Finite.surjective_of_injective hp
    apply nofull
    intro e _
    obtain ⟨i,hi⟩ := sur e.2
    rw [← hi]
    exact mem_ports p i

theorem host_nested_left {x : Fin k → ℕ} {f : Word k → ℕ} (hf : Host x l r f) :
    ∃ A : Word k → Finset (Fin l),
      (∀ X Y, X ⊆ Y → A Y ⊆ A X) ∧
        ∀ X Y, X ⊆ Y → resid x f Y < resid x f X → A Y ⊂ A X := by
  classical
  obtain ⟨G,u,v,p,hp,hx,opt⟩ := hf
  have has (X : Word k) :
      ∃ n, ∃ A B, Fits G p X A B ∧ A.sum u + B.sum v = f X ∧ A.card = n := by
    obtain ⟨A,B,hfit,hcost⟩ := (opt X).1
    exact ⟨A.card,A,B,hfit,hcost,rfl⟩
  have fam (X : Word k) := Nat.find_spec (has X)
  choose A B fFit fCost fCard using fam
  have leftMin (X : Word k) (C : Finset (Fin l)) (D : Finset (Fin r))
      (fit : Fits G p X C D) (cost : C.sum u + D.sum v = f X) : (A X).card ≤ C.card := by
    rw [fCard]
    exact Nat.find_min' (has X) ⟨C,D,fit,cost,rfl⟩
  have nested (X Y : Word k) (sub : X ⊆ Y) : A Y ⊆ A X := by
    obtain ⟨hI,hU⟩ := fit_uncross (fFit X) (fFit Y)
    rw [inter_eq_left.mpr sub] at hI
    rw [union_eq_right.mpr sub] at hU
    have hlowI := (opt X).2 _ _ hI
    have hlowU := (opt Y).2 _ _ hU
    have left : (A X ∪ A Y).sum u + (A X ∩ A Y).sum u = (A X).sum u + (A Y).sum u :=
      sum_union_inter (s₁ := A X) (s₂ := A Y) (f := u)
    have right : (B X ∪ B Y).sum v + (B X ∩ B Y).sum v = (B X).sum v + (B Y).sum v :=
      sum_union_inter (s₁ := B X) (s₂ := B Y) (f := v)
    have ex := fCost X
    have ey := fCost Y
    have uEq : (A X ∩ A Y).sum u + (B X ∪ B Y).sum v = f Y := by omega
    have lc := leftMin Y _ _ hU uEq
    have eq := eq_of_subset_of_card_le (inter_subset_right : A X ∩ A Y ⊆ A Y) lc
    rw [← eq]
    exact inter_subset_left
  refine ⟨A,nested,?_⟩
  intro X Y sub less
  have hsub := nested X Y sub
  apply Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro eq
  have hY : Fits G p Y (A X) (B Y) := by rw [←eq]; exact fFit Y
  obtain ⟨E,hE,hECost⟩ := repin hp hx (fFit X) hY
  have xLo := (opt X).2 _ _ hE
  have yEq := fCost Y
  rw [sum_split hp hx hY, eq] at yEq
  have hnat : f X + Y.sum x ≤ f Y + X.sum x := by omega
  have hrat : (f X : ℚ) + (Y.sum x : ℕ) ≤ (f Y : ℚ) + (X.sum x : ℕ) := by exact_mod_cast hnat
  dsimp [resid] at less
  linarith

end PEqualNP.Outside.L_lib_2567.Proof


namespace PEqualNP.Outside.L_lib_2567.Proof

open Finset
open scoped BigOperators

variable {k c l r : ℕ} {x w : Fin k → ℕ} {β : Fin k → ℚ}
variable {R : Fin k → Fin k → Prop} {f : Word k → ℕ}

def bias (w : Fin k → ℕ) (β : Fin k → ℚ) (X : Word k) : ℚ :=
  X.sum (fun i => β i * (w i : ℚ))

theorem mass_split (x w : Fin k → ℕ) (β : Fin k → ℚ) (X : Word k) :
    mass x w β X = (X.sum x : ℕ) + bias w β X := by
  rw [mass,bias,Nat.cast_sum]
  exact sum_add_distrib

theorem menu_value (hg : Agrees c w β R f) {t : ℚ} {X : Word k} (hm : Menu β R t X) :
    (f X : ℚ) = (c : ℚ) - bias w β X := by
  have he := (hg t X).2 hm
  have hs : (∑ i, (w i : ℚ) * min 0 (t - β i)) =
      X.sum (fun i => (w i : ℚ) * (t - β i)) := by
    classical
    calc
      _ = ∑ i, if i ∈ X then (w i : ℚ) * (t - β i) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ X
        · have hβ : t ≤ β i := le_of_not_gt fun ht => hm.2.1 i ht hi
          simp [hi,min_eq_right (sub_nonpos.mpr hβ)]
        · have hβ : β i ≤ t := le_of_not_gt fun ht => hi (hm.1 i ht)
          simp [hi,min_eq_left (sub_nonneg.mpr hβ)]
      _ = _ := by rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have hl : X.sum (fun i => (w i : ℚ) * (t - β i)) =
      t * (X.sum w : ℕ) - bias w β X := by
    simp only [bias,Nat.cast_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hs,hl] at he
  dsimp [price] at he
  linarith

theorem menu_resid (hg : Agrees c w β R f) {t : ℚ} {X : Word k} (hm : Menu β R t X) :
    resid x f X = (c : ℚ) - mass x w β X := by
  rw [resid,mass_split,menu_value hg hm]
  ring

theorem exists_empty_menu (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) :
    ∃ t, Menu β R t ∅ := by
  let T := insert 0 ((univ : Word k).image β)
  have ne : T.Nonempty := ⟨0,mem_insert_self ..⟩
  refine ⟨T.max' ne,?_⟩
  have bound (i : Fin k) : β i ≤ T.max' ne :=
    le_max' T _ (mem_insert_of_mem (mem_image_of_mem β (mem_univ i)))
  exact ⟨fun i hi => False.elim (not_lt_of_ge (bound i) hi), by simp, by simp⟩

theorem exists_univ_menu (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) :
    ∃ t, Menu β R t univ := by
  let T := insert 0 ((univ : Word k).image β)
  have ne : T.Nonempty := ⟨0,mem_insert_self ..⟩
  refine ⟨T.min' ne,?_⟩
  have bound (i : Fin k) : T.min' ne ≤ β i :=
    min'_le T _ (mem_insert_of_mem (mem_image_of_mem β (mem_univ i)))
  exact ⟨by simp, fun i hi => False.elim (not_lt_of_ge (bound i) hi), by simp⟩

def Rel (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (i j : Fin k) : Prop :=
  β i < β j ∨ R i j

theorem rel_trans (hR : ∀ i j s, R i j → R j s → R i s) (hβ : ∀ i j, R i j → β i = β j)
    {i j s : Fin k} (hij : Rel β R i j) (hjs : Rel β R j s) : Rel β R i s := by
  rcases hij with hij | hij <;> rcases hjs with hjs | hjs
  · exact Or.inl (hij.trans hjs)
  · exact Or.inl (by rwa [← hβ _ _ hjs])
  · exact Or.inl (by rwa [hβ _ _ hij])
  · exact Or.inr (hR _ _ _ hij hjs)

@[simp] theorem mem_inside {i : Fin k} {X : Word k} :
    i ∈ inside β R X ↔ i ∈ X ∧ ∀ j, Rel β R i j → j ∈ X := by
  classical
  simp only [inside,mem_filter,Rel]

theorem inside_closed (hR : ∀ i j s, R i j → R j s → R i s)
    (hβ : ∀ i j, R i j → β i = β j)
    {X : Word k} {i j : Fin k} (hi : i ∈ inside β R X) (hr : Rel β R i j) :
    j ∈ inside β R X := by
  have req := (mem_inside.mp hi).2
  exact mem_inside.mpr ⟨req _ hr,fun s hs => req s (rel_trans hR hβ hr hs)⟩

theorem inside_menu (hR : ∀ i j s, R i j → R j s → R i s)
    (hβ : ∀ i j, R i j → β i = β j) (X : Word k) :
    ∃ t, Menu β R t (inside β R X) := by
  classical
  by_cases has : (inside β R X).Nonempty
  · let C := inside β R X
    have hn := has.image β
    let t := (C.image β).min' hn
    obtain ⟨i,hi,hit⟩ := mem_image.mp (min'_mem (C.image β) hn)
    refine ⟨t,?_⟩
    refine ⟨?_,?_,fun i j hij hi => inside_closed hR hβ hi (Or.inr hij)⟩
    · intro j hj
      apply inside_closed hR hβ hi
      exact Or.inl (hit.symm ▸ hj)
    · intro j hj hin
      exact not_lt_of_ge (min'_le (C.image β) _ (mem_image_of_mem β hin)) hj
  · rw [not_nonempty_iff_eq_empty.mp has]
    exact exists_empty_menu β R

theorem upper_bound (hf : Host x l r f) (hg : Agrees c w β R f)
    (hR : ∀ i j s, R i j → R j s → R i s) (hβ : ∀ i j, R i j → β i = β j)
    (X : Word k) : (f X : ℚ) ≤ upper c x w β R X := by
  obtain ⟨t,hm⟩ := inside_menu hR hβ X
  have hu := host_resid_antitone hf (X := inside β R X) (Y := X) (fun _ hi => (mem_inside.mp hi).1)
  rw [menu_resid hg hm] at hu
  dsimp [resid,upper] at *
  linarith

noncomputable def above (β : Fin k → ℚ) (t : ℚ) : Word k :=
  univ.filter (fun i => t < β i)

@[simp] theorem mem_above {t : ℚ} {i : Fin k} : i ∈ above β t ↔ t < β i := by
  simp [above]

theorem above_menu (hβ : ∀ i j, R i j → β i = β j) (t : ℚ) :
    Menu β R t (above β t) :=
  ⟨fun _ hi => mem_above.mpr hi,
    fun _ hj hi => (not_lt_of_ge hj.le) (mem_above.mp hi),
    fun i j hij hi => mem_above.mpr (hβ i j hij ▸ mem_above.mp hi)⟩

theorem lower_bound (hf : Host x l r f) (hg : Agrees c w β R f)
    (hβ : ∀ i j, R i j → β i = β j) (X : Word k) :
    (c : ℚ) + (X.sum x : ℕ) - mass x w β X ≤ (f X : ℚ) := by
  rw [mass_split]
  suffices goal : (c : ℚ) - bias w β X ≤ (f X : ℚ) by linarith
  classical
  refine Finset.strongInductionOn X ?_
  intro X ih
  by_cases hne : X.Nonempty
  · have hn := hne.image β
    let t := (X.image β).min' hn
    obtain ⟨i,hi,hit⟩ := mem_image.mp (min'_mem (X.image β) hn)
    let P := above β t
    let Y := X ∩ P
    let D := X \ P
    have small : Y ⊂ X := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun he => ?_⟩
      have ht : t < β i := mem_above.mp (mem_inter.mp (he.symm ▸ hi)).2
      change β i = t at hit
      rw [hit] at ht
      exact lt_irrefl t ht
    have hy := ih Y small
    have cut1 : (X ∪ P) \ P = D := by
      ext j
      simp only [mem_sdiff,mem_union,D]
      tauto
    have cut2 : X \ Y = D := by
      ext j
      simp only [mem_sdiff,mem_inter,Y,D]
      tauto
    have ws : (X ∪ P).sum w = D.sum w + P.sum w := by
      have hsum := sum_sdiff (subset_union_right : P ⊆ X ∪ P) (f := w)
      rw [cut1] at hsum
      exact hsum.symm
    have bs : bias w β X = bias w β D + bias w β Y := by
      have hsum := sum_sdiff (inter_subset_left : Y ⊆ X) (f := fun j => β j * (w j : ℚ))
      rw [cut2] at hsum
      exact hsum.symm
    have flat : bias w β D = t * (D.sum w : ℕ) := by
      simp only [bias,Nat.cast_sum,mul_sum]
      apply sum_congr rfl
      intro j hj
      obtain ⟨hx,hp⟩ := mem_sdiff.mp hj
      have hge : t ≤ β j := min'_le (X.image β) _ (mem_image_of_mem β hx)
      have hle : β j ≤ t := le_of_not_gt (fun hb => hp (mem_above.mpr hb))
      rw [le_antisymm hle hge]
    have opt := ((hg t P).1.mpr (above_menu hβ t)) (X ∪ P)
    have mod : (f Y : ℚ) + f (X ∪ P) ≤ f X + f P := by
      exact_mod_cast host_submodular hf X P
    simp only [price,ws,Nat.cast_add,mul_add] at opt
    rw [bs,flat]
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hne]
    obtain ⟨t,hm⟩ := exists_empty_menu β R
    rw [menu_value hg hm]

end PEqualNP.Outside.L_lib_2567.Proof


namespace PEqualNP.Outside.L_lib_2567.Proof

open Finset
open scoped BigOperators

variable {k c l r : ℕ} {x w : Fin k → ℕ} {β : Fin k → ℚ}
variable {R : Fin k → Fin k → Prop} {f : Word k → ℕ}

noncomputable def block (R : Fin k → Fin k → Prop) (i : Fin k) : Word k :=
  by classical exact univ.filter (fun j => R i j ∧ R j i)

@[simp] theorem mem_block {i j : Fin k} : j ∈ block R i ↔ R i j ∧ R j i := by
  classical
  simp [block]

noncomputable def blocks (R : Fin k → Fin k → Prop) : Finset (Word k) :=
  univ.image (block R)

abbrev Block (R : Fin k → Fin k → Prop) := ↥(blocks R)

noncomputable instance (R : Fin k → Fin k → Prop) : Fintype (Block R) :=
  (blocks R).fintypeCoeSort

noncomputable def classOf (R : Fin k → Fin k → Prop) (i : Fin k) : Block R :=
  ⟨block R i,mem_image_of_mem (block R) (mem_univ i)⟩

noncomputable def rep (C : Block R) : Fin k :=
  Classical.choose (mem_image.mp C.property)

@[simp] theorem rep_spec (C : Block R) : block R (rep C) = C.val :=
  (Classical.choose_spec (mem_image.mp C.property)).2

@[simp] theorem classOf_rep (C : Block R) : classOf R (rep C) = C :=
  Subtype.ext (rep_spec C)

abbrev Positive (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) :=
  {C : Block R // 0 < mass x w β C.val}

noncomputable instance (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) :
    Fintype (Positive x w β R) :=
  by classical exact Fintype.ofFinite _

theorem block_eq_iff (hRefl : ∀ i, R i i) (hR : ∀ i j s, R i j → R j s → R i s)
    (i j : Fin k) : block R i = block R j ↔ R i j ∧ R j i := by
  constructor
  · intro he
    have hh : i ∈ block R j := he ▸ mem_block.mpr ⟨hRefl i,hRefl i⟩
    exact (mem_block.mp hh).symm
  · rintro ⟨hij,hji⟩
    ext s
    simp only [mem_block]
    exact ⟨fun hs => ⟨hR _ _ _ hji hs.1,hR _ _ _ hs.2 hij⟩,
      fun hs => ⟨hR _ _ _ hij hs.1,hR _ _ _ hs.2 hji⟩⟩

theorem mem_class_iff (hRefl : ∀ i, R i i) (hR : ∀ i j s, R i j → R j s → R i s)
    (i : Fin k) (C : Block R) : i ∈ C.val ↔ classOf R i = C := by
  constructor
  · intro hi
    have hr : i ∈ block R (rep C) := by rwa [rep_spec]
    apply Subtype.ext
    change block R i = C.val
    rw [← rep_spec C]
    exact (block_eq_iff hRefl hR _ _).mpr (mem_block.mp hr).symm
  · rintro rfl
    exact mem_block.mpr ⟨hRefl i,hRefl i⟩

private theorem rel_replace (hR : ∀ i j s, R i j → R j s → R i s)
    (hβ : ∀ i j, R i j → β i = β j) {i i' j j' : Fin k}
    (hi : R i i' ∧ R i' i) (hj : R j j' ∧ R j' j) :
    Rel β R i j ↔ Rel β R i' j' := by
  exact ⟨fun hh => rel_trans hR hβ (Or.inr hi.2) (rel_trans hR hβ hh (Or.inr hj.1)),
    fun hh => rel_trans hR hβ (Or.inr hi.1) (rel_trans hR hβ hh (Or.inr hj.2))⟩

private theorem rep_related (hRefl : ∀ i, R i i) (hR : ∀ i j s, R i j → R j s → R i s)
    (i : Fin k) : R i (rep (classOf R i)) ∧ R (rep (classOf R i)) i :=
  (block_eq_iff hRefl hR i (rep (classOf R i))).mp (rep_spec (classOf R i)).symm

noncomputable def need (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (C : Block R) : Word k :=
  by classical exact univ.filter (Rel β R (rep C))

@[simp] theorem mem_need {i : Fin k} {C : Block R} :
    i ∈ need β R C ↔ Rel β R (rep C) i := by
  classical
  simp [need]

theorem mem_inside_iff_need (hRefl : ∀ i, R i i) (hR : ∀ i j s, R i j → R j s → R i s)
    (hβ : ∀ i j, R i j → β i = β j) {X : Word k} {i : Fin k} :
    i ∈ inside β R X ↔ need β R (classOf R i) ⊆ X := by
  have equiv (j : Fin k) : Rel β R i j ↔ Rel β R (rep (classOf R i)) j :=
    rel_replace hR hβ (rep_related hRefl hR i) ⟨hRefl j,hRefl j⟩
  constructor
  · intro hi j hj
    exact (mem_inside.mp hi).2 j ((equiv j).mpr (mem_need.mp hj))
  · intro hh
    refine mem_inside.mpr ⟨?_,fun j hj => hh (mem_need.mpr ((equiv j).mp hj))⟩
    exact hh (mem_need.mpr ((equiv i).mp (Or.inr (hRefl i))))

private noncomputable abbrev blockOrder (hRefl : ∀ i, R i i)
    (hR : ∀ i j s, R i j → R j s → R i s) (hβ : ∀ i j, R i j → β i = β j) :
    PartialOrder (Block R) where
  le C D := Rel β R (rep C) (rep D)
  lt C D := Rel β R (rep C) (rep D) ∧ ¬ Rel β R (rep D) (rep C)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl C := Or.inr (hRefl (rep C))
  le_trans C D E := rel_trans hR hβ
  le_antisymm C D cd dc := by
    rcases cd with cd | cd <;> rcases dc with dc | dc
    · exact (lt_asymm cd dc).elim
    · exact (lt_irrefl _ ((hβ _ _ dc) ▸ cd)).elim
    · exact (lt_irrefl _ ((hβ _ _ cd) ▸ dc)).elim
    · apply Subtype.ext
      rw [← rep_spec C, ← rep_spec D]
      exact (block_eq_iff hRefl hR _ _).mpr ⟨cd,dc⟩

theorem block_data (hf : Host x l r f) (hg : Agrees c w β R f)
    (hRefl : ∀ i, R i i) (hR : ∀ i j s, R i j → R j s → R i s)
    (hβ : ∀ i j, R i j → β i = β j) :
    (∀ C : Block R, ∃ n : ℕ, (n : ℚ) = mass x w β C.val) ∧
      Nonempty (Positive x w β R ↪ Fin l) := by
  classical
  let ord : PartialOrder (Block R) := blockOrder hRefl hR hβ
  let _ : PartialOrder (Block R) := ord
  let _ : Preorder (Block R) := ord.toPreorder
  let _ : LE (Block R) := ord.toLE
  let rank := @toLinearExtension (Block R) ord
  let base (C : Block R) : Word k := univ.filter (fun i => rank C < rank (classOf R i))
  let full (C : Block R) : Word k := univ.filter (fun i => rank C ≤ rank (classOf R i))
  have memBase (C : Block R) (i : Fin k) : i ∈ base C ↔ rank C < rank (classOf R i) := by
    simp [base]
  have memFull (C : Block R) (i : Fin k) : i ∈ full C ↔ rank C ≤ rank (classOf R i) := by
    simp [full]
  have rise {i j : Fin k} (rel : Rel β R i j) : rank (classOf R i) ≤ rank (classOf R j) := by
    apply rank.monotone
    exact (rel_replace hR hβ (rep_related hRefl hR i) (rep_related hRefl hR j)).mp rel
  have injective : Function.Injective rank := fun _ _ h => h
  have slope {i j : Fin k} (hij : β i < β j) : rank (classOf R i) < rank (classOf R j) := by
    apply lt_of_le_of_ne (rise (Or.inl hij))
    intro eq
    have eqClass := injective eq
    have eqBlock : block R i = block R j := congrArg Subtype.val eqClass
    exact (ne_of_lt hij) (hβ _ _ ((block_eq_iff hRefl hR _ _).mp eqBlock).1)
  have bigger (C : Block R) {i : Fin k} (hb : β (rep C) < β i) :
      rank C < rank (classOf R i) := by
    simpa using slope hb
  have smaller (C : Block R) {i : Fin k} (hb : β i < β (rep C)) :
      rank (classOf R i) < rank C := by
    simpa using slope hb
  have baseMenu (C : Block R) : Menu β R (β (rep C)) (base C) :=
    ⟨fun i hi => (memBase C i).mpr (bigger C hi),
      fun i hi hb => (not_lt_of_ge (smaller C hi).le) ((memBase C i).mp hb),
      fun i j hij hi => (memBase C j).mpr (((memBase C i).mp hi).trans_le (rise (Or.inr hij)))⟩
  have fullMenu (C : Block R) : Menu β R (β (rep C)) (full C) :=
    ⟨fun i hi => (memFull C i).mpr (bigger C hi).le,
      fun i hi hb => (not_le_of_gt (smaller C hi)) ((memFull C i).mp hb),
      fun i j hij hi => (memFull C j).mpr (((memFull C i).mp hi).trans (rise (Or.inr hij)))⟩
  have baseFull (C : Block R) : base C ⊆ full C := fun i hi =>
    (memFull C i).mpr ((memBase C i).mp hi).le
  have delta (C : Block R) : full C \ base C = C.val := by
    ext i
    rw [mem_sdiff,memFull,memBase,mem_class_iff hRefl hR]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact injective (le_antisymm (le_of_not_gt h₂) h₁)
    · rintro hEq
      simp [hEq]
  have diff (C : Block R) : resid x f (base C) - resid x f (full C) = mass x w β C.val := by
    rw [menu_resid hg (baseMenu C),menu_resid hg (fullMenu C)]
    have hs := sum_sdiff (baseFull C) (f := h x w β)
    rw [delta] at hs
    change mass x w β C.val + mass x w β (base C) = mass x w β (full C) at hs
    linarith
  refine ⟨?_,?_⟩
  · intro C
    let nb := f (base C) - (base C).sum x
    let nf := f (full C) - (full C).sum x
    have cb : (nb : ℚ) = resid x f (base C) := by
      simp only [nb,Nat.cast_sub (host_pins_cost hf _),resid]
    have cf : (nf : ℚ) = resid x f (full C) := by
      simp only [nf,Nat.cast_sub (host_pins_cost hf _),resid]
    have mono := host_resid_antitone hf (baseFull C)
    rw [← cb, ← cf] at mono
    have smaller : nf ≤ nb := by exact_mod_cast mono
    exact ⟨nb-nf,by rw [Nat.cast_sub smaller,cb,cf,diff]⟩
  · obtain ⟨A,hA,strict⟩ := host_nested_left hf
    have existsLeft (C : Positive x w β R) : ∃ a, a ∈ A (base C.val) ∧ a ∉ A (full C.val) := by
      have hd := diff C.val
      have hc := C.property
      have hm : resid x f (full C.val) < resid x f (base C.val) := by linarith
      have hs := strict _ _ (baseFull C.val) hm
      by_contra! no
      exact (Finset.ssubset_iff_subset_ne.mp hs).2 (Subset.antisymm (hA _ _ (baseFull C.val)) no)
    choose place spec using existsLeft
    refine ⟨⟨place,?_⟩⟩
    intro C D eq
    have comp {C D : Positive x w β R} (hlt : rank C.val < rank D.val) :
        place C ≠ place D := by
      have sub : full D.val ⊆ base C.val := fun i hi =>
        (memBase C.val i).mpr (hlt.trans_le ((memFull D.val i).mp hi))
      have hin := hA _ _ sub (spec C).1
      intro he
      exact (spec D).2 (he ▸ hin)
    rcases lt_trichotomy (rank C.val) (rank D.val) with lt | he | gt
    · exact (comp lt eq).elim
    · exact Subtype.ext (injective he)
    · exact (comp gt eq.symm).elim

end PEqualNP.Outside.L_lib_2567.Proof


namespace PEqualNP.Outside.L_lib_2567.Proof

open Finset
open scoped BigOperators

variable {k c l r : ℕ} {x w : Fin k → ℕ} {β : Fin k → ℚ}
variable {R : Fin k → Fin k → Prop} {f : Word k → ℕ}

private theorem block_sum_inside (hRefl : ∀ i, R i i)
    (hR : ∀ i j s, R i j → R j s → R i s) (hβ : ∀ i j, R i j → β i = β j)
    (X : Word k) :
    mass x w β (inside β R X) =
      ∑ C : Block R, if need β R C ⊆ X then mass x w β C.val else 0 := by
  classical
  let S := inside β R X
  have partition :
      mass x w β S =
        ∑ C : Block R, (S.filter (fun i => classOf R i = C)).sum (h x w β) := by
    unfold mass
    exact (sum_fiberwise_of_maps_to (fun i _ => mem_univ (classOf R i)) (h x w β)).symm
  rw [partition]
  apply sum_congr rfl
  intro C _
  have fiber (i : Fin k) : i ∈ S.filter (fun j => classOf R j = C) ↔
      i ∈ C.val ∧ need β R C ⊆ X := by
    rw [mem_filter,mem_inside_iff_need hRefl hR hβ,mem_class_iff hRefl hR]
    constructor
    · rintro ⟨hh,hh'⟩
      exact ⟨hh',hh' ▸ hh⟩
    · rintro ⟨hh,hh'⟩
      exact ⟨hh.symm ▸ hh',hh⟩
  by_cases hc : need β R C ⊆ X
  · have he : S.filter (fun j => classOf R j = C) = C.val := by
      ext i
      rw [fiber, and_iff_left hc]
    rw [he,ite_eq_left hc]
    rfl
  · have he : S.filter (fun j => classOf R j = C) = ∅ := by
      ext i
      simp [fiber,hc]
    rw [he,ite_eq_right hc,sum_empty]

private theorem block_sum_univ (hRefl : ∀ i, R i i)
    (hR : ∀ i j s, R i j → R j s → R i s) (hβ : ∀ i j, R i j → β i = β j) :
    mass x w β univ = ∑ C : Block R, mass x w β C.val := by
  have hi : inside β R univ = univ := by
    ext i
    simp
  simpa only [hi,subset_univ,ite_true] using
    (block_sum_inside (x := x) (w := w) hRefl hR hβ univ)

theorem coefficients (hf : Host x l r f) (hg : Agrees c w β R f)
    (hRefl : ∀ i, R i i) (hR : ∀ i j s, R i j → R j s → R i s)
    (hβ : ∀ i j, R i j → β i = β j) :
    ∃ (d : ℕ) (_e : Fin d ↪ Fin l) (needs : Fin d → Word k) (weight : Fin d → ℕ) (base : ℕ),
      (0 < base → 0 < l ∧ k < r) ∧
      ∀ X, ((base + X.sum x + ∑ j, if needs j ⊆ X then 0 else weight j : ℕ) : ℚ) =
        upper c x w β R X := by
  classical
  obtain ⟨hNat,⟨embed⟩⟩ := block_data hf hg hRefl hR hβ
  choose measure hmeasure using hNat
  let d := Fintype.card (Positive x w β R)
  let e := (Fintype.equivFin (Positive x w β R)).symm
  let base := f univ - univ.sum x
  obtain ⟨t,ht⟩ := exists_univ_menu β R
  have baseValue : (base : ℚ) = (c : ℚ) - mass x w β univ := by
    rw [← menu_resid hg ht]
    exact Nat.cast_sub (host_pins_cost hf univ)
  refine ⟨d,e.toEmbedding.trans embed,fun j => need β R (e j).val,
    fun j => measure (e j).val,base,host_base_positive hf,?_⟩
  intro X
  let missing (C : Block R) : ℚ := if need β R C ⊆ X then 0 else mass x w β C.val
  have total : mass x w β univ =
      mass x w β (inside β R X) + ∑ C : Block R, missing C := by
    rw [block_sum_univ hRefl hR hβ,block_sum_inside hRefl hR hβ, ← sum_add_distrib]
    apply sum_congr rfl
    intro C _
    by_cases hh : need β R C ⊆ X <;> simp [missing,hh]
  have allPos : (∑ C : Block R, missing C) =
      ∑ C : Positive x w β R, missing C.val := by
    let kept : Finset (Block R) := univ.filter (fun C => 0 < mass x w β C.val)
    have subSum : kept.sum missing = ∑ C : Positive x w β R, missing C.val :=
      Finset.sum_subtype (p := fun C : Block R => 0 < mass x w β C.val)
        (F := inferInstance) kept (by simp [kept]) missing
    rw [← subSum]
    symm
    apply Finset.sum_subset (subset_univ kept)
    intro C _ hC
    have npos : ¬ 0 < mass x w β C.val := by simpa [kept] using hC
    have nonneg : 0 ≤ mass x w β C.val := by
      rw [← hmeasure]
      positivity
    have zero : mass x w β C.val = 0 := le_antisymm (le_of_not_gt npos) nonneg
    simp [zero]
  have natural : ((∑ j : Fin d, if need β R (e j).val ⊆ X then 0 else measure (e j).val : ℕ) : ℚ) =
      ∑ C : Positive x w β R, missing C.val := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ j : Fin d, missing (e j).val := by
        apply sum_congr rfl
        intro j _
        by_cases hj : need β R (e j).val ⊆ X <;> simp [missing,hj,hmeasure]
      _ = _ := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [Nat.cast_add,Nat.cast_add,natural,← allPos,baseValue]
  unfold upper
  rw [total]
  ring

theorem agrees_upper (hf : Host x l r f) (hg : Agrees c w β R f)
    (hR : ∀ i j s, R i j → R j s → R i s) (hβ : ∀ i j, R i j → β i = β j)
    {g : Word k → ℕ} (same : ∀ X, (g X : ℚ) = upper c x w β R X) :
    Agrees c w β R g := by
  have fLe (t : ℚ) (X : Word k) : price f w t X ≤ price g w t X := by
    have lo := upper_bound hf hg hR hβ X
    rw [← same X] at lo
    dsimp [price]
    linarith
  have exactMenu (t : ℚ) (X : Word k) (hm : Menu β R t X) : price g w t X = price f w t X := by
    have he : inside β R X = X := by
      ext i
      rw [mem_inside]
      constructor
      · exact And.left
      · intro hi
        refine ⟨hi,fun j hj => ?_⟩
        rcases hj with hj | hj
        · have hti : t ≤ β i := le_of_not_gt (fun h => hm.2.1 i h hi)
          exact hm.1 j (hti.trans_lt hj)
        · exact hm.2.2 i j hj hi
    have fv := menu_resid (x := x) hg hm
    rw [price,price,same,upper,he]
    dsimp [resid] at fv
    linarith
  intro t X
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro optG
    apply (hg t X).1.mp
    let P := above β t
    have hmP : Menu β R t P := above_menu hβ t
    intro Y
    exact ((fLe t X).trans ((optG P).trans_eq (exactMenu t P hmP))).trans
      ((hg t P).1.mpr hmP Y)
  · intro hm Y
    exact ((exactMenu t X hm).le.trans ((hg t X).1.mpr hm Y)).trans (fLe t Y)
  · intro hm
    exact (exactMenu t X hm).trans ((hg t X).2 hm)

end PEqualNP.Outside.L_lib_2567.Proof


namespace PEqualNP.Outside.L_lib_2567.Proof.Realize

variable {k l r : ℕ}

def Host (x : Fin k → ℕ) (l r : ℕ) (f : Finset (Fin k) → ℕ) : Prop :=
  ∃ (G : Finset (Fin l × Fin r)) (u : Fin l → ℕ) (v : Fin r → ℕ) (p : Fin k → Fin r),
    Function.Injective p ∧ (∀ i, v (p i) = x i) ∧ ∀ X : Finset (Fin k),
      let fits := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
        (∀ e ∈ G, e.1 ∈ A ∨ e.2 ∈ B) ∧ (∀ i, p i ∈ B ↔ i ∈ X)
      (∃ A B, fits A B ∧ A.sum u + B.sum v = f X) ∧
        ∀ A B, fits A B → f X ≤ A.sum u + B.sum v

noncomputable def portCost (p : Fin k → Fin r) (x : Fin k → ℕ) (b : Fin r) : ℕ := by
  classical
  exact ∑ i, if p i = b then x i else 0

theorem port_eq {p : Fin k → Fin r} (pinj : Function.Injective p)
    (x : Fin k → ℕ) (i : Fin k) : portCost p x (p i) = x i := by
  classical
  simp [portCost, pinj.eq_iff]

theorem port_sum (p : Fin k → Fin r) (x : Fin k → ℕ)
    (X : Finset (Fin k)) (B : Finset (Fin r)) (pins : ∀ i, p i ∈ B ↔ i ∈ X) :
    B.sum (portCost p x) = X.sum x := by
  classical
  unfold portCost
  rw [Finset.sum_comm]
  simp [pins]

noncomputable def offset {A : Type*} (base : ℕ) (q : 0 < base → A) (a : A) : ℕ := by
  classical
  exact if hp : 0 < base then if a = q hp then base else 0 else 0

theorem offset_sum {A : Type*} [DecidableEq A] (base : ℕ) (q : 0 < base → A) (B : Finset A) :
    B.sum (offset base q) =
      if hp : 0 < base then
        if q hp ∈ B then base else 0
      else 0 := by
  classical
  by_cases hp : 0 < base
  · rw [dite_eq_left hp]
    rw [show offset base q = (fun a => if a = q hp then base else 0) by
      funext a
      unfold offset
      rw [dite_eq_left hp]
      by_cases e : a = q hp <;> simp [e]]
    simp
  · simp [offset,hp]

noncomputable def centers (need : Fin l → Finset (Fin k)) (X : Finset (Fin k)) : Finset (Fin l) :=
  Finset.univ.filter (fun j => ¬ need j ⊆ X)

theorem centers_sum (need : Fin l → Finset (Fin k)) (mass : Fin l → ℕ)
    (X : Finset (Fin k)) :
    (centers need X).sum mass = ∑ j, if need j ⊆ X then 0 else mass j := by
  classical
  rw [centers,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : need j ⊆ X <;> simp [h]

theorem realize (x : Fin k → ℕ) (p : Fin k ↪ Fin r)
    (need : Fin l → Finset (Fin k)) (mass : Fin l → ℕ) (base : ℕ)
    (q : 0 < base → Fin l) (s : 0 < base → Fin r)
    (fresh : ∀ hp i, p i ≠ s hp) :
    Host x l r (fun X => base + X.sum x + ∑ j, if need j ⊆ X then 0 else mass j) := by
  classical
  let G : Finset (Fin l × Fin r) :=
    Finset.univ.filter fun z =>
      (∃ i ∈ need z.1, p i = z.2) ∨ (∃ hp : 0 < base, z.1 = q hp ∧ z.2 = s hp)
  let u : Fin l → ℕ := fun a => mass a + offset base q a
  let v : Fin r → ℕ := fun b => portCost p x b + offset base s b
  refine ⟨G,u,v,p,p.injective,fun i => ?_,fun X => ?_⟩
  · unfold v
    rw [port_eq p.injective]
    by_cases hp : 0 < base
    · simp [offset,hp,fresh hp i]
    · simp [offset,hp]
  · have weight (A : Finset (Fin l)) (B : Finset (Fin r))
        (pins : ∀ i, p i ∈ B ↔ i ∈ X) :
        A.sum u + B.sum v =
          A.sum mass + X.sum x + (A.sum (offset base q) + B.sum (offset base s)) := by
      simp only [u,v,Finset.sum_add_distrib,port_sum p x X B pins]
      change A.sum mass + A.sum (offset base q) +
        (X.sum x + B.sum (offset base s)) = _
      omega
    let A := centers need X
    let B := X.image p ∪
      (if hp : 0 < base then (if q hp ∈ A then ∅ else {s hp}) else ∅)
    have pins (i : Fin k) : p i ∈ B ↔ i ∈ X := by
      by_cases hp : 0 < base
      · by_cases hq : q hp ∈ A
        · simp [B,hp,hq,p.injective.eq_iff]
        · simp [B,hp,hq,p.injective.eq_iff,fresh hp i]
      · simp [B,hp,p.injective.eq_iff]
    have legal (z : Fin l × Fin r) (edge : z ∈ G) : z.1 ∈ A ∨ z.2 ∈ B := by
      rcases (Finset.mem_filter.mp edge).2 with ⟨i,ni,ip⟩ | ⟨hp,a,b⟩
      · by_cases hx : need z.1 ⊆ X
        · exact Or.inr (ip ▸ (pins i).2 (hx ni))
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
      · by_cases hq : q hp ∈ A
        · exact Or.inl (a.symm ▸ hq)
        · right
          simp [B,hp,hq,b]
    refine ⟨⟨A,B,⟨legal,pins⟩,?_⟩,?_⟩
    · rw [weight A B pins,show A.sum mass = _ from centers_sum need mass X,
        offset_sum,offset_sum]
      by_cases hp : 0 < base
      · by_cases hq : q hp ∈ A
        · have ne : s hp ∉ X.image p := by
            simp only [Finset.mem_image, not_exists, not_and]
            exact fun i _ => fresh hp i
          simp [hp,hq,B,ne]
          omega
        · have mem : s hp ∈ B := by simp [B,hp,hq]
          simp [hp,hq,mem]
          omega
      · have zero : base = 0 := by omega
        simp [zero]
        omega
    · intro A' B' fits
      have mandatory : A ⊆ A' := by
        intro a ha
        have demand : ¬ need a ⊆ X := (Finset.mem_filter.mp ha).2
        rw [Finset.subset_iff] at demand
        push Not at demand
        obtain ⟨i, hi, hx⟩ := demand
        have edge : (a,p i) ∈ G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨i,hi,rfl⟩⟩
        exact (fits.1 _ edge).resolve_right (fun h => hx ((fits.2 i).1 h))
      have main := Finset.sum_le_sum_of_subset mandatory (f := mass)
      change A.sum mass ≤ A'.sum mass at main
      rw [show A.sum mass = _ from centers_sum need mass X] at main
      rw [weight A' B' fits.2,offset_sum,offset_sum]
      by_cases hp : 0 < base
      · have edge : (q hp,s hp) ∈ G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨hp,rfl,rfl⟩⟩
        rcases fits.1 _ edge with hq | hs
        · simp only [dite_eq_left hp,ite_eq_left hq]
          omega
        · simp only [dite_eq_left hp,ite_eq_left hs]
          omega
      · have zero : base = 0 := by omega
        simp [zero]
        omega

end PEqualNP.Outside.L_lib_2567.Proof.Realize


namespace PEqualNP.Outside.L_lib_2567.Proof

open Finset
open scoped BigOperators

variable {k c l r : ℕ} {x w : Fin k → ℕ} {β : Fin k → ℚ}
variable {R : Fin k → Fin k → Prop} {f : Word k → ℕ}

private theorem h_nonneg_of_host (hf : Host x l r f) (hg : Agrees c w β R f)
    (hβ : ∀ i j, R i j → β i = β j) (i : Fin k) : 0 ≤ h x w β i := by
  classical
  let A0 := above β (β i)
  have hnot : i ∉ A0 := by simp [A0]
  have opt := ((hg (β i) A0).1.mpr (above_menu hβ (β i))) (insert i A0)
  have mono := host_resid_antitone hf (Finset.subset_insert i A0)
  have ws : (insert i A0).sum w = w i + A0.sum w := Finset.sum_insert hnot
  have xs : (insert i A0).sum x = x i + A0.sum x := Finset.sum_insert hnot
  dsimp [price, resid] at opt mono
  rw [ws, Nat.cast_add] at opt
  rw [xs, Nat.cast_add] at mono
  dsimp [h]
  linarith

private theorem h_zero_inj (hf : Host x l r f) (hg : Agrees c w β R f)
    (hβ : ∀ i j, R i j → β i = β j) {i j : Fin k}
    (h0 : h x w β i = 0) (hij : R i j) : i = j := by
  classical
  let A0 := above β (β i)
  have hnot : i ∉ A0 := by simp [A0]
  have optA := (hg (β i) A0).1.mpr (above_menu hβ (β i))
  have opt_le := optA (insert i A0)
  have mono := host_resid_antitone hf (Finset.subset_insert i A0)
  have ws : (insert i A0).sum w = w i + A0.sum w := Finset.sum_insert hnot
  have xs : (insert i A0).sum x = x i + A0.sum x := Finset.sum_insert hnot
  dsimp [price, resid] at opt_le mono
  rw [ws, Nat.cast_add] at opt_le
  rw [xs, Nat.cast_add] at mono
  have hval : h x w β i = (x i : ℚ) + β i * (w i : ℚ) := rfl
  have price_eq : price f w (β i) (insert i A0) = price f w (β i) A0 := by
    dsimp [price]
    rw [ws, Nat.cast_add]
    linarith
  have hm : Menu β R (β i) (insert i A0) := (hg (β i) (insert i A0)).1.mp fun Y => by
    rw [price_eq]
    exact optA Y
  have hj : j ∈ insert i A0 := hm.2.2 i j hij (Finset.mem_insert_self i A0)
  rcases Finset.mem_insert.mp hj with rfl | hjA
  · rfl
  · exfalso
    have hlt : β i < β j := mem_above.mp hjA
    rw [hβ i j hij] at hlt
    exact lt_irrefl _ hlt

private theorem posClasses_eq (hRefl : ∀ i, R i i) (hR : ∀ i j s, R i j → R j s → R i s)
    (hnn : ∀ i, 0 ≤ h x w β i) :
    (Finset.univ.filter (fun i => 0 < h x w β i)).image (block R) =
      (blocks R).filter (fun B => 0 < mass x w β B) := by
  classical
  ext B
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, blocks]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    have him : i ∈ block R i := mem_block.mpr ⟨hRefl i, hRefl i⟩
    have hle : h x w β i ≤ (block R i).sum (h x w β) :=
      Finset.single_le_sum (fun j _ => hnn j) him
    exact hi.trans_le hle
  · rintro ⟨⟨i, rfl⟩, hpos⟩
    have hex : ∃ j ∈ block R i, 0 < h x w β j := by
      by_contra! hall
      have hle : (block R i).sum (h x w β) ≤ 0 := Finset.sum_nonpos hall
      exact not_lt_of_ge hle hpos
    obtain ⟨j, hj, hjpos⟩ := hex
    have hjb : block R j = block R i :=
      (block_eq_iff hRefl hR j i).mpr (mem_block.mp hj).symm
    exact ⟨j, hjpos, hjb⟩

private theorem card_posClasses (hRefl : ∀ i, R i i) (hR : ∀ i j s, R i j → R j s → R i s)
    (hnn : ∀ i, 0 ≤ h x w β i) :
    ((Finset.univ.filter (fun i => 0 < h x w β i)).image (block R)).card =
      Fintype.card (Positive x w β R) := by
  rw [posClasses_eq hRefl hR hnn]
  let S := (blocks R).filter (fun B => 0 < mass x w β B)
  have e : Positive x w β R ≃ S :=
    { toFun := fun C => ⟨C.val.val, Finset.mem_filter.mpr ⟨C.val.property, C.property⟩⟩
      invFun := fun B => ⟨⟨B.val, (Finset.mem_filter.mp B.property).1⟩,
        (Finset.mem_filter.mp B.property).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]

private theorem block_sum_inside_local (hRefl : ∀ i, R i i)
    (hR : ∀ i j s, R i j → R j s → R i s) (hβ : ∀ i j, R i j → β i = β j)
    (X : Word k) :
    mass x w β (inside β R X) =
      ∑ C : Block R, if need β R C ⊆ X then mass x w β C.val else 0 := by
  classical
  let S := inside β R X
  have partition :
      mass x w β S =
        ∑ C : Block R, (S.filter (fun i => classOf R i = C)).sum (h x w β) := by
    unfold mass
    exact (Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (classOf R i)) (h x w β)).symm
  rw [partition]
  apply Finset.sum_congr rfl
  intro C _
  have fiber (i : Fin k) : i ∈ S.filter (fun j => classOf R j = C) ↔
      i ∈ C.val ∧ need β R C ⊆ X := by
    rw [Finset.mem_filter, mem_inside_iff_need hRefl hR hβ, mem_class_iff hRefl hR]
    constructor
    · rintro ⟨hh, hh'⟩
      exact ⟨hh', hh' ▸ hh⟩
    · rintro ⟨hh, hh'⟩
      exact ⟨hh.symm ▸ hh', hh⟩
  by_cases hc : need β R C ⊆ X
  · have he : S.filter (fun j => classOf R j = C) = C.val := by
      ext i
      rw [fiber, and_iff_left hc]
    rw [he, if_pos hc]
    rfl
  · have he : S.filter (fun j => classOf R j = C) = ∅ := by
      ext i
      simp [fiber, hc]
    rw [he, if_neg hc, Finset.sum_empty]

private theorem block_sum_univ_local (hRefl : ∀ i, R i i)
    (hR : ∀ i j s, R i j → R j s → R i s) (hβ : ∀ i j, R i j → β i = β j) :
    mass x w β univ = ∑ C : Block R, mass x w β C.val := by
  have hi : inside β R univ = univ := by
    ext i
    simp
  simpa only [hi, Finset.subset_univ, if_true] using
    (block_sum_inside_local (x := x) (w := w) hRefl hR hβ univ)

private theorem forward_dir
    (hRefl : ∀ i, R i i) (hR : ∀ i j s, R i j → R j s → R i s)
    (hβ : ∀ i j, R i j → β i = β j)
    (hf : Host x l r f) (hg : Agrees c w β R f) :
    (∀ i, 0 ≤ h x w β i) ∧
    (∀ i, h x w β i = 0 → ∀ j, R i j → i = j) ∧
    (∀ i, ∃ m : ℕ, (m : ℚ) = (block R i).sum (h x w β)) ∧
    mass x w β Finset.univ ≤ (c : ℚ) ∧
    max ((Finset.univ.filter (fun i => 0 < h x w β i)).image (block R)).card
      (if mass x w β Finset.univ < (c : ℚ) then 1 else 0) ≤ l ∧
    k + (if mass x w β Finset.univ < (c : ℚ) then 1 else 0) ≤ r := by
  have hnn : ∀ i, 0 ≤ h x w β i := h_nonneg_of_host hf hg hβ
  have hzero : ∀ i, h x w β i = 0 → ∀ j, R i j → i = j := fun i h0 j hij =>
    h_zero_inj hf hg hβ h0 hij
  obtain ⟨hNat, ⟨embed⟩⟩ := block_data hf hg hRefl hR hβ
  have hcls : ∀ i, ∃ m : ℕ, (m : ℚ) = (block R i).sum (h x w β) := fun i =>
    hNat (classOf R i)
  obtain ⟨tu, htu⟩ := exists_univ_menu β R
  have hres := menu_resid (x := x) hg htu
  have hpins := host_pins_cost hf univ
  have hres_nonneg : 0 ≤ resid x f univ := by
    dsimp [resid]
    have : ((univ.sum x : ℕ) : ℚ) ≤ (f univ : ℚ) := by exact_mod_cast hpins
    linarith
  have hsum_le : mass x w β univ ≤ (c : ℚ) := by linarith
  have hpos_le : ((Finset.univ.filter (fun i => 0 < h x w β i)).image (block R)).card ≤ l := by
    rw [card_posClasses hRefl hR hnn]
    simpa using Fintype.card_le_of_injective embed embed.injective
  have hkr : k ≤ r := by
    obtain ⟨_, _, _, p, hp, _, _⟩ := hf
    simpa using Fintype.card_le_of_injective p hp
  have hextra : mass x w β univ < (c : ℚ) → 0 < l ∧ k < r := by
    intro hlt
    have hpos_res : 0 < resid x f univ := by linarith
    have hbase : 0 < f univ - univ.sum x := by
      have hcast : ((univ.sum x : ℕ) : ℚ) < (f univ : ℚ) := by
        dsimp [resid] at hpos_res
        linarith
      have hnat : univ.sum x < f univ := by exact_mod_cast hcast
      omega
    exact host_base_positive hf hbase
  refine ⟨hnn, hzero, hcls, hsum_le, ?_, ?_⟩
  · by_cases hlt : mass x w β univ < (c : ℚ)
    · have hl0 := (hextra hlt).1
      rw [if_pos hlt]
      exact max_le hpos_le hl0
    · rw [if_neg hlt]
      exact max_le hpos_le (Nat.zero_le l)
  · by_cases hlt : mass x w β univ < (c : ℚ)
    · have hkr' := (hextra hlt).2
      rw [if_pos hlt]
      omega
    · rw [if_neg hlt]
      omega

private theorem agrees_of_upper
    (hw : ∀ i, 0 < w i) (hR : ∀ i j s, R i j → R j s → R i s)
    (hβ : ∀ i j, R i j → β i = β j)
    (hnn : ∀ i, 0 ≤ h x w β i)
    (hzero : ∀ i, h x w β i = 0 → ∀ j, R i j → i = j)
    {g : Word k → ℕ} (hsame : ∀ X, (g X : ℚ) = upper c x w β R X) :
    Agrees c w β R g := by
  classical
  let term (t : ℚ) (X : Word k) (i : Fin k) : ℚ :=
    if i ∈ inside β R X then (w i : ℚ) * (t - β i - min 0 (t - β i))
    else if i ∈ X then h x w β i + (w i : ℚ) * (t - β i - min 0 (t - β i))
    else -((w i : ℚ) * min 0 (t - β i))
  have term_nonneg (t : ℚ) (X : Word k) (i : Fin k) : 0 ≤ term t X i := by
    dsimp [term]
    have hw_nonneg : (0 : ℚ) ≤ (w i : ℚ) := by exact_mod_cast (hw i).le
    by_cases hi1 : i ∈ inside β R X
    · rw [if_pos hi1]
      exact mul_nonneg hw_nonneg (sub_nonneg.mpr (min_le_right 0 _))
    · rw [if_neg hi1]
      by_cases hi2 : i ∈ X
      · rw [if_pos hi2]
        exact add_nonneg (hnn i) (mul_nonneg hw_nonneg (sub_nonneg.mpr (min_le_right 0 _)))
      · rw [if_neg hi2]
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hw_nonneg (min_le_left 0 _))
  have price_diff (t : ℚ) (X : Word k) :
      price g w t X - ((c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t - β i)) = ∑ i, term t X i := by
    dsimp [price]
    rw [hsame X, upper, mass]
    have hinside_sub : inside β R X ⊆ X := fun i hi => (mem_inside.mp hi).1
    have hsplit_X : X.sum (fun i => (x i : ℚ) + t * (w i : ℚ)) =
        (inside β R X).sum (fun i => (x i : ℚ) + t * (w i : ℚ)) +
        (X \ inside β R X).sum (fun i => (x i : ℚ) + t * (w i : ℚ)) := by
      rw [← Finset.sum_sdiff hinside_sub, add_comm]
    have hxsum : (X.sum x : ℕ) = (X.sum (fun i => (x i : ℚ)) : ℚ) := by
      push_cast; rfl
    have hwsum : t * ((X.sum w : ℕ) : ℚ) = X.sum (fun i => t * (w i : ℚ)) := by
      push_cast; rw [Finset.mul_sum]
    have lhs_eq : (c : ℚ) + (X.sum x : ℕ) - (inside β R X).sum (h x w β) + t * (X.sum w : ℕ) =
        (c : ℚ) + ((inside β R X).sum (fun i => (w i : ℚ) * (t - β i)) +
          (X \ inside β R X).sum (fun i => h x w β i + (w i : ℚ) * (t - β i))) := by
      have hadd : X.sum (fun i => (x i : ℚ)) + X.sum (fun i => t * (w i : ℚ)) =
          X.sum (fun i => (x i : ℚ) + t * (w i : ℚ)) := Finset.sum_add_distrib.symm
      rw [hxsum, hwsum]
      have h1 : (inside β R X).sum (fun i => (x i : ℚ) + t * (w i : ℚ)) - (inside β R X).sum (h x w β) =
          (inside β R X).sum (fun i => (w i : ℚ) * (t - β i)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [h]
        ring
      have h2 : (X \ inside β R X).sum (fun i => (x i : ℚ) + t * (w i : ℚ)) =
          (X \ inside β R X).sum (fun i => h x w β i + (w i : ℚ) * (t - β i)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [h]
        ring
      linarith
    have rhs_eq : ∑ i, term t X i =
        ((inside β R X).sum (fun i => (w i : ℚ) * (t - β i)) +
          (X \ inside β R X).sum (fun i => h x w β i + (w i : ℚ) * (t - β i))) -
        ∑ i, (w i : ℚ) * min 0 (t - β i) := by
      have s1 : (inside β R X).sum (fun i => (w i : ℚ) * (t - β i)) =
          ∑ i, if i ∈ inside β R X then (w i : ℚ) * (t - β i) else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have s2 : (X \ inside β R X).sum (fun i => h x w β i + (w i : ℚ) * (t - β i)) =
          ∑ i, if i ∈ X ∧ i ∉ inside β R X then h x w β i + (w i : ℚ) * (t - β i) else 0 := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp [Finset.mem_sdiff]
      rw [s1, s2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [term]
      by_cases hi1 : i ∈ inside β R X
      · simp [hi1]; ring
      · by_cases hi2 : i ∈ X
        · simp [hi1, hi2]; ring
        · simp [hi1, hi2]
    rw [lhs_eq, rhs_eq]
    ring
  have menu_zero (t : ℚ) (X : Word k) (hm : Menu β R t X) :
      price g w t X = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t - β i) := by
    have hsum_zero : ∑ i, term t X i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi_inside : i ∈ X → i ∈ inside β R X := by
        intro hi
        refine mem_inside.mpr ⟨hi, fun j hj => ?_⟩
        rcases hj with hj | hj
        · have hti : t ≤ β i := le_of_not_gt (fun h => hm.2.1 i h hi)
          exact hm.1 j (hti.trans_lt hj)
        · exact hm.2.2 i j hj hi
      dsimp [term]
      by_cases hi1 : i ∈ inside β R X
      · have hiX : i ∈ X := (mem_inside.mp hi1).1
        have hti : t ≤ β i := le_of_not_gt (fun h => hm.2.1 i h hiX)
        simp [hi1, min_eq_right (sub_nonpos.mpr hti)]
      · have hiX : i ∉ X := fun h => hi1 (hi_inside h)
        have hbt : β i ≤ t := le_of_not_gt (fun h => hiX (hm.1 i h))
        simp [hi1, hiX, min_eq_left (sub_nonneg.mpr hbt)]
    have hdiff := price_diff t X
    rw [hsum_zero] at hdiff
    linarith
  intro t X
  refine ⟨⟨?_, ?_⟩, menu_zero t X⟩
  · intro hopt
    have hle : price g w t X ≤ price g w t (above β t) := hopt (above β t)
    rw [menu_zero t (above β t) (above_menu hβ t)] at hle
    have hdiff := price_diff t X
    have hsum_nonpos : ∑ i, term t X i ≤ 0 := by linarith
    have hsum_nonneg : 0 ≤ ∑ i, term t X i := Finset.sum_nonneg fun i _ => term_nonneg t X i
    have hsum_zero : ∑ i, term t X i = 0 := le_antisymm hsum_nonpos hsum_nonneg
    have hterm_zero : ∀ i ∈ (Finset.univ : Finset (Fin k)), term t X i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => term_nonneg t X i).mp hsum_zero
    have hw_pos : ∀ i : Fin k, (0 : ℚ) < (w i : ℚ) := fun i => by exact_mod_cast hw i
    refine ⟨?_, ?_, ?_⟩
    · intro i hti
      by_contra hnot
      have ht0 := hterm_zero i (Finset.mem_univ i)
      have hi1 : i ∉ inside β R X := fun h => hnot (mem_inside.mp h).1
      dsimp [term] at ht0
      rw [if_neg hi1, if_neg hnot] at ht0
      have hmin_neg : min 0 (t - β i) < 0 := min_lt_iff.mpr (Or.inr (sub_neg.mpr hti))
      have hprod_neg : (w i : ℚ) * min 0 (t - β i) < 0 := mul_neg_of_pos_of_neg (hw_pos i) hmin_neg
      linarith
    · intro i hbi hiX
      have ht0 := hterm_zero i (Finset.mem_univ i)
      have hdiff_pos : 0 < t - β i - min 0 (t - β i) := by
        rw [min_eq_left (sub_nonneg.mpr hbi.le)]
        linarith
      have hprod_pos : 0 < (w i : ℚ) * (t - β i - min 0 (t - β i)) :=
        mul_pos (hw_pos i) hdiff_pos
      dsimp [term] at ht0
      by_cases hi1 : i ∈ inside β R X
      · rw [if_pos hi1] at ht0
        linarith
      · rw [if_neg hi1, if_pos hiX] at ht0
        have := hnn i
        linarith
    · intro i j hij hiX
      by_cases hi1 : i ∈ inside β R X
      · exact (mem_inside.mp hi1).2 j (Or.inr hij)
      · have ht0 := hterm_zero i (Finset.mem_univ i)
        dsimp [term] at ht0
        rw [if_neg hi1, if_pos hiX] at ht0
        have hsub_nonneg : 0 ≤ (w i : ℚ) * (t - β i - min 0 (t - β i)) :=
          mul_nonneg (hw_pos i).le (sub_nonneg.mpr (min_le_right 0 _))
        have h0 : h x w β i = 0 := by
          have := hnn i
          linarith
        rw [hzero i h0 j hij] at hiX
        exact hiX
  · intro hm Y
    rw [menu_zero t X hm]
    have hdiff := price_diff t Y
    have hsum_nonneg : 0 ≤ ∑ i, term t Y i := Finset.sum_nonneg fun i _ => term_nonneg t Y i
    linarith

private theorem backward_dir
    (hw : ∀ i, 0 < w i) (hRefl : ∀ i, R i i) (hR : ∀ i j s, R i j → R j s → R i s)
    (hβ : ∀ i j, R i j → β i = β j)
    (hnn : ∀ i, 0 ≤ h x w β i)
    (hzero : ∀ i, h x w β i = 0 → ∀ j, R i j → i = j)
    (hcls : ∀ i, ∃ m : ℕ, (m : ℚ) = (block R i).sum (h x w β))
    (hsum : mass x w β univ ≤ (c : ℚ))
    (hl : max ((Finset.univ.filter (fun i => 0 < h x w β i)).image (block R)).card
      (if mass x w β univ < (c : ℚ) then 1 else 0) ≤ l)
    (hr : k + (if mass x w β univ < (c : ℚ) then 1 else 0) ≤ r) :
    ∃ f : Word k → ℕ, Host x l r f ∧ Agrees c w β R f := by
  classical
  have hBlockNat : ∀ C : Block R, ∃ m : ℕ, (m : ℚ) = mass x w β C.val := by
    intro C
    obtain ⟨m, hm⟩ := hcls (rep C)
    refine ⟨m, ?_⟩
    rw [hm, rep_spec C]
    rfl
  choose measure hmeasure using hBlockNat
  let totalNat : ℕ := ∑ C : Block R, measure C
  have htotal : (totalNat : ℚ) = mass x w β univ := by
    rw [block_sum_univ_local hRefl hR hβ]
    simp only [totalNat, Nat.cast_sum, hmeasure]
  have hle_c : totalNat ≤ c := by
    have : (totalNat : ℚ) ≤ (c : ℚ) := htotal ▸ hsum
    exact_mod_cast this
  let base : ℕ := c - totalNat
  have hbase : (base : ℚ) = (c : ℚ) - mass x w β univ := by
    rw [← htotal]
    exact Nat.cast_sub hle_c
  let d := Fintype.card (Positive x w β R)
  have hd_eq : d = ((Finset.univ.filter (fun i => 0 < h x w β i)).image (block R)).card :=
    (card_posClasses hRefl hR hnn).symm
  have hdl : d ≤ l := hd_eq ▸ (le_trans (le_max_left _ _) hl)
  have hkr : k ≤ r := by
    by_cases hlt : mass x w β univ < (c : ℚ)
    · rw [if_pos hlt] at hr; omega
    · rw [if_neg hlt] at hr; omega
  have hpos_base : 0 < base → 0 < l ∧ k < r := by
    intro hb
    have hlt : mass x w β univ < (c : ℚ) := by
      have : (0 : ℚ) < (base : ℚ) := by exact_mod_cast hb
      linarith
    rw [if_pos hlt] at hl hr
    exact ⟨lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hl), by omega⟩
  let e := (Fintype.equivFin (Positive x w β R)).symm
  let place : Fin d ↪ Fin l := Fin.castLEEmb hdl
  let needs : Fin l → Word k := Function.extend place (fun j => need β R (e j).val) (fun _ => ∅)
  let weights : Fin l → ℕ := Function.extend place (fun j => measure (e j).val) (fun _ => 0)
  let g : Word k → ℕ := fun X => base + X.sum x + ∑ j : Fin l, if needs j ⊆ X then 0 else weights j
  have hpadded (X : Word k) :
      (∑ j : Fin l, if needs j ⊆ X then 0 else weights j) =
        ∑ j : Fin d, if need β R (e j).val ⊆ X then 0 else measure (e j).val := by
    have sIncluded : Finset.univ.map place ⊆ (Finset.univ : Finset (Fin l)) := Finset.subset_univ _
    have zero (j : Fin l) (_ : j ∈ Finset.univ) (no : j ∉ Finset.univ.map place) :
        (if needs j ⊆ X then 0 else weights j) = 0 := by
      have absent : ¬ ∃ i, place i = j := by simpa [Finset.mem_map] using no
      change (if needs j ⊆ X then 0 else Function.extend place (fun j => measure (e j).val) (fun _ => 0) j) = 0
      rw [Function.extend_apply' _ _ _ absent]
      simp
    rw [← Finset.sum_subset sIncluded zero, Finset.sum_map]
    simp [needs, weights, place.injective]
  have hsame (X : Word k) : (g X : ℚ) = upper c x w β R X := by
    dsimp [g]
    rw [Nat.cast_add, Nat.cast_add, hpadded X, hbase]
    let missing (C : Block R) : ℚ := if need β R C ⊆ X then 0 else mass x w β C.val
    have total : mass x w β univ =
        mass x w β (inside β R X) + ∑ C : Block R, missing C := by
      rw [block_sum_univ_local hRefl hR hβ, block_sum_inside_local hRefl hR hβ, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro C _
      by_cases hh : need β R C ⊆ X <;> simp [missing, hh]
    have allPos : (∑ C : Block R, missing C) = ∑ C : Positive x w β R, missing C.val := by
      let kept : Finset (Block R) := Finset.univ.filter (fun C => 0 < mass x w β C.val)
      have subSum : kept.sum missing = ∑ C : Positive x w β R, missing C.val :=
        Finset.sum_subtype (p := fun C : Block R => 0 < mass x w β C.val)
          (F := inferInstance) kept (by simp [kept]) missing
      rw [← subSum]
      symm
      apply Finset.sum_subset (Finset.subset_univ kept)
      intro C _ hC
      have npos : ¬ 0 < mass x w β C.val := by simpa [kept] using hC
      have nonneg : 0 ≤ mass x w β C.val := by
        rw [← hmeasure C]
        positivity
      have zero : mass x w β C.val = 0 := le_antisymm (le_of_not_gt npos) nonneg
      simp [missing, zero]
    have natural : ((∑ j : Fin d, if need β R (e j).val ⊆ X then 0 else measure (e j).val : ℕ) : ℚ) =
        ∑ C : Positive x w β R, missing C.val := by
      rw [Nat.cast_sum]
      calc
        _ = ∑ j : Fin d, missing (e j).val := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : need β R (e j).val ⊆ X <;> simp [missing, hj, hmeasure]
        _ = _ := Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [natural, ← allPos]
    unfold upper
    rw [total]
    ring
  let p : Fin k ↪ Fin r := Fin.castLEEmb hkr
  let q (hb : 0 < base) : Fin l := ⟨0, (hpos_base hb).1⟩
  let s (hb : 0 < base) : Fin r := ⟨k, (hpos_base hb).2⟩
  have hfresh (hb : 0 < base) (i : Fin k) : p i ≠ s hb := by
    intro heq
    have hval : (p i).val = (s hb).val := congrArg Fin.val heq
    change i.val = k at hval
    exact i.isLt.ne hval
  have hReal : Realize.Host x l r g := Realize.realize x p needs weights base q s hfresh
  change Host x l r g at hReal
  exact ⟨g, hReal, agrees_of_upper hw hR hβ hnn hzero hsame⟩

end PEqualNP.Outside.L_lib_2567.Proof

open PEqualNP.Outside.L_lib_2567.Proof in
theorem PEqualNP.Outside.L_lib_2567 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k c : ℕ) (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop),
  (∀ i, 0 < w i) → (∀ i, R i i) → (∀ i j s, R i j → R j s → R i s) →
  (∀ i j, R i j → β i = β j) →
  let S := Finset (Fin k)
  let h := fun i => (x i : ℚ) + β i*(w i : ℚ)
  let host := fun (nl nr : ℕ) (f : S → ℕ) =>
    ∃ (G : Finset (Fin nl × Fin nr)) (u : Fin nl → ℕ) (v : Fin nr → ℕ) (p : Fin k → Fin nr),
      Function.Injective p ∧ (∀ i, v (p i) = x i) ∧ ∀ X : S,
        let fits := fun (A : Finset (Fin nl)) (B : Finset (Fin nr)) =>
          (∀ e ∈ G, e.1 ∈ A ∨ e.2 ∈ B) ∧ (∀ i, p i ∈ B ↔ i ∈ X)
        (∃ A B, fits A B ∧ A.sum u + B.sum v = f X) ∧
          ∀ A B, fits A B → f X ≤ A.sum u + B.sum v
  let agrees := fun (f : S → ℕ) =>
    let price := fun (t : ℚ) (X : S) => (f X : ℚ) + t*((X.sum w : ℕ) : ℚ)
    let menu := fun (t : ℚ) (X : S) => (∀ i, t < β i → i ∈ X) ∧
      (∀ i, β i < t → i ∉ X) ∧ (∀ i j, R i j → i ∈ X → j ∈ X)
    ∀ t X, ((∀ Y, price t X ≤ price t Y) ↔ menu t X) ∧
      (menu t X → price t X = (c : ℚ) + ∑ i, (w i : ℚ)*min 0 (t-β i))
  let cls := fun i => Finset.univ.filter (fun j => R i j ∧ R j i)
  let posClasses := (Finset.univ.filter (fun i => 0 < h i)).image cls
  let extra : ℕ := if (∑ i, h i) < (c : ℚ) then 1 else 0
  ∀ l r : ℕ, (∃ f, host l r f ∧ agrees f) ↔
    (∀ i, 0 ≤ h i) ∧ (∀ i, h i = 0 → ∀ j, R i j → i = j) ∧
    (∀ i, ∃ mass : ℕ, (mass : ℚ) = (cls i).sum h) ∧ (∑ i, h i) ≤ (c : ℚ) ∧
    max posClasses.card extra ≤ l ∧ k+extra ≤ r) := by
  classical
  dsimp only
  intro k c x w β R hw hRefl hR hβ l r
  have result :
      (∃ f, Host x l r f ∧ Agrees c w β R f) ↔
      (∀ i, 0 ≤ h x w β i) ∧
      (∀ i, h x w β i = 0 → ∀ j, R i j → i = j) ∧
      (∀ i, ∃ m : ℕ, (m : ℚ) = (block R i).sum (h x w β)) ∧
      mass x w β Finset.univ ≤ (c : ℚ) ∧
      max ((Finset.univ.filter (fun i => 0 < h x w β i)).image (block R)).card
        (if mass x w β Finset.univ < (c : ℚ) then 1 else 0) ≤ l ∧
      k + (if mass x w β Finset.univ < (c : ℚ) then 1 else 0) ≤ r := by
    constructor
    · rintro ⟨f, hf, hg⟩
      exact forward_dir hRefl hR hβ hf hg
    · rintro ⟨hnn, hzero, hcls, hsum, hl, hr⟩
      exact backward_dir hw hRefl hR hβ hnn hzero hcls hsum hl hr
  unfold Host Fits Agrees Menu price mass h block at result
  convert result using 1 <;> congr! 12
