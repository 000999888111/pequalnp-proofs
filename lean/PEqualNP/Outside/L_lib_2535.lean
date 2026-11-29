import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.PGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Group
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2535_aux

abbrev Ports (S : Type) := Fin 2 → Equiv.Perm S

def Moves {S : Type} (w : Ports S) (x y : S) : Prop :=
  ∃ j, w j x = y ∨ w j y = x

def Connected {S : Type} (w : Ports S) : Prop :=
  ∀ x y, Relation.ReflTransGen (Moves w) x y

def Commutes {S : Type} (w : Ports S) (g : Equiv.Perm S) : Prop :=
  ∀ j x, g (w j x) = w j (g x)

def Symmetry {S : Type} (w : Ports S) : Subgroup (Equiv.Perm S) where
  carrier := {g | Commutes w g}
  one_mem' := by intro j x; rfl
  mul_mem' := by
    intro g h hg hh j x
    change g (h (w j x)) = w j (g (h x))
    rw [hh j x, hg j (h x)]
  inv_mem' := by
    intro g hg j x
    apply g.injective
    change g (g.symm (w j x)) = g (w j (g.symm x))
    rw [Equiv.apply_symm_apply, hg j (g.symm x), Equiv.apply_symm_apply]

lemma symmetry_agrees {S : Type} {w : Ports S} {g h : Equiv.Perm S}
    (hg : Commutes w g) (hh : Commutes w h) {r x : S}
    (track : Relation.ReflTransGen (Moves w) r x) (atRoot : g r = h r) : g x = h x := by
  induction track with
  | refl => exact atRoot
  | @tail y z _ step ih =>
    obtain ⟨j, step | step⟩ := step
    · rw [← step, hg j y, hh j y, ih]
    · apply (w j).injective
      rw [← hg j z, ← hh j z, step]
      exact ih

lemma symmetry_free {S : Type} {w : Ports S} (tr : Connected w) (root : S) :
    Function.Injective (fun a : Symmetry w => a.val root) := by
  intro a b same
  apply Subtype.ext
  ext x
  exact symmetry_agrees a.property b.property (tr root x) same

def orbitSetoid {G S : Type} [Group G] (act : G →* Equiv.Perm S) : Setoid S where
  r x y := ∃ a, act a x = y
  iseqv := by
    constructor
    · intro x
      exact ⟨1, by simp⟩
    · rintro x y ⟨a, ha⟩
      refine ⟨a⁻¹, ?_⟩
      rw [← ha, map_inv]
      exact (act a).symm_apply_apply x
    · rintro x y z ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨b*a, ?_⟩
      rw [map_mul, Equiv.Perm.mul_apply, ha, hb]

def Orbit {G S : Type} [Group G] (act : G →* Equiv.Perm S) :=
  Quotient (orbitSetoid act)

noncomputable def representative {G S : Type} [Group G] (act : G →* Equiv.Perm S)
    (q : Orbit act) : S := q.out

lemma representative_class {G S : Type} [Group G] (act : G →* Equiv.Perm S)
    (q : Orbit act) : Quotient.mk (orbitSetoid act) (representative act q) = q := Quotient.out_eq q

noncomputable def orbitImage {G S : Type} [Group G] (act : G →* Equiv.Perm S)
    (entry : G × Orbit act) : S := act entry.1 (representative act entry.2)

lemma orbitImage_class {G S : Type} [Group G] (act : G →* Equiv.Perm S)
    (entry : G × Orbit act) :
    Quotient.mk (orbitSetoid act) (orbitImage act entry) = entry.2 := by
  rw [← representative_class act entry.2]
  exact (Quotient.sound (s := orbitSetoid act) ⟨entry.1, rfl⟩).symm

theorem orbitImage_bijective {G S : Type} [Group G] (act : G →* Equiv.Perm S)
    (free : ∀ x, Function.Injective (fun a : G => act a x)) :
    Function.Bijective (orbitImage act) := by
  constructor
  · rintro ⟨a,p⟩ ⟨b,q⟩ same
    have pq : p=q := by
      exact (orbitImage_class act (a,p)).symm.trans
        ((congrArg (Quotient.mk (orbitSetoid act)) same).trans (orbitImage_class act (b,q)))
    subst q
    have ab : a=b := free (representative act p) same
    subst b
    rfl
  · intro x
    let q : Orbit act := Quotient.mk (orbitSetoid act) x
    have related := Quotient.exact (representative_class act q)
    obtain ⟨a, ha⟩ := related
    exact ⟨(a,q), ha⟩

noncomputable def orbitIso {G S : Type} [Group G] (act : G →* Equiv.Perm S)
    (free : ∀ x, Function.Injective (fun a : G => act a x)) :
    G × Orbit act ≃ S := Equiv.ofBijective (orbitImage act) (orbitImage_bijective act free)

lemma orbitIso_mul {G S : Type} [Group G] (act : G →* Equiv.Perm S)
    (free : ∀ x, Function.Injective (fun a : G => act a x))
    (b a : G) (q : Orbit act) :
    orbitIso act free (b*a,q) = act b (orbitIso act free (a,q)) := by
  change act (b*a) (representative act q) = act b (act a (representative act q))
  rw [map_mul, Equiv.Perm.mul_apply]

noncomputable instance orbitFintype {G S : Type} [Group G] [Finite S]
    (act : G →* Equiv.Perm S) : Fintype (Orbit act) := by
  letI : Finite (Orbit act) := Finite.of_surjective (Quotient.mk (orbitSetoid act)) Quotient.mk_surjective
  exact Fintype.ofFinite _

theorem freeActions_conjugate {G S : Type} [Group G] [Fintype G] [Fintype S]
    (actA actB : G →* Equiv.Perm S)
    (freeA : ∀ x, Function.Injective (fun g : G => actA g x))
    (freeB : ∀ x, Function.Injective (fun g : G => actB g x)) :
    ∃ glue : Equiv.Perm S, ∀ g x, actB g (glue x) = glue (actA g x) := by
  let ea := orbitIso actA freeA
  let eb := orbitIso actB freeB
  have cardProd : Fintype.card (G × Orbit actA) = Fintype.card (G × Orbit actB) :=
    (Fintype.card_congr ea).trans (Fintype.card_congr eb).symm
  simp only [Fintype.card_prod] at cardProd
  have sides := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := G)) cardProd
  let eqOrbit : Orbit actA ≃ Orbit actB := Fintype.equivOfCardEq sides
  let glue := ea.symm.trans (((Equiv.refl G).prodCongr eqOrbit).trans eb)
  refine ⟨glue, ?_⟩
  have pair (a : G) (q : Orbit actA) : glue (ea (a,q)) = eb (a,eqOrbit q) := by
    simp [glue, Equiv.prodCongr_apply]
  intro b x
  obtain ⟨⟨a,q⟩, rfl⟩ := ea.surjective x
  calc
    actB b (glue (ea (a,q))) = actB b (eb (a,eqOrbit q)) := by rw [pair]
    _ = eb (b*a,eqOrbit q) := (orbitIso_mul actB freeB b a (eqOrbit q)).symm
    _ = glue (ea (b*a,q)) := (pair (b*a) q).symm
    _ = glue (actA b (ea (a,q))) := congrArg glue (orbitIso_mul actA freeA b a q)

def Inclusion {S : Type} (w : Ports S) : Symmetry w →* Equiv.Perm S :=
  (Symmetry w).subtype

lemma inclusion_free {S : Type} {w : Ports S} (tr : Connected w) (x : S) :
    Function.Injective (fun a : Symmetry w => Inclusion w a x) :=
  symmetry_free tr x

theorem symmetry_card_dvd {S : Type} [Fintype S] {w : Ports S}
    (tr : Connected w) : Nat.card (Symmetry w) ∣ Nat.card S := by
  let act := Inclusion w
  let iso := orbitIso act (inclusion_free tr)
  use Nat.card (Orbit act)
  rw [← Nat.card_prod]
  exact (Nat.card_congr iso).symm

lemma chosen_conjugate {S : Type} {w z : Ports S} (glue : Equiv.Perm S)
    (valid : ∀ g : Equiv.Perm S, Commutes z g →
      ∃ a : Equiv.Perm S, Commutes w a ∧ ∀ x, g (glue x) = glue (a x))
    (g : Symmetry z) : Commutes w (glue⁻¹ * (g.val * glue)) := by
  obtain ⟨a, ha, pair⟩ := valid g.val g.property
  have same : glue⁻¹ * (g.val * glue) = a := by
    ext x
    change glue.symm (g.val (glue x)) = a x
    rw [pair x, Equiv.symm_apply_apply]
  exact same.symm ▸ ha

theorem embedding_iff_gluing {S : Type} [Fintype S] {w z : Ports S}
    (aConn : Connected w) (bConn : Connected z) :
    (∃ f : Symmetry z →* Symmetry w, Function.Injective f) ↔
      ∃ glue : Equiv.Perm S, ∀ g : Equiv.Perm S, Commutes z g →
        ∃ a : Equiv.Perm S, Commutes w a ∧ ∀ x, g (glue x) = glue (a x) := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let actA := (Inclusion w).comp f
    let actB := Inclusion z
    have freeA (x : S) : Function.Injective (fun g : Symmetry z => actA g x) :=
      (inclusion_free aConn x).comp hf
    obtain ⟨glue, law⟩ := freeActions_conjugate actA actB freeA (inclusion_free bConn)
    refine ⟨glue, fun g hg => ?_⟩
    let b : Symmetry z := ⟨g,hg⟩
    exact ⟨(f b).val, (f b).property, law b⟩
  · rintro ⟨glue, law⟩
    let f : Symmetry z →* Symmetry w := {
      toFun g := ⟨glue⁻¹ * (g.val * glue), chosen_conjugate glue law g⟩
      map_one' := by
        apply Subtype.ext
        change glue⁻¹ * (1 * glue) = 1
        simp
      map_mul' := by
        intro a b
        apply Subtype.ext
        change glue⁻¹ * ((a.val * b.val) * glue) =
          (glue⁻¹ * (a.val * glue)) * (glue⁻¹ * (b.val * glue))
        simp [mul_assoc]
    }
    refine ⟨f, ?_⟩
    intro a b same
    apply Subtype.ext
    exact mul_right_cancel (mul_left_cancel (congrArg Subtype.val same))

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

theorem centralInvolution {G : Type} [Group G] [Finite G] [Nontrivial G]
    (twoGroup : IsPGroup 2 G) :
    ∃ u : G, u ≠ 1 ∧ u*u = 1 ∧ ∀ a : G, a*u = u*a := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Nontrivial (Subgroup.center G) := twoGroup.center_nontrivial
  obtain ⟨c, hc⟩ := exists_ne (1 : Subgroup.center G)
  obtain ⟨power,hpower⟩ := (twoGroup.to_subgroup (Subgroup.center G)).exists_orderOf_eq_pow c
  cases power with
  | zero =>
    apply False.elim
    exact hc (orderOf_eq_one_iff.mp (by simpa using hpower))
  | succ k =>
    let u := c ^ (2^k)
    have square : u*u = 1 := by
      rw [← pow_two, show u = c ^ (2^k) from rfl, ← pow_mul, ← pow_succ, ← hpower,
        pow_orderOf_eq_one]
    have notTrivial : u ≠ 1 := by
      intro e
      have divisor : orderOf c ∣ 2^k := orderOf_dvd_iff_pow_eq_one.mpr e
      rw [hpower, pow_succ] at divisor
      have upper := Nat.le_of_dvd (by positivity : 0 < (2:Nat)^k) divisor
      have positive : 0 < (2:Nat)^k := by positivity
      omega
    refine ⟨u.val, fun eq => notTrivial (Subtype.ext eq), ?_, ?_⟩
    · exact congrArg Subtype.val square
    · intro a
      exact (Subgroup.mem_center_iff.mp u.property) a

def Admissible {G : Type} [Group G] (H : Subgroup G) (a : G) : Prop :=
  a ∉ H ∧ a*a ∈ H ∧ ∀ x : G, x*a*x⁻¹*a⁻¹ ∈ H

theorem admissible_exists {G : Type} [Group G] [Finite G] (twoGroup : IsPGroup 2 G)
    (H : Subgroup G) [H.Normal] (proper : H ≠ ⊤) :
    ∃ a, Admissible H a := by
  classical
  let q := QuotientGroup.mk' H
  have find : ∃ g : G, g ∉ H := by
    by_contra! all
    exact proper ((Subgroup.eq_top_iff' (H := H)).mpr all)
  obtain ⟨g,hg⟩ := find
  have quotientNontrivial : q g ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff (N := H) g).mp h)
  letI : Nontrivial (G ⧸ H) := ⟨⟨q g, 1, quotientNontrivial⟩⟩
  obtain ⟨u,hu,square,central⟩ := centralInvolution (twoGroup.to_quotient H)
  obtain ⟨a,ha⟩ := Quotient.mk_surjective u
  change q a = u at ha
  refine ⟨a, ⟨fun mem => hu (ha ▸ (QuotientGroup.eq_one_iff (N := H) a).mpr mem), ?_, ?_⟩⟩
  · apply (QuotientGroup.eq_one_iff (a*a)).mp
    change q (a*a) = 1
    simpa only [map_mul, ha] using square
  · intro x
    apply (QuotientGroup.eq_one_iff (x*a*x⁻¹*a⁻¹)).mp
    change q (x*a*x⁻¹*a⁻¹) = 1
    simp only [map_mul, map_inv, ha]
    rw [central (q x)]
    simp [mul_assoc]

def twoElementGroup {G : Type} [Group G] (a : G) (square : a*a=1) : Subgroup G where
  carrier := {x | x=1 ∨ x=a}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    change x=1 ∨ x=a at hx
    change y=1 ∨ y=a at hy
    change x*y=1 ∨ x*y=a
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [square]
  inv_mem' := by
    intro x hx
    change x=1 ∨ x=a at hx
    change x⁻¹=1 ∨ x⁻¹=a
    rcases hx with h | h
    · rw [h, inv_one]
      exact Or.inl rfl
    · rw [h]
      right
      calc
        a⁻¹ = a⁻¹*(a*a) := by rw [square, mul_one]
        _ = a := by rw [← mul_assoc, inv_mul_cancel, one_mul]

theorem twoElementGroup_normal {G : Type} [Group G] (a : G)
    (square : a*a=1) (central : ∀ x, x*a=a*x) : (twoElementGroup a square).Normal where
  conj_mem := by
    intro x hx y
    change x=1 ∨ x=a at hx
    change y*x*y⁻¹=1 ∨ y*x*y⁻¹=a
    rcases hx with rfl | rfl
    · simp
    · rw [central y]
      simp [mul_assoc]

lemma admissible_square {G : Type} [Group G] {H : Subgroup G} [H.Normal] {a : G}
    (valid : Admissible H a) : QuotientGroup.mk' H a * QuotientGroup.mk' H a = 1 := by
  rw [← map_mul]
  exact (QuotientGroup.eq_one_iff (a*a)).mpr valid.2.1

lemma admissible_central {G : Type} [Group G] {H : Subgroup G} [H.Normal] {a : G}
    (valid : Admissible H a) (x : G ⧸ H) :
    x * QuotientGroup.mk' H a = QuotientGroup.mk' H a * x := by
  obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
  let q := QuotientGroup.mk' H
  change q g * q a = q a * q g
  have identity := (QuotientGroup.eq_one_iff (g*a*g⁻¹*a⁻¹)).mpr (valid.2.2 g)
  change q (g*a*g⁻¹*a⁻¹) = 1 at identity
  simp only [map_mul, map_inv] at identity
  have conjugate : q g * q a * (q g)⁻¹ = q a := by
    have h := congrArg (fun u : G ⧸ H => u * q a) identity
    simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul] using h
  have h := congrArg (fun u : G ⧸ H => u * q g) conjugate
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h

def Extend {G : Type} [Group G] (H : Subgroup G) [H.Normal] (a : G)
    (valid : Admissible H a) : Subgroup G :=
  (twoElementGroup (QuotientGroup.mk' H a) (admissible_square valid)).comap (QuotientGroup.mk' H)

theorem extend_normal {G : Type} [Group G] {H : Subgroup G} [H.Normal] {a : G}
    (valid : Admissible H a) : (Extend H a valid).Normal :=
  (twoElementGroup_normal _ _ (admissible_central valid)).comap (QuotientGroup.mk' H)

theorem mem_extend {G : Type} [Group G] {H : Subgroup G} [H.Normal] {a : G}
    (valid : Admissible H a) (x : G) :
    x ∈ Extend H a valid ↔ x ∈ H ∨ a⁻¹*x ∈ H := by
  let q := QuotientGroup.mk' H
  change (q x=1 ∨ q x=q a) ↔ (x∈H ∨ a⁻¹*x∈H)
  rw [← QuotientGroup.eq_one_iff x, ← QuotientGroup.eq_one_iff (a⁻¹*x)]
  change (q x=1 ∨ q x=q a) ↔ (q x=1 ∨ q (a⁻¹*x)=1)
  rw [map_mul, map_inv]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · rw [h]
      exact Or.inr (inv_mul_cancel _)
  · rintro (h | h)
    · exact Or.inl h
    · right
      have left := congrArg (fun u : G ⧸ H => q a * u) h
      simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_one] using left

def doubleCoset {G : Type} [Group G] {H : Subgroup G} [H.Normal] {a : G}
    (valid : Admissible H a) : H ⊕ H → Extend H a valid
  | Sum.inl x => ⟨x.val, (mem_extend valid x.val).mpr (Or.inl x.property)⟩
  | Sum.inr x => ⟨a*x.val, (mem_extend valid _).mpr (Or.inr (by simpa [mul_assoc] using x.property))⟩

lemma doubleCoset_bijective {G : Type} [Group G] {H : Subgroup G} [H.Normal] {a : G}
    (valid : Admissible H a) : Function.Bijective (doubleCoset valid) := by
  have separate (x y : H) (same : x.val = a*y.val) : False := by
    apply valid.1
    have mem : x.val * y.val⁻¹ ∈ H := H.mul_mem x.property (H.inv_mem y.property)
    rw [same, mul_assoc, mul_inv_cancel, mul_one] at mem
    exact mem
  constructor
  · intro p q eq
    cases p with
    | inl x =>
      cases q with
      | inl y =>
        have vals : x.val = y.val := congrArg (fun v : Extend H a valid => v.val) eq
        exact congrArg Sum.inl (Subtype.ext vals)
      | inr y => exact (separate x y (congrArg Subtype.val eq)).elim
    | inr x =>
      cases q with
      | inl y => exact (separate y x (congrArg Subtype.val eq).symm).elim
      | inr y =>
        exact congrArg Sum.inr (Subtype.ext (mul_left_cancel (congrArg Subtype.val eq)))
  · intro x
    rcases (mem_extend valid x.val).mp x.property with hx | hx
    · exact ⟨Sum.inl ⟨x.val,hx⟩, Subtype.ext rfl⟩
    · refine ⟨Sum.inr ⟨a⁻¹*x.val,hx⟩, Subtype.ext ?_⟩
      change a*(a⁻¹*x.val) = x.val
      simp [← mul_assoc]

theorem extend_card {G : Type} [Group G] [Finite G] {H : Subgroup G} [H.Normal] {a : G}
    (valid : Admissible H a) : Nat.card (Extend H a valid) = 2 * Nat.card H := by
  let eq := Equiv.ofBijective _ (doubleCoset_bijective valid)
  have card := Nat.card_congr eq
  simpa [Nat.card_sum, two_mul] using card.symm

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

structure Stage (G : Type) [Group G] where
  grp : Subgroup G
  normal : grp.Normal

def Smallest {G : Type} [Group G] {n : ℕ} (label : G → Fin n)
    (s : Stage G) (a : G) : Prop :=
  Admissible s.grp a ∧ ∀ b, Admissible s.grp b → label a ≤ label b

lemma smallest_exists {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (hG : IsPGroup 2 G) (s : Stage G) (proper : s.grp ≠ ⊤) :
    ∃ a, Smallest label s a := by
  classical
  letI : s.grp.Normal := s.normal
  obtain ⟨a,ha⟩ := admissible_exists hG s.grp proper
  let options := Finset.univ.filter (Admissible s.grp)
  have nonempty : options.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  obtain ⟨b,hb,best⟩ := options.exists_min_image label nonempty
  refine ⟨b, (Finset.mem_filter.mp hb).2, fun c hc => ?_⟩
  exact best c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)

lemma smallest_unique {G : Type} [Group G] {n : ℕ} {label : G → Fin n}
    (inj : Function.Injective label) {s : Stage G} {a b : G}
    (ha : Smallest label s a) (hb : Smallest label s b) : a=b :=
  inj (le_antisymm (ha.2 b hb.1) (hb.2 a ha.1))

noncomputable def chosen {G : Type} [Group G] {n : ℕ}
    (label : G → Fin n) (s : Stage G) : G := by
  classical
  exact if valid : ∃ a, Smallest label s a then Classical.choose valid else 1

lemma chosen_smallest {G : Type} [Group G] {n : ℕ} {label : G → Fin n}
    {s : Stage G} (existsSmall : ∃ a, Smallest label s a) :
    Smallest label s (chosen label s) := by
  classical
  simpa only [chosen, dif_pos existsSmall] using Classical.choose_spec existsSmall

lemma chosen_top {G : Type} [Group G] {n : ℕ} {label : G → Fin n}
    {s : Stage G} (top : s.grp = ⊤) : chosen label s = 1 := by
  classical
  have none : ¬ ∃ a, Smallest label s a := by
    rintro ⟨a,ha⟩
    exact ha.1.1 (by simp [top])
  simp only [chosen, dif_neg none]

noncomputable def advance {G : Type} [Group G] {n : ℕ}
    (label : G → Fin n) (s : Stage G) : Stage G := by
  classical
  letI : s.grp.Normal := s.normal
  exact if valid : Admissible s.grp (chosen label s) then
    ⟨Extend s.grp (chosen label s) valid, extend_normal valid⟩ else s

lemma advance_covers {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (hG : IsPGroup 2 G) (s : Stage G) (x : G) :
    x ∈ (advance label s).grp ↔ x ∈ s.grp ∨ (chosen label s)⁻¹*x ∈ s.grp := by
  classical
  letI : s.grp.Normal := s.normal
  by_cases top : s.grp = ⊤
  · have trivialChoice : chosen label s = 1 := chosen_top top
    have inval : ¬ Admissible s.grp (chosen label s) := fun h => h.1 (by simp [top])
    have unchanged : advance label s = s := by simp only [advance, dif_neg inval]
    rw [unchanged, trivialChoice, inv_one, one_mul, or_self]
  · have valid := (chosen_smallest (smallest_exists label hG s top)).1
    simpa only [advance, dif_pos valid] using mem_extend valid x

lemma advance_top {G : Type} [Group G] {n : ℕ} {label : G → Fin n}
    {s : Stage G} (top : s.grp = ⊤) : advance label s = s := by
  classical
  have inval : ¬ Admissible s.grp (chosen label s) := fun h => h.1 (by simp [top])
  simp only [advance, dif_neg inval]

lemma advance_card {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (hG : IsPGroup 2 G) (s : Stage G) (proper : s.grp ≠ ⊤) :
    Nat.card (advance label s).grp = 2 * Nat.card s.grp := by
  classical
  letI : s.grp.Normal := s.normal
  have valid := (chosen_smallest (smallest_exists label hG s proper)).1
  simpa only [advance, dif_pos valid] using extend_card valid

noncomputable def stages {G : Type} [Group G] {n : ℕ} (label : G → Fin n) : ℕ → Stage G
  | 0 => ⟨⊥,inferInstance⟩
  | i+1 => advance label (stages label i)

lemma stages_card_or_top {G : Type} [Group G] [Fintype G] {n : ℕ}
    (label : G → Fin n) (hG : IsPGroup 2 G) (i : ℕ) :
    (stages label i).grp = ⊤ ∨ Nat.card (stages label i).grp = 2^i := by
  induction i with
  | zero => exact Or.inr (by simp [stages])
  | succ i ih =>
    change (advance label (stages label i)).grp = ⊤ ∨
      Nat.card (advance label (stages label i)).grp = 2^(i+1)
    by_cases top : (stages label i).grp = ⊤
    · exact Or.inl (by rw [advance_top top, top])
    · right
      rw [advance_card label hG _ top, ih.resolve_left top, pow_succ, Nat.mul_comm]

theorem stages_cover {G : Type} [Group G] [Fintype G] {n : ℕ}
    (label : G → Fin n) (hG : IsPGroup 2 G) (t : ℕ) (bound : Nat.card G ≤ 2^t) :
    (stages label t).grp = ⊤ := by
  rcases stages_card_or_top label hG t with top | sz
  · exact top
  · apply Subgroup.eq_top_of_le_card
    simpa only [sz] using bound

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

def earlier {k : ℕ} (bits : Fin (k+1) → Bool) : Fin k → Bool :=
  fun j => bits j.castSucc

lemma earlier_snoc {k : ℕ} (bits : Fin k → Bool) (last : Bool) :
    earlier (Fin.snoc bits last) = bits := by
  funext j
  exact Fin.snoc_castSucc (α := fun _ : Fin (k+1) => Bool) last bits j

def formValid {G : Type} [Group G] {n : ℕ} (label : G → Fin n) :
    (k : ℕ) → (Fin k → Bool) → Prop
  | 0, _ => True
  | k+1, bits => formValid label k (earlier bits) ∧
      ((stages label k).grp = ⊤ → bits (Fin.last k) = false)

noncomputable def formVal {G : Type} [Group G] {n : ℕ} (label : G → Fin n) :
    (k : ℕ) → (Fin k → Bool) → G
  | 0, _ => 1
  | k+1, bits =>
      let rest := formVal label k (earlier bits)
      bif bits (Fin.last k) then chosen label (stages label k) * rest else rest

lemma form_mem {G : Type} [Group G] [Fintype G] {n : ℕ}
    (label : G → Fin n) (hG : IsPGroup 2 G) (k : ℕ) (bits : Fin k → Bool) :
    formVal label k bits ∈ (stages label k).grp := by
  induction k with
  | zero => simp [formVal, stages]
  | succ k ih =>
    change formVal label (k+1) bits ∈ (advance label (stages label k)).grp
    rw [advance_covers label hG]
    have previous := ih (earlier bits)
    cases h : bits (Fin.last k)
    · exact Or.inl (by simpa [formVal,h] using previous)
    · apply Or.inr
      simpa [formVal,h,mul_assoc] using previous

lemma chosen_escapes {G : Type} [Group G] [Fintype G] {n : ℕ}
    (label : G → Fin n) (hG : IsPGroup 2 G) (s : Stage G) (proper : s.grp ≠ ⊤)
    {x y : G} (xm : x ∈ s.grp) (ym : y ∈ s.grp) :
    chosen label s * x ≠ y := by
  intro eq
  have admissible := (chosen_smallest (smallest_exists label hG s proper)).1
  apply admissible.1
  have product := s.grp.mul_mem ym (s.grp.inv_mem xm)
  simpa [← eq, mul_assoc] using product

theorem form_eq {G : Type} [Group G] [Fintype G] {n : ℕ}
    (label : G → Fin n) (hG : IsPGroup 2 G) (k : ℕ)
    (a b : Fin k → Bool) (ha : formValid label k a) (hb : formValid label k b)
    (same : formVal label k a = formVal label k b) : a=b := by
  induction k with
  | zero => exact Subsingleton.elim a b
  | succ k ih =>
    have va : formValid label k (earlier a) := ha.1
    have vb : formValid label k (earlier b) := hb.1
    have final : a (Fin.last k) = b (Fin.last k) := by
      by_cases top : (stages label k).grp = ⊤
      · exact (ha.2 top).trans (hb.2 top).symm
      · have xa := form_mem label hG k (earlier a)
        have xb := form_mem label hG k (earlier b)
        cases ea : a (Fin.last k) <;> cases eb : b (Fin.last k) <;> try rfl
        · exact (chosen_escapes label hG _ top xb xa (by simpa [formVal,ea,eb] using same.symm)).elim
        · exact (chosen_escapes label hG _ top xa xb (by simpa [formVal,ea,eb] using same)).elim
    have head : formVal label k (earlier a) = formVal label k (earlier b) := by
      cases ba : a (Fin.last k) with
      | false => simpa [formVal,ba,← final] using same
      | true =>
        apply mul_left_cancel (a := chosen label (stages label k))
        simpa [formVal,ba,← final] using same
    have headEq := ih (earlier a) (earlier b) va vb head
    funext j
    exact Fin.lastCases final (fun i => congrFun headEq i) j

theorem form_surj {G : Type} [Group G] [Fintype G] {n : ℕ}
    (label : G → Fin n) (hG : IsPGroup 2 G) (k : ℕ) (a : G)
    (ha : a ∈ (stages label k).grp) :
    ∃ bits : Fin k → Bool, formValid label k bits ∧ formVal label k bits = a := by
  classical
  induction k generalizing a with
  | zero =>
    have eq : a=1 := ha
    exact ⟨Fin.elim0, trivial, eq.symm⟩
  | succ k ih =>
    change a ∈ (advance label (stages label k)).grp at ha
    rw [advance_covers label hG] at ha
    by_cases contained : a ∈ (stages label k).grp
    · obtain ⟨bits, valid, eval⟩ := ih a contained
      refine ⟨Fin.snoc bits false, ?_, ?_⟩
      · simpa [formValid, earlier_snoc] using valid
      · simpa [formVal, earlier_snoc] using eval
    · have rightSide := ha.resolve_left contained
      obtain ⟨bits, valid, eval⟩ := ih _ rightSide
      refine ⟨Fin.snoc bits true, ?_, ?_⟩
      · refine ⟨by simpa only [earlier_snoc] using valid, ?_⟩
        intro top
        exact (contained (by simp [top])).elim
      · simp [formVal, earlier_snoc, eval, ← mul_assoc]

noncomputable def formIso {G : Type} [Group G] [Fintype G] {n : ℕ}
    (label : G → Fin n) (hG : IsPGroup 2 G) (t : ℕ) (size : Nat.card G ≤ 2^t) :
    {bits : Fin t → Bool // formValid label t bits} ≃ G :=
  Equiv.ofBijective (fun v => formVal label t v.val) (by
    constructor
    · intro a b eq
      exact Subtype.ext (form_eq label hG t a.val b.val a.property b.property eq)
    · intro x
      have inside : x ∈ (stages label t).grp := by rw [stages_cover label hG t size]; exact Subgroup.mem_top x
      obtain ⟨d,hd,eq⟩ := form_surj label hG t x inside
      exact ⟨⟨d,hd⟩,eq⟩)

def FinProduct {G : Type} [Group G] :
    (k : ℕ) → (Fin k → G) → (Fin k → Bool) → G
  | 0, _, _ => 1
  | k+1, generators, bits =>
    let rest := FinProduct k (fun i => generators i.castSucc) (earlier bits)
    bif bits (Fin.last k) then generators (Fin.last k) * rest else rest

lemma FinProduct_map {G H : Type} [Group G] [Group H] (f : G →* H)
    (k : ℕ) (generators : Fin k → G) (bits : Fin k → Bool) :
    f (FinProduct k generators bits) = FinProduct k (f ∘ generators) bits := by
  induction k with
  | zero => simp [FinProduct]
  | succ k ih =>
    cases h : bits (Fin.last k) <;>
      simp [FinProduct, h, map_mul, ih, Function.comp_def]

noncomputable def wordGens {G : Type} [Group G] {n : ℕ}
    (label : G → Fin n) {k : ℕ} (i : Fin k) : G := chosen label (stages label i.val)

lemma formVal_word {G : Type} [Group G] {n : ℕ} (label : G → Fin n) (k : ℕ) (bits : Fin k → Bool) :
    formVal label k bits = FinProduct k (wordGens label) bits := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have earlierGen : (fun i : Fin k => (wordGens label : Fin (k+1) → G) i.castSucc)
        = (wordGens label : Fin k → G) := rfl
    cases h : bits (Fin.last k)
    · simpa only [formVal, FinProduct, h, Bool.cond_false, earlierGen] using ih (earlier bits)
    · simp only [formVal, FinProduct, h, Bool.cond_true, earlierGen, ih]
      rfl

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

abbrev ShortCode (t : ℕ) := Fin t → Bool
abbrev Assignment (t : ℕ) := Fin t → ShortCode t

structure Presentation (G : Type) [Group G] (t : ℕ) where
  allowed : ShortCode t → Prop
  decode : {w // allowed w} ≃ G
  active : Fin t → Prop
  basis : Fin t → G
  expansion : ∀ w : {w // allowed w}, decode w = FinProduct t basis w.val
  inactive : ∀ j, ¬ active j → basis j = 1

noncomputable def canonicalPresentation {G : Type} [Group G] [Fintype G] {n : ℕ}
    (label : G → Fin n) (hG : IsPGroup 2 G) (t : ℕ) (size : Nat.card G ≤ 2^t) :
    Presentation G t where
  allowed := formValid label t
  decode := formIso label hG t size
  active j := (stages label j.val).grp ≠ ⊤
  basis := wordGens label
  expansion w := formVal_word label t w.val
  inactive _ h := chosen_top (not_not.mp h)

namespace Presentation

variable {G H : Type} [Group G] [Group H] {t : ℕ}

noncomputable def encode (p : Presentation G t) (g : G) : ShortCode t := (p.decode.symm g).val

lemma encode_allowed (p : Presentation G t) (g : G) : p.allowed (p.encode g) :=
  (p.decode.symm g).property

noncomputable def read (p : Presentation G t) (w : ShortCode t) : G := by
  classical
  exact if h : p.allowed w then p.decode ⟨w,h⟩ else 1

lemma read_encode (p : Presentation G t) (g : G) : p.read (p.encode g) = g := by
  classical
  rw [read, dif_pos (p.encode_allowed g)]
  exact p.decode.apply_symm_apply g

lemma encode_read (p : Presentation G t) (w : ShortCode t) (h : p.allowed w) :
    p.encode (p.read w) = w := by
  classical
  rw [read, dif_pos h, encode, Equiv.symm_apply_apply]

noncomputable def certificate (p : Presentation G t) (q : Presentation H t) (f : G →* H) :
    Assignment t := by
  classical
  exact fun i => if p.active i then q.encode (f (p.basis i)) else fun _ => false

noncomputable def images (p : Presentation G t) (q : Presentation H t) (c : Assignment t) :
    Fin t → H := by
  classical
  exact fun i => if p.active i then q.read (c i) else 1

noncomputable def proposed (p : Presentation G t) (q : Presentation H t) (c : Assignment t)
    (g : G) : H :=
  FinProduct t (p.images q c) (p.decode.symm g).val

def Good (p : Presentation G t) (q : Presentation H t) (c : Assignment t) : Prop :=
  (∀ i, (p.active i → q.allowed (c i)) ∧ (¬ p.active i → c i = fun _ => false)) ∧
  (∀ i, p.proposed q c (p.basis i) = p.images q c i) ∧
  Function.Injective (p.proposed q c) ∧
  ∀ x y, p.proposed q c (x*y) = p.proposed q c x * p.proposed q c y

lemma images_certificate (p : Presentation G t) (q : Presentation H t) (f : G →* H) :
    p.images q (p.certificate q f) = f ∘ p.basis := by
  classical
  funext i
  by_cases h : p.active i
  · simp [images, certificate, h, q.read_encode]
  · simp [images, h, p.inactive i h]

lemma proposed_certificate (p : Presentation G t) (q : Presentation H t) (f : G →* H) :
    p.proposed q (p.certificate q f) = f := by
  funext g
  change FinProduct t (p.images q (p.certificate q f)) (p.decode.symm g).val = f g
  rw [images_certificate, ← FinProduct_map, ← p.expansion, Equiv.apply_symm_apply]

lemma good_certificate (p : Presentation G t) (q : Presentation H t) (f : G →* H)
    (inj : Function.Injective f) : p.Good q (p.certificate q f) := by
  classical
  unfold Good
  rw [proposed_certificate, images_certificate]
  refine ⟨?_, fun _ => rfl, inj, map_mul f⟩
  intro i
  constructor
  · intro h
    simpa only [certificate, if_pos h] using q.encode_allowed (f (p.basis i))
  · intro h
    simp only [certificate, if_neg h]

noncomputable def recovered (p : Presentation G t) (q : Presentation H t)
    (c : Assignment t) (good : p.Good q c) : G →* H :=
  MonoidHom.mk' (p.proposed q c) good.2.2.2

lemma certificate_recovered (p : Presentation G t) (q : Presentation H t)
    (c : Assignment t) (good : p.Good q c) : p.certificate q (p.recovered q c good) = c := by
  classical
  funext i
  by_cases trueBranch : p.active i
  · have reads := good.2.1 i
    have allowed := (good.1 i).1 trueBranch
    have eq := q.encode_read (c i) allowed
    rw [certificate, if_pos trueBranch]
    change q.encode (p.proposed q c (p.basis i)) = c i
    rw [reads, images, if_pos trueBranch]
    exact eq
  · rw [certificate, if_neg trueBranch]
    exact ((good.1 i).2 trueBranch).symm

noncomputable def certificateEquiv (p : Presentation G t) (q : Presentation H t) :
    {f : G →* H // Function.Injective f} ≃ {c : Assignment t // p.Good q c} where
  toFun f := ⟨p.certificate q f.val, p.good_certificate q f.val f.property⟩
  invFun c := ⟨p.recovered q c.val c.property, c.property.2.2.1⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    exact congrFun (p.proposed_certificate q f.val) x
  right_inv c := Subtype.ext (p.certificate_recovered q c.val c.property)

end Presentation

def flattenCertificate (t : ℕ) : Assignment t ≃ (Fin (t*t) → Bool) where
  toFun c k := let p := finProdFinEquiv.symm k; c p.1 p.2
  invFun c i j := c (finProdFinEquiv (i,j))
  left_inv c := by funext i j; simp
  right_inv c := by
    funext k
    let e : Fin t × Fin t ≃ Fin (t*t) := finProdFinEquiv
    let p := e.symm k
    change c (e (p.1,p.2)) = c k
    have eta : (p.1,p.2) = p := rfl
    rw [eta]
    exact congrArg c (e.apply_symm_apply k)

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev BitFn (n : Nat) := (Fin n → Bool) → Bool

structure Bank (n : Nat) where
  gates : List Gate
  basis : FanInTwo ⟨gates,0⟩
  back : ReadsBack n ⟨gates,0⟩

namespace Bank
variable {n : Nat}

def val (B : Bank n) (i : Nat) (x : Fin n → Bool) : Bool :=
  ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).getD i false

def dep (B : Bank n) (i : Nat) : Nat := (⟨B.gates,i⟩ : Circuit).depth n

def Has (B : Bank n) (d : Nat) (f : BitFn n) : Prop :=
  ∃ i < n + B.gates.length, B.dep i ≤ d ∧ ∀ x, B.val i x = f x

def Ext (B D : Bank n) : Prop := ∀ {d f}, B.Has d f → D.Has d f

def Grow (B : Bank n) (cost : Nat) (p : Bank n → Prop) : Prop :=
  ∃ D, B.Ext D ∧ D.gates.length ≤ B.gates.length + cost ∧ p D

def empty (n : Nat) : Bank n := ⟨[],by simp [FanInTwo],by simp [ReadsBack]⟩

lemma input (i : Fin n) : (empty n).Has 0 (fun x => x i) := by
  refine ⟨i,i.isLt,?_,?_⟩
  · simp [dep,empty,Circuit.depth,Circuit.depths,List.getD_eq_getElem?_getD,i.isLt]
  · intro x
    simp [val,empty,Circuit.wires,List.getD_eq_getElem?_getD,i.isLt]

lemma Has.raise {B : Bank n} {a b f} (h : B.Has a f) (le : a≤b) : B.Has b f := by
  obtain ⟨i,h,d,e⟩:=h
  exact ⟨i,h,d.trans le,e⟩

lemma Grow.pure (B : Bank n) {p : Bank n → Prop} (h : p B) : B.Grow 0 p :=
  ⟨B,fun h => h,by omega,h⟩

lemma Grow.weaken {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (hab : a ≤ b) (hpq : ∀ D, p D → q D) : B.Grow b q := by
  obtain ⟨D,e,c,t⟩ := h
  exact ⟨D,e,by omega,hpq D t⟩

lemma Grow.bind {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (f : ∀ D, B.Ext D → p D → D.Grow b q) : B.Grow (a+b) q := by
  obtain ⟨D,e,c,t⟩ := h
  obtain ⟨E,e',c',t'⟩ := f D e t
  exact ⟨E,fun h => e' (e h),by omega,t'⟩

private lemma wireLen (gs : List Gate) (x : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires x).length = x.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires,List.foldl_append] at ih ⊢
    omega

private lemma depthLen (gs : List Gate) (n : Nat) :
    ((⟨gs,0⟩ : Circuit).depths n).length = n+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.depths]
  | append_singleton gs g ih =>
    simp [Circuit.depths,List.foldl_append] at ih ⊢
    omega

private lemma gate (B : Bank n) (g : Gate) (d : Nat)
    (ok : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (back : ∀ i ∈ g.inputs, i < n+B.gates.length)
    (bound : (g.inputs.map B.dep).foldr max 0 ≤ d) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => g.op.eval (g.inputs.map fun i => B.val i x))) := by
  let D : Bank n :=
    { gates := B.gates ++ [g]
      basis := by
        intro g' h
        change g' ∈ B.gates ++ [g] at h
        rcases List.mem_append.mp h with h|h
        · exact B.basis g' h
        · simpa using (show g' = g from List.mem_singleton.mp h) ▸ ok
      back := by
        intro j hj w hw
        change j < (B.gates ++ [g]).length at hj
        change w ∈ ((B.gates ++ [g]).getD j _).inputs at hw
        by_cases h : j < B.gates.length
        · rw [List.getD_append _ _ _ _ h] at hw
          exact B.back j h w hw
        · have he : j = B.gates.length := by simp at hj; omega
          subst j
          simp at hw
          exact back w hw }
  have hv (x : Fin n → Bool) :
      ((⟨D.gates,0⟩ : Circuit).wires (List.ofFn x)) =
        ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)) ++
        [g.op.eval (g.inputs.map fun i => B.val i x)] := by
    simp [D,val,Circuit.wires,List.foldl_append]
  have hd : ((⟨D.gates,0⟩ : Circuit).depths n) =
      ((⟨B.gates,0⟩ : Circuit).depths n) ++ [(g.inputs.map B.dep).foldr max 0+1] := by
    simp [D,Circuit.depths,List.foldl_append]
    rfl
  have hl (x : Fin n → Bool) :
      ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).length = n+B.gates.length := by
    simp [wireLen]
  have dh := depthLen B.gates n
  have depthAt (C : Bank n) (i : Nat) : C.dep i = ((⟨C.gates,0⟩ : Circuit).depths n).getD i 0 := rfl
  refine ⟨D,?_,by simp [D],n+B.gates.length,by simp [D],?_,?_⟩
  · intro dz f hf
    obtain ⟨i,hi,dd,he⟩ := hf
    refine ⟨i,by simp [D]; omega,?_,?_⟩
    · rwa [depthAt,hd,List.getD_append _ _ _ _ (by omega)]
    · intro x
      unfold val
      rw [hv,List.getD_append _ _ _ _ (by rw [hl]; exact hi)]
      exact he x
  · rw [depthAt,hd,←dh]
    simpa [List.getD_eq_getElem?_getD] using Nat.succ_le_succ bound
  · intro x
    unfold val
    rw [hv,← hl x]
    simp [val,List.getD_eq_getElem?_getD]

lemma const (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Has 1 (fun _ => b)) := by
  cases b with
  | false => simpa [GateOp.eval] using B.gate ⟨.or,[]⟩ 0 (by simp) (by simp) (by simp)
  | true => simpa [GateOp.eval] using B.gate ⟨.and,[]⟩ 0 (by simp) (by simp) (by simp)

lemma meet {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x && g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.and,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma join {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x || g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.or,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma collectList {α : Type} (B : Bank n) (l : List α) (cost : Nat) (P : α → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow cost (P i)) :
    B.Grow (l.length*cost) (fun D => ∀ i ∈ l, P i D) := by
  induction l with
  | nil => simpa using (Grow.pure B (p:=fun D => ∀ i ∈ ([] : List α), P i D) (by simp))
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost) (q:=fun E => ∀ i ∈ a::l, P i E) (by
      intro D e haveL
      obtain ⟨E,e',c',ha⟩ := emit D e a (by simp)
      refine ⟨E,e',c',?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact ha
      · exact mono e' i (haveL i h))
    simpa [Nat.succ_mul] using out

lemma collectFin (B : Bank n) (m cost : Nat) (P : Fin m → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (m*cost) (fun D => ∀ i, P i D) := by
  simpa using B.collectList (List.finRange m) cost P mono (fun D e i _ => emit D e i)


lemma neg {B : Bank n} {d} {f : BitFn n} (hf : B.Has d f) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => !f x)) := by
  obtain ⟨i,hi,di,he⟩ := hf
  simpa [GateOp.eval,he] using B.gate ⟨.not,[i]⟩ d (by simp) (by simp [hi]) (by simp [di])

def Wire (B : Bank n) (f : BitFn n) : Prop := ∃ d, B.Has d f

lemma Wire.extend {B D : Bank n} {f : BitFn n} (h : B.Wire f) (ext : B.Ext D) : D.Wire f := by
  obtain ⟨d,h⟩ := h
  exact ⟨d,ext h⟩

lemma growConstant (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Wire (fun _ => b)) :=
  (B.const b).weaken le_rfl (fun _ h => ⟨_,h⟩)

lemma growNot {B : Bank n} {f : BitFn n} (h : B.Wire f) : B.Grow 1 (fun D => D.Wire (fun x => !f x)) := by
  obtain ⟨d, h⟩ := h
  exact (neg h).weaken le_rfl (fun _ h => ⟨_,h⟩)

lemma growAnd {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x && g x)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact (meet (ha.raise (Nat.le_max_left a b)) (hb.raise (Nat.le_max_right a b))).weaken le_rfl
    (fun _ h => ⟨_,h⟩)

lemma growOr {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x || g x)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact (join (ha.raise (Nat.le_max_left a b)) (hb.raise (Nat.le_max_right a b))).weaken le_rfl
    (fun _ h => ⟨_,h⟩)

lemma growAny {B : Bank n} (items : List (BitFn n))
    (provided : ∀ f ∈ items, B.Wire f) :
    B.Grow (items.length + 1) (fun D => D.Wire (fun x => items.any (fun f => f x))) := by
  induction items with
  | nil => simpa using B.growConstant false
  | cons f fs ih =>
    have tail := ih (fun g hg => provided g (List.mem_cons_of_mem _ hg))
    have next := tail.bind (q := fun D => D.Wire (fun x => (f :: fs).any (fun g => g x)))
      (fun D ext law => by simpa using growOr ((provided f (by simp)).extend ext) law)
    simpa [List.length_cons, Nat.add_assoc] using next

lemma growAll {B : Bank n} (items : List (BitFn n))
    (provided : ∀ f ∈ items, B.Wire f) :
    B.Grow (items.length + 1) (fun D => D.Wire (fun x => items.all (fun f => f x))) := by
  induction items with
  | nil => simpa using B.growConstant true
  | cons f fs ih =>
    have tail := ih (fun g hg => provided g (List.mem_cons_of_mem _ hg))
    have next := tail.bind (q := fun D => D.Wire (fun x => (f :: fs).all (fun g => g x)))
      (fun D ext law => by simpa using growAnd ((provided f (by simp)).extend ext) law)
    simpa [List.length_cons, Nat.add_assoc] using next

end Bank
end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

inductive Formula (A : Type)
  | atom (a : A)
  | fixed (value : Bool)
  | neg (inner : Formula A)
  | meet (left right : Formula A)
  | join (left right : Formula A)

namespace Formula

variable {A : Type}

def value (input : A → Bool) : Formula A → Bool
  | atom a => input a
  | fixed b => b
  | neg f => !(f.value input)
  | meet a b => a.value input && b.value input
  | join a b => a.value input || b.value input

def cost : Formula A → ℕ
  | atom _ => 0
  | fixed _ => 1
  | neg f => f.cost + 1
  | meet a b => a.cost + b.cost + 1
  | join a b => a.cost + b.cost + 1

def all (terms : List (Formula A)) : Formula A := terms.foldr meet (fixed true)
def any (terms : List (Formula A)) : Formula A := terms.foldr join (fixed false)

lemma all_value (input : A → Bool) (terms : List (Formula A)) :
    (all terms).value input = terms.all (value input) := by
  induction terms <;> simp_all [Formula.all, Formula.value]

lemma any_value (input : A → Bool) (terms : List (Formula A)) :
    (any terms).value input = terms.any (value input) := by
  induction terms <;> simp_all [Formula.any, Formula.value]

lemma all_cost (terms : List (Formula A)) (bound : ℕ)
    (small : ∀ f ∈ terms, f.cost ≤ bound) :
    (all terms).cost ≤ terms.length*(bound+1)+1 := by
  induction terms with
  | nil => simp [all, cost]
  | cons f fs ih =>
    have hf := small f (by simp)
    have hs := ih (fun g hg => small g (List.mem_cons_of_mem _ hg))
    simp only [all, List.foldr_cons, cost, List.length_cons]
    change f.cost + (all fs).cost + 1 ≤ (fs.length+1)*(bound+1)+1
    rw [Nat.add_mul]
    omega

lemma any_cost (terms : List (Formula A)) (bound : ℕ)
    (small : ∀ f ∈ terms, f.cost ≤ bound) :
    (any terms).cost ≤ terms.length*(bound+1)+1 := by
  induction terms with
  | nil => simp [any, cost]
  | cons f fs ih =>
    have hf := small f (by simp)
    have hs := ih (fun g hg => small g (List.mem_cons_of_mem _ hg))
    simp only [any, List.foldr_cons, cost, List.length_cons]
    change f.cost + (any fs).cost + 1 ≤ (fs.length+1)*(bound+1)+1
    rw [Nat.add_mul]
    omega

lemma realize {n : ℕ} (B : Bank n) (input : A → BitFn n)
    (available : ∀ a, B.Wire (input a)) (f : Formula A) :
    B.Grow f.cost (fun D => D.Wire (fun x => f.value (fun a => input a x))) := by
  induction f generalizing B with
  | atom a => exact Bank.Grow.pure _ (available a)
  | fixed b => exact B.growConstant b
  | neg f ih =>
    exact (ih B available).bind (fun _ _ stem => Bank.growNot stem)
  | meet l r il ir =>
    change B.Grow (l.cost + r.cost + 1) (fun D =>
      D.Wire (fun x => l.value (fun a => input a x) && r.value (fun a => input a x)))
    rw [Nat.add_assoc]
    have stepLeft := il B available
    refine stepLeft.bind ?_
    intro D first left
    have stepRight := ir D (fun a => (available a).extend first)
    exact stepRight.bind (fun _ ext right => Bank.growAnd (left.extend ext) right)
  | join l r il ir =>
    change B.Grow (l.cost + r.cost + 1) (fun D =>
      D.Wire (fun x => l.value (fun a => input a x) || r.value (fun a => input a x)))
    rw [Nat.add_assoc]
    have stepLeft := il B available
    refine stepLeft.bind ?_
    intro D first left
    have stepRight := ir D (fun a => (available a).extend first)
    exact stepRight.bind (fun _ ext right => Bank.growOr (left.extend ext) right)

lemma realizeMany {n : ℕ} {T : Type} [Fintype T]
    (B : Bank n) (input : A → BitFn n) (available : ∀ a, B.Wire (input a))
    (plan : T → Formula A) (bound : ℕ) (small : ∀ t, (plan t).cost ≤ bound) :
    B.Grow (Fintype.card T * bound) (fun D =>
      ∀ t, D.Wire (fun x => (plan t).value (fun a => input a x))) := by
  classical
  let e := Fintype.equivFin T
  refine (B.collectFin (Fintype.card T) bound
    (fun i D => D.Wire (fun x => (plan (e.symm i)).value (fun a => input a x)))
    (fun ext _ h => h.extend ext) ?_).weaken le_rfl ?_
  · intro D ext i
    exact (realize D input (fun a => (available a).extend ext) (plan (e.symm i))).weaken
      (small _) (fun _ h => h)
  · intro D wires t
    simpa only [Equiv.symm_apply_apply] using wires (e t)

def run {n : ℕ} (start : A → BitFn n) (plan : ℕ → A → Formula A) :
    ℕ → A → BitFn n
  | 0 => start
  | s+1 => fun a x => (plan s a).value (fun b => run start plan s b x)

lemma realizeRun {n : ℕ} [Fintype A] (B : Bank n) (start : A → BitFn n)
    (available : ∀ a, B.Wire (start a)) (plan : ℕ → A → Formula A)
    (k bound : ℕ) (small : ∀ i < k, ∀ j, (plan i j).cost ≤ bound) :
    B.Grow (k * (Fintype.card A * bound)) (fun D =>
      ∀ a, D.Wire (run start plan k a)) := by
  induction k with
  | zero => simpa only [Nat.zero_mul] using Bank.Grow.pure B available
  | succ k ih =>
    have prior := ih (fun i hi j => small i (Nat.lt_succ_of_lt hi) j)
    have step := prior.bind (q := fun E => ∀ a, E.Wire (run start plan (k+1) a)) (fun D _ here => by
      exact realizeMany D (run start plan k) here (plan k) bound (small k (Nat.lt_succ_self k)))
    simpa only [Nat.succ_mul] using step

end Formula

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux.ActionTable

namespace Reach

variable {A : Type*}

def squares (r : A → A → Prop) : ℕ → A → A → Prop
  | 0, x, y => r x y
  | k + 1, x, y => ∃ z, squares r k x z ∧ squares r k z y

theorem squares_sound (r : A → A → Prop) (k : ℕ) {x y : A} (h : squares r k x y) :
    Relation.ReflTransGen r x y := by
  induction k generalizing x y with
  | zero => exact .single h
  | succ k ih =>
    obtain ⟨z, left, right⟩ := h
    exact (ih left).trans (ih right)

private theorem walk_square {r : A → A → Prop} (ref : ∀ x, r x x)
    {G : SimpleGraph A} (adj : ∀ ⦃x y⦄, G.Adj x y → r x y)
    (k : ℕ) {x y : A} (p : G.Walk x y) (len : p.length ≤ 2 ^ k) :
    squares r k x y := by
  induction k generalizing x y with
  | zero =>
    cases p with
    | nil => exact ref _
    | cons h p =>
      cases p with
      | nil => exact adj h
      | cons h' q => simp at len
  | succ k ih =>
    have length : p.length ≤ 2 ^ k + 2 ^ k := by
      simpa [pow_succ, Nat.mul_two] using len
    refine ⟨p.getVert (2 ^ k), ih (p.take (2 ^ k)) ?_, ih (p.drop (2 ^ k)) ?_⟩
    · rw [SimpleGraph.Walk.take_length]
      exact inf_le_left
    · rw [SimpleGraph.Walk.drop_length]
      omega

theorem squares_iff [Fintype A] (r : A → A → Prop) (ref : ∀ x, r x x) (sym : ∀ ⦃x y⦄, r x y → r y x)
    {k : ℕ} (bound : Fintype.card A ≤ 2 ^ k) (x y : A) :
    squares r k x y ↔ Relation.ReflTransGen r x y := by
  constructor
  · exact squares_sound r k
  · intro h
    let G : SimpleGraph A := {
      Adj := fun a b => r a b ∧ a ≠ b
      symm := ⟨fun _ _ e => ⟨sym e.1, e.2.symm⟩⟩
      loopless := ⟨fun _ e => e.2 rfl⟩ }
    have path : G.Reachable x y := by
      classical
      induction h with
      | refl => exact SimpleGraph.Reachable.rfl
      | @tail z w _ step ih =>
        by_cases e : z = w
        · exact e ▸ ih
        · have edge : G.Adj z w := ⟨step, e⟩
          exact ih.trans edge.reachable
    obtain ⟨walk⟩ := path
    classical
    have short := walk.bypass_isPath.length_lt_natCard
    rw [Nat.card_eq_fintype_card] at short
    exact walk_square ref (by intro a b e; exact e.1) k walk.bypass (short.le.trans bound)

end Reach

namespace Budgets

def H (n : ℕ) : ℕ := Nat.log2 (n+1)+1

theorem lt_power (n : ℕ) : n < 2 ^ H n := by
  unfold H
  rw [Nat.log2_eq_log_two]
  exact (Nat.lt_succ_self n).trans (Nat.lt_pow_succ_log_self (by decide) (n+1))

theorem finiteLog (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    Nat.log2 (n^r)+1 ≤ r*H n := by
  rw [Nat.log2_eq_log_two, ← Nat.lt_iff_add_one_le]
  apply Nat.log_lt_of_lt_pow (Nat.ne_of_gt (pow_pos hn _))
  rw [Nat.mul_comm r, pow_mul]
  exact Nat.pow_lt_pow_left (lt_power n) (Nat.ne_of_gt hr)

theorem pairs (n : ℕ) : n*n ≤ 2^(2*H n) := by
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (lt_power n).le (lt_power n).le

theorem size (n : ℕ) :
    2+8*n^3+14*n^4+(2*H n)*(6*n^6)+6*n^4+n^3 ≤ 100*(n+1)^7 := by
  have small : H n ≤ n+1 := by
    unfold H
    rw [Nat.log2_eq_log_two]
    exact Nat.log_lt_self 2 (Nat.succ_ne_zero _)
  calc
    _ ≤ 2+8*n^3+14*n^4+(2*(n+1))*(6*n^6)+6*n^4+n^3 := by gcongr
    _ ≤ _ := by
      ring_nf
      omega

theorem depth (n : ℕ) :
    ((1+H n+3)+(2*H n)*(2*H n+1)+1+3*H n)+1 ≤ 32*(H n)^2 := by
  have pos : 1 ≤ H n := Nat.succ_pos _
  have sq : H n ≤ H n ^ 2 := by
    rw [pow_two]
    simpa only [one_mul] using Nat.mul_le_mul_right (H n) pos
  ring_nf
  omega

end Budgets

namespace Proof2534

abbrev S (n : ℕ) := Fin n
abbrev Perms (n : ℕ) := Fin 2 → Equiv.Perm (S n)
abbrev Pair (n : ℕ) := S n × S n

def Transition {n} (w : Perms n) (x y : S n) :=
  ∃ j, w j x=y ∨ w j y=x

def Transitive {n} (w : Perms n) :=
  ∀ x y, Relation.ReflTransGen (Transition w) x y

def Commutes {n} (w : Perms n) (g : Equiv.Perm (S n)) :=
  ∀ j x, g (w j x)=w j (g x)

def PairStep {n} (w : Perms n) (x y : Pair n) :=
  ∃ j, (w j x.1=y.1 ∧ w j x.2=y.2) ∨ (w j y.1=x.1 ∧ w j y.2=x.2)

def PairBase {n} (w : Perms n) (x y : Pair n) := x=y ∨ PairStep w x y

abbrev Orbit {n} (w : Perms n) := Relation.ReflTransGen (PairBase w)

def Functional {n} (w : Perms n) (root y : S n) :=
  ∀ u v v', Orbit w (root,y) (u,v) → Orbit w (root,y) (u,v') → v=v'

theorem pairBase_symmetric {n} (w : Perms n) : ∀ x y, PairBase w x y → PairBase w y x := by
  rintro x y (h|⟨j,h|h⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨j,Or.inr h⟩
  · exact Or.inr ⟨j,Or.inl h⟩

theorem pairBase_refl {n} (w : Perms n) : ∀ x, PairBase w x x :=
  fun _ => Or.inl rfl

theorem lift_first {n} {w : Perms n} {a b : S n} (h : Relation.ReflTransGen (Transition w) a b)
    (y : S n) : ∃ v, Orbit w (a,y) (b,v) := by
  induction h with
  | refl => exact ⟨y,.refl⟩
  | @tail b c h e ih =>
    obtain ⟨v,p⟩ := ih
    rcases e with ⟨j,e|e⟩
    · exact ⟨w j v,p.tail (Or.inr ⟨j,Or.inl ⟨e,rfl⟩⟩)⟩
    · exact ⟨(w j).symm v,p.tail (Or.inr ⟨j,Or.inr ⟨e,(w j).apply_symm_apply v⟩⟩)⟩

theorem orbit_swap {n} {w : Perms n} {a b : Pair n} (h : Orbit w a b) :
    Orbit w a.swap b.swap := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    apply ih.tail
    rcases e with h|⟨j,h|h⟩
    · exact Or.inl (congrArg Prod.swap h)
    · exact Or.inr ⟨j,Or.inl ⟨h.2,h.1⟩⟩
    · exact Or.inr ⟨j,Or.inr ⟨h.2,h.1⟩⟩

theorem lift_second {n} {w : Perms n} {a b : S n} (h : Relation.ReflTransGen (Transition w) a b)
    (x : S n) : ∃ u, Orbit w (x,a) (u,b) := by
  obtain ⟨u,h⟩ := lift_first h x
  exact ⟨u,orbit_swap h⟩

theorem tracks {n} {w : Perms n} {g : Equiv.Perm (S n)} (comm : Commutes w g)
    {root y : S n} (start : g root=y) {p : Pair n} (h : Orbit w (root,y) p) : g p.1=p.2 := by
  induction h with
  | refl => exact start
  | @tail a b _ e ih =>
    rcases e with h|⟨j,h|h⟩
    · rwa [←h]
    · rw [←h.1,comm,ih,h.2]
    · apply (w j).injective
      rw [←comm,h.1,ih,h.2]

theorem orbit_automorphism {n} {w : Perms n} (tr : Transitive w) (root y u v : S n) :
    (Orbit w (root,y) (u,v) ∧ Functional w root y) ↔
      ∃ g : Equiv.Perm (S n), Commutes w g ∧ g root=y ∧ g u=v := by
  classical
  constructor
  · rintro ⟨atUV,unique⟩
    let f (a : S n) : S n := Classical.choose (lift_first (tr root a) y)
    have hf (a : S n) : Orbit w (root,y) (a,f a) := Classical.choose_spec (lift_first (tr root a) y)
    have surj : Function.Surjective f := by
      intro b
      obtain ⟨a,ha⟩ := lift_second (tr y b) root
      exact ⟨a,unique a (f a) b (hf a) ha⟩
    let g : Equiv.Perm (S n) := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj,surj⟩
    refine ⟨g,?_,unique root (f root) y (hf root) .refl,unique u (f u) v (hf u) atUV⟩
    intro j a
    exact unique (w j a) (f (w j a)) (w j (f a)) (hf (w j a))
      ((hf a).tail (Or.inr ⟨j,Or.inl ⟨rfl,rfl⟩⟩))
  · rintro ⟨g,comm,hr,hv⟩
    refine ⟨?_,fun a b c p q => (tracks comm hr p).symm.trans (tracks comm hr q)⟩
    obtain ⟨v',r⟩ := lift_first (tr root u) y
    have h : v'=v := (tracks comm hr r).symm.trans hv
    simpa only [h] using r

end Proof2534

namespace Proof2534
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev BitFn (n : Nat) := (Fin n → Bool) → Bool

structure Bank (n : Nat) where
  gates : List Gate
  mono : Monotone2 ⟨gates,0⟩
  back : ReadsBack n ⟨gates,0⟩

namespace Bank
variable {n : Nat}

def val (B : Bank n) (i : Nat) (x : Fin n → Bool) : Bool :=
  ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).getD i false

def dep (B : Bank n) (i : Nat) : Nat := (⟨B.gates,i⟩ : Circuit).depth n

def Has (B : Bank n) (d : Nat) (f : BitFn n) : Prop :=
  ∃ i < n + B.gates.length, B.dep i ≤ d ∧ ∀ x, B.val i x = f x

def Ext (B D : Bank n) : Prop := ∀ {d f}, B.Has d f → D.Has d f

def Grow (B : Bank n) (cost : Nat) (p : Bank n → Prop) : Prop :=
  ∃ D, B.Ext D ∧ D.gates.length ≤ B.gates.length + cost ∧ p D

def empty (n : Nat) : Bank n := ⟨[],by simp [Monotone2],by simp [ReadsBack]⟩

lemma input (i : Fin n) : (empty n).Has 0 (fun x => x i) := by
  refine ⟨i,i.isLt,?_,?_⟩
  · simp [dep,empty,Circuit.depth,Circuit.depths,List.getD_eq_getElem?_getD,i.isLt]
  · intro x
    simp [val,empty,Circuit.wires,List.getD_eq_getElem?_getD,i.isLt]

lemma Has.raise {B : Bank n} {a b f} (h : B.Has a f) (le : a≤b) : B.Has b f := by
  obtain ⟨i,h,d,e⟩:=h
  exact ⟨i,h,d.trans le,e⟩

lemma Grow.pure (B : Bank n) {p : Bank n → Prop} (h : p B) : B.Grow 0 p :=
  ⟨B,fun h => h,by omega,h⟩

lemma Grow.weaken {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (hab : a ≤ b) (hpq : ∀ D, p D → q D) : B.Grow b q := by
  obtain ⟨D,e,c,t⟩ := h
  exact ⟨D,e,by omega,hpq D t⟩

lemma Grow.bind {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (f : ∀ D, B.Ext D → p D → D.Grow b q) : B.Grow (a+b) q := by
  obtain ⟨D,e,c,t⟩ := h
  obtain ⟨E,e',c',t'⟩ := f D e t
  exact ⟨E,fun h => e' (e h),by omega,t'⟩

private lemma wireLen (gs : List Gate) (x : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires x).length = x.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires,List.foldl_append] at ih ⊢
    omega

private lemma depthLen (gs : List Gate) (n : Nat) :
    ((⟨gs,0⟩ : Circuit).depths n).length = n+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.depths]
  | append_singleton gs g ih =>
    simp [Circuit.depths,List.foldl_append] at ih ⊢
    omega

private lemma gate (B : Bank n) (g : Gate) (d : Nat)
    (ok : g.op ∈ ({GateOp.and, .or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (back : ∀ i ∈ g.inputs, i < n+B.gates.length)
    (bound : (g.inputs.map B.dep).foldr max 0 ≤ d) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => g.op.eval (g.inputs.map fun i => B.val i x))) := by
  let D : Bank n :=
    { gates := B.gates ++ [g]
      mono := by
        intro g' h
        change g' ∈ B.gates ++ [g] at h
        rcases List.mem_append.mp h with h|h
        · exact B.mono g' h
        · simpa using (show g' = g from List.mem_singleton.mp h) ▸ ok
      back := by
        intro j hj w hw
        change j < (B.gates ++ [g]).length at hj
        change w ∈ ((B.gates ++ [g]).getD j _).inputs at hw
        by_cases h : j < B.gates.length
        · rw [List.getD_append _ _ _ _ h] at hw
          exact B.back j h w hw
        · have he : j = B.gates.length := by simp at hj; omega
          subst j
          simp at hw
          exact back w hw }
  have hv (x : Fin n → Bool) :
      ((⟨D.gates,0⟩ : Circuit).wires (List.ofFn x)) =
        ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)) ++
        [g.op.eval (g.inputs.map fun i => B.val i x)] := by
    simp [D,val,Circuit.wires,List.foldl_append]
  have hd : ((⟨D.gates,0⟩ : Circuit).depths n) =
      ((⟨B.gates,0⟩ : Circuit).depths n) ++ [(g.inputs.map B.dep).foldr max 0+1] := by
    simp [D,Circuit.depths,List.foldl_append]
    rfl
  have hl (x : Fin n → Bool) :
      ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).length = n+B.gates.length := by
    simp [wireLen]
  have dh := depthLen B.gates n
  have depthAt (C : Bank n) (i : Nat) : C.dep i = ((⟨C.gates,0⟩ : Circuit).depths n).getD i 0 := rfl
  refine ⟨D,?_,by simp [D],n+B.gates.length,by simp [D],?_,?_⟩
  · intro dz f hf
    obtain ⟨i,hi,dd,he⟩ := hf
    refine ⟨i,by simp [D]; omega,?_,?_⟩
    · rwa [depthAt,hd,List.getD_append _ _ _ _ (by omega)]
    · intro x
      unfold val
      rw [hv,List.getD_append _ _ _ _ (by rw [hl]; exact hi)]
      exact he x
  · rw [depthAt,hd,←dh]
    simpa [List.getD_eq_getElem?_getD] using Nat.succ_le_succ bound
  · intro x
    unfold val
    rw [hv,← hl x]
    simp [val,List.getD_eq_getElem?_getD]

lemma const (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Has 1 (fun _ => b)) := by
  cases b with
  | false => simpa [GateOp.eval] using B.gate ⟨.or,[]⟩ 0 (by simp) (by simp) (by simp)
  | true => simpa [GateOp.eval] using B.gate ⟨.and,[]⟩ 0 (by simp) (by simp) (by simp)

lemma meet {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x && g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.and,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma join {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x || g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.or,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma collectList {α : Type} (B : Bank n) (l : List α) (cost : Nat) (P : α → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow cost (P i)) :
    B.Grow (l.length*cost) (fun D => ∀ i ∈ l, P i D) := by
  induction l with
  | nil => simpa using (Grow.pure B (p:=fun D => ∀ i ∈ ([] : List α), P i D) (by simp))
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost) (q:=fun E => ∀ i ∈ a::l, P i E) (by
      intro D e haveL
      obtain ⟨E,e',c',ha⟩ := emit D e a (by simp)
      refine ⟨E,e',c',?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact ha
      · exact mono e' i (haveL i h))
    simpa [Nat.succ_mul] using out

lemma collectFin (B : Bank n) (m cost : Nat) (P : Fin m → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (m*cost) (fun D => ∀ i, P i D) := by
  simpa using B.collectList (List.finRange m) cost P mono (fun D e i _ => emit D e i)

end Bank
end Proof2534

namespace Proof2534

abbrev Dual (I : ℕ) := BitFn I × BitFn I

def dConst {I} (b : Bool) : Dual I := (fun _ => b,fun _ => !b)
def dFlip {I} (a : Dual I) : Dual I := (a.2,a.1)
def dAnd {I} (a b : Dual I) : Dual I :=
  (fun x => a.1 x && b.1 x, fun x => a.2 x || b.2 x)
def dOr {I} (a b : Dual I) : Dual I :=
  (fun x => a.1 x || b.1 x, fun x => a.2 x && b.2 x)

noncomputable def dAny {I} {α : Type} (f : α → Dual I) : Dual I := by
  classical
  exact (fun x => decide (∃ i, (f i).1 x=true),fun x => decide (∀ i, (f i).2 x=true))

def Holds {I} (x : Fin I → Bool) (a : Dual I) (P : Prop) : Prop :=
  (a.1 x=true ↔ P) ∧ (a.2 x=true ↔ ¬P)

lemma holds_congr {I P Q} {x : Fin I → Bool} {a : Dual I} (h : Holds x a P) (e : P ↔ Q) :
    Holds x a Q := ⟨h.1.trans e,h.2.trans (not_congr e)⟩

lemma holds_true {I} (x : Fin I → Bool) : Holds x (dConst true) True := by
  simp [Holds,dConst]

lemma holds_false {I} (x : Fin I → Bool) : Holds x (dConst false) False := by
  simp [Holds,dConst]

lemma holds_flip {I P} {x : Fin I → Bool} {a : Dual I} (h : Holds x a P) : Holds x (dFlip a) (¬P) := by
  classical
  exact ⟨h.2,h.1.trans not_not.symm⟩

lemma holds_and {I P Q} {x : Fin I → Bool} {a b : Dual I} (ha : Holds x a P) (hb : Holds x b Q) :
    Holds x (dAnd a b) (P ∧ Q) := by
  classical
  simp only [Holds,dAnd,Bool.and_eq_true,Bool.or_eq_true,ha.1,ha.2,hb.1,hb.2]
  tauto

lemma holds_or {I P Q} {x : Fin I → Bool} {a b : Dual I} (ha : Holds x a P) (hb : Holds x b Q) :
    Holds x (dOr a b) (P ∨ Q) := by
  classical
  simp only [Holds,dOr,Bool.and_eq_true,Bool.or_eq_true,ha.1,ha.2,hb.1,hb.2]
  tauto

lemma holds_any {I} {α : Type} {x : Fin I → Bool} {f : α → Dual I} {P : α → Prop}
    (h : ∀ i, Holds x (f i) (P i)) : Holds x (dAny f) (∃ i, P i) := by
  classical
  simp only [Holds,dAny,decide_eq_true_eq]
  exact ⟨exists_congr (fun i => (h i).1), (forall_congr' (fun i => (h i).2)).trans not_exists.symm⟩

namespace Bank

def HasDual {I} (B : Bank I) (d : ℕ) (a : Dual I) := B.Has d a.1 ∧ B.Has d a.2

lemma HasDual.raise {I d e} {B : Bank I} {a : Dual I} (h : B.HasDual d a) (le : d≤e) :
    B.HasDual e a := ⟨h.1.raise le,h.2.raise le⟩

lemma HasDual.lift {I d} {B D : Bank I} {a : Dual I} (h : B.HasDual d a) (e : B.Ext D) :
    D.HasDual d a := ⟨e h.1,e h.2⟩

lemma HasDual.flip {I d} {B : Bank I} {a : Dual I} (h : B.HasDual d a) :
    B.HasDual d (dFlip a) := ⟨h.2,h.1⟩

lemma dualConst {I} (B : Bank I) : B.Grow 2 (fun F => F.HasDual 1 (dConst false)) := by
  obtain ⟨D,e,c,h⟩ := B.const false
  obtain ⟨F,e',c',h'⟩ := D.const true
  exact ⟨F,fun z => e' (e z),by omega,⟨e' h,h'⟩⟩

lemma dualAnd {I d} {B : Bank I} {a b : Dual I} (ha : B.HasDual d a) (hb : B.HasDual d b) :
    B.Grow 2 (fun F => F.HasDual (d+1) (dAnd a b)) := by
  obtain ⟨D,e,c,h⟩ := Bank.meet ha.1 hb.1
  obtain ⟨F,e',c',h'⟩ := Bank.join (e ha.2) (e hb.2)
  exact ⟨F,fun z => e' (e z),by omega,⟨e' h,h'⟩⟩

lemma dualOr {I d} {B : Bank I} {a b : Dual I} (ha : B.HasDual d a) (hb : B.HasDual d b) :
    B.Grow 2 (fun F => F.HasDual (d+1) (dOr a b)) := by
  refine (dualAnd ha.flip hb.flip).weaken (by rfl) (fun F h => ?_)
  exact h.flip

lemma collectType {I} (B : Bank I) (α : Type) [Fintype α] (cost : ℕ) (P : α → Bank I → Prop)
    (mono : ∀ {B D : Bank I}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank I, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (Fintype.card α*cost) (fun D => ∀ i, P i D) := by
  classical
  simpa using B.collectList (Finset.univ : Finset α).toList cost P mono (fun D e i _ => emit D e i)

private def left {h} (i : Fin (2^h)) : Fin (2^(h+1)) :=
  ⟨i.val, by rw [pow_succ]; omega⟩

private def right {h} (i : Fin (2^h)) : Fin (2^(h+1)) :=
  ⟨2^h+i.val, by rw [pow_succ]; omega⟩

private lemma covered {h} (i : Fin (2^(h+1))) :
    (∃ j, left j=i) ∨ (∃ j, right j=i) := by
  by_cases hi : i.val<2^h
  · exact Or.inl ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  · have lt : i.val < 2^h * 2 := i.isLt.trans_eq (pow_succ 2 h)
    refine Or.inr ⟨⟨i.val-2^h,by omega⟩,Fin.ext ?_⟩
    change 2^h+(i.val-2^h)=i.val
    omega

private lemma split_any {I h} (f : Fin (2^(h+1)) → Dual I) :
    dOr (dAny (fun i => f (left i))) (dAny (fun i => f (right i))) = dAny f := by
  apply Prod.ext
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [dOr,dAny,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨i,hi⟩|⟨i,hi⟩) <;> exact ⟨_,hi⟩
    · rintro ⟨i,hi⟩
      rcases covered i with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact Or.inl ⟨j,hi⟩
      · exact Or.inr ⟨j,hi⟩
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [dOr,dAny,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro both i
      rcases covered i with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact both.1 j
      · exact both.2 j
    · intro all
      exact ⟨fun i => all (left i),fun i => all (right i)⟩

lemma anyPower {I h d} (B : Bank I) (f : Fin (2^h) → Dual I)
    (hf : ∀ i, B.HasDual d (f i)) :
    B.Grow (2*(2^h-1)) (fun E => E.HasDual (d+h) (dAny f)) := by
  induction h generalizing B with
  | zero =>
    have he : dAny f = f ⟨0,by decide⟩ := by
      apply Prod.ext
      · funext x
        apply Bool.eq_iff_iff.mpr
        simp [dAny,Fin.exists_fin_one]
      · funext x
        apply Bool.eq_iff_iff.mpr
        simp [dAny,Fin.forall_fin_one]
    simpa [he] using Bank.Grow.pure B (hf ⟨0,by decide⟩)
  | succ h ih =>
    obtain ⟨L,extL,cL,hl⟩ := ih B (fun i => f (left i)) (fun i => hf _)
    obtain ⟨R,extR,cR,hr⟩ := ih L (fun i => f (right i)) (fun i => (hf _).lift extL)
    obtain ⟨F,extF,cF,hf'⟩ := dualOr (hl.lift extR) hr
    have hpow : 0<2^h := by positivity
    refine ⟨F,fun h => extF (extR (extL h)),?_,?_⟩
    · rw [pow_succ]; omega
    · simpa only [Nat.add_assoc,split_any] using hf'

private noncomputable def pad {I} {α : Type} [Fintype α] (f : α → Dual I)
    (i : Fin (2^(Nat.log2 (Fintype.card α)+1))) : Dual I :=
  if h : i.val<Fintype.card α then f ((Fintype.equivFin α).symm ⟨i.val,h⟩) else dConst false

private lemma pad_spec {I} {α : Type} [Fintype α] (f : α → Dual I) : dAny (pad f) = dAny f := by
  classical
  have all (i) : (∃ a, pad f i=f a) ∨ pad f i=dConst false := by
    unfold pad
    split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr rfl
  have every (a : α) : ∃ i, pad f i=f a := by
    let j := Fintype.equivFin α a
    let i : Fin (2^(Nat.log2 (Fintype.card α)+1)) := ⟨j.val,j.isLt.trans Nat.lt_log2_self⟩
    refine ⟨i,?_⟩
    have hi : i.val<Fintype.card α := j.isLt
    rw [pad,dite_eq_left hi]
    change f ((Fintype.equivFin α).symm j)=f a
    simp only [j, Equiv.symm_apply_apply]
  apply Prod.ext
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [dAny,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi⟩
      rcases all i with ⟨a,ha⟩|hf
      · exact ⟨a,ha ▸ hi⟩
      · simp [hf,dConst] at hi
    · rintro ⟨a,ha⟩
      obtain ⟨i,hi⟩ := every a
      exact ⟨i,hi.symm ▸ ha⟩
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp only [dAny,decide_eq_true_eq]
    constructor
    · intro h a
      obtain ⟨i,hi⟩ := every a
      exact hi ▸ h i
    · intro h i
      rcases all i with ⟨a,ha⟩|hf
      · exact ha.symm ▸ h a
      · simp [hf,dConst]

lemma dualAny {I d} {α : Type} [Fintype α] [Nonempty α] (B : Bank I) (f : α → Dual I)
    (falseRail : B.HasDual d (dConst false)) (hf : ∀ i, B.HasDual d (f i)) :
    B.Grow (4*Fintype.card α)
      (fun E => E.HasDual (d+(Nat.log2 (Fintype.card α)+1)) (dAny f)) := by
  classical
  have hpad (i) : B.HasDual d (pad f i) := by unfold pad; split; exacts [hf _,falseRail]
  have p := Nat.log2_self_le (Nat.ne_of_gt (Fintype.card_pos (α:=α)))
  exact (anyPower B (pad f) hpad).weaken (by rw [pow_succ]; omega)
    (fun E h => by simpa only [pad_spec] using h)

end Bank

inductive Expr (α : Type) where
  | atom (a : α)
  | and (l r : Expr α)
  | or (l r : Expr α)

namespace Expr

def depth {α} : Expr α → ℕ
  | .atom _ => 0
  | .and l r | .or l r => max l.depth r.depth + 1

def size {α} : Expr α → ℕ
  | .atom _ => 0
  | .and l r | .or l r => l.size + r.size + 1

def dualEval {I α} (inlet : α → Dual I) : Expr α → Dual I
  | .atom a => inlet a
  | .and l r => dAnd (l.dualEval inlet) (r.dualEval inlet)
  | .or l r => dOr (l.dualEval inlet) (r.dualEval inlet)

def relEval {α} (inlet : α → Prop) : Expr α → Prop
  | .atom a => inlet a
  | .and l r => l.relEval inlet ∧ r.relEval inlet
  | .or l r => l.relEval inlet ∨ r.relEval inlet

lemma eval_holds {I α} {x : Fin I → Bool} {f : α → Dual I} {P : α → Prop}
    (h : ∀ a, Holds x (f a) (P a)) (t : Expr α) :
    Holds x (t.dualEval f) (t.relEval P) := by
  induction t with
  | atom a => exact h a
  | and l r hl hr => exact holds_and hl hr
  | or l r hl hr => exact holds_or hl hr

lemma grow {I α d} (B : Bank I) (f : α → Dual I) (hf : ∀ a, B.HasDual d (f a)) (t : Expr α) :
    B.Grow (2*t.size) (fun E => E.HasDual (d+t.depth) (t.dualEval f)) := by
  induction t generalizing B with
  | atom a => simpa [size,depth,dualEval] using Bank.Grow.pure B (hf a)
  | and l r il ir =>
    obtain ⟨L,eL,cL,hl⟩ := il B hf
    obtain ⟨R,eR,cR,hr⟩ := ir L (fun a => (hf a).lift eL)
    have hl' := (hl.lift eR).raise (Nat.add_le_add_left (le_max_left l.depth r.depth) d)
    have hr' := hr.raise (Nat.add_le_add_left (le_max_right l.depth r.depth) d)
    obtain ⟨F,eF,cF,h⟩ := Bank.dualAnd hl' hr'
    exact ⟨F,fun h => eF (eR (eL h)),by simp only [size]; omega,
      by simpa only [depth,dualEval,Nat.add_assoc] using h⟩
  | or l r il ir =>
    obtain ⟨L,eL,cL,hl⟩ := il B hf
    obtain ⟨R,eR,cR,hr⟩ := ir L (fun a => (hf a).lift eL)
    have hl' := (hl.lift eR).raise (Nat.add_le_add_left (le_max_left l.depth r.depth) d)
    have hr' := hr.raise (Nat.add_le_add_left (le_max_right l.depth r.depth) d)
    obtain ⟨F,eF,cF,h⟩ := Bank.dualOr hl' hr'
    exact ⟨F,fun h => eF (eR (eL h)),by simp only [size]; omega,
      by simpa only [depth,dualEval,Nat.add_assoc] using h⟩

end Expr
end Proof2534

namespace Proof2534

open PEqualNP.Outside.L_lib_2535_aux.ActionTable

abbrev Input (n : ℕ) := 2*(n*n)
abbrev Atom (n : ℕ) := Fin 2 × Pair n
abbrev Triple (n : ℕ) := Fin n × (Fin n × Fin n)

def address {n} (a : Atom n) : Fin (Input n) :=
  finProdFinEquiv (a.1,finProdFinEquiv a.2)

def encode {n} (w : Perms n) (i : Fin (Input n)) : Bool :=
  let (j,k) := (finProdFinEquiv (m:=2) (n:=n*n)).symm i
  let (x,y) := (finProdFinEquiv (m:=n) (n:=n)).symm k
  decide (w j x=y)

lemma encode_address {n} (w : Perms n) (a : Atom n) :
    encode w (address a)=decide (w a.1 a.2.1=a.2.2) := by
  simp [encode,address]

def bits {n} (w : Perms n) :=
  (List.ofFn (fun j : Fin 2 => (List.ofFn
    (fun x : Fin n => List.ofFn (fun y : Fin n => decide (w j x=y)))).flatten)).flatten

lemma encode_bits {n} (w : Perms n) : List.ofFn (encode w)=bits w := by
  unfold bits
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext j
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext x
  apply congrArg List.ofFn
  funext y
  rw [←encode_address w (j,x,y)]
  congr 1
  apply Fin.ext
  simp [address, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

def raw {n} (a : Atom n) : BitFn (Input n) := fun x => x (address a)

def alternate {n} (a : Atom n) (t : S n) : Dual (Input n) :=
  if t=a.2.2 then dConst false else (raw (a.1,a.2.1,t),fun _ => true)

noncomputable def literal {n} (a : Atom n) : Dual (Input n) :=
  (raw a,(dAny (alternate a)).1)

lemma literal_holds {n} (w : Perms n) (a : Atom n) :
    Holds (encode w) (literal a) (w a.1 a.2.1=a.2.2) := by
  classical
  have choice (t : S n) : (alternate a t).1 (encode w)=true ↔ t≠a.2.2 ∧ w a.1 a.2.1=t := by
    by_cases h : t=a.2.2 <;> simp [alternate,h,dConst,raw,encode_address]
  constructor
  · simp [literal,raw,encode_address]
  · simp only [literal,dAny,decide_eq_true_eq]
    rw [exists_congr choice]
    exact ⟨fun ⟨t,ne,eq⟩ e => ne (eq.symm.trans e),fun ne => ⟨_,ne,rfl⟩⟩

def moveExpr {n} (j : Fin 2) (a b : Pair n) : Expr (Atom n) :=
  .or (.and (.atom (j,a.1,b.1)) (.atom (j,a.2,b.2)))
      (.and (.atom (j,b.1,a.1)) (.atom (j,b.2,a.2)))

def adjacentExpr {n} (a b : Pair n) : Expr (Atom n) :=
  .or (moveExpr 0 a b) (moveExpr 1 a b)

noncomputable def edge {n} (a b : Pair n) : Dual (Input n) :=
  if a=b then dConst true else (adjacentExpr a b).dualEval literal

lemma edge_holds {n} (w : Perms n) (a b : Pair n) :
    Holds (encode w) (edge a b) (PairBase w a b) := by
  classical
  by_cases h : a=b
  · rw [edge,ite_eq_left h]
    exact holds_congr (holds_true _) (by simp [PairBase,h])
  · rw [edge,ite_eq_right h]
    apply holds_congr (Expr.eval_holds (literal_holds w) (adjacentExpr a b))
    simp only [PairBase,h, false_or, PairStep, Fin.exists_fin_two, adjacentExpr,moveExpr,Expr.relEval]

noncomputable def power {n} : ℕ → Pair n → Pair n → Dual (Input n)
  | 0, a, b => edge a b
  | k+1, a, b => dAny (fun t : Pair n => dAnd (power k a t) (power k t b))

lemma power_holds {n} (w : Perms n) (k : ℕ) (a b : Pair n) :
    Holds (encode w) (power k a b) (Reach.squares (PairBase w) k a b) := by
  induction k generalizing a b with
  | zero => exact edge_holds w a b
  | succ k ih => exact holds_any (fun t => holds_and (ih a t) (ih t b))

lemma power_orbit {n} (w : Perms n) {k : ℕ} (limit : Fintype.card (Pair n) ≤ 2^k) (a b : Pair n) :
    Holds (encode w) (power k a b) (Orbit w a b) :=
  holds_congr (power_holds w k a b) (Reach.squares_iff _ (pairBase_refl w)
    (fun {x y} h => pairBase_symmetric w x y h) limit a b)

noncomputable def badRow {n} (k : ℕ) (root y : S n) (t : Triple n) : Dual (Input n) :=
  if t.2.1=t.2.2 then dConst false else
    dAnd (power k (root,y) (t.1,t.2.1)) (power k (root,y) (t.1,t.2.2))

noncomputable def goodRoot {n} (k : ℕ) (root y : S n) : Dual (Input n) :=
  dFlip (dAny (badRow k root y))

noncomputable def result {n} (k : ℕ) (root y u v : S n) : Dual (Input n) :=
  dAnd (power k (root,y) (u,v)) (goodRoot k root y)

lemma bad_holds {n} (w : Perms n) {k : ℕ} (limit : Fintype.card (Pair n) ≤ 2^k)
    (root y : S n) (t : Triple n) :
    Holds (encode w) (badRow k root y t)
      (t.2.1≠t.2.2 ∧ Orbit w (root,y) (t.1,t.2.1) ∧ Orbit w (root,y) (t.1,t.2.2)) := by
  classical
  by_cases h : t.2.1=t.2.2
  · rw [badRow,ite_eq_left h]
    exact holds_congr (holds_false _) (by simp [h])
  · rw [badRow,ite_eq_right h]
    refine holds_congr (holds_and (power_orbit w limit _ _) (power_orbit w limit _ _)) ?_
    simp [h]

lemma good_holds {n} (w : Perms n) {k : ℕ} (limit : Fintype.card (Pair n) ≤ 2^k) (root y : S n) :
    Holds (encode w) (goodRoot k root y) (Functional w root y) := by
  classical
  apply holds_congr (holds_flip (holds_any (bad_holds w limit root y)))
  constructor
  · intro no u v v' one two
    by_contra ne
    exact no ⟨(u,v,v'),ne,one,two⟩
  · rintro f ⟨⟨u,v,v'⟩,ne,one,two⟩
    exact ne (f u v v' one two)

lemma result_holds {n} (w : Perms n) (tr : Transitive w) {k : ℕ} (limit : Fintype.card (Pair n) ≤ 2^k)
    (root y u v : S n) :
    Holds (encode w) (result k root y u v)
      (∃ g : Equiv.Perm (S n), Commutes w g ∧ g root=y ∧ g u=v) :=
  holds_congr (holds_and (power_orbit w limit _ _) (good_holds w limit _ _)) (orbit_automorphism tr root y u v)

end Proof2534

namespace Proof2534

lemma growLiterals {n d} [Nonempty (Fin n)] (B : Bank (Input n))
    (input : (Bank.empty (Input n)).Ext B) (zero : B.HasDual 1 (dConst false))
    (width : Nat.log2 n+1≤d) :
    B.Grow (8*n^3) (fun F => ∀ a, F.HasDual (1+d) (literal a)) := by
  let P (a : Atom n) (F : Bank (Input n)) := F.HasDual (1+d) (literal a)
  have all := B.collectType (Atom n) (4*n) P (fun e _ h => h.lift e) (by
    intro D e a
    have df := zero.lift e
    have alt (t : Fin n) : D.HasDual 1 (alternate a t) := by
      by_cases q : t=a.2.2
      · simpa only [alternate,ite_eq_left q] using df
      · rw [alternate,ite_eq_right q]
        exact ⟨(e (input (Bank.input _))).raise (by decide),df.2⟩
    obtain ⟨F,ext,c,h⟩ := D.dualAny (alternate a) df alt
    refine ⟨F,ext,by simpa only [Fintype.card_fin] using c,?_⟩
    exact ⟨(ext (e (input (Bank.input _)))).raise (by omega),
      h.1.raise (by simpa only [Fintype.card_fin] using Nat.add_le_add_left width 1)⟩)
  refine all.weaken (le_of_eq ?_) (fun D h => h)
  simp [Fintype.card_prod]
  ring

lemma growEdges {n d} (B : Bank (Input n))
    (zero : B.HasDual d (dConst false)) (lit : ∀ a, B.HasDual d (literal a)) :
    B.Grow (14*n^4) (fun F => ∀ a b, F.HasDual (d+3) (edge a b)) := by
  let P (t : Pair n × Pair n) (F : Bank (Input n)) := F.HasDual (d+3) (edge t.1 t.2)
  have all := B.collectType (Pair n × Pair n) 14 P (fun e _ h => h.lift e) (by
    intro D e t
    change D.Grow 14 (fun F => F.HasDual (d+3) (edge t.1 t.2))
    by_cases h : t.1=t.2
    · rw [edge,ite_eq_left h]
      exact (Bank.Grow.pure D ((zero.lift e).flip.raise (by omega))).weaken (by decide) (fun _ q => q)
    · rw [edge,ite_eq_right h]
      exact Expr.grow D literal (fun a => (lit a).lift e) (adjacentExpr t.1 t.2))
  refine all.weaken (le_of_eq ?_) (fun _ h a b => h (a,b))
  simp [Fintype.card_prod]
  ring

lemma growSquare {n d k q} [Nonempty (Fin n)] (B : Bank (Input n))
    (zero : B.HasDual d (dConst false)) (mat : ∀ a b, B.HasDual d (power k a b))
    (width : Nat.log2 (n^2)+1≤q) :
    B.Grow (6*n^6) (fun F => ∀ a b, F.HasDual (d+(q+1)) (power (k+1) a b)) := by
  let P (t : Pair n × Pair n) (F : Bank (Input n)) :=
    F.HasDual (d+(q+1)) (power (k+1) t.1 t.2)
  have card : Fintype.card (Pair n) = n^2 := by simp [Fintype.card_prod,pow_two]
  have all := B.collectType (Pair n × Pair n) (6*n^2) P (fun e _ h => h.lift e) (by
    intro D e t
    let term (z : Pair n) := dAnd (power k t.1 z) (power k z t.2)
    have parts := D.collectType (Pair n) 2 (fun z F => F.HasDual (d+1) (term z))
      (fun f _ h => h.lift f) (fun F f z =>
        Bank.dualAnd ((mat t.1 z).lift e |>.lift f) ((mat z t.2).lift e |>.lift f))
    obtain ⟨G,eG,cG,hG⟩ := parts
    have const := ((zero.lift e).lift eG).raise (Nat.le_succ d)
    obtain ⟨F,eF,cF,hF⟩ := G.dualAny term const hG
    refine ⟨F,fun h => eF (eG h),?_,?_⟩
    · rw [card] at cG cF
      omega
    · have le : d+1+(Nat.log2 (Fintype.card (Pair n))+1) ≤ d+(q+1) := by rw [card]; omega
      exact hF.raise le)
  refine all.weaken (le_of_eq ?_) (fun _ h a b => h (a,b))
  simp only [Fintype.card_prod,card]
  ring

lemma growPowers {n d q} [Nonempty (Fin n)] (B : Bank (Input n))
    (zero : B.HasDual d (dConst false)) (edges : ∀ a b, B.HasDual d (edge a b))
    (width : Nat.log2 (n^2)+1≤q) (steps : ℕ) :
    B.Grow (steps*(6*n^6)) (fun F => ∀ a b, F.HasDual (d+steps*(q+1)) (power steps a b)) := by
  induction steps with
  | zero =>
    simpa only [Nat.zero_mul,Nat.add_zero,power] using Bank.Grow.pure B edges
  | succ k ih =>
    obtain ⟨D,e,c,mat⟩ := ih
    have df := (zero.lift e).raise (show d≤d+k*(q+1) by omega)
    obtain ⟨F,eF,cF,hF⟩ := growSquare D df mat width
    refine ⟨F,fun h => eF (e h),?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · intro a b
      simpa only [Nat.succ_mul,Nat.add_assoc] using hF a b

lemma growGood {n d k q} [Nonempty (Fin n)] (root : S n) (B : Bank (Input n))
    (zero : B.HasDual d (dConst false)) (mat : ∀ a b, B.HasDual d (power k a b))
    (width : Nat.log2 (n^3)+1≤q) :
    B.Grow (6*n^4) (fun F => ∀ y, F.HasDual (d+1+q) (goodRoot k root y)) := by
  let P (y : S n) (F : Bank (Input n)) := F.HasDual (d+1+q) (goodRoot k root y)
  have card : Fintype.card (Triple n) = n^3 := by simp [Fintype.card_prod,pow_succ,Nat.mul_comm]
  have all := B.collectType (S n) (6*n^3) P (fun e _ h => h.lift e) (by
    intro D e y
    have parts := D.collectType (Triple n) 2 (fun t F => F.HasDual (d+1) (badRow k root y t))
      (fun f _ h => h.lift f) (by
        intro F f t
        by_cases h : t.2.1=t.2.2
        · rw [badRow,ite_eq_left h]
          exact (Bank.Grow.pure F (((zero.lift e).lift f).raise (Nat.le_succ d))).weaken
            (by decide) (fun _ hr => hr)
        · rw [badRow,ite_eq_right h]
          exact Bank.dualAnd ((mat (root,y) (t.1,t.2.1)).lift e |>.lift f)
            ((mat (root,y) (t.1,t.2.2)).lift e |>.lift f))
    obtain ⟨G,eG,cG,hG⟩ := parts
    have const := ((zero.lift e).lift eG).raise (Nat.le_succ d)
    obtain ⟨F,eF,cF,hF⟩ := G.dualAny (badRow k root y) const hG
    refine ⟨F,fun h => eF (eG h),?_,?_⟩
    · rw [card] at cG cF
      omega
    · have le : d+1+(Nat.log2 (Fintype.card (Triple n))+1) ≤ d+1+q := by rw [card]; omega
      exact hF.flip.raise le)
  refine all.weaken (le_of_eq ?_) (fun D h => h)
  simp only [Fintype.card_fin]
  ring

lemma growOutputs {n d e k} (root : S n) (B : Bank (Input n))
    (mat : ∀ a b, B.HasDual d (power k a b)) (good : ∀ y, B.HasDual e (goodRoot k root y))
    (bound : d≤e) :
    B.Grow (n^3) (fun F => ∀ y u v, F.Has (e+1) (result k root y u v).1) := by
  let P (t : Triple n) (F : Bank (Input n)) := F.Has (e+1) (result k root t.1 t.2.1 t.2.2).1
  have all := B.collectType (Triple n) 1 P (fun f _ h => f h) (by
    intro D f t
    exact Bank.meet ((f (mat (root,t.1) t.2).1).raise bound) (f (good t.1).1))
  refine all.weaken (le_of_eq ?_) (fun _ h y u v => h (y,u,v))
  simp [Fintype.card_prod,pow_succ,Nat.mul_comm]

end Proof2534

theorem root_table : (∀ (n : Nat) (root : Fin n),
  let S := Fin n
  let P := Fin 2 → Equiv.Perm S
  let bits := fun w : P => (List.ofFn (fun j : Fin 2 =>
    (List.ofFn (fun x : S => List.ofFn (fun y : S => decide (w j x = y)))).flatten)).flatten
  let trans := fun w : P => ∀ x y, Relation.ReflTransGen
    (fun u v => ∃ j, w j u = v ∨ w j v = u) x y
  let comm := fun (w : P) (g : Equiv.Perm S) => ∀ j x, g (w j x) = w j (g x)
  ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : S → S → S → Nat),
    PEqualNP.NotPremium.MonoBasis2 gates ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n*n) ⟨gates, 0⟩ ∧
    gates.length ≤ 100*(n+1)^7 ∧
    (∀ y u v, out y u v < 2*n*n + gates.length ∧
      (PEqualNP.CircuitLowerBounds.Circuit.depth ⟨gates, out y u v⟩ (2*n*n))
        ≤ 32*(Nat.log2 (n+1)+1)^2) ∧
    ∀ w : P, trans w → ∀ y u v,
      (PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out y u v⟩ (bits w) = true ↔
        ∃ g : Equiv.Perm S, comm w g ∧ g root = y ∧ g u = v)) := by
  intro n root S P bits trans comm
  classical
  open Proof2534 PEqualNP.CircuitLowerBounds PEqualNP.Outside.L_lib_2535_aux.ActionTable in
  exact by
    let _ : Nonempty (Fin n) := ⟨root⟩
    have pos : 0<n := Nat.zero_lt_of_lt root.isLt
    let q := 2*Budgets.H n
    let d₁ := 1+Budgets.H n+3
    let d₂ := d₁+q*(q+1)
    let d₃ := d₂+1+3*Budgets.H n
    have width₁ : Nat.log2 n+1≤Budgets.H n := by
      simpa using Budgets.finiteLog n 1 pos (by decide)
    have width₂ : Nat.log2 (n^2)+1≤q := Budgets.finiteLog n 2 pos (by decide)
    have width₃ : Nat.log2 (n^3)+1≤3*Budgets.H n := Budgets.finiteLog n 3 pos (by decide)
    let start := Proof2534.Bank.empty (Input n)
    obtain ⟨B₁,e₁,c₁,h₁⟩ := Proof2534.Bank.dualConst start
    obtain ⟨B₂,e₂,c₂,lits⟩ := growLiterals B₁ e₁ h₁ width₁
    have z₂ := (h₁.lift e₂).raise (show 1≤1+Budgets.H n by omega)
    obtain ⟨B₃,e₃,c₃,edges⟩ := growEdges B₂ z₂ lits
    have z₃ : B₃.HasDual d₁ (dConst false) :=
      (z₂.lift e₃).raise (show 1+Budgets.H n≤d₁ by dsimp [d₁]; omega)
    obtain ⟨B₄,e₄,c₄,mat⟩ := growPowers B₃ z₃ edges width₂ q
    have z₄ : B₄.HasDual d₂ (dConst false) :=
      (z₃.lift e₄).raise (show d₁≤d₂ by dsimp [d₂]; omega)
    obtain ⟨B₅,e₅,c₅,good⟩ := growGood root B₄ z₄ mat width₃
    obtain ⟨B₆,_,c₆,outBank⟩ := growOutputs root B₅ (fun a b => (mat a b).lift e₅) good
      (show d₂≤d₃ by dsimp [d₃]; omega)
    let out (y u v : Fin n) := Classical.choose (outBank y u v)
    have spec (y u v : Fin n) :
        out y u v < Input n + B₆.gates.length ∧ B₆.dep (out y u v) ≤ d₃+1 ∧
        ∀ a, B₆.val (out y u v) a = (result q root y u v).1 a :=
      Classical.choose_spec (outBank y u v)
    have startSize : start.gates.length=0 := rfl
    have cost : B₆.gates.length ≤ 2+8*n^3+14*n^4+q*(6*n^6)+6*n^4+n^3 := by omega
    have mono : PEqualNP.NotPremium.MonoBasis2 B₆.gates := by
      simpa [PEqualNP.MetaComplexity.Monotone2,PEqualNP.NotPremium.MonoBasis2] using B₆.mono
    refine ⟨B₆.gates,out,mono,?_,cost.trans (Budgets.size n),?_,?_⟩
    · simpa only [Input,Nat.mul_assoc] using B₆.back
    · intro y u v
      obtain ⟨ok,dep,_⟩ := spec y u v
      exact ⟨by simpa only [Input,Nat.mul_assoc] using ok,
        by simpa only [Proof2534.Bank.dep,Input,Nat.mul_assoc,Budgets.H] using dep.trans (Budgets.depth n)⟩
    · intro w tr y u v
      change (⟨B₆.gates,out y u v⟩ : Circuit).eval (Proof2534.bits w) = true ↔
        ∃ g : Equiv.Perm (Fin n), Commutes w g ∧ g root=y ∧ g u=v
      rw [←encode_bits w]
      change B₆.val (out y u v) (encode w) = true ↔ _
      rw [(spec y u v).2.2]
      have limit : Fintype.card (Pair n) ≤ 2^q := by
        simpa only [Fintype.card_prod,Fintype.card_fin] using Budgets.pairs n
      exact (result_holds w tr limit root y u v).1

end PEqualNP.Outside.L_lib_2535_aux.ActionTable

namespace PEqualNP.Outside.L_lib_2535_aux

def zeroWord (k : ℕ) : ShortCode k := fun _ => false

lemma zeroWord_valid {G : Type} [Group G] {n : ℕ} (label : G → Fin n) (k : ℕ) :
    formValid label k (zeroWord k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨ih, fun _ => rfl⟩

lemma zeroWord_eval {G : Type} [Group G] {n : ℕ} (label : G → Fin n) (k : ℕ) :
    formVal label k (zeroWord k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

def foldWord {A : Type} (op : A → A → A) (unit : A) :
    (k : ℕ) → (Fin k → A) → ShortCode k → A
  | 0, _, _ => unit
  | k+1, gens, bits =>
    let old := foldWord op unit k (fun i => gens i.castSucc) (earlier bits)
    bif bits (Fin.last k) then op (gens (Fin.last k)) old else old

theorem foldWord_sound {A G : Type} [Group G] (op : A → A → A) (unit : A)
    (valid : A → Prop) (interpret : A → G)
    (unitOK : valid unit) (unitValue : interpret unit = 1)
    (opOK : ∀ {x y}, valid x → valid y → valid (op x y) ∧ interpret (op x y) = interpret x * interpret y)
    (k : ℕ) (gens : Fin k → A) (genOK : ∀ i, valid (gens i)) (bits : ShortCode k) :
    valid (foldWord op unit k gens bits) ∧
      interpret (foldWord op unit k gens bits) = FinProduct k (interpret ∘ gens) bits := by
  induction k with
  | zero => exact ⟨unitOK, unitValue⟩
  | succ k ih =>
    have old := ih (fun i => gens i.castSucc) (fun i => genOK i.castSucc) (earlier bits)
    cases h : bits (Fin.last k)
    · simpa only [foldWord, FinProduct, h, Bool.cond_false, Function.comp_def] using old
    · obtain ⟨good, eq⟩ := opOK (genOK (Fin.last k)) old.1
      exact ⟨by simpa only [foldWord,h,Bool.cond_true] using good,
        by simpa only [foldWord,FinProduct,h,Bool.cond_true,Function.comp_def,old.2] using eq⟩

inductive Compact : ℕ → Type
  | zero : Compact 0
  | extend {k : ℕ} (previous : Compact k) (active : Bool)
    (square : ShortCode k) (conjugates : Fin k → ShortCode k) : Compact (k+1)

def wordMul : {k : ℕ} → Compact k → ShortCode k → ShortCode k → ShortCode k
  | 0, .zero, _, _ => zeroWord 0
  | k+1, .extend previous _ square conjugates, a, b =>
    if b (Fin.last k) then
      let ca := foldWord (wordMul previous) (zeroWord k) k conjugates (earlier a)
      let tail := wordMul previous ca (earlier b)
      bif a (Fin.last k) then Fin.snoc (wordMul previous square tail) false else Fin.snoc tail true
    else Fin.snoc (wordMul previous (earlier a) (earlier b)) (a (Fin.last k))

def ProductFits {G : Type} [Group G] {n : ℕ} (label : G → Fin n) (k : ℕ)
    (op : ShortCode k → ShortCode k → ShortCode k) : Prop :=
  ∀ {a b}, formValid label k a → formValid label k b →
    formValid label k (op a b) ∧ formVal label k (op a b) = formVal label k a * formVal label k b

lemma compactZero_fits {G : Type} [Group G] {n : ℕ} (label : G → Fin n) :
    ProductFits label 0 (wordMul Compact.zero) := by
  intro a b ha hb
  simp [formValid, formVal]

lemma compactStage_fits {G : Type} [Group G] {n : ℕ} (label : G → Fin n)
    {k : ℕ} {previous : Compact k} (oldOK : ProductFits label k (wordMul previous))
    (active : Bool) (sq : ShortCode k) (conjs : Fin k → ShortCode k)
    (sqValid : formValid label k sq) (conjValid : ∀ j, formValid label k (conjs j))
    (sqValue : formVal label k sq = chosen label (stages label k) * chosen label (stages label k))
    (conjValue : ∀ j, formVal label k (conjs j) =
      (chosen label (stages label k))⁻¹ * wordGens label j * chosen label (stages label k)) :
    ProductFits label (k+1) (wordMul (.extend previous active sq conjs)) := by
  intro a b va vb
  let u := chosen label (stages label k)
  let ca := foldWord (wordMul previous) (zeroWord k) k conjs (earlier a)
  have tailA : formValid label k (earlier a) := va.1
  have tailB : formValid label k (earlier b) := vb.1
  have normalFold :=
    foldWord_sound (wordMul previous) (zeroWord k) (formValid label k) (formVal label k)
      (zeroWord_valid label k) (zeroWord_eval label k) (fun h₁ h₂ => oldOK h₁ h₂) k conjs conjValid (earlier a)
  have foldValue : formVal label k ca = u⁻¹ * formVal label k (earlier a) * u := by
    let conjugator : G →* G := (MulAut.conj u⁻¹).toMonoidHom
    have law (x : G) : conjugator x = u⁻¹*x*u := by simp [conjugator, MulAut.conj_apply]
    have generators : (formVal label k ∘ conjs) = conjugator ∘ (wordGens label : Fin k → G) := by
      funext j
      exact (conjValue j).trans (law (wordGens label j)).symm
    change formVal label k (foldWord (wordMul previous) (zeroWord k) k conjs (earlier a)) = _
    rw [normalFold.2, generators, ← FinProduct_map, ← formVal_word]
    exact law _
  have first := oldOK tailA tailB
  have conjugated := oldOK normalFold.1 tailB
  have squared := oldOK sqValid conjugated.1
  have blockedA : (stages label k).grp = ⊤ → a (Fin.last k) = false := va.2
  have blockedB : (stages label k).grp = ⊤ → b (Fin.last k) = false := vb.2
  cases ea : a (Fin.last k) <;> cases eb : b (Fin.last k)
  · simp only [wordMul, eb, Bool.false_eq_true, if_false, ea, formValid, earlier_snoc, Fin.snoc_last,
      formVal, Bool.cond_false]
    exact ⟨⟨first.1, fun _ => True.intro⟩, first.2⟩
  · simp only [wordMul, eb, if_true, ea, Bool.cond_false, formValid, earlier_snoc, Fin.snoc_last,
      Bool.true_eq_false, formVal, Bool.cond_true]
    refine ⟨⟨conjugated.1, fun top => Bool.noConfusion (eb.symm.trans (blockedB top))⟩, ?_⟩
    change u * formVal label k (wordMul previous ca (earlier b)) = _
    rw [conjugated.2, foldValue]
    dsimp only [u]
    group
  · simp only [wordMul, eb, Bool.false_eq_true, if_false, ea, formValid, earlier_snoc, Fin.snoc_last,
      Bool.true_eq_false, formVal, Bool.cond_false, Bool.cond_true]
    refine ⟨⟨first.1, fun top => Bool.noConfusion (ea.symm.trans (blockedA top))⟩, ?_⟩
    rw [first.2, mul_assoc]
  · simp only [wordMul, eb, if_true, ea, Bool.cond_true, formValid, earlier_snoc, Fin.snoc_last,
      formVal, Bool.cond_false]
    refine ⟨⟨squared.1, fun _ => True.intro⟩, ?_⟩
    change formVal label k (wordMul previous sq (wordMul previous ca (earlier b))) =
      (u * formVal label k (earlier a)) * (u * formVal label k (earlier b))
    rw [squared.2, sqValue, conjugated.2, foldValue]
    dsimp only [u]
    group

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

lemma stageMono {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) : Monotone (fun k => (stages label k).grp) := by
  apply monotone_nat_of_le_succ
  intro i x hx
  exact (advance_covers label two (stages label i) x).mpr (Or.inl hx)

lemma chosen_mem_next {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) (k : ℕ) : chosen label (stages label k) ∈ (stages label (k+1)).grp := by
  change chosen label (stages label k) ∈ (advance label (stages label k)).grp
  rw [advance_covers label two]
  right
  simp

lemma wordGens_mem {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) {k : ℕ} (j : Fin k) :
    wordGens label j ∈ (stages label k).grp :=
  stageMono label two j.isLt (chosen_mem_next label two j.val)

lemma chosen_square_mem {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) (k : ℕ) :
    chosen label (stages label k) * chosen label (stages label k) ∈ (stages label k).grp := by
  by_cases top : (stages label k).grp = ⊤
  · simp [top]
  · exact (chosen_smallest (smallest_exists label two _ top)).1.2.1

lemma conjugateGen_mem {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) {k : ℕ} (j : Fin k) :
    (chosen label (stages label k))⁻¹ * wordGens label j * chosen label (stages label k)
      ∈ (stages label k).grp := by
  have mem := (stages label k).normal.conj_mem _ (wordGens_mem label two j)
    (chosen label (stages label k))⁻¹
  simpa only [inv_inv] using mem

noncomputable def writeForm {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) (k : ℕ) (x : G) (hx : x ∈ (stages label k).grp) : ShortCode k :=
  Classical.choose (form_surj label two k x hx)

lemma writeForm_correct {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) (k : ℕ) (x : G) (hx : x ∈ (stages label k).grp) :
    formValid label k (writeForm label two k x hx) ∧ formVal label k (writeForm label two k x hx) = x :=
  Classical.choose_spec (form_surj label two k x hx)

noncomputable def stageSquare {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) (k : ℕ) : ShortCode k :=
  writeForm label two k _ (chosen_square_mem label two k)

noncomputable def stageConjugate {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) {k : ℕ} (j : Fin k) : ShortCode k :=
  writeForm label two k _ (conjugateGen_mem label two j)

noncomputable def stageActive {G : Type} [Group G] {n : ℕ} (label : G → Fin n)
    (k : ℕ) : Bool := by
  classical
  exact decide ((stages label k).grp ≠ ⊤)

noncomputable def describe {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) : (k : ℕ) → Compact k
  | 0 => Compact.zero
  | k+1 => Compact.extend (describe label two k) (stageActive label k)
      (stageSquare label two k) (stageConjugate label two)

theorem describe_mul {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) (k : ℕ) : ProductFits label k (wordMul (describe label two k)) := by
  induction k with
  | zero => exact compactZero_fits label
  | succ k ih =>
    apply compactStage_fits label ih
    · exact (writeForm_correct label two k _ (chosen_square_mem label two k)).1
    · intro j
      exact (writeForm_correct label two k _ (conjugateGen_mem label two j)).1
    · exact (writeForm_correct label two k _ (chosen_square_mem label two k)).2
    · intro j
      exact (writeForm_correct label two k _ (conjugateGen_mem label two j)).2

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

abbrev Field (t : ℕ) := Fin t ⊕ ((Fin t × Fin t) ⊕ ((Fin t × Fin t) × Fin t))

def activeField {t : ℕ} (i : Fin t) : Field t := .inl i
def squareField {t : ℕ} (i j : Fin t) : Field t := .inr (.inl (i,j))
def conjugateField {t : ℕ} (i j k : Fin t) : Field t := .inr (.inr ((i,j),k))

lemma fieldCard (t : ℕ) : Fintype.card (Field t) ≤ (t+1)^3 := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have ht : 0 ≤ t := Nat.zero_le t
  have hsq : 0 ≤ t*t := Nat.zero_le _
  nlinarith

noncomputable def fieldAddress (t : ℕ) (id : Field t) : Fin ((t+1)^3) :=
  (Fintype.equivFin (Field t) id).castLE (fieldCard t)

lemma fieldAddress_injective (t : ℕ) : Function.Injective (fieldAddress t) := by
  intro a b eq
  exact (Fintype.equivFin (Field t)).injective (Fin.ext (congrArg (fun i : Fin ((t+1)^3) => i.val) eq))

noncomputable def padFields (t : ℕ) (fields : Field t → Bool) : Fin ((t+1)^3) → Bool := by
  classical
  exact fun address =>
    if h : ∃ i, fieldAddress t i = address then fields (Classical.choose h) else false

lemma padFields_read (t : ℕ) (fields : Field t → Bool) (i : Field t) :
    padFields t fields (fieldAddress t i) = fields i := by
  classical
  have h : ∃ k, fieldAddress t k = fieldAddress t i := ⟨i,rfl⟩
  rw [padFields, dite_eq_left h]
  exact congrArg fields (fieldAddress_injective t (Classical.choose_spec h))

noncomputable def flatDescription {G : Type} [Group G] [Fintype G] {n : ℕ}
    (label : G → Fin n) (two : IsPGroup 2 G) {t : ℕ} : Field t → Bool
  | Sum.inl i => stageActive label i.val
  | Sum.inr (Sum.inl (i,j)) =>
    if h : j.val < i.val then stageSquare label two i.val ⟨j.val,h⟩ else false
  | Sum.inr (Sum.inr ((i,j),k)) =>
    if h : j.val < i.val then
      if h' : k.val < i.val then stageConjugate label two ⟨j.val,h⟩ ⟨k.val,h'⟩ else false
    else false

def readFields {t : ℕ} (f : Field t → Bool) : (k : ℕ) → k ≤ t → Compact k
  | 0, _ => .zero
  | k+1, h =>
    let i : Fin t := ⟨k, Nat.lt_of_succ_le h⟩
    let emb (j : Fin k) : Fin t := ⟨j.val, j.isLt.trans i.isLt⟩
    Compact.extend (readFields f k (Nat.le_of_succ_le h))
      (f (activeField i))
      (fun j => f (squareField i (emb j)))
      (fun j l => f (conjugateField i (emb j) (emb l)))

lemma readFields_correct {G : Type} [Group G] [Fintype G] {n : ℕ}
    (label : G → Fin n) (two : IsPGroup 2 G) (t k : ℕ) (h : k ≤ t) :
    readFields (flatDescription label two : Field t → Bool) k h = describe label two k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [readFields, describe, ih]
    congr 1
    · funext i
      simp [flatDescription, squareField, i.isLt]
    · funext i j
      simp [flatDescription, conjugateField, i.isLt, j.isLt]

noncomputable def decodeDescription (t : ℕ) (code : Fin ((t+1)^3) → Bool) : Compact t :=
  readFields (code ∘ fieldAddress t) t le_rfl

lemma decodeDescription_correct {G : Type} [Group G] [Fintype G] {n : ℕ}
    (label : G → Fin n) (two : IsPGroup 2 G) (t : ℕ) :
    decodeDescription t (padFields t (flatDescription label two)) = describe label two t := by
  have eq : padFields t (flatDescription label two) ∘ fieldAddress t =
      flatDescription label two := by
    funext i
    exact padFields_read t _ i
  rw [decodeDescription, eq]
  exact readFields_correct label two t t le_rfl

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

theorem formValid_positions {G : Type} [Group G] {n : ℕ} (label : G → Fin n) :
    ∀ k (bits : ShortCode k), formValid label k bits ↔
      ∀ i : Fin k, (stages label i.val).grp = ⊤ → bits i = false := by
  intro k
  induction k with
  | zero =>
    intro bits
    exact ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩
  | succ k ih =>
    intro bits
    change (formValid label k (earlier bits) ∧
        ((stages label k).grp = ⊤ → bits (Fin.last k) = false)) ↔ _
    rw [ih]
    constructor
    · intro facts j
      exact Fin.lastCases facts.2 (fun i => facts.1 i) j
    · intro facts
      exact ⟨fun i => facts i.castSucc, facts (Fin.last k)⟩

def singleWord {t : ℕ} (j : Fin t) : ShortCode t :=
  fun i => decide (i=j)

theorem FinProduct_zeroWord {G : Type} [Group G] (t : ℕ) (gens : Fin t → G) :
    FinProduct t gens (zeroWord t) = 1 := by
  induction t with
  | zero => rfl
  | succ k ih => exact ih (fun i => gens i.castSucc)

lemma single_last_head (k : ℕ) : earlier (singleWord (Fin.last k)) = zeroWord k := by
  funext i
  simp [earlier, singleWord, zeroWord, Fin.castSucc_ne_last]

lemma single_cast_head {k : ℕ} (j : Fin k) : earlier (singleWord j.castSucc) = singleWord j := by
  funext i
  simp [earlier, singleWord]

theorem FinProduct_singleWord {G : Type} [Group G] (t : ℕ) (gens : Fin t → G) (j : Fin t) :
    FinProduct t gens (singleWord j) = gens j := by
  induction t with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have final : singleWord (Fin.last k) (Fin.last k) = true := by simp [singleWord]
      simp [FinProduct, final, single_last_head, FinProduct_zeroWord]
    · have final : singleWord i.castSucc (Fin.last k) = false := by
        simp [singleWord, Ne.symm (Fin.castSucc_ne_last i)]
      simpa [FinProduct, final, single_cast_head] using ih (fun i => gens i.castSucc) i

lemma singleWord_valid {G : Type} [Group G] {n k : ℕ} (label : G → Fin n) (j : Fin k)
    (active : (stages label j.val).grp ≠ ⊤) : formValid label k (singleWord j) := by
  apply (formValid_positions label k (singleWord j)).mpr
  intro i stopped
  by_cases same : i=j
  · exact (active (same ▸ stopped)).elim
  · simp [singleWord, same]

theorem formVal_singleWord {G : Type} [Group G] {n k : ℕ} (label : G → Fin n) (j : Fin k) :
    formVal label k (singleWord j) = wordGens label j := by
  rw [formVal_word, FinProduct_singleWord]

def gateWord {t : ℕ} (f : Field t → Bool) (i : Fin t) : ShortCode t :=
  bif f (activeField i) then singleWord i else zeroWord t

lemma gateWord_models {G : Type} [Group G] [Fintype G] {n : ℕ} (label : G → Fin n)
    (two : IsPGroup 2 G) (k : ℕ) (j : Fin k) :
    formValid label k (gateWord (flatDescription label two) j) ∧
      formVal label k (gateWord (flatDescription label two) j) = wordGens label j := by
  classical
  by_cases active : (stages label j.val).grp ≠ ⊤
  · have selected : flatDescription label two (activeField j) = true := by
      simp [flatDescription, activeField, stageActive, active]
    rw [gateWord, selected, Bool.cond_true]
    exact ⟨singleWord_valid label j active, formVal_singleWord label j⟩
  · have stopped := not_not.mp active
    have selected : flatDescription label two (activeField j) = false := by
      simp [flatDescription, activeField, stageActive, stopped]
    rw [gateWord, selected, Bool.cond_false]
    exact ⟨zeroWord_valid label k, (zeroWord_eval label k).trans (chosen_top stopped).symm⟩

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

noncomputable def homAsFunctions {G H : Type} [Group G] [Group H] :
    {f : G →* H // Function.Injective f} ≃
      {f : G → H // Function.Injective f ∧
        ∀ x y e : G, e = x * y → f e = f x * f y} where
  toFun f := ⟨f.val, f.property, fun x y e h => h ▸ map_mul f.val x y⟩
  invFun f := ⟨MonoidHom.mk' f.val (fun x y => f.property.2 x y (x*y) rfl), f.property.1⟩
  left_inv f := by apply Subtype.ext; ext x; rfl
  right_inv f := by apply Subtype.ext; rfl

noncomputable def symmetryFunctions {n : ℕ} (w z : Fin 2 → Equiv.Perm (Fin n)) :
    {f : Symmetry z →* Symmetry w // Function.Injective f} ≃
      {f : Symmetry z → Symmetry w // Function.Injective f ∧
        ∀ x y e : Symmetry z, e.val = x.val*y.val → (f e).val = (f x).val*(f y).val} :=
  homAsFunctions.trans (Equiv.subtypeEquivRight (fun f => by
    constructor
    · rintro ⟨inj,h⟩
      exact ⟨inj, fun x y e he => congrArg Subtype.val (h x y e (Subtype.ext he))⟩
    · rintro ⟨inj,h⟩
      exact ⟨inj, fun x y e he => Subtype.ext (h x y e (congrArg Subtype.val he))⟩))

def decodeAssignment (t : ℕ) : (Fin (t^2) → Bool) ≃ Assignment t :=
  (Equiv.arrowCongr (finCongr (pow_two t)) (Equiv.refl Bool)).trans
    (flattenCertificate t).symm

theorem certificateReceipt {G H : Type} [Group G] [Group H] {t : ℕ}
    (p : Presentation G t) (q : Presentation H t) (accept : (Fin (t^2) → Bool) → Bool)
    (sound : ∀ raw, accept raw = true ↔ p.Good q (decodeAssignment t raw)) :
    let good := Finset.univ.filter (fun raw : Fin (t^2) → Bool => accept raw = true)
    good.card = Nat.card {f : G →* H // Function.Injective f} ∧
      (good.Nonempty ↔ Nonempty {f : G →* H // Function.Injective f}) := by
  classical
  let good := Finset.univ.filter (fun raw : Fin (t^2) → Bool => accept raw = true)
  let e : ↥good ≃ {f : G →* H // Function.Injective f} :=
    (Equiv.subtypeEquiv (decodeAssignment t) (fun raw => by simpa [good] using sound raw)).trans
      (p.certificateEquiv q).symm
  refine ⟨?_, ?_⟩
  · rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  · constructor
    · rintro ⟨x,hx⟩
      exact ⟨e ⟨x,hx⟩⟩
    · rintro ⟨f⟩
      exact ⟨(e.symm f).val, (e.symm f).property⟩

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux.Formula

variable {A : Type}

noncomputable def some {T : Type} [Fintype T] (body : T → Formula A) : Formula A :=
  any ((List.finRange (Fintype.card T)).map (body ∘ (Fintype.equivFin T).symm))

noncomputable def every {T : Type} [Fintype T] (body : T → Formula A) : Formula A :=
  all ((List.finRange (Fintype.card T)).map (body ∘ (Fintype.equivFin T).symm))

theorem some_true {T : Type} [Fintype T] (input : A → Bool) (body : T → Formula A) :
    (some body).value input = true ↔ ∃ i, (body i).value input = true := by
  rw [some, any_value, List.any_eq_true]
  constructor
  · rintro ⟨f, hf, yes⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact ⟨(Fintype.equivFin T).symm i, yes⟩
  · rintro ⟨i, hi⟩
    exact ⟨body i, List.mem_map.mpr ⟨Fintype.equivFin T i, List.mem_finRange _,
      by simp⟩, hi⟩

theorem every_true {T : Type} [Fintype T] (input : A → Bool) (body : T → Formula A) :
    (every body).value input = true ↔ ∀ i, (body i).value input = true := by
  rw [every, all_value, List.all_eq_true]
  constructor
  · intro h i
    exact h _ (List.mem_map.mpr ⟨Fintype.equivFin T i, List.mem_finRange _, by simp⟩)
  · intro h f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    exact h _

theorem some_cost {T : Type} [Fintype T] (body : T → Formula A) (b : ℕ)
    (small : ∀ i, (body i).cost ≤ b) :
    (some body).cost ≤ Fintype.card T * (b+1)+1 := by
  unfold some
  apply le_trans (any_cost _ b ?_) (by simp)
  intro f hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  exact small _

theorem every_cost {T : Type} [Fintype T] (body : T → Formula A) (b : ℕ)
    (small : ∀ i, (body i).cost ≤ b) :
    (every body).cost ≤ Fintype.card T * (b+1)+1 := by
  unfold every
  apply le_trans (all_cost _ b ?_) (by simp)
  intro f hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  exact small _

def branch (cond yes no : Formula A) : Formula A :=
  .join (.meet cond yes) (.meet (.neg cond) no)

theorem branch_value (input : A → Bool) (cond yes no : Formula A) :
    (branch cond yes no).value input =
      (bif cond.value input then yes.value input else no.value input) := by
  cases h : cond.value input <;> simp [branch, value, h]

theorem branch_cost (b : ℕ) {cond yes no : Formula A}
    (hc : cond.cost ≤ b) (hy : yes.cost ≤ b) (hn : no.cost ≤ b) :
    (branch cond yes no).cost ≤ 4*b+4 := by
  simp only [branch,cost]
  omega

noncomputable def lookup {T : Type} [Fintype T]
    (selector data : T → Formula A) : Formula A :=
  some fun i => .meet (selector i) (data i)

theorem lookup_value {T : Type} [Fintype T] (input : A → Bool)
    (selector data : T → Formula A) (i : T)
    (exactly : ∀ j, (selector j).value input = true ↔ j = i) :
    (lookup selector data).value input = (data i).value input := by
  apply Bool.eq_iff_iff.mpr
  rw [lookup, some_true]
  simp only [value, Bool.and_eq_true, exactly]
  constructor
  · rintro ⟨j,rfl,h⟩
    exact h
  · intro h
    exact ⟨i,rfl,h⟩

theorem lookup_cost {T : Type} [Fintype T] (selector data : T → Formula A) (b c : ℕ)
    (hs : ∀ i, (selector i).cost ≤ b) (hd : ∀ i, (data i).cost ≤ c) :
    (lookup selector data).cost ≤ Fintype.card T*(b+c+2)+1 := by
  apply some_cost _ (b+c+1)
  intro i
  simp only [cost]
  have := hs i
  have := hd i
  omega

end PEqualNP.Outside.L_lib_2535_aux.Formula

namespace PEqualNP.Outside.L_lib_2535_aux

namespace Bank

variable {n : ℕ} {X A T : Type}

def Model (B : Bank n) (input : X → Fin n → Bool) (semantics : X → Bool) : Prop :=
  ∃ f : BitFn n, B.Wire f ∧ ∀ x, f (input x) = semantics x

lemma Model.extend {B D : Bank n} {input : X → Fin n → Bool} {f : X → Bool}
    (h : B.Model input f) (ext : B.Ext D) : D.Model input f := by
  obtain ⟨w, haveWire, sound⟩ := h
  exact ⟨w, haveWire.extend ext, sound⟩

lemma Model.congr {B : Bank n} {input : X → Fin n → Bool} {f g : X → Bool}
    (h : B.Model input f) (eq : ∀ x, f x = g x) : B.Model input g := by
  obtain ⟨w, haveWire, sound⟩ := h
  exact ⟨w, haveWire, fun x => (sound x).trans (eq x)⟩

lemma Model.input (input : X → Fin n → Bool) (j : Fin n) :
    (empty n).Model input (fun x => input x j) :=
  ⟨fun x => x j, ⟨0, Bank.input j⟩, fun _ => rfl⟩

lemma modelLayer (B : Bank n) (input : X → Fin n → Bool)
    (data : A → X → Bool) (available : ∀ a, B.Model input (data a))
    [Fintype T] (plan : T → Formula A) (bound : ℕ) (small : ∀ t, (plan t).cost ≤ bound)
    (result : T → X → Bool)
    (sound : ∀ t x, (plan t).value (fun a => data a x) = result t x) :
    B.Grow (Fintype.card T * bound) (fun D => ∀ t, D.Model input (result t)) := by
  classical
  choose wires located correct using available
  refine (Formula.realizeMany B wires located plan bound small).weaken le_rfl ?_
  intro D targets t
  exact ⟨fun x => (plan t).value (fun a => wires a x), targets t, fun x => by
    have eq : (fun a => wires a (input x)) = fun a => data a x :=
      funext fun a => correct a x
    change (plan t).value (fun a => wires a (input x)) = _
    rw [eq]
    exact sound t x⟩

lemma modelSingle (B : Bank n) (input : X → Fin n → Bool)
    (data : A → X → Bool) (available : ∀ a, B.Model input (data a))
    (plan : Formula A) (result : X → Bool)
    (sound : ∀ x, plan.value (fun a => data a x) = result x) :
    B.Grow plan.cost (fun D => D.Model input result) := by
  classical
  choose wires located correct using available
  refine (Formula.realize B wires located plan).weaken le_rfl ?_
  intro D target
  exact ⟨fun x => plan.value (fun a => wires a x), target, fun x => by
    have eq : (fun a => wires a (input x)) = fun a => data a x :=
      funext fun a => correct a x
    change plan.value (fun a => wires a (input x)) = _
    rw [eq]
    exact sound x⟩

lemma Model.output {B : Bank n} {input : X → Fin n → Bool} {f : X → Bool}
    (h : B.Model input f) :
    ∃ i < n+B.gates.length,
      ∀ x, (⟨B.gates,i⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval
        (List.ofFn (input x)) = f x := by
  obtain ⟨_, ⟨_,i,small,_,correct⟩, sound⟩ := h
  exact ⟨i, small, fun x => (correct (input x)).trans (sound x)⟩

end Bank
end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

lemma wordCard (k : ℕ) : Fintype.card (ShortCode k) = 2^k := by simp [ShortCode]

namespace Formula

variable {A : Type}

noncomputable def selectsWord {k : ℕ} (code : Fin k → Formula A)
    (word : ShortCode k) : Formula A :=
  every fun j => bif word j then code j else .neg (code j)

theorem selectsWord_true {k : ℕ} (input : A → Bool) (code : Fin k → Formula A)
    (word : ShortCode k) :
    (selectsWord code word).value input = true ↔ word = fun j => (code j).value input := by
  rw [selectsWord, every_true]
  rw [funext_iff]
  apply forall_congr'
  intro j
  cases hj : word j <;> cases hc : (code j).value input <;> simp [hj, value, hc]

theorem selectsWord_cost {k : ℕ} (code : Fin k → Formula A) (word : ShortCode k)
    (d : ℕ) (small : ∀ j, (code j).cost ≤ d) :
    (selectsWord code word).cost ≤ k*(d+2)+1 := by
  have h := every_cost (fun j => bif word j then code j else .neg (code j))
    (d+1) (fun j => by
      have hj := small j
      cases h : word j <;> simp only [h, Bool.cond_true, Bool.cond_false, cost] <;> omega)
  simpa [selectsWord, Nat.add_assoc] using h

noncomputable def readBinaryTable {k : ℕ} (left right : Fin k → Formula A)
    (entry : ShortCode k → ShortCode k → Formula A) : Formula A :=
  lookup (fun pair : ShortCode k × ShortCode k =>
    .meet (selectsWord left pair.1) (selectsWord right pair.2))
    (fun pair => entry pair.1 pair.2)

theorem readBinaryTable_value {k : ℕ} (input : A → Bool) (left right : Fin k → Formula A)
    (entry : ShortCode k → ShortCode k → Formula A) :
    (readBinaryTable left right entry).value input =
      (entry (fun j => (left j).value input) (fun j => (right j).value input)).value input := by
  apply lookup_value _ _ _ ((fun j => (left j).value input), (fun j => (right j).value input))
  intro pair
  rw [value, Bool.and_eq_true, selectsWord_true, selectsWord_true, Prod.ext_iff]

theorem readBinaryTable_cost {k : ℕ} (left right : Fin k → Formula A)
    (entry : ShortCode k → ShortCode k → Formula A) (d : ℕ)
    (hl : ∀ j, (left j).cost ≤ d) (hr : ∀ j, (right j).cost ≤ d)
    (he : ∀ a b, (entry a b).cost ≤ d) :
    (readBinaryTable left right entry).cost ≤
      (2^k * 2^k) * (2*(k*(d+2)+1)+1+d+2)+1 := by
  unfold readBinaryTable
  rw [← wordCard k, ← Fintype.card_prod]
  apply lookup_cost _ _ (2*(k*(d+2)+1)+1) d
  · intro pair
    simp only [cost]
    have l := selectsWord_cost left pair.1 d hl
    have r := selectsWord_cost right pair.2 d hr
    omega
  · exact fun p => he p.1 p.2

end Formula

namespace Bank

variable {n k : ℕ} {X T : Type}

def Code (B : Bank n) (input : X → Fin n → Bool) (data : X → ShortCode k) : Prop :=
  ∀ j, B.Model input (fun x => data x j)

lemma Code.extend {B D : Bank n} {input : X → Fin n → Bool} {data : X → ShortCode k}
    (coded : B.Code input data) (extension : B.Ext D) : D.Code input data :=
  fun j => (coded j).extend extension

lemma modelConstant (B : Bank n) (input : X → Fin n → Bool) :
    B.Grow 2 (fun D => ∀ b : Bool, D.Model input (fun _ => b)) := by
  obtain ⟨D, e, d, wFalse⟩ := B.growConstant false
  obtain ⟨E, e', d', wTrue⟩ := D.growConstant true
  refine ⟨E, fun h => e' (e h), by omega, ?_⟩
  intro b
  cases b
  · exact ⟨_,wFalse.extend e', fun _ => rfl⟩
  · exact ⟨_,wTrue,fun _ => rfl⟩

abbrev LookupAddress (k : ℕ) (T : Type) :=
  ((T × Fin k) ⊕ (T × Fin k)) ⊕ ((ShortCode k × ShortCode k) × Fin k)

noncomputable def binaryLookupPlan {k : ℕ} {T : Type} (i : T) (bit : Fin k) :
    Formula (LookupAddress k T) :=
  Formula.readBinaryTable (fun j => .atom (.inl (.inl (i,j))))
    (fun j => .atom (.inl (.inr (i,j)))) (fun a b => .atom (.inr ((a,b),bit)))

def binaryLookupData {k : ℕ} {X T : Type} (left right : T → X → ShortCode k)
    (table : ShortCode k → ShortCode k → X → ShortCode k) :
    LookupAddress k T → X → Bool
  | .inl (.inl (i,j)) => fun x => left i x j
  | .inl (.inr (i,j)) => fun x => right i x j
  | .inr ((a,b),j) => fun x => table a b x j

def lookupBudget (k : ℕ) : ℕ := (2^k * 2^k) * (4*k+5)+1

theorem binaryLookupPlan_small (i : T) (j : Fin k) :
    (binaryLookupPlan i j).cost ≤ lookupBudget k := by
  have h := Formula.readBinaryTable_cost (A := LookupAddress k T)
    (fun j => Formula.atom (.inl (.inl (i,j))))
    (fun j => Formula.atom (.inl (.inr (i,j))))
    (fun a b => Formula.atom (.inr ((a,b),j))) 0
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => le_rfl)
  change (binaryLookupPlan i j).cost ≤ _ at h
  unfold lookupBudget
  have eq : 2*(k*(0+2)+1)+1+0+2 = 4*k+5 := by omega
  rwa [eq] at h

theorem modelBinaryLookup [Fintype T] (B : Bank n) (input : X → Fin n → Bool)
    (left right : T → X → ShortCode k) (table : ShortCode k → ShortCode k → X → ShortCode k)
    (hl : ∀ i, B.Code input (left i)) (hr : ∀ i, B.Code input (right i))
    (ht : ∀ a b, B.Code input (table a b)) :
    B.Grow (Fintype.card T * k * lookupBudget k) (fun D => ∀ i,
      D.Code input (fun x => table (left i x) (right i x) x)) := by
  have build := B.modelLayer input (binaryLookupData left right table)
    (T := T × Fin k) (fun address => by
      rcases address with ((⟨i,j⟩ | ⟨i,j⟩) | ⟨⟨a,b⟩,j⟩)
      · exact hl i j
      · exact hr i j
      · exact ht a b j)
    (fun p => binaryLookupPlan p.1 p.2) (lookupBudget k)
    (fun p => binaryLookupPlan_small p.1 p.2)
    (fun pair x => table (left pair.1 x) (right pair.1 x) x pair.2)
    (fun pair x => by
      rw [binaryLookupPlan, Formula.readBinaryTable_value]
      rfl)
  simpa [Code] using build

end Bank
end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux.Bank

variable {n m k : ℕ} {X T : Type}

noncomputable def selectPlan (i : T) (j : Fin m) :
    Formula (T ⊕ ((T × Fin m) ⊕ (T × Fin m))) :=
  Formula.branch (.atom (.inl i)) (.atom (.inr (.inl (i,j)))) (.atom (.inr (.inr (i,j))))

def selectData (guard : T → X → Bool) (yes no : T → X → ShortCode m) :
    (T ⊕ ((T × Fin m) ⊕ (T × Fin m))) → X → Bool
  | .inl i => guard i
  | .inr (.inl (i,j)) => fun x => yes i x j
  | .inr (.inr (i,j)) => fun x => no i x j

lemma modelCodeSelect [Fintype T] (B : Bank n) (input : X → Fin n → Bool)
    (guard : T → X → Bool) (yes no : T → X → ShortCode m)
    (hg : ∀ i, B.Model input (guard i)) (hy : ∀ i, B.Code input (yes i))
    (hn : ∀ i, B.Code input (no i)) :
    B.Grow (Fintype.card T*m*4) (fun D => ∀ i,
      D.Code input (fun x => bif guard i x then yes i x else no i x)) := by
  have build := B.modelLayer input (selectData guard yes no) (T := T × Fin m)
    (fun a => by
      rcases a with (i | ⟨i,j⟩ | ⟨i,j⟩)
      · exact hg i
      · exact hy i j
      · exact hn i j)
    (fun p => selectPlan p.1 p.2) 4
    (fun _ => Formula.branch_cost 0 le_rfl le_rfl le_rfl)
    (fun p x => (bif guard p.1 x then yes p.1 x else no p.1 x) p.2)
    (fun p x => by
      rw [selectPlan, Formula.branch_value]
      cases hc : guard p.1 x <;> simp [Formula.value, selectData, hc])
  simpa [Code] using build

theorem modelFolds [Fintype T] (B : Bank n) (input : X → Fin n → Bool)
    (op : ShortCode m → ShortCode m → X → ShortCode m) (unit : X → ShortCode m)
    (ht : ∀ a b, B.Code input (op a b)) (hu : B.Code input unit)
    (bits : T → X → ShortCode k) (gens : T → X → Fin k → ShortCode m)
    (hb : ∀ i, B.Code input (bits i)) (hg : ∀ i j, B.Code input (fun x => gens i x j)) :
    B.Grow (k * (Fintype.card T*m*lookupBudget m + Fintype.card T*m*4)) (fun D => ∀ i,
      D.Code input (fun x => foldWord (fun a b => op a b x) (unit x) k (gens i x) (bits i x))) := by
  induction k generalizing B with
  | zero =>
    simpa only [Nat.zero_mul, foldWord] using Grow.pure B (p := fun D => ∀ _, D.Code input unit) (fun _ => hu)
  | succ k ih =>
    let previous (i : T) (x : X) :=
      foldWord (fun a b => op a b x) (unit x) k (fun j => gens i x j.castSucc) (earlier (bits i x))
    have first := ih B ht hu (fun i x => earlier (bits i x))
      (fun i x j => gens i x j.castSucc) (fun i j => hb i j.castSucc) (fun i j => hg i j.castSucc)
    rw [Nat.succ_mul]
    refine first.bind ?_
    intro D ext old
    have new := modelBinaryLookup D input (fun i x => gens i x (Fin.last k)) previous op
      (fun i => (hg i (Fin.last k)).extend ext) old (fun a b => (ht a b).extend ext)
    refine new.bind ?_
    intro E e here
    exact modelCodeSelect E input (fun i x => bits i x (Fin.last k))
      (fun i x => op (gens i x (Fin.last k)) (previous i x) x) previous
      (fun i => (hb i (Fin.last k)).extend (fun h => e (ext h))) here
      (fun i => (old i).extend e)

end PEqualNP.Outside.L_lib_2535_aux.Bank

namespace PEqualNP.Outside.L_lib_2535_aux

namespace Compact

def prior {k : ℕ} : Compact (k+1) → Compact k
  | .extend p _ _ _ => p

def enabled {k : ℕ} : Compact (k+1) → Bool
  | .extend _ b _ _ => b

def squareCode {k : ℕ} : Compact (k+1) → ShortCode k
  | .extend _ _ s _ => s

def conjugateCode {k : ℕ} : Compact (k+1) → Fin k → ShortCode k
  | .extend _ _ _ c => c

lemma productStep {k : ℕ} (d : Compact (k+1)) (a b : ShortCode (k+1)) :
    wordMul d a b =
      if b (Fin.last k) then
        let q := foldWord (wordMul d.prior) (zeroWord k) k d.conjugateCode (earlier a)
        let tail := wordMul d.prior q (earlier b)
        bif a (Fin.last k) then Fin.snoc (wordMul d.prior d.squareCode tail) false
          else Fin.snoc tail true
      else Fin.snoc (wordMul d.prior (earlier a) (earlier b)) (a (Fin.last k)) := by
  cases d
  rfl

end Compact

namespace Bank

variable {n : ℕ} {X : Type}

lemma codeFixed {k : ℕ} (B : Bank n) (input : X → Fin n → Bool)
    (constant : ∀ b, B.Model input (fun _ => b)) (v : ShortCode k) :
    B.Code input (fun _ => v) :=
  fun j => constant (v j)

lemma codeSnoc {k : ℕ} {B : Bank n} {input : X → Fin n → Bool}
    {prev : X → ShortCode k} {new : X → Bool}
    (hp : B.Code input prev) (hb : B.Model input new) :
    B.Code input (fun x => Fin.snoc (prev x) (new x)) := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [Fin.snoc_last] using hb
  · simpa only [Fin.snoc_castSucc] using hp i

lemma Code.congrTable {k : ℕ} {B : Bank n} {input : X → Fin n → Bool}
    {f g : X → ShortCode k} (h : B.Code input f) (eq : ∀ x, f x = g x) : B.Code input g :=
  fun j => (h j).congr (fun x => congrFun (eq x) j)

def Description (B : Bank n) (input : X → Fin n → Bool) : (k : ℕ) → (X → Compact k) → Prop
  | 0, _ => True
  | k+1, d =>
    Description B input k (fun x => (d x).prior) ∧
    B.Model input (fun x => (d x).enabled) ∧
    B.Code input (fun x => (d x).squareCode) ∧
    ∀ j, B.Code input (fun x => (d x).conjugateCode j)

lemma Description.extend {k : ℕ} {B D : Bank n} {input : X → Fin n → Bool}
    {d : X → Compact k} (hd : Description B input k d) (e : B.Ext D) :
    Description D input k d := by
  induction k with
  | zero => trivial
  | succ k ih =>
    exact ⟨ih hd.1, hd.2.1.extend e, hd.2.2.1.extend e, fun j => (hd.2.2.2 j).extend e⟩

def foldStepBudget (k : ℕ) : ℕ :=
  k*(2^k*k*lookupBudget k + 2^k*k*4)

def tailStepBudget (k : ℕ) : ℕ :=
  (2^k*2^k)*k*lookupBudget k

def mulTableBudget : ℕ → ℕ
  | 0 => 0
  | k+1 => mulTableBudget k + (foldStepBudget k + (tailStepBudget k + tailStepBudget k))

theorem modelMulTable (B : Bank n) (input : X → Fin n → Bool)
    (constant : ∀ b, B.Model input (fun _ => b)) (k : ℕ) (d : X → Compact k)
    (fields : B.Description input k d) :
    B.Grow (mulTableBudget k) (fun D => ∀ a b, D.Code input (fun x => wordMul (d x) a b)) := by
  induction k generalizing B with
  | zero => exact Grow.pure B (fun _ _ j => Fin.elim0 j)
  | succ k ih =>
    let p := fun x => (d x).prior
    let sq := fun x => (d x).squareCode
    let cj := fun x => (d x).conjugateCode
    let op := fun a b x => wordMul (p x) a b
    let conjugated (a : ShortCode k) (x : X) := foldWord
      (fun a b => op a b x) (zeroWord k) k (cj x) a
    let tail (pair : ShortCode k × ShortCode k) (x : X) :=
      op (conjugated pair.1 x) pair.2 x
    change B.Grow (mulTableBudget k + (foldStepBudget k + (tailStepBudget k + tailStepBudget k))) _
    refine (ih B constant p fields.1).bind ?_
    intro D ext table
    have constants := fun b => (constant b).extend ext
    have makeFold := modelFolds (T := ShortCode k) D input op (fun _ => zeroWord k)
      table (D.codeFixed input constants _) (fun a _ => a) (fun _ x => cj x)
      (fun a => D.codeFixed input constants a) (fun _ j => (fields.2.2.2 j).extend ext)
    rw [wordCard] at makeFold
    refine makeFold.bind ?_
    intro E extendD allFolds
    have makeTails := modelBinaryLookup E input (fun pair : ShortCode k × ShortCode k => conjugated pair.1)
      (fun pair _ => pair.2) op (fun pair => allFolds pair.1)
      (fun pair => E.codeFixed input (fun b => (constants b).extend extendD) pair.2)
      (fun a b => (table a b).extend extendD)
    rw [Fintype.card_prod, wordCard] at makeTails
    refine makeTails.bind ?_
    intro F extendE tails
    have makeSquared := modelBinaryLookup F input (fun _ => sq) tail op
      (fun _ => (fields.2.2.1.extend ext).extend extendD |>.extend extendE)
      tails (fun a b => ((table a b).extend extendD).extend extendE)
    rw [Fintype.card_prod, wordCard] at makeSquared
    obtain ⟨V, extendF, cost, squared⟩ := makeSquared
    refine ⟨V, extendF, cost, ?_⟩
    intro a b
    have hConst (bit : Bool) := (((constants bit).extend extendD).extend extendE).extend extendF
    have prior (a b : ShortCode k) := (((table a b).extend extendD).extend extendE).extend extendF
    have t (pair : ShortCode k × ShortCode k) := (tails pair).extend extendF
    cases hb : b (Fin.last k) <;> cases ha : a (Fin.last k)
    · exact (codeSnoc (prior (earlier a) (earlier b)) (hConst false)).congrTable (fun x => by
        simp only [Compact.productStep, hb, ha, Bool.false_eq_true, if_false]
        rfl)
    · exact (codeSnoc (prior (earlier a) (earlier b)) (hConst true)).congrTable (fun x => by
        simp only [Compact.productStep, hb, ha, Bool.false_eq_true, if_false]
        rfl)
    · exact (codeSnoc (t (earlier a, earlier b)) (hConst true)).congrTable (fun x => by
        simp only [Compact.productStep, hb, ha, if_true, Bool.cond_false]
        rfl)
    · exact (codeSnoc (squared (earlier a, earlier b)) (hConst false)).congrTable (fun x => by
        simp only [Compact.productStep, hb, ha, if_true, Bool.cond_true]
        rfl)

end Bank
end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev ConnectedPorts (n : ℕ) := {w : Ports (Fin n) // Connected w}

noncomputable instance symmetryFintype {n : ℕ} (w : Ports (Fin n)) :
    Fintype (Symmetry w) := Fintype.ofFinite _

def labelAt {n : ℕ} (root : Fin n) (w : ConnectedPorts n) (g : Symmetry w.val) : Fin n :=
  g.val root

lemma labelAt_inj {n : ℕ} (root : Fin n) (w : ConnectedPorts n) :
    Function.Injective (labelAt root w) := symmetry_free w.property root

lemma labelAt_one {n : ℕ} (root : Fin n) (w : ConnectedPorts n) :
    labelAt root w 1 = root := rfl

def labelled {n : ℕ} (root : Fin n) (w : ConnectedPorts n) (y : Fin n) : Prop :=
  ∃ g : Symmetry w.val, labelAt root w g = y

def productRow {n : ℕ} (root : Fin n) (w : ConnectedPorts n) (a b c : Fin n) : Prop :=
  ∃ (g h : Symmetry w.val),
    labelAt root w g = a ∧ labelAt root w h = b ∧ labelAt root w (g*h) = c

lemma labelled_iff_action {n : ℕ} (root : Fin n) (w : ConnectedPorts n) (a : Fin n) :
    labelled root w a ↔ ∃ g : Equiv.Perm (Fin n), Commutes w.val g ∧ g root = a ∧ g root = a := by
  constructor
  · rintro ⟨g,eg⟩
    exact ⟨g.val,g.property,eg,eg⟩
  · rintro ⟨g,hg,eg,_⟩
    exact ⟨⟨g,hg⟩,eg⟩

lemma productRow_iff_action {n : ℕ} (root : Fin n) (w : ConnectedPorts n) (a b c : Fin n) :
    productRow root w a b c ↔ labelled root w b ∧
      ∃ g : Equiv.Perm (Fin n), Commutes w.val g ∧ g root = a ∧ g b = c := by
  constructor
  · rintro ⟨g,h,eg,eh,ec⟩
    refine ⟨⟨h,eh⟩,g.val,g.property,eg,?_⟩
    change h.val root = b at eh
    rw [←eh]
    exact ec
  · rintro ⟨⟨h,eh⟩,g,hg,eg,ec⟩
    refine ⟨⟨g,hg⟩,h,eg,eh,?_⟩
    change h.val root = b at eh
    change g (h.val root) = c
    rwa [eh]

lemma productRow_labels {n : ℕ} (root : Fin n) (w : ConnectedPorts n)
    (g h : Symmetry w.val) (c : Fin n) :
    productRow root w (labelAt root w g) (labelAt root w h) c ↔ labelAt root w (g*h) = c := by
  constructor
  · rintro ⟨g',h',eg,eh,ec⟩
    rw [← labelAt_inj root w eg, ← labelAt_inj root w eh]
    exact ec
  · exact fun ec => ⟨g,h,rfl,rfl,ec⟩

def encoderInput {n : ℕ} (w : ConnectedPorts n) : Fin (2*(n*n)) → Bool :=
  ActionTable.Proof2534.encode w.val

lemma encoderInput_bits {n : ℕ} (w : ConnectedPorts n) :
    List.ofFn (encoderInput w) = ActionTable.Proof2534.bits w.val :=
  ActionTable.Proof2534.encode_bits _

noncomputable def decides (P : Prop) : Bool := @decide P (Classical.propDecidable P)

@[simp] lemma decides_true (P : Prop) : decides P = true ↔ P := by simp [decides]

@[simp] lemma decides_false (P : Prop) : decides P = false ↔ ¬ P := by simp [decides]

lemma modelOfTruth {n : ℕ} {X : Type} {B : Bank n} {input : X → Fin n → Bool}
    {f : X → Bool} {P : X → Prop} (h : B.Model input f) (eq : ∀ x, f x = true ↔ P x) :
    B.Model input (fun x => decides (P x)) := by
  apply h.congr
  intro x
  exact Bool.eq_iff_iff.mpr ((eq x).trans (decides_true _).symm)

lemma actionBank {n : ℕ} (root : Fin n) :
    ∃ B : Bank (2*(n*n)), B.gates.length ≤ 100*(n+1)^7 ∧
      ∀ y u v : Fin n, B.Model encoderInput (fun w : ConnectedPorts n =>
        decides (∃ g, Commutes w.val g ∧ g root = y ∧ g u = v)) := by
  obtain ⟨gates,out,mono,back,size,bounds,spec⟩ :=
    ActionTable.root_table n root
  let B : Bank (2*(n*n)) := ⟨gates,by
    intro g hg
    obtain ⟨left | right,arity⟩ := mono g hg
    · exact ⟨by simp [left],arity⟩
    · exact ⟨by simp [right],arity⟩,
    by simpa only [Nat.mul_assoc] using back⟩
  refine ⟨B,size,fun y u v => ?_⟩
  refine modelOfTruth (f := fun w => B.val (out y u v) (encoderInput w)) ?_ ?_
  · have range := (bounds y u v).1
    exact ⟨B.val (out y u v), ⟨B.dep (out y u v),out y u v,
      by simpa only [Nat.mul_assoc] using range,le_rfl,fun _ => rfl⟩, fun _ => rfl⟩
  · intro w
    change (⟨gates,out y u v⟩ : Circuit).eval (List.ofFn (encoderInput w)) = true ↔ _
    rw [encoderInput_bits]
    exact spec w.val w.property y u v

lemma labelledModels {n : ℕ} {root : Fin n} {B : Bank (2*(n*n))}
    (actions : ∀ y u v : Fin n, B.Model encoderInput (fun w : ConnectedPorts n =>
      decides (∃ g, Commutes w.val g ∧ g root = y ∧ g u = v))) (a : Fin n) :
    B.Model encoderInput (fun w : ConnectedPorts n => decides (labelled root w a)) := by
  apply modelOfTruth (actions a root a)
  intro w
  exact (decides_true _).trans (labelled_iff_action root w a).symm

lemma productModels {n : ℕ} {root : Fin n} {B : Bank (2*(n*n))}
    (actions : ∀ y u v : Fin n, B.Model encoderInput (fun w : ConnectedPorts n =>
      decides (∃ g, Commutes w.val g ∧ g root = y ∧ g u = v))) :
    B.Grow (n^3) (fun D => ∀ a b c : Fin n,
      D.Model encoderInput (fun w : ConnectedPorts n => decides (productRow root w a b c))) := by
  let inputs (a : Fin n × Fin n × Fin n) (useLabelled : Bool) (w : ConnectedPorts n) :=
    bif useLabelled then decides (labelled root w a.2.1)
    else decides (∃ g, Commutes w.val g ∧ g root = a.1 ∧ g a.2.1 = a.2.2)
  have build := B.modelLayer encoderInput (fun d : (Fin n × Fin n × Fin n) × Bool => inputs d.1 d.2)
    (fun a => by
      rcases a with ⟨⟨a,b,c⟩,q⟩
      cases q
      · exact actions a b c
      · exact labelledModels actions b)
    (fun a => Formula.meet (.atom (a,true)) (.atom (a,false))) 1 (fun _ => le_rfl)
    (fun (a : Fin n × Fin n × Fin n) w => decides (productRow root w a.1 a.2.1 a.2.2))
    (fun a w => Bool.eq_iff_iff.mpr (by
      simp only [Formula.value, inputs, Bool.cond_true, Bool.cond_false, Bool.and_eq_true, decides_true]
      exact (productRow_iff_action root w a.1 a.2.1 a.2.2).symm))
  refine build.weaken (by simp [pow_succ, Nat.mul_assoc]) ?_
  exact fun D h a b c => h (a,b,c)

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

variable {t : ℕ}

abbrev EncLabel (t : ℕ) := Fin (2^t)
abbrev EncContext (t : ℕ) := ConnectedPorts (2^t)
abbrev EncBank (t : ℕ) := Bank (2*(2^t*2^t))

def rootAt (t : ℕ) : EncLabel t := ⟨0, by positivity⟩
abbrev selectedLabel {t : ℕ} := labelAt (rootAt t)
abbrev encPred {t : ℕ} (B : EncBank t) (f : EncContext t → Prop) :=
  B.Model encoderInput (fun x => decides (f x))

lemma symSize (w : EncContext t) : Nat.card (Symmetry w.val) ∣ 2^t := by
  simpa [Nat.card_eq_fintype_card] using symmetry_card_dvd w.property

lemma powerGroup (w : EncContext t) : IsPGroup 2 (Symmetry w.val) :=
  IsPGroup.of_card_dvd_pow (symSize w)

lemma symBound (w : EncContext t) : Nat.card (Symmetry w.val) ≤ 2^t :=
  Nat.le_of_dvd (by positivity) (symSize w)

abbrev encGroup (w : EncContext t) : EncLabel t → Prop := labelled (rootAt t) w
abbrev encProd (w : EncContext t) : EncLabel t → EncLabel t → EncLabel t → Prop :=
  productRow (rootAt t) w

def wordRow (w : EncContext t) (k : ℕ) (word : ShortCode k) (y : EncLabel t) : Prop :=
  formValid (selectedLabel w) k word ∧ selectedLabel w (formVal (selectedLabel w) k word) = y

def oldMember (w : EncContext t) (k : ℕ) (y : EncLabel t) : Prop :=
  ∃ a : Symmetry w.val, selectedLabel w a = y ∧ a ∈ (stages (selectedLabel w) k).grp

lemma oldMember_labels (w : EncContext t) (k : ℕ) (a : Symmetry w.val) :
    oldMember w k (selectedLabel w a) ↔ a ∈ (stages (selectedLabel w) k).grp := by
  constructor
  · rintro ⟨b,eq,hb⟩
    rwa [← labelAt_inj (rootAt t) w eq]
  · exact fun ha => ⟨a,rfl,ha⟩

lemma oldMember_words (w : EncContext t) (k : ℕ) (y : EncLabel t) :
    oldMember w k y ↔ ∃ word : ShortCode k, wordRow w k word y := by
  constructor
  · rintro ⟨a,ea,ha⟩
    obtain ⟨bits,hb,eq⟩ := form_surj (selectedLabel w) (powerGroup w) k a ha
    exact ⟨bits,hb,(congrArg (selectedLabel w) eq).trans ea⟩
  · rintro ⟨bits,hb,ea⟩
    exact ⟨_,ea,form_mem (selectedLabel w) (powerGroup w) k bits⟩

def stepCandidate (w : EncContext t) (k : ℕ) (a : EncLabel t) : Prop :=
  ∃ g : Symmetry w.val, selectedLabel w g = a ∧ Admissible (stages (selectedLabel w) k).grp g

def stepChoice (w : EncContext t) (k : ℕ) (a : EncLabel t) : Prop :=
  selectedLabel w (chosen (selectedLabel w) (stages (selectedLabel w) k)) = a

lemma stepCandidate_test (w : EncContext t) (k : ℕ) (a : EncLabel t) :
    stepCandidate w k a ↔ encGroup w a ∧ ¬ oldMember w k a ∧
      (∀ b, encProd w a a b → oldMember w k b) ∧
      (∀ x y z b, encProd w x a y → encProd w a x z →
        encProd w b z y → oldMember w k b) := by
  constructor
  · rintro ⟨g,eq,hg⟩
    subst a
    refine ⟨⟨g,rfl⟩, (oldMember_labels w k g).not.mpr hg.1, ?_, ?_⟩
    · intro b h
      have e := (productRow_labels _ _ g g _).mp h
      rw [← e, oldMember_labels]
      exact hg.2.1
    · rintro x y z b ⟨c,g',hc,hg',hy⟩ ⟨g'',c',hg'',hc',hz⟩ ⟨d,h,hd,hh,cross⟩
      have e₁ := labelAt_inj (rootAt t) w hg'
      have e₂ := labelAt_inj (rootAt t) w hg''
      have e₃ := labelAt_inj (rootAt t) w (hc'.trans hc.symm)
      subst g'
      subst g''
      subst c'
      have eh := labelAt_inj (rootAt t) w (hh.trans hz.symm)
      have ep := labelAt_inj (rootAt t) w (cross.trans hy.symm)
      rw [eh] at ep
      have ed : d = c*g*c⁻¹*g⁻¹ := by
        calc
          d = (d*(g*c))*(g*c)⁻¹ := by group
          _ = c*g*c⁻¹*g⁻¹ := by rw [ep]; group
      rw [← hd, oldMember_labels, ed]
      exact hg.2.2 c
  · rintro ⟨⟨g,eq⟩,outside,square,conj⟩
    subst a
    refine ⟨g,rfl,(oldMember_labels w k g).not.mp outside, ?_, ?_⟩
    · exact (oldMember_labels w k _).mp (square _ ⟨g,g,rfl,rfl,rfl⟩)
    · intro c
      let d := c*g*c⁻¹*g⁻¹
      apply (oldMember_labels w k d).mp
      exact conj (selectedLabel w c) (selectedLabel w (c*g)) (selectedLabel w (g*c))
        (selectedLabel w d) ⟨c,g,rfl,rfl,rfl⟩ ⟨g,c,rfl,rfl,rfl⟩
        ⟨d,g*c,rfl,rfl,congrArg (selectedLabel w) (by dsimp [d]; group)⟩

lemma stepActive_exists (w : EncContext t) (k : ℕ) :
    (∃ a, stepCandidate w k a) ↔ (stages (selectedLabel w) k).grp ≠ ⊤ := by
  constructor
  · rintro ⟨_,g,_,hg⟩ top
    exact hg.1 (by simp [top])
  · intro proper
    obtain ⟨g,hg⟩ := smallest_exists (selectedLabel w) (powerGroup w) _ proper
    exact ⟨selectedLabel w g,g,rfl,hg.1⟩

lemma stepChoice_test (w : EncContext t) (k : ℕ) (a : EncLabel t) :
    stepChoice w k a ↔
      (stepCandidate w k a ∧ ∀ b, b < a → ¬ stepCandidate w k b) ∨
      (a = rootAt t ∧ ¬ ∃ b, stepCandidate w k b) := by
  classical
  by_cases top : (stages (selectedLabel w) k).grp = ⊤
  · have none : ¬∃ b, stepCandidate w k b := fun h => (stepActive_exists w k).mp h top
    have no : ¬ stepCandidate w k a := fun h => none ⟨a,h⟩
    simp [stepChoice,chosen_top top,labelAt_one,none,no,eq_comm]
  · have actual := chosen_smallest (smallest_exists (selectedLabel w) (powerGroup w) _ top)
    have existsC := (stepActive_exists w k).mpr top
    simp only [existsC,not_true_eq_false,and_false,or_false]
    constructor
    · intro h
      unfold stepChoice at h
      refine ⟨⟨_,h,actual.1⟩, ?_⟩
      rintro b lt ⟨g,eg,hg⟩
      exact not_lt_of_ge (by rw [←h,←eg]; exact actual.2 g hg) lt
    · rintro ⟨⟨g,eg,hg⟩,least⟩
      change selectedLabel w (chosen (selectedLabel w) (stages (selectedLabel w) k)) = a
      apply le_antisymm (by rw [←eg]; exact actual.2 g hg)
      apply le_of_not_gt
      intro lt
      exact least _ lt ⟨_,rfl,actual.1⟩

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

lemma bool_not_true (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b <;> decide

namespace Formula

def implies {A : Type} (a b : Formula A) : Formula A := .join (.neg a) b

@[simp] lemma negate_true {A : Type} (inputs : A → Bool) (p : Formula A) :
    (Formula.neg p).value inputs = true ↔ p.value inputs ≠ true := by
  cases h : p.value inputs <;> simp [value,h]

@[simp] lemma implication_true {A : Type} (inputs : A → Bool) (p q : Formula A) :
    (implies p q).value inputs = true ↔ (p.value inputs = true → q.value inputs = true) := by
  cases hp : p.value inputs <;> cases hq : q.value inputs <;> simp [implies,value,hp,hq]

end Formula

lemma Bank.modelPredLayer {n : ℕ} {X A T : Type} [Fintype T]
    (B : Bank n) (input : X → Fin n → Bool)
    (data : A → X → Prop) (hw : ∀ a, B.Model input (fun x => decides (data a x)))
    (plan : T → Formula A) (bound : ℕ) (small : ∀ i, (plan i).cost ≤ bound)
    (out : T → X → Prop)
    (sound : ∀ i x, (plan i).value (fun a => decides (data a x)) = true ↔ out i x) :
    B.Grow (Fintype.card T * bound) (fun D => ∀ i, D.Model input (fun x => decides (out i x))) :=
  B.modelLayer input (fun a x => decides (data a x)) hw plan bound small
    (fun i x => decides (out i x)) (fun i x => Bool.eq_iff_iff.mpr ((sound i x).trans (decides_true _).symm))

variable {t : ℕ}

lemma oldMemberCircuit (B : EncBank t) (k : ℕ)
    (previous : ∀ b y, encPred B (fun w => wordRow w k b y)) :
    B.Grow (2^t*(2^k+1)) (fun D => ∀ y, encPred D (fun w => oldMember w k y)) := by
  let plan (y : EncLabel t) : Formula (ShortCode k × EncLabel t) :=
    Formula.some fun b => .atom (b,y)
  have make := B.modelPredLayer encoderInput (fun (a : ShortCode k × EncLabel t) w => wordRow w k a.1 a.2)
    (fun a => previous a.1 a.2) plan (2^k+1) (fun y => by
      simpa only [wordCard,Nat.zero_add,Nat.mul_one] using
        Formula.some_cost (fun b : ShortCode k => Formula.atom (b,y)) 0 (fun _ => le_rfl))
    (fun y w => oldMember w k y) (fun y w => by
      simp only [plan,Formula.some_true,Formula.value,decides_true]
      exact (oldMember_words w k y).symm)
  simpa only [Fintype.card_fin] using make

inductive CandidateAtom (t : ℕ)
  | groupMember (a : EncLabel t)
  | old (a : EncLabel t)
  | product (a b c : EncLabel t)

def candidateData (k : ℕ) : CandidateAtom t → EncContext t → Prop
  | .groupMember a, w => encGroup w a
  | .old a, w => oldMember w k a
  | .product a b c, w => encProd w a b c

noncomputable def candidatePlan (a : EncLabel t) : Formula (CandidateAtom t) :=
  let p x y z := Formula.atom (.product x y z)
  let h x := Formula.atom (.old x)
  let sq := Formula.every fun b => Formula.implies (p a a b) (h b)
  let conj := Formula.every fun (r : EncLabel t × EncLabel t × EncLabel t × EncLabel t) =>
    Formula.implies (p r.1 a r.2.1)
      (Formula.implies (p a r.1 r.2.2.1) (Formula.implies (p r.2.2.2 r.2.2.1 r.2.1) (h r.2.2.2)))
  .meet (.atom (.groupMember a)) (.meet (.neg (h a)) (.meet sq conj))

def candidateBudget (n : ℕ) : ℕ := 4 + (3*n+1) + (7*(n*n*n*n)+1)

lemma candidatePlan_cost (a : EncLabel t) : (candidatePlan a).cost ≤ candidateBudget (2^t) := by
  let p (x y z : EncLabel t) : Formula (CandidateAtom t) := .atom (.product x y z)
  let h (x : EncLabel t) : Formula (CandidateAtom t) := .atom (.old x)
  have sq := Formula.every_cost (fun (b : EncLabel t) => Formula.implies (p a a b) (h b)) 2
    (fun _ => le_rfl)
  have cj := Formula.every_cost (fun (r : EncLabel t × EncLabel t × EncLabel t × EncLabel t) =>
    Formula.implies (p r.1 a r.2.1)
      (Formula.implies (p a r.1 r.2.2.1) (Formula.implies (p r.2.2.2 r.2.2.1 r.2.1) (h r.2.2.2)))) 6
    (fun _ => le_rfl)
  simp only [Fintype.card_prod,Fintype.card_fin] at sq cj
  simp only [candidatePlan,Formula.cost,candidateBudget]
  rw [Nat.mul_comm (2^t) 3] at sq
  rw [Nat.mul_comm _ 7] at cj
  dsimp only [p,h] at sq cj
  simp only [Nat.mul_assoc] at cj ⊢
  omega

lemma candidateCircuit (B : EncBank t) (k : ℕ)
    (members : ∀ y, encPred B (fun w => encGroup w y))
    (products : ∀ a b c, encPred B (fun w => encProd w a b c))
    (old : ∀ y, encPred B (fun w => oldMember w k y)) :
    B.Grow (2^t*candidateBudget (2^t)) (fun D => ∀ y, encPred D (fun w => stepCandidate w k y)) := by
  have make := B.modelPredLayer encoderInput (candidateData k) (fun i => by
      cases i with
      | groupMember a => exact members a
      | old a => exact old a
      | product a b c => exact products a b c)
    candidatePlan (candidateBudget (2^t)) candidatePlan_cost
    (fun y w => stepCandidate w k y) (fun y w => by
      simp only [candidatePlan,Formula.value,Formula.every_true,Formula.implication_true,
        bool_not_true, Bool.and_eq_true,candidateData,decides_true,Prod.forall]
      exact (stepCandidate_test w k y).symm)
  simpa only [Fintype.card_fin] using make

noncomputable def choicePlan (slot : Option (EncLabel t)) : Formula (EncLabel t) :=
  let seen := Formula.some Formula.atom
  match slot with
  | none => seen
  | some a =>
    let lower := Formula.every fun b =>
      if b < a then Formula.neg (Formula.atom b) else Formula.fixed true
    .join (.meet (.atom a) lower)
      (.meet (.fixed (decide (a = rootAt t))) (.neg seen))

def chosenOutput (w : EncContext t) (k : ℕ) (slot : Option (EncLabel t)) : Prop :=
  match slot with
  | none => (stages (selectedLabel w) k).grp ≠ ⊤
  | some a => stepChoice w k a

lemma choicePlan_cost (slot : Option (EncLabel t)) :
    (choicePlan slot).cost ≤ 3*2^t+8 := by
  have any := Formula.some_cost (A := EncLabel t) (T := EncLabel t) Formula.atom 0
    (fun _ => le_rfl)
  simp only [Fintype.card_fin,Nat.zero_add,Nat.mul_one] at any
  cases slot with
  | none => exact any.trans (by omega)
  | some a =>
    have all := Formula.every_cost (A := EncLabel t)
      (fun b => if b<a then Formula.neg (.atom b) else Formula.fixed true) 1 (fun b => by
        split <;> exact le_rfl)
    simp only [Fintype.card_fin] at all
    simp only [choicePlan,Formula.cost]
    omega

lemma choiceCircuit (B : EncBank t) (k : ℕ)
    (candidates : ∀ y, encPred B (fun w => stepCandidate w k y)) :
    B.Grow ((2^t+1)*(3*2^t+8)) (fun D => ∀ s, encPred D (fun w => chosenOutput w k s)) := by
  have make := B.modelPredLayer encoderInput (fun a w => stepCandidate w k a)
    candidates choicePlan (3*2^t+8) choicePlan_cost (fun slot w => chosenOutput w k slot)
    (fun slot w => by
      cases slot with
      | none =>
        simp only [choicePlan,chosenOutput,Formula.some_true,Formula.value,decides_true]
        exact stepActive_exists w k
      | some a =>
        simp only [choicePlan,chosenOutput,Formula.value,Bool.or_eq_true,Bool.and_eq_true,
          Formula.some_true,Formula.every_true,bool_not_true,decides_true,decide_eq_true_eq]
        have lower : (∀ b : EncLabel t,
              ((if b<a then Formula.neg (Formula.atom b) else Formula.fixed true) :
                Formula (EncLabel t)).value (fun c => decides (stepCandidate w k c)) = true) ↔
            (∀ b, b<a → ¬ stepCandidate w k b) := by
          apply forall_congr'
          intro b
          by_cases hb : b<a <;> simp [hb,Formula.value]
        rw [lower,stepChoice_test])
  simpa only [Fintype.card_option,Fintype.card_fin] using make

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

variable {t : ℕ}

noncomputable abbrev chosenFor (w : EncContext t) (k : ℕ) :=
  chosen (selectedLabel w) (stages (selectedLabel w) k)

lemma wordRow_next (w : EncContext t) (k : ℕ) (b : ShortCode (k+1)) (y : EncLabel t) :
    wordRow w (k+1) b y ↔
      if b (Fin.last k) then
        chosenOutput w k none ∧ ∃ a x, stepChoice w k a ∧
          wordRow w k (earlier b) x ∧ encProd w a x y
      else wordRow w k (earlier b) y := by
  classical
  cases hb : b (Fin.last k) with
  | false => simp [wordRow, formValid, formVal, hb]
  | true =>
    simp only [hb, if_true, wordRow, formValid, formVal, Bool.true_eq_false, imp_false,
      Bool.cond_true, chosenOutput]
    constructor
    · rintro ⟨⟨good,act⟩,eq⟩
      exact ⟨act,_,_,rfl,⟨good,rfl⟩,_,_,rfl,rfl,eq⟩
    · rintro ⟨act,a,x,ea,⟨good,ex⟩,prod⟩
      unfold stepChoice at ea
      subst a
      subst x
      exact ⟨⟨good,act⟩,(productRow_labels _ _ _ _ _).mp prod⟩

lemma writeForm_test (w : EncContext t) (k : ℕ) (g : Symmetry w.val)
    (hg : g ∈ (stages (selectedLabel w) k).grp) (j : Fin k) :
    writeForm (selectedLabel w) (powerGroup w) k g hg j = true ↔
      ∃ b, wordRow w k b (selectedLabel w g) ∧ b j = true := by
  have spec := writeForm_correct (selectedLabel w) (powerGroup w) k g hg
  constructor
  · exact fun bit => ⟨_,⟨spec.1,congrArg (selectedLabel w) spec.2⟩,bit⟩
  · rintro ⟨b,⟨valid,eq⟩,bit⟩
    have same := (labelAt_inj (rootAt t) w) eq
    have e := form_eq (selectedLabel w) (powerGroup w) k _ _ spec.1 valid (spec.2.trans same.symm)
    rwa [e]

lemma squareBit_test (w : EncContext t) (k : ℕ) (j : Fin k) :
    stageSquare (selectedLabel w) (powerGroup w) k j = true ↔
      ∃ (a y : EncLabel t) (b : ShortCode k), stepChoice w k a ∧
        encProd w a a y ∧ wordRow w k b y ∧ b j = true := by
  rw [stageSquare, writeForm_test]
  constructor
  · rintro ⟨b,good,bit⟩
    exact ⟨_,_,b,rfl,⟨_,_,rfl,rfl,rfl⟩,good,bit⟩
  · rintro ⟨a,y,b,ea,p,good,bit⟩
    unfold stepChoice at ea
    subst a
    have yEq := (productRow_labels _ _ _ _ _).mp p
    exact ⟨b,Eq.mp (congrArg (wordRow w k b) yEq.symm) good,bit⟩

def generatorRow (w : EncContext t) {k : ℕ} (j : Fin k) (a : EncLabel t) : Prop :=
  selectedLabel w (wordGens (selectedLabel w) j) = a

lemma conjugateBit_test (w : EncContext t) (k : ℕ) (j bit : Fin k) :
    stageConjugate (selectedLabel w) (powerGroup w) j bit = true ↔
      ∃ (a g y u : EncLabel t) (b : ShortCode k), stepChoice w k a ∧
        generatorRow w j g ∧ encProd w g a u ∧ encProd w a y u ∧ wordRow w k b y ∧ b bit = true := by
  rw [stageConjugate, writeForm_test]
  let a := chosenFor w k
  let g := wordGens (selectedLabel w) j
  let c := a⁻¹*g*a
  have eq : a*c = g*a := by dsimp [c]; group
  constructor
  · rintro ⟨b,good,bit⟩
    exact ⟨selectedLabel w a,selectedLabel w g,selectedLabel w c,selectedLabel w (g*a),b,
      rfl,rfl,⟨g,a,rfl,rfl,rfl⟩,⟨a,c,rfl,rfl,congrArg (selectedLabel w) eq⟩,good,bit⟩
  · rintro ⟨aL,gL,y,u,b,ea,eg,left,⟨a',c',ea',ec',ep⟩,good,last⟩
    unfold stepChoice at ea
    unfold generatorRow at eg
    subst aL
    subst gL
    have sameA := labelAt_inj (rootAt t) w ea'
    have leftP := (productRow_labels _ _ _ _ _).mp left
    have p : a*c' = g*a := labelAt_inj (rootAt t) w (by simpa only [sameA] using ep.trans leftP.symm)
    have e : c'=c := mul_left_cancel (p.trans eq.symm)
    have hc : selectedLabel w c = y := e ▸ ec'
    exact ⟨b,hc ▸ good,last⟩

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

variable {t : ℕ}

inductive StageAtom (t k : ℕ)
  | previous (bits : ShortCode k) (y : EncLabel t)
  | selection (slot : Option (EncLabel t))
  | generator (j : Fin k) (y : EncLabel t)
  | multiply (a b c : EncLabel t)

abbrev StageSlot (t k : ℕ) :=
  (ShortCode (k+1) × EncLabel t) ⊕ (Fin k ⊕ (Fin k × Fin k))

def stageData (k : ℕ) : StageAtom t k → EncContext t → Prop
  | .previous bits a, w => wordRow w k bits a
  | .selection slot, w => chosenOutput w k slot
  | .generator j a, w => generatorRow w j a
  | .multiply a b c, w => encProd w a b c

def stageResult (k : ℕ) : StageSlot t k → EncContext t → Prop
  | .inl (bits,y), w => wordRow w (k+1) bits y
  | .inr (.inl j), w => stageSquare (selectedLabel w) (powerGroup w) k j = true
  | .inr (.inr (j,h)), w => stageConjugate (selectedLabel w) (powerGroup w) j h = true

noncomputable def newWordPlan {k : ℕ} (b : ShortCode (k+1)) (y : EncLabel t) :
    Formula (StageAtom t k) :=
  if b (Fin.last k) then
    .meet (.atom (.selection none)) (Formula.some fun (p : EncLabel t × EncLabel t) =>
      .meet (.atom (.selection (some p.1)))
        (.meet (.atom (.previous (earlier b) p.2)) (.atom (.multiply p.1 p.2 y))))
  else .atom (.previous (earlier b) y)

noncomputable def newSquarePlan {k : ℕ} (j : Fin k) : Formula (StageAtom t k) :=
  Formula.some fun (p : EncLabel t × EncLabel t × ShortCode k) =>
    .meet (.atom (.selection (some p.1))) (.meet (.atom (.multiply p.1 p.1 p.2.1))
      (.meet (.atom (.previous p.2.2 p.2.1)) (.fixed (p.2.2 j))))

noncomputable def newConjugatePlan {k : ℕ} (j h : Fin k) : Formula (StageAtom t k) :=
  Formula.some fun (p : EncLabel t × EncLabel t × EncLabel t × EncLabel t × ShortCode k) =>
    .meet (.atom (.selection (some p.1))) (.meet (.atom (.generator j p.2.1))
      (.meet (.atom (.multiply p.2.1 p.1 p.2.2.2.1)) (.meet (.atom (.multiply p.1 p.2.2.1 p.2.2.2.1))
        (.meet (.atom (.previous p.2.2.2.2 p.2.2.1)) (.fixed (p.2.2.2.2 h))))))

noncomputable def newStagePlan {k : ℕ} : StageSlot t k → Formula (StageAtom t k)
  | .inl (b,y) => newWordPlan b y
  | .inr (.inl j) => newSquarePlan j
  | .inr (.inr (j,h)) => newConjugatePlan j h

lemma newStagePlan_correct {k : ℕ} (slot : StageSlot t k) (w : EncContext t) :
    (newStagePlan slot).value (fun a => decides (stageData k a w)) = true ↔ stageResult k slot w := by
  rcases slot with (⟨b,y⟩ | j | ⟨j,h⟩)
  · simp only [newStagePlan,newWordPlan,stageResult,wordRow_next]
    cases hb : b (Fin.last k) <;> simp only [hb, Bool.false_eq_true, if_false, if_true, Formula.value,
      Formula.some_true, Bool.and_eq_true, stageData, chosenOutput, decides_true, Prod.exists]
  · simp only [newStagePlan,newSquarePlan,stageResult,Formula.some_true,Formula.value,
      Bool.and_eq_true,stageData,chosenOutput,decides_true,Prod.exists]
    exact (squareBit_test w k j).symm
  · simp only [newStagePlan,newConjugatePlan,stageResult,Formula.some_true,Formula.value,
      Bool.and_eq_true,stageData,chosenOutput,decides_true,Prod.exists]
    exact (conjugateBit_test w k j h).symm

def stageFinishBudget (n k : ℕ) : ℕ :=
  (n*n*3+2) + (n*(n*2^k)*5+1) + (n*(n*(n*(n*2^k)))*7+1)

lemma newStagePlan_cost {k : ℕ} (slot : StageSlot t k) :
    (newStagePlan slot).cost ≤ stageFinishBudget (2^t) k := by
  rcases slot with (⟨b,y⟩ | j | ⟨j,h⟩)
  · dsimp only [newStagePlan,newWordPlan]
    split
    · have cost := Formula.some_cost
        (fun (p : EncLabel t × EncLabel t) =>
          (Formula.meet (.atom (.selection (some p.1)))
            (.meet (.atom (.previous (earlier b) p.2)) (.atom (.multiply p.1 p.2 y))) :
              Formula (StageAtom t k))) 2 (fun _ => le_rfl)
      simp only [Fintype.card_prod,Fintype.card_fin] at cost
      simp only [Formula.cost,stageFinishBudget]
      omega
    · exact Nat.zero_le _
  · dsimp only [newStagePlan,newSquarePlan]
    refine le_trans (Formula.some_cost _ 4 (fun _ => le_rfl)) ?_
    simp only [Fintype.card_prod,Fintype.card_fin,wordCard,stageFinishBudget]
    omega
  · dsimp only [newStagePlan,newConjugatePlan]
    refine le_trans (Formula.some_cost _ 6 (fun _ => le_rfl)) ?_
    simp only [Fintype.card_prod,Fintype.card_fin,wordCard,stageFinishBudget]
    omega

def stageFinishCost (n k : ℕ) : ℕ :=
  (2^(k+1)*n + (k+k*k))*stageFinishBudget n k

lemma newStageCircuit (B : EncBank t) (k : ℕ)
    (prev : ∀ b y, encPred B (fun w => wordRow w k b y))
    (pick : ∀ s, encPred B (fun w => chosenOutput w k s))
    (gens : ∀ j : Fin k, ∀ y, encPred B (fun w => generatorRow w j y))
    (prod : ∀ a b c, encPred B (fun w => encProd w a b c)) :
    B.Grow (stageFinishCost (2^t) k) (fun D => ∀ slot, encPred D (fun w => stageResult k slot w)) := by
  have create := B.modelPredLayer encoderInput (stageData k) (fun a => by
      cases a with
      | previous b y => exact prev b y
      | selection s => exact pick s
      | generator j y => exact gens j y
      | multiply a b c => exact prod a b c)
    newStagePlan (stageFinishBudget (2^t) k) newStagePlan_cost (stageResult k) newStagePlan_correct
  simpa only [stageFinishCost,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,wordCard] using create

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

variable {t : ℕ}

def encodedStages (B : EncBank t) (k : ℕ) : Prop :=
  ∀ i : Fin k,
    B.Model encoderInput (fun w : EncContext t => stageActive (selectedLabel w) i.val) ∧
    (∀ j : Fin i.val, B.Model encoderInput (fun w : EncContext t =>
      stageSquare (selectedLabel w) (powerGroup w) i.val j)) ∧
    ∀ j h : Fin i.val, B.Model encoderInput (fun w : EncContext t =>
      stageConjugate (selectedLabel w) (powerGroup w) j h)

def encoderState (B : EncBank t) (k : ℕ) : Prop :=
  (∀ b y, encPred B (fun w => wordRow w k b y)) ∧
  (∀ j : Fin k, ∀ y, encPred B (fun w => generatorRow w j y)) ∧
  encodedStages B k

def encoderStepBudget (n k : ℕ) : ℕ :=
  n*(2^k+1) + (n*candidateBudget n + ((n+1)*(3*n+8) + stageFinishCost n k))

def encoderBudget (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => encoderBudget t k + encoderStepBudget (2^t) k

lemma encoderStages (B : EncBank t)
    (const : ∀ b : Bool, B.Model encoderInput (fun _ : EncContext t => b))
    (members : ∀ y, encPred B (fun w => encGroup w y))
    (products : ∀ a b c, encPred B (fun w => encProd w a b c)) (k : ℕ) :
    B.Grow (encoderBudget t k) (fun D => encoderState D k) := by
  induction k with
  | zero =>
    refine Bank.Grow.pure B ⟨?_, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    intro word y
    apply modelOfTruth (const (decides (rootAt t = y)))
    intro w
    simp [wordRow,formValid,formVal,labelAt_one]
  | succ k ih =>
    change B.Grow (encoderBudget t k + encoderStepBudget (2^t) k) _
    refine ih.bind ?_
    intro D ext state
    have mem := fun y => (members y).extend ext
    have prod := fun a b c => (products a b c).extend ext
    unfold encoderStepBudget
    refine (oldMemberCircuit D k state.1).bind ?_
    intro E e old
    refine (candidateCircuit E k (fun y => (mem y).extend e)
      (fun a b c => (prod a b c).extend e) old).bind ?_
    intro F f candidates
    refine (choiceCircuit F k candidates).bind ?_
    intro V v choices
    have oldWords : ∀ b y, encPred V (fun w => wordRow w k b y) :=
      fun b y => (((state.1 b y).extend e).extend f).extend v
    have oldGens : ∀ (j : Fin k) y, encPred V (fun w => generatorRow w j y) :=
      fun j y => (((state.2.1 j y).extend e).extend f).extend v
    have table := fun a b c => (((prod a b c).extend e).extend f).extend v
    obtain ⟨Z,z,cost,next⟩ := newStageCircuit V k oldWords choices oldGens table
    refine ⟨Z,z,cost,fun b a => next (.inl (b,a)),?_,?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact fun y => (choices (some y)).extend z
      · exact fun y => (oldGens i y).extend z
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · refine ⟨((choices none).extend z).congr (fun w => ?_), ?_, ?_⟩
        · apply Bool.eq_iff_iff.mpr
          simp [chosenOutput,stageActive]
        · intro bit
          refine (next (.inr (.inl bit))).congr ?_
          intro w
          exact Bool.eq_iff_iff.mpr (decides_true _)
        · intro i bit
          refine (next (.inr (.inr (i,bit)))).congr ?_
          intro w
          exact Bool.eq_iff_iff.mpr (decides_true _)
      · have e' : D.Ext Z := fun h => z (v (f (e h)))
        exact ⟨((state.2.2 i).1).extend e',
          fun p => ((state.2.2 i).2.1 p).extend e',
          fun p q => ((state.2.2 i).2.2 p q).extend e'⟩

lemma flatModels (B : EncBank t)
    (const : ∀ b : Bool, B.Model encoderInput (fun _ : EncContext t => b))
    (fields : encodedStages B t) (slot : Field t) :
    B.Model encoderInput (fun w : EncContext t =>
      flatDescription (selectedLabel w) (powerGroup w) slot) := by
  rcases slot with (i | ⟨i,j⟩ | ⟨⟨i,j⟩,h⟩)
  · exact (fields i).1
  · by_cases hj : j.val < i.val
    · simpa only [flatDescription,dite_eq_left hj] using (fields i).2.1 ⟨j.val,hj⟩
    · simpa only [flatDescription,dite_eq_right hj] using const false
  · by_cases hj : j.val < i.val
    · by_cases hh : h.val < i.val
      · simpa only [flatDescription,dite_eq_left hj,dite_eq_left hh] using
          (fields i).2.2 ⟨j.val,hj⟩ ⟨h.val,hh⟩
      · simpa only [flatDescription,dite_eq_left hj,dite_eq_right hh] using const false
    · simpa only [flatDescription,dite_eq_right hj] using const false

noncomputable def symmetryCode (w : EncContext t) : ShortCode ((t+1)^3) :=
  padFields t (flatDescription (selectedLabel w) (powerGroup w))

lemma encoderModel (t : ℕ) :
    ∃ B : EncBank t,
      B.gates.length ≤ 100*(2^t+1)^7 + (2^t)^3 + 2 + encoderBudget t t ∧
      B.Code encoderInput (fun w : EncContext t => symmetryCode w) := by
  classical
  obtain ⟨B,bc,actions⟩ := actionBank (rootAt t)
  obtain ⟨D,e,dc,prod⟩ := productModels actions
  obtain ⟨E,f,ec,const⟩ := D.modelConstant (X := EncContext t) encoderInput
  have members := fun y => ((labelledModels actions y).extend e).extend f
  obtain ⟨F,g,fc,state⟩ := encoderStages E const members (fun a b c => (prod a b c).extend f) t
  refine ⟨F,by omega,?_⟩
  intro j
  by_cases inUse : ∃ f : Field t, fieldAddress t f = j
  · refine (flatModels F (fun b => (const b).extend g) state.2.2 (Classical.choose inUse)).congr ?_
    intro w
    simp only [symmetryCode,padFields,dite_eq_left inUse]
  · refine ((const false).extend g).congr ?_
    intro w
    simp only [symmetryCode,padFields,dite_eq_right inUse]

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

variable {t : ℕ}

noncomputable def canonical (w : EncContext t) : Presentation (Symmetry w.val) t :=
  canonicalPresentation (selectedLabel w) (powerGroup w) t (symBound w)

abbrev repValid (w : EncContext t) := formValid (selectedLabel w) t
noncomputable abbrev repVal (w : EncContext t) := formVal (selectedLabel w) t
noncomputable abbrev repMul (w : EncContext t) :=
  wordMul (describe (selectedLabel w) (powerGroup w) t)

noncomputable def repGenerator (w : EncContext t) (i : Fin t) : ShortCode t :=
  gateWord (flatDescription (selectedLabel w) (powerGroup w)) i

lemma repMul_sound (w : EncContext t) : ProductFits (selectedLabel w) t (repMul w) :=
  describe_mul (selectedLabel w) (powerGroup w) t

lemma repGenerator_sound (w : EncContext t) (i : Fin t) :
    repValid w (repGenerator w i) ∧ repVal w (repGenerator w i) = (canonical w).basis i :=
  gateWord_models (selectedLabel w) (powerGroup w) t i

def AllowedRows (w z : EncContext t) (c : Assignment t) : Prop :=
  ∀ i, ((canonical z).active i → repValid w (c i)) ∧
    (¬ (canonical z).active i → c i = zeroWord t)

noncomputable def mapCode (w : EncContext t) (c : Assignment t) (src : ShortCode t) : ShortCode t :=
  foldWord (repMul w) (zeroWord t) t c src

def CodeGood (w z : EncContext t) (c : Assignment t) : Prop :=
  AllowedRows w z c ∧
  (∀ i, mapCode w c (repGenerator z i) = c i) ∧
  (∀ a b, repValid z a → repValid z b → mapCode w c a = mapCode w c b → a=b) ∧
  (∀ a b, repValid z a → repValid z b →
    mapCode w c (repMul z a b) = repMul w (mapCode w c a) (mapCode w c b))

lemma allowedRows_sound {w z : EncContext t} {c : Assignment t}
    (h : AllowedRows w z c) (i : Fin t) :
    repValid w (c i) ∧ repVal w (c i) = (canonical z).images (canonical w) c i := by
  classical
  by_cases active : (canonical z).active i
  · refine ⟨(h i).1 active, ?_⟩
    have allowed : (canonical w).allowed (c i) := (h i).1 active
    rw [Presentation.images, if_pos active, Presentation.read, dite_eq_left allowed]
    rfl
  · rw [Presentation.images, if_neg active, (h i).2 active]
    exact ⟨zeroWord_valid _ _, zeroWord_eval _ _⟩

lemma canonicalReadCode {w : EncContext t} {a : ShortCode t} (h : repValid w a) :
    ((canonical w).decode.symm (repVal w a)).val = a := by
  exact congrArg Subtype.val ((canonical w).decode.symm_apply_apply ⟨a,h⟩)

lemma mapCode_sound {w z : EncContext t} {c : Assignment t}
    (h : AllowedRows w z c) {a : ShortCode t} (valid : repValid z a) :
    repValid w (mapCode w c a) ∧
      repVal w (mapCode w c a) = (canonical z).proposed (canonical w) c (repVal z a) := by
  have fold := foldWord_sound (repMul w) (zeroWord t) (repValid w) (repVal w)
    (zeroWord_valid _ _) (zeroWord_eval _ _) (fun a b => repMul_sound w a b)
    t c (fun i => (allowedRows_sound h i).1) a
  refine ⟨fold.1,?_⟩
  change repVal w (mapCode w c a) =
    FinProduct t ((canonical z).images (canonical w) c) ((canonical z).decode.symm (repVal z a)).val
  rw [canonicalReadCode valid]
  rw [show (canonical z).images (canonical w) c = repVal w ∘ c from
    funext (fun i => (allowedRows_sound h i).2.symm)]
  exact fold.2

lemma repVal_inj {w : EncContext t} {a b : ShortCode t}
    (ha : repValid w a) (hb : repValid w b) : repVal w a = repVal w b ↔ a=b :=
  ⟨form_eq (selectedLabel w) (powerGroup w) t a b ha hb,congrArg (repVal w)⟩

theorem codeGood_iff (w z : EncContext t) (c : Assignment t) :
    CodeGood w z c ↔ (canonical z).Good (canonical w) c := by
  let P := canonical z
  let Q := canonical w
  let f := P.proposed Q c
  have checks (rows : AllowedRows w z c) :
      ((∀ i, mapCode w c (repGenerator z i) = c i) ↔ ∀ i, f (P.basis i) = P.images Q c i) ∧
      ((∀ a b, repValid z a → repValid z b → mapCode w c a = mapCode w c b → a=b) ↔
        Function.Injective f) ∧
      ((∀ a b, repValid z a → repValid z b →
        mapCode w c (repMul z a b) = repMul w (mapCode w c a) (mapCode w c b)) ↔
        ∀ x y, f (x*y) = f x * f y) := by
    have read (a : ShortCode t) (good : repValid z a) :=
      mapCode_sound rows good
    let sample (g : Symmetry z.val) := P.decode.symm g
    have actual (g : Symmetry z.val) : repVal z (sample g).val = g :=
      P.decode.apply_symm_apply g
    have mult (a b : ShortCode t) (ha : repValid z a) (hb : repValid z b) :
        mapCode w c (repMul z a b) = repMul w (mapCode w c a) (mapCode w c b) ↔
          f (repVal z a * repVal z b) = f (repVal z a) * f (repVal z b) := by
      have inSource := repMul_sound z ha hb
      have outA := read a ha
      have outB := read b hb
      have outCombined := read (repMul z a b) inSource.1
      have inTarget := repMul_sound w outA.1 outB.1
      have sourceValue : repVal z (repMul z a b) = repVal z a * repVal z b := inSource.2
      have targetValue : repVal w (repMul w (mapCode w c a) (mapCode w c b)) =
        repVal w (mapCode w c a) * repVal w (mapCode w c b) := inTarget.2
      rw [← repVal_inj outCombined.1 inTarget.1, outCombined.2, sourceValue,
        targetValue, outA.2, outB.2]
    refine ⟨?_,?_,?_⟩
    · apply forall_congr'
      intro i
      have basis := repGenerator_sound z i
      have value := read _ basis.1
      have image := allowedRows_sound rows i
      rw [← repVal_inj value.1 image.1, value.2, basis.2, image.2]
    · constructor
      · intro inj x y same
        have hx : repValid z (sample x).val := (sample x).property
        have hy : repValid z (sample y).val := (sample y).property
        have codeEq := inj _ _ hx hy ((repVal_inj (read _ hx).1 (read _ hy).1).mp (by
          rw [(read _ hx).2, (read _ hy).2, actual x, actual y]
          exact same))
        exact (actual x).symm.trans ((congrArg (repVal z) codeEq).trans (actual y))
      · intro inj a b ha hb cEq
        apply (repVal_inj ha hb).mp
        apply inj
        exact ((read a ha).2).symm.trans ((congrArg (repVal w) cEq).trans (read b hb).2)
    · constructor
      · intro keeps x y
        have fact := (mult _ _ (sample x).property (sample y).property).mp
          (keeps _ _ (sample x).property (sample y).property)
        rw [actual x,actual y] at fact
        exact fact
      · intro keeps a b ha hb
        exact (mult a b ha hb).mpr (keeps _ _)
  change (AllowedRows w z c ∧ _) ↔ (AllowedRows w z c ∧ _)
  constructor
  · rintro ⟨h,a,b,d⟩
    obtain ⟨p,i,m⟩ := checks h
    exact ⟨h,p.mp a,i.mp b,m.mp d⟩
  · rintro ⟨h,a,b,d⟩
    obtain ⟨p,i,m⟩ := checks h
    exact ⟨h,p.mpr a,i.mpr b,m.mpr d⟩

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

variable {t : ℕ}

abbrev codeWidth (t : ℕ) := (t+1)^3
abbrev verifierWidth (t : ℕ) := codeWidth t + codeWidth t + t^2
abbrev VerBank (t : ℕ) := Bank (verifierWidth t)

structure VerCase (t : ℕ) where
  target : EncContext t
  source : EncContext t
  raw : ShortCode (t^2)

noncomputable def verifierInput (x : VerCase t) : ShortCode (verifierWidth t) :=
  Fin.append (Fin.append (symmetryCode x.target) (symmetryCode x.source)) x.raw

lemma verifierInput_list (x : VerCase t) :
    List.ofFn (verifierInput x) = List.ofFn (symmetryCode x.target) ++
      List.ofFn (symmetryCode x.source) ++ List.ofFn x.raw := by
  simp [verifierInput,List.ofFn_fin_append]

def VerCase.side (x : VerCase t) (target : Bool) : EncContext t :=
  bif target then x.target else x.source

abbrev VerCase.assignment (x : VerCase t) : Assignment t := decodeAssignment t x.raw

lemma RawBit (x : VerCase t) (i j : Fin t) :
    x.assignment i j = x.raw ((finCongr (pow_two t)).symm (finProdFinEquiv (i,j))) := rfl

abbrev verBit (B : VerBank t) (f : VerCase t → Bool) :=
  B.Model verifierInput f

abbrev verPred (B : VerBank t) (f : VerCase t → Prop) :=
  B.Model verifierInput (fun x => decides (f x))

lemma verifierFields (b : Bool) (f : Field t) :
    verBit (Bank.empty (verifierWidth t)) (fun x =>
      flatDescription (selectedLabel (x.side b)) (powerGroup (x.side b)) f) := by
  let j := fieldAddress t f
  cases b
  · let address : Fin (verifierWidth t) := (j.natAdd (codeWidth t)).castAdd (t^2)
    apply (Bank.Model.input verifierInput address).congr
    intro x
    simp only [address,verifierInput,Fin.append_left,Fin.append_right,VerCase.side,Bool.cond_false]
    exact padFields_read t _ f
  · let address : Fin (verifierWidth t) := (j.castAdd (codeWidth t)).castAdd (t^2)
    apply (Bank.Model.input verifierInput address).congr
    intro x
    simp only [address,verifierInput,Fin.append_left,VerCase.side,Bool.cond_true]
    exact padFields_read t _ f

lemma verifierCertificate (i : Fin t) :
    (Bank.empty (verifierWidth t)).Code verifierInput (fun x => x.assignment i) := by
  intro j
  let k : Fin (t^2) := (finCongr (pow_two t)).symm (finProdFinEquiv (i,j))
  apply (Bank.Model.input verifierInput (k.natAdd (codeWidth t+codeWidth t))).congr
  intro x
  exact Fin.append_right _ _ k

lemma verifierPart {B : VerBank t} (b : Bool)
    (available : ∀ f : Field t, verBit B (fun x =>
      flatDescription (selectedLabel (x.side b)) (powerGroup (x.side b)) f))
    (k : ℕ) (hk : k ≤ t) :
    B.Description verifierInput k (fun x =>
      describe (selectedLabel (x.side b)) (powerGroup (x.side b)) k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    let i : Fin t := ⟨k,Nat.lt_of_succ_le hk⟩
    let up (j : Fin k) : Fin t := ⟨j.val,j.isLt.trans i.isLt⟩
    refine ⟨ih (Nat.le_of_succ_le hk), available (activeField i), ?_, ?_⟩
    · intro j
      simpa [flatDescription,squareField,up,i,j.isLt,describe,Compact.squareCode] using available (squareField i (up j))
    · intro j l
      simpa [flatDescription,conjugateField,up,i,j.isLt,l.isLt,describe,Compact.conjugateCode] using
        available (conjugateField i (up j) (up l))

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

open Bank

variable {t : ℕ}

lemma verGenerator {B : VerBank t} (side : Bool)
    (active : ∀ j : Fin t, verBit B (fun x => stageActive (selectedLabel (x.side side)) j.val))
    (constant : ∀ b : Bool, verBit B (fun _ => b)) (i : Fin t) :
    B.Code verifierInput (fun x => repGenerator (x.side side) i) := by
  intro j
  by_cases same : j=i
  · subst j
    refine (active i).congr (fun x => ?_)
    simp only [repGenerator,gateWord,flatDescription,activeField]
    cases stageActive (selectedLabel (x.side side)) i.val <;> simp [singleWord,zeroWord]
  · refine (constant false).congr (fun x => ?_)
    simp only [repGenerator,gateWord,flatDescription,activeField]
    cases stageActive (selectedLabel (x.side side)) i.val <;> simp [singleWord,zeroWord,same]

noncomputable abbrev iterImage (x : VerCase t) := mapCode x.target x.assignment

def verificationTables (D : VerBank t) : Prop :=
  (∀ a : ShortCode t, D.Code verifierInput (fun x => iterImage x a)) ∧
  (∀ i : Fin t, D.Code verifierInput (fun x => iterImage x (repGenerator x.source i))) ∧
  (∀ a b : ShortCode t, D.Code verifierInput (fun x => iterImage x (repMul x.source a b))) ∧
  (∀ a b : ShortCode t, D.Code verifierInput
    (fun x => repMul x.target (iterImage x a) (iterImage x b)))

def verificationTableCost (t : ℕ) : ℕ :=
  foldStepBudget t + (tailStepBudget t + (tailStepBudget t + t*t*Bank.lookupBudget t))

theorem buildVerificationTables (B : VerBank t)
    (constant : ∀ b : Bool, verBit B (fun _ => b))
    (certificate : ∀ i : Fin t, B.Code verifierInput (fun x => x.assignment i))
    (sourceGens : ∀ i : Fin t, B.Code verifierInput (fun x => repGenerator x.source i))
    (targetTable : ∀ a b : ShortCode t, B.Code verifierInput (fun x => repMul x.target a b))
    (sourceTable : ∀ a b : ShortCode t, B.Code verifierInput (fun x => repMul x.source a b)) :
    B.Grow (verificationTableCost t) verificationTables := by
  let target (a b : ShortCode t) (x : VerCase t) := repMul x.target a b
  let unit (_ : VerCase t) := zeroWord t
  have makeImages := B.modelFolds (T := ShortCode t) verifierInput target unit targetTable
    (B.codeFixed verifierInput constant _) (fun a _ => a) (fun _ x => x.assignment)
    (fun a => B.codeFixed verifierInput constant a) (fun _ i => certificate i)
  rw [wordCard] at makeImages
  unfold verificationTableCost
  refine makeImages.bind ?_
  intro C ext images
  let targetImages (a b : ShortCode t) (x : VerCase t) := iterImage x a
  have first := C.modelBinaryLookup verifierInput
    (fun pair : ShortCode t × ShortCode t => fun x => iterImage x pair.1)
      (fun pair x => iterImage x pair.2) target (fun p => images p.1) (fun p => images p.2)
      (fun a b => (targetTable a b).extend ext)
  rw [Fintype.card_prod,wordCard] at first
  refine first.bind ?_
  intro D e products
  have second := D.modelBinaryLookup verifierInput
    (fun p : ShortCode t × ShortCode t => fun x => repMul x.source p.1 p.2)
      (fun _ => unit) targetImages (fun p => ((sourceTable p.1 p.2).extend ext).extend e)
      (fun _ => D.codeFixed verifierInput (fun b => ((constant b).extend ext).extend e) _)
      (fun a _ => (images a).extend e)
  rw [Fintype.card_prod,wordCard] at second
  refine second.bind ?_
  intro E f mapped
  have third := E.modelBinaryLookup verifierInput (fun i : Fin t => fun x => repGenerator x.source i)
    (fun _ => unit) targetImages
    (fun i => (((sourceGens i).extend ext).extend e).extend f)
    (fun _ => E.codeFixed verifierInput (fun b => (((constant b).extend ext).extend e).extend f) _)
    (fun a _ => ((images a).extend e).extend f)
  rw [Fintype.card_fin] at third
  obtain ⟨F,g,cost,result⟩ := third
  exact ⟨F,g,cost,fun a => (((images a).extend e).extend f).extend g, result,
    fun a b => (mapped (a,b)).extend g, fun a b => ((products (a,b)).extend f).extend g⟩

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

namespace Formula

variable {A : Type} {t : ℕ}

def sameBit (a b : Formula A) : Formula A := .join (.meet a b) (.meet (.neg a) (.neg b))

lemma sameBit_true (inputs : A → Bool) (a b : Formula A) :
    (sameBit a b).value inputs = true ↔ a.value inputs = b.value inputs := by
  cases ha : a.value inputs <;> cases hb : b.value inputs <;> simp [sameBit,value,ha,hb]

noncomputable def sameCode (a b : Fin t → Formula A) : Formula A :=
  every fun i => sameBit (a i) (b i)

lemma sameCode_true (inputs : A → Bool) (a b : Fin t → Formula A) :
    (sameCode a b).value inputs = true ↔ (fun i => (a i).value inputs) = fun i => (b i).value inputs := by
  simp only [sameCode,every_true,sameBit_true,funext_iff]

lemma sameCode_cost (a b : Fin t → A) :
    (sameCode (.atom ∘ a) (.atom ∘ b)).cost ≤ t*6+1 := by
  simpa only [sameCode,Function.comp_apply,Fintype.card_fin] using every_cost
    (fun i => sameBit (.atom (a i)) (.atom (b i))) 5 (fun _ => le_rfl)

lemma sameCode_atoms_true (inputs : A → Bool) (a b : Fin t → A) :
    (sameCode (.atom ∘ a) (.atom ∘ b)).value inputs = true ↔
      (fun i => inputs (a i)) = fun i => inputs (b i) :=
  sameCode_true inputs _ _

end Formula

variable {t : ℕ}

inductive VerAtom (t : ℕ)
  | active (target : Bool) (i : Fin t)
  | assigned (i j : Fin t)
  | image (a : ShortCode t) (j : Fin t)
  | genImage (i j : Fin t)
  | mappedProduct (a b : ShortCode t) (j : Fin t)
  | productMapped (a b : ShortCode t) (j : Fin t)

noncomputable def verData : VerAtom t → VerCase t → Bool
  | .active target i, x => stageActive (selectedLabel (x.side target)) i.val
  | .assigned i j, x => x.assignment i j
  | .image a j, x => iterImage x a j
  | .genImage i j, x => iterImage x (repGenerator x.source i) j
  | .mappedProduct a b j, x => iterImage x (repMul x.source a b) j
  | .productMapped a b j, x => repMul x.target (iterImage x a) (iterImage x b) j

lemma validTests (w : EncContext t) (a : ShortCode t) :
    (∀ j : Fin t, a j = true → stageActive (selectedLabel w) j.val = true) ↔ repValid w a := by
  change _ ↔ formValid (selectedLabel w) t a
  rw [formValid_positions]
  apply forall_congr'
  intro j
  simp only [stageActive,decide_eq_true_eq]
  cases hj : a j <;> simp [hj]

lemma certActive (w : EncContext t) (i : Fin t) :
    stageActive (selectedLabel w) i.val = true ↔ (canonical w).active i := by
  simp [stageActive,canonical,canonicalPresentation]

abbrev VerSlot (t : ℕ) := (Fin t ⊕ Fin t) ⊕ (ShortCode t × ShortCode t)

noncomputable def allowablePlan (i : Fin t) : Formula (VerAtom t) :=
  let src := Formula.atom (.active false i)
  let allowed := Formula.every fun j => Formula.implies (.atom (.assigned i j)) (.atom (.active true j))
  let zero := Formula.every fun j => Formula.neg (.atom (.assigned i j))
  .meet (Formula.implies src allowed) (Formula.implies (.neg src) zero)

noncomputable def validSourcePlan (a : ShortCode t) : Formula (VerAtom t) :=
  Formula.every fun j => Formula.implies (.fixed (a j)) (.atom (.active false j))

noncomputable def pairPlan (a b : ShortCode t) : Formula (VerAtom t) :=
  let good := Formula.meet (validSourcePlan a) (validSourcePlan b)
  let inj := Formula.implies (Formula.sameCode (.atom ∘ .image a) (.atom ∘ .image b)) (.fixed (decide (a=b)))
  let mult := Formula.sameCode (.atom ∘ .mappedProduct a b) (.atom ∘ .productMapped a b)
  Formula.implies good (.meet inj mult)

noncomputable def verTest : VerSlot t → Formula (VerAtom t)
  | .inl (.inl i) => allowablePlan i
  | .inl (.inr i) => Formula.sameCode (.atom ∘ .genImage i) (.atom ∘ .assigned i)
  | .inr (a,b) => pairPlan a b

noncomputable def verificationPlan (t : ℕ) : Formula (VerAtom t) :=
  Formula.every (verTest (t := t))

lemma allowablePlan_true (x : VerCase t) (i : Fin t) :
    (allowablePlan i).value (fun a => verData a x) = true ↔
      ((canonical x.source).active i → repValid x.target (x.assignment i)) ∧
      (¬ (canonical x.source).active i → x.assignment i = zeroWord t) := by
  have zero : (∀ j : Fin t, ¬ x.assignment i j = true) ↔ x.assignment i = zeroWord t := by
    rw [funext_iff]
    apply forall_congr'
    intro j
    change (¬ x.assignment i j = true) ↔ x.assignment i j = false
    cases x.assignment i j <;> decide
  simp only [allowablePlan,Formula.value,Bool.and_eq_true,Formula.implication_true,
    Formula.every_true,bool_not_true,verData,VerCase.side,Bool.cond_true,Bool.cond_false,
    zero]
  exact and_congr
    (imp_congr (certActive x.source i) (validTests x.target (x.assignment i)))
    (imp_congr (not_congr (certActive x.source i)) Iff.rfl)

lemma validSourcePlan_true (x : VerCase t) (a : ShortCode t) :
    (validSourcePlan a).value (fun j => verData j x) = true ↔ repValid x.source a := by
  simp only [validSourcePlan,Formula.every_true,Formula.implication_true,Formula.value,
    verData,VerCase.side,Bool.cond_false]
  exact validTests x.source a

lemma pairPlan_true (x : VerCase t) (a b : ShortCode t) :
    (pairPlan a b).value (fun j => verData j x) = true ↔
      (repValid x.source a ∧ repValid x.source b →
        (iterImage x a = iterImage x b → a=b) ∧
        iterImage x (repMul x.source a b) = repMul x.target (iterImage x a) (iterImage x b)) := by
  simp only [pairPlan,Formula.implication_true,Formula.value,Bool.and_eq_true,
    validSourcePlan_true,Formula.sameCode_atoms_true,decide_eq_true_eq]
  rfl

lemma verificationPlan_true (x : VerCase t) :
    (verificationPlan t).value (fun j => verData j x) = true ↔ CodeGood x.target x.source x.assignment := by
  rw [verificationPlan,Formula.every_true]
  have gen (i : Fin t) :
      (verTest (.inl (.inr i))).value (fun j => verData j x) = true ↔
        iterImage x (repGenerator x.source i) = x.assignment i := by
    rw [verTest,Formula.sameCode_atoms_true]
    rfl
  constructor
  · intro h
    refine ⟨fun i => (allowablePlan_true x i).mp (h (.inl (.inl i))),
      fun i => (gen i).mp (h (.inl (.inr i))), ?_, ?_⟩
    · intro a b ha hb
      exact ((pairPlan_true x a b).mp (h (.inr (a,b))) ⟨ha,hb⟩).1
    · intro a b ha hb
      exact ((pairPlan_true x a b).mp (h (.inr (a,b))) ⟨ha,hb⟩).2
  · rintro ⟨a,g,i,p⟩ ((j | j) | ⟨b,c⟩)
    · exact (allowablePlan_true x j).mpr (a j)
    · exact (gen j).mpr (g j)
    · exact (pairPlan_true x b c).mpr (fun h => ⟨i b c h.1 h.2,p b c h.1 h.2⟩)

lemma allowablePlan_cost (i : Fin t) : (allowablePlan i).cost ≤ 30*(t+1) := by
  have allow := Formula.every_cost (A := VerAtom t)
    (fun j => Formula.implies (.atom (.assigned i j)) (.atom (.active true j))) 2 (fun _ => le_rfl)
  have zero := Formula.every_cost (A := VerAtom t)
    (fun j => Formula.neg (.atom (.assigned i j))) 1 (fun _ => le_rfl)
  simp only [Fintype.card_fin,Formula.implies] at allow zero
  simp only [allowablePlan,Formula.implies,Formula.cost]
  omega

lemma validSourcePlan_cost (a : ShortCode t) : (validSourcePlan a).cost ≤ t*4+1 := by
  simpa only [validSourcePlan,Fintype.card_fin] using
    Formula.every_cost (A := VerAtom t)
      (fun j => Formula.implies (.fixed (a j)) (.atom (.active false j))) 3 (fun _ => le_rfl)

lemma pairPlan_cost (a b : ShortCode t) : (pairPlan a b).cost ≤ 30*(t+1) := by
  have goodA := validSourcePlan_cost a
  have goodB := validSourcePlan_cost b
  have inj := Formula.sameCode_cost (VerAtom.image a) (VerAtom.image b)
  have mult := Formula.sameCode_cost (VerAtom.mappedProduct a b) (VerAtom.productMapped a b)
  simp only [pairPlan,Formula.implies,Formula.cost]
  omega

def verifierCheckCost (t : ℕ) : ℕ := (t+t+2^t*2^t)*(30*(t+1)+1)+1

lemma verificationPlan_cost (t : ℕ) : (verificationPlan t).cost ≤ verifierCheckCost t := by
  have h := Formula.every_cost (verTest (t := t)) (30*(t+1)) (fun s => by
    rcases s with ((i | i) | ⟨a,b⟩)
    · exact allowablePlan_cost i
    · exact (Formula.sameCode_cost (VerAtom.genImage i) (VerAtom.assigned i)).trans (by omega)
    · exact pairPlan_cost a b)
  simpa only [verificationPlan,verifierCheckCost,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_prod,wordCard] using h

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

def verifierBudget (t : ℕ) : ℕ :=
  2 + (Bank.mulTableBudget t + (Bank.mulTableBudget t +
    (verificationTableCost t + verifierCheckCost t)))

theorem verifierModel (t : ℕ) :
    ∃ B : VerBank t, B.gates.length ≤ verifierBudget t ∧
      verPred B (fun x => (canonical x.source).Good (canonical x.target) x.assignment) := by
  let A := Bank.empty (verifierWidth t)
  obtain ⟨B,ext,sizeB,const⟩ := A.modelConstant verifierInput
  have sources := verifierPart (B := B) false (fun f => (verifierFields false f).extend ext) t le_rfl
  have targets := verifierPart (B := B) true (fun f => (verifierFields true f).extend ext) t le_rfl
  obtain ⟨C,e,sizeC,first⟩ := B.modelMulTable verifierInput const t _ targets
  have constC := fun b => (const b).extend e
  obtain ⟨D,f,sizeD,second⟩ := C.modelMulTable verifierInput constC t _ (sources.extend e)
  have constD := fun b => (constC b).extend f
  have certificates := fun i => ((verifierCertificate i).extend ext).extend (fun h => f (e h))
  have activeD (side : Bool) (i : Fin t) : verBit D (fun x => stageActive (selectedLabel (x.side side)) i.val) :=
    ((verifierFields side (activeField i)).extend ext).extend (fun h => f (e h))
  have gens := verGenerator false (activeD false) constD
  obtain ⟨E,g,sizeE,tables⟩ := buildVerificationTables D constD certificates gens
    (fun a b => (first a b).extend f) second
  have available : ∀ a, verBit E (fun x => verData a x) := by
    intro a
    cases a with
    | active side i => exact (activeD side i).extend g
    | assigned i j => exact (certificates i j).extend g
    | image a j => exact tables.1 a j
    | genImage i j => exact tables.2.1 i j
    | mappedProduct a b j => exact tables.2.2.1 a b j
    | productMapped a b j => exact tables.2.2.2 a b j
  obtain ⟨V,_,sizeV,correct⟩ := E.modelSingle verifierInput verData available (verificationPlan t)
    (fun x => decides ((canonical x.source).Good (canonical x.target) x.assignment)) (fun x =>
      Bool.eq_iff_iff.mpr ((verificationPlan_true x).trans ((codeGood_iff x.target x.source x.assignment).trans
        (decides_true _).symm)))
  have zero : A.gates.length = 0 := rfl
  have final := verificationPlan_cost t
  exact ⟨V,by unfold verifierBudget; omega,correct⟩

end PEqualNP.Outside.L_lib_2535_aux

namespace PEqualNP.Outside.L_lib_2535_aux

def Polynomial {X : Type} (measure cost : X → ℕ) : Prop :=
  ∃ e : ℕ, ∀ x, cost x ≤ (measure x+2)^e

namespace Polynomial

variable {X : Type} {measure f g : X → ℕ}

lemma ofLe (h : Polynomial measure g) (le : ∀ x, f x ≤ g x) : Polynomial measure f := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,fun x => (le x).trans (h x)⟩

lemma base (measure : X → ℕ) : Polynomial measure measure :=
  ⟨1,fun x => by simp⟩

lemma constant (measure : X → ℕ) (c : ℕ) : Polynomial measure (fun _ => c) :=
  ⟨c,fun x => c.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

lemma add (pf : Polynomial measure f) (pg : Polynomial measure g) :
    Polynomial measure (fun x => f x + g x) := by
  obtain ⟨e,h⟩ := pf
  obtain ⟨d,j⟩ := pg
  refine ⟨max e d+1,fun x => ?_⟩
  have u : 0 < measure x+2 := by omega
  have l := (h x).trans (Nat.pow_le_pow_right u (Nat.le_max_left e d))
  have r := (j x).trans (Nat.pow_le_pow_right u (Nat.le_max_right e d))
  have both := Nat.add_le_add l r
  rw [← two_mul] at both
  exact both.trans (by rw [pow_succ,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega))

lemma mul (pf : Polynomial measure f) (pg : Polynomial measure g) :
    Polynomial measure (fun x => f x * g x) := by
  obtain ⟨e,h⟩ := pf
  obtain ⟨d,j⟩ := pg
  exact ⟨e+d,fun x => by
    rw [pow_add]
    exact Nat.mul_le_mul (h x) (j x)⟩

lemma pow (h : Polynomial measure f) (k : ℕ) :
    Polynomial measure (fun x => f x^k) := by
  obtain ⟨d,h⟩ := h
  exact ⟨d*k, fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (h x) _⟩

lemma pullback {Y : Type} (h : Polynomial measure f) (φ : Y → X) :
    Polynomial (measure ∘ φ) (f ∘ φ) := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,fun y => h (φ y)⟩

end Polynomial

abbrev Slice := {p : ℕ × ℕ // p.2 ≤ p.1}
def stepMeasure (p : Slice) : ℕ := 2^p.val.1

lemma stepPower : Polynomial stepMeasure (fun p : Slice => 2^p.val.2) :=
  (Polynomial.base stepMeasure).ofLe (fun p => Nat.pow_le_pow_right (by decide) p.property)

lemma stepTime : Polynomial stepMeasure (fun p : Slice => p.val.2) :=
  stepPower.ofLe (fun p => p.val.2.lt_two_pow_self.le)

lemma stepLimit : Polynomial stepMeasure (fun p : Slice => p.val.1) :=
  (Polynomial.base stepMeasure).ofLe (fun p => p.val.1.lt_two_pow_self.le)

lemma polynomialStages (budget cost : ℕ → ℕ → ℕ)
    (zero : ∀ t, budget t 0 = 0)
    (step : ∀ t i, budget t (i+1) = budget t i + cost t i)
    (each : Polynomial stepMeasure (fun p : Slice => cost p.val.1 p.val.2)) :
    Polynomial (fun t : ℕ => 2^t) (fun t => budget t t) := by
  obtain ⟨e,h⟩ := each
  refine ⟨e+1,fun t => ?_⟩
  have steps : ∀ i ≤ t, budget t i ≤ i*(2^t+2)^e := by
    intro i limit
    induction i with
    | zero => simp [zero]
    | succ i ih =>
      have current := h ⟨(t,i),Nat.le_of_succ_le limit⟩
      change cost t i ≤ (2^t+2)^e at current
      rw [step,Nat.succ_mul]
      exact Nat.add_le_add (ih (Nat.le_of_succ_le limit)) current
  apply (steps t le_rfl).trans
  change t*(2^t+2)^e ≤ (2^t+2)^(e+1)
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (t.lt_two_pow_self.le.trans (Nat.le_add_right _ _))

lemma encodeCostBound :
    Polynomial (fun t : ℕ => 2^t)
      (fun t => 100*(2^t+1)^7 + (2^t)^3 + 2 + encoderBudget t t) := by
  have stages : Polynomial (fun t : ℕ => 2^t) (fun t => encoderBudget t t) := by
    apply polynomialStages encoderBudget (fun t i => encoderStepBudget (2^t) i)
      (fun _ => rfl) (fun _ _ => rfl)
    simp only [encoderStepBudget,stageFinishCost,stageFinishBudget,candidateBudget,pow_succ]
    repeat' first
      | exact stepTime
      | exact stepPower
      | exact Polynomial.base stepMeasure
      | apply Polynomial.add
      | apply Polynomial.mul
      | apply Polynomial.pow
      | apply Polynomial.constant
  repeat' first
    | exact stages
    | exact Polynomial.base (fun t : ℕ => 2^t)
    | apply Polynomial.add
    | apply Polynomial.mul
    | apply Polynomial.pow
    | apply Polynomial.constant

lemma decoderStepsBound :
    Polynomial stepMeasure (fun p : Slice => Bank.foldStepBudget p.val.2 +
      (Bank.tailStepBudget p.val.2 + Bank.tailStepBudget p.val.2)) := by
  simp only [Bank.foldStepBudget,Bank.tailStepBudget,Bank.lookupBudget]
  repeat' first
    | exact stepTime
    | exact stepPower
    | apply Polynomial.add
    | apply Polynomial.mul
    | apply Polynomial.pow
    | apply Polynomial.constant

lemma checkCostBound :
    Polynomial (fun t : ℕ => 2^t) verifierBudget := by
  have tableBounds : Polynomial (fun t : ℕ => 2^t) Bank.mulTableBudget :=
    polynomialStages (fun _ k => Bank.mulTableBudget k)
      (fun _ k => Bank.foldStepBudget k + (Bank.tailStepBudget k + Bank.tailStepBudget k))
      (fun _ => rfl) (fun _ _ => rfl) decoderStepsBound
  have timeBound : Polynomial (fun t : ℕ => 2^t) (fun t => t) :=
    (Polynomial.base (fun t : ℕ => 2^t)).ofLe (fun t => t.lt_two_pow_self.le)
  unfold verifierBudget
  simp only [verificationTableCost,verifierCheckCost,Bank.foldStepBudget,
    Bank.tailStepBudget,Bank.lookupBudget]
  repeat' first
    | exact tableBounds
    | exact timeBound
    | exact Polynomial.base (fun t : ℕ => 2^t)
    | apply Polynomial.add
    | apply Polynomial.mul
    | apply Polynomial.pow
    | apply Polynomial.constant

end PEqualNP.Outside.L_lib_2535_aux

open PEqualNP.Outside.L_lib_2535_aux PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_lib_2535 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ t : Nat,
  let n := 2^t
  let S := Fin n
  let P := Fin 2 → Equiv.Perm S
  let bits := fun w : P => (List.ofFn (fun j : Fin 2 =>
    (List.ofFn (fun x : S => List.ofFn (fun y : S => decide (w j x = y)))).flatten)).flatten
  let trans := fun w : P => ∀ x y, Relation.ReflTransGen
    (fun u v => ∃ j, w j u = v ∨ w j v = u) x y
  let comm := fun (w : P) (g : Equiv.Perm S) => ∀ j x, g (w j x) = w j (g x)
  let width := (t+1)^3
  let h := t^2
  ∃ (enc : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin width → Nat)
      (ver : PEqualNP.CircuitLowerBounds.Circuit),
    PEqualNP.NotPremium.Basis2 enc ∧ PEqualNP.MetaComplexity.FanInTwo ver ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n*n) ⟨enc, 0⟩ ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*width+h) ver ∧
    (∀ j, out j < 2*n*n + enc.length) ∧ ver.output < 2*width+h + ver.size ∧
    enc.length + ver.size ≤ (n+2)^K ∧
    let code := fun w : P => List.ofFn (fun j : Fin width =>
      PEqualNP.CircuitLowerBounds.Circuit.eval ⟨enc, out j⟩ (bits w))
    ∀ w z : P, trans w → trans z →
      let A := {g : Equiv.Perm S // comm w g}
      let B := {g : Equiv.Perm S // comm z g}
      let good := Finset.univ.filter (fun cert : Fin h → Bool =>
        ver.eval (code w ++ code z ++ List.ofFn cert) = true)
      good.card = Nat.card {f : B → A // Function.Injective f ∧
        ∀ x y e : B, e.val = x.val * y.val → (f e).val = (f x).val * (f y).val} ∧
      (good.Nonempty ↔ ∃ glue : Equiv.Perm S, ∀ g : Equiv.Perm S, comm z g →
        ∃ a : Equiv.Perm S, comm w a ∧ ∀ x, g (glue x) = glue (a x))) := by
  classical
  obtain ⟨K,bound⟩ := encodeCostBound.add checkCostBound
  refine ⟨K,?_⟩
  intro t n S P bits trans comm width h
  obtain ⟨E,sE,encoder⟩ := encoderModel t
  obtain ⟨V,sV,verifier⟩ := verifierModel t
  have outs (j : Fin width) : ∃ i < 2*(n*n)+E.gates.length, ∀ w : EncContext t,
      (⟨E.gates,i⟩ : Circuit).eval (List.ofFn (encoderInput w)) = symmetryCode w j :=
    (encoder j).output
  choose out outBounds encSpec using outs
  obtain ⟨wire,verBound,verSpec⟩ := verifier.output
  refine ⟨E.gates,out,⟨V.gates,wire⟩,?_,V.basis,?_,?_,?_,?_,?_,?_⟩
  · simpa [PEqualNP.NotPremium.Basis2,PEqualNP.MetaComplexity.FanInTwo] using E.basis
  · simpa only [Nat.mul_assoc] using E.back
  · simpa only [Nat.two_mul,verifierWidth,codeWidth,width,h,PEqualNP.MetaComplexity.NestedCover.ReadsBack,PEqualNP.MetaComplexity.NestedCover.gateAt] using V.back
  · intro j
    simpa only [Nat.mul_assoc] using outBounds j
  · simpa only [Nat.two_mul,verifierWidth,codeWidth,width,h,Circuit.size] using verBound
  · exact (Nat.add_le_add sE sV).trans (bound t)
  · intro code w z hw hz
    intro A B good
    let a : EncContext t := ⟨w,hw⟩
    let b : EncContext t := ⟨z,hz⟩
    have codeSpec (x : EncContext t) : code x.val = List.ofFn (symmetryCode x) := by
      change List.ofFn (fun j : Fin width => (⟨E.gates,out j⟩ : Circuit).eval (bits x.val)) = _
      apply congrArg List.ofFn
      funext j
      have listEq : List.ofFn (encoderInput x) = bits x.val := by
        rw [encoderInput_bits]
        unfold ActionTable.Proof2534.bits bits
        apply congrArg List.flatten
        apply congrArg List.ofFn
        funext j
        apply congrArg List.flatten
        apply congrArg List.ofFn
        funext u
        apply congrArg List.ofFn
        funext v
        exact Bool.eq_iff_iff.mpr (by simp)
      rw [← listEq]
      exact encSpec j x
    have accepted (raw : Fin h → Bool) :
        (⟨V.gates,wire⟩ : Circuit).eval (code w ++ code z ++ List.ofFn raw) = true ↔
          (canonical b).Good (canonical a) (decodeAssignment t raw) := by
      change (⟨V.gates,wire⟩ : Circuit).eval (code a.val ++ code b.val ++ List.ofFn raw) = true ↔ _
      rw [codeSpec a,codeSpec b,← verifierInput_list (⟨a,b,raw⟩ : VerCase t),verSpec]
      exact decides_true _
    have receipt := certificateReceipt (canonical b) (canonical a) _ accepted
    let ordinary := Finset.univ.filter (fun raw : Fin (t^2) → Bool =>
      (⟨V.gates,wire⟩ : Circuit).eval (code w ++ code z ++ List.ofFn raw) = true)
    have same : good = ordinary := by
      ext u
      simp only [good,ordinary,Finset.mem_filter,Finset.mem_univ,true_and]
    have count : ordinary.card = Nat.card {f : Symmetry z →* Symmetry w // Function.Injective f} := receipt.1
    have possible : ordinary.Nonempty ↔ (∃ f : Symmetry z →* Symmetry w, Function.Injective f) :=
      receipt.2.trans nonempty_subtype
    rw [same]
    exact ⟨count.trans (Nat.card_congr (symmetryFunctions w z)),
      possible.trans (embedding_iff_gluing hw hz)⟩
