import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2943_aux

noncomputable section
open Classical BigOperators Submodule

abbrev Hosts (k : Nat) := Finset (Finset (Fin k))
abbrev Word (k q : Nat) := Fin k → Fin q
abbrev Slice (k n : Nat) := {S : Finset (Fin k) // S.card = n}

def extensions {k : Nat} (q : Nat) (H : Hosts k) : Finset (Word k q) :=
  Finset.univ.filter fun f => ∀ N ∈ H, ∃ d, ∀ x ∈ N, f x ≠ d

def table {k q : Nat} (A : Finset (Word k q)) : Hosts k :=
  Finset.univ.filter fun Q => Q.card ≤ q ∧ ∃ f ∈ A, Set.InjOn f (Q : Set (Fin k))

def enumS {k n : Nat} (S : Slice k n) : Fin n ↪o Fin k := S.val.orderEmbOfFin S.property

def ofEmb {k n : Nat} (e : Fin n ↪o Fin k) : Slice k n :=
  ⟨Finset.univ.image e, by simp [Finset.card_image_of_injective _ e.injective]⟩

theorem enum_ofEmb {k n : Nat} (e : Fin n ↪o Fin k) : enumS (ofEmb e) = e := by
  symm
  exact Finset.orderEmbOfFin_unique' _ fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)

def minorCoord {k n : Nat} (U : Slice k n) (f : Word k (n+1)) : ℚ :=
  Matrix.det (Matrix.of fun i j : Fin n => ((f (enumS U i)).val : ℚ) ^ (j.val + 1))

def test {k n : Nat} (S : Slice k (n+1)) (f : Word k (n+1)) : ℚ :=
  Matrix.det (Matrix.vandermonde fun i => ((f (enumS S i)).val : ℚ))

def space (k n : Nat) := span ℚ (Set.range (@minorCoord k n))

theorem test_mem {k n : Nat} (S : Slice k (n+1)) : test S ∈ space k n := by
  let face (i : Fin (n+1)) := ofEmb ((Fin.succAboveOrderEmb i).trans (enumS S))
  have h : test S = ∑ i : Fin (n+1), ((-1 : ℚ)^i.val) • minorCoord (face i) := by
    funext f
    rw [test, Matrix.det_succ_column_zero]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vandermonde_apply,
      Fin.val_zero, pow_zero, mul_one]
    apply Finset.sum_congr rfl
    intro i _
    simp only [minorCoord, face, enum_ofEmb]
    rfl
  rw [h]
  exact (space k n).sum_mem fun i _ => (space k n).smul_mem _ (subset_span (Set.mem_range_self _))

theorem test_ne {k n : Nat} (S : Slice k (n+1)) (f : Word k (n+1)) :
    test S f ≠ 0 ↔ Set.InjOn f (S.val : Set (Fin k)) := by
  rw [test, Matrix.det_vandermonde_ne_zero_iff]
  have hr : Set.range (enumS S) = (S.val : Set (Fin k)) := Finset.range_orderEmbOfFin _ _
  constructor
  · intro h x hx y hy hxy
    rw [← hr] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact congrArg (enumS S) (h (congrArg (fun c : Fin (n+1) => (c.val : ℚ)) hxy))
  · intro h i j hij
    apply (enumS S).injective
    apply h (hr ▸ Set.mem_range_self i) (hr ▸ Set.mem_range_self j)
    apply Fin.ext
    change ((f (enumS S i)).val : ℚ) = ((f (enumS S j)).val : ℚ) at hij
    exact_mod_cast hij

theorem no_missing {k n : Nat} (N : Finset (Fin k)) (f : Word k (n+1)) :
    (∀ d, ∃ x ∈ N, f x = d) ↔ ∃ S : Slice k (n+1), S.val ⊆ N ∧ test S f ≠ 0 := by
  constructor
  · intro h
    choose x hx he using h
    have inj : Function.Injective x := Function.LeftInverse.injective he
    let S : Slice k (n+1) := ⟨Finset.univ.image x, by simp [Finset.card_image_of_injective _ inj]⟩
    refine ⟨S, ?_, (test_ne S f).mpr ?_⟩
    · intro a ha
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ha
      exact hx d
    · intro a ha b hb hab
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      exact congrArg x (by simpa only [he] using hab)
  · rintro ⟨S, hSN, ht⟩ d
    let g (i : Fin (n+1)) := f (enumS S i)
    have hm (i) : enumS S i ∈ S.val := Finset.orderEmbOfFin_mem _ _ _
    have hinj : Function.Injective g := fun _ _ he =>
      (enumS S).injective ((test_ne S f).mp ht (hm _) (hm _) he)
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj d
    exact ⟨_, hSN (hm i), hi⟩


def constraints {k : Nat} (n : Nat) (H : Hosts k) : Finset (Slice k (n+1)) :=
  Finset.univ.filter fun S => ∃ N ∈ H, S.val ⊆ N

theorem mem_ext {k n : Nat} (H : Hosts k) (f : Word k (n+1)) :
    f ∈ extensions (n+1) H ↔ ∀ S ∈ constraints n H, test S f = 0 := by
  simp only [extensions, constraints, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h S ⟨N, hN, hSN⟩
    by_contra hn
    obtain ⟨d, hd⟩ := h N hN
    obtain ⟨x, hx, he⟩ := (no_missing N f).mpr ⟨S, hSN, hn⟩ d
    exact hd x hx he
  · intro h N hN
    by_contra hn
    push Not at hn
    obtain ⟨S, hSN, hne⟩ := (no_missing N f).mp hn
    exact hne (h S ⟨N, hN, hSN⟩)

theorem sparse {k n : Nat} (R : Finset (Slice k (n+1))) :
    ∃ S : Finset (Slice k (n+1)), S.card ≤ k.choose n ∧
      ∀ f, (∀ i ∈ S, test i f = 0) ↔ ∀ i ∈ R, test i f = 0 := by
  have hEmpty : LinearIndepOn ℚ (@test k n) (∅ : Set (Slice k (n+1))) :=
    linearIndependent_empty_type
  obtain ⟨s, hsR, _, hspan, hind⟩ := exists_linearIndepOn_extension hEmpty
    (Set.empty_subset (R : Set (Slice k (n+1))))
  let S := s.toFinset
  have hS : (S : Set (Slice k (n+1))) = s := Set.coe_toFinset _
  have hd : Module.finrank ℚ (space k n) ≤ k.choose n := by
    refine (finrank_range_le_card (@minorCoord k n)).trans ?_
    simp [Slice]
  have hr : span ℚ (Set.range ((@test k n) ∘ (@Subtype.val _ (· ∈ s)))) ≤ space k n := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact test_mem _
  have hc : S.card ≤ k.choose n := by
    rw [show S.card = Fintype.card s by simp [S]]
    rw [← finrank_span_eq_card hind.linearIndependent]
    exact (Submodule.finrank_mono hr).trans hd
  refine ⟨S, hc, fun f => ⟨?_, ?_⟩⟩
  · intro h i hi
    have hk : span ℚ (test '' s) ≤ LinearMap.ker (LinearMap.proj f) := by
      apply span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact h j (by simpa [S] using hj)
    exact hk (hspan ⟨i, hi, rfl⟩)
  · intro h i hi
    exact h i (hsR (by simpa [S] using hi))

theorem slots {I : Type} [Fintype I] (S : Finset I) {m : Nat} (hc : S.card ≤ m) :
    ∃ c : Fin m → Option I, ∀ i, i ∈ S ↔ ∃ j, c j = some i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := S) (β := Fin m) (by simpa using hc)
  let c (j : Fin m) : Option I :=
    if h : ∃ t : S, e t = j then some h.choose.val else none
  refine ⟨c, fun i => ⟨?_, ?_⟩⟩
  · intro hi
    let t : S := ⟨i, hi⟩
    refine ⟨e t, ?_⟩
    have hex : ∃ u : S, e u = e t := ⟨t, rfl⟩
    simp only [c, dite_eq_left hex, e.injective hex.choose_spec, t]
  · rintro ⟨j, hj⟩
    by_cases h : ∃ t : S, e t = j
    · simp only [c, dite_eq_left h, Option.some.injEq] at hj
      exact hj ▸ h.choose.property
    · simp only [c, dite_eq_right h, reduceCtorEq] at hj

theorem upper {k n : Nat} :
    (Finset.univ.image (@extensions k (n+1))).card ≤
      (1 + k.choose (n+1))^(k.choose n) := by
  let Code := Fin (k.choose n) → Option (Slice k (n+1))
  let decode (c : Code) : Finset (Word k (n+1)) :=
    Finset.univ.filter fun f => ∀ i, (∃ j, c j = some i) → test i f = 0
  have hsub : Finset.univ.image (@extensions k (n+1)) ⊆ Finset.univ.image decode := by
    intro A hA
    obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨S, hc, he⟩ := sparse (constraints n H)
    obtain ⟨c, hslots⟩ := slots S hc
    refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
    ext f
    simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, mem_ext, ← hslots, he]
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ Fintype.card Code := Finset.card_image_le.trans_eq Finset.card_univ
    _ = _ := by simp [Code, Slice, Nat.add_comm]


abbrev Bank (p : Nat) := Fin p ⊕ Bool
abbrev Prefix (p s : Nat) := Fin p → Fin s
abbrev Family (p s : Nat) := Prefix p s → Equiv.Perm (Fin s)

def picks {p s : Nat} (a : Prefix p s) (x y : Fin s) : Bank p → Fin s
  | .inl i => a i
  | .inr false => x
  | .inr true => y

def pin {p s k : Nat} (e : (Bank p × Fin s) ↪ Fin k)
    (a : Prefix p s) (x y : Fin s) (b : Bank p) : Fin k := e (b, picks a x y b)

theorem pin_inj {p s k : Nat} (e : (Bank p × Fin s) ↪ Fin k)
    (a : Prefix p s) (x y : Fin s) : Function.Injective (pin e a x y) := by
  intro i j h
  exact congrArg Prod.fst (e.injective h)

def clique {p s k : Nat} (e : (Bank p × Fin s) ↪ Fin k)
    (a : Prefix p s) (x y : Fin s) : Finset (Fin k) := Finset.univ.image (pin e a x y)

def host {p s k : Nat} (e : (Bank p × Fin s) ↪ Fin k) (π : Family p s) : Hosts k :=
  Finset.univ.image fun u : Prefix p s × Fin s => clique e u.1 u.2 (π u.1 u.2)

def shade {p s : Nat} (π : Family p s) (a : Prefix p s) (x : Fin s) :
    Bank p × Fin s → Bank p
  | (.inl i, z) => if z = a i then .inl i else .inr false
  | (.inr false, z) => if z = x then .inr false else .inr true
  | (.inr true, z) => if z = π a x then .inr false else .inr true

theorem shade_query {p s : Nat} (π : Family p s) (a : Prefix p s)
    (x y : Fin s) (hn : π a x ≠ y) (b : Bank p) :
    shade π a x (b, picks a x y b) = b := by
  rcases b with i | b
  · simp [picks, shade]
  · cases b <;> simp [picks, shade, Ne.symm hn]

theorem shade_matched {p s : Nat} (π : Family p s) (a a' : Prefix p s) (x j : Fin s) :
    ¬ Function.Surjective (fun b => shade π a x (b, picks a' j (π a' j) b)) := by
  intro hsur
  have he : a' = a := by
    funext i
    obtain ⟨b, hb⟩ := hsur (Sum.inl i)
    rcases b with l | b
    · change (if a' l = a l then Sum.inl l else Sum.inr false) = Sum.inl i at hb
      split at hb
      next hz =>
        cases hb
        exact hz
      next => contradiction
    · cases b
      · by_cases hj : j = x <;> simp [picks, shade, hj] at hb
      · by_cases hj : π a' j = π a x <;> simp [picks, shade, hj] at hb
  subst a'
  have hi := Finite.injective_iff_surjective.mpr hsur
  have hcollision : shade π a x (Sum.inr false, picks a j (π a j) (Sum.inr false)) =
      shade π a x (Sum.inr true, picks a j (π a j) (Sum.inr true)) := by
    by_cases hj : j = x <;> simp [shade, picks, hj]
  have hf : (Sum.inr false : Bank p) = Sum.inr true := hi hcollision
  cases hf

theorem clique_test {p s k q : Nat} (e : (Bank p × Fin s) ↪ Fin k) (E : Bank p ≃ Fin q)
    (π : Family p s) (a : Prefix p s) (x y : Fin s) :
    clique e a x y ∈ table (extensions q (host e π)) ↔ π a x ≠ y := by
  have hm (a' : Prefix p s) (j l : Fin s) (b : Bank p) :
      pin e a' j l b ∈ clique e a' j l := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hc : (clique e a x y).card = q := by
    rw [clique, Finset.card_image_of_injective _ (pin_inj e a x y), Finset.card_univ,
      Fintype.card_congr E, Fintype.card_fin]
  constructor
  · intro h hy
    obtain ⟨_, f, hf, hinj⟩ := (Finset.mem_filter.mp h).2
    have hH : clique e a x y ∈ host e π := by
      exact Finset.mem_image.mpr ⟨(a,x), Finset.mem_univ _, by rw [← hy]⟩
    obtain ⟨d, hd⟩ := (Finset.mem_filter.mp hf).2 _ hH
    let g := fun b => E.symm (f (pin e a x y b))
    have hg : Function.Injective g := fun i j he => pin_inj e a x y
      (hinj (hm _ _ _ i) (hm _ _ _ j) (E.symm.injective he))
    obtain ⟨b, hb⟩ := Finite.surjective_of_injective hg (E.symm d)
    exact hd _ (hm _ _ _ b) (E.symm.injective hb)
  · intro hne
    let f : Word k q := fun v => E (Function.extend e (shade π a x) (fun _ => Sum.inr false) v)
    have hf (a' : Prefix p s) (j l : Fin s) (b : Bank p) :
        f (pin e a' j l b) = E (shade π a x (b, picks a' j l b)) := by
      simp only [f, pin, e.injective.extend_apply]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.le, f, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro N hN
      obtain ⟨⟨a', j⟩, _, rfl⟩ := Finset.mem_image.mp hN
      have hmiss := shade_matched π a a' x j
      unfold Function.Surjective at hmiss
      push Not at hmiss
      obtain ⟨c, hmiss⟩ := hmiss
      refine ⟨E c, ?_⟩
      intro v hv he
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
      exact hmiss b (E.injective ((hf _ _ _ _).symm.trans he))
    · intro v hv w hw he
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hw
      simp only [hf, shade_query π a x y hne, E.injective.eq_iff] at he
      exact congrArg _ he

theorem lower {k q : Nat} (hq : 3 ≤ q) :
    ((k/q).factorial)^((k/q)^(q-2)) ≤
      (Finset.univ.image (fun H : Hosts k => table (extensions q H))).card := by
  let p := q-2
  let s := k/q
  have hb : Fintype.card (Bank p) = q := by simp [Bank, p]; omega
  let E : Bank p ≃ Fin q := Fintype.equivOfCardEq (by simpa using hb)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bank p × Fin s) (β := Fin k)
    (by simpa [Fintype.card_prod, hb, s, Nat.mul_comm] using Nat.div_mul_le_self k q)
  let ans (π : Family p s) := table (extensions q (host e π))
  have inj : Function.Injective ans := by
    intro π τ he
    funext a
    apply Equiv.ext
    intro x
    by_contra hn
    have hmem := (clique_test e E π a x (τ a x)).mpr hn
    change clique e a x (τ a x) ∈ ans π at hmem
    rw [he] at hmem
    exact (clique_test e E τ a x (τ a x)).mp hmem rfl
  have hsub : Finset.univ.image ans ⊆
      Finset.univ.image (fun H : Hosts k => table (extensions q H)) := by
    intro A hA
    obtain ⟨π, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.mem_image.mpr ⟨host e π, Finset.mem_univ _, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ] at hcard
  simpa [Family, Prefix, Fintype.card_perm, p, s] using hcard


def allAnswers (k q : Nat) := Finset.univ.image (fun H : Hosts k => table (extensions q H))

def allExt (k q : Nat) := Finset.univ.image (@extensions k q)

theorem counts (k q : Nat) (hq : 3 ≤ q) :
    ((k/q).factorial)^((k/q)^(q-2)) ≤ (allAnswers k q).card ∧
    (allAnswers k q).card ≤ (allExt k q).card ∧
    (allExt k q).card ≤ (1 + k.choose q)^(k.choose (q-1)) := by
  refine ⟨lower hq, ?_, ?_⟩
  · unfold allAnswers allExt
    change (Finset.univ.image (table ∘ @extensions k q)).card ≤ _
    rw [← Finset.image_image]
    exact Finset.card_image_le
  · obtain ⟨n, rfl⟩ : ∃ n, q = n+1 := ⟨q-1, by omega⟩
    exact upper

end
end PEqualNP.Outside.L_lib_2943_aux

open PEqualNP.Outside.L_lib_2943_aux

theorem PEqualNP.Outside.L_lib_2943 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q k : Nat, 3 ≤ q →
  let s := k/q
  let T := Fin k
  let ext := fun H : Finset (Finset T) =>
    (Finset.univ : Finset (T → Fin q)).filter (fun f =>
      ∀ N ∈ H, ∃ d : Fin q, ∀ x ∈ N, f x ≠ d)
  let answers := fun H : Finset (Finset T) =>
    (Finset.univ : Finset (Finset T)).filter (fun (Q : Finset T) =>
      Q.card ≤ q ∧ ∃ f ∈ ext H, Set.InjOn f (Q : Set T))
  let hosts := (Finset.univ : Finset (Finset (Finset T)))
  (s.factorial)^(s^(q-2)) ≤ (hosts.image answers).card ∧
    (hosts.image answers).card ≤ (hosts.image ext).card ∧
    (hosts.image ext).card ≤ (1 + Nat.choose k q)^(Nat.choose k (q-1))) := by
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro q k hq s T ext answers hosts
  have he : ext = @extensions k q := by
    funext H
    apply Finset.ext
    intro f
    simp [ext, extensions]
    rfl
  have ha : answers = fun H : Hosts k => table (extensions q H) := by
    funext H
    apply Finset.ext
    intro Q
    simp only [answers, table, Finset.mem_filter, Finset.mem_univ, true_and, he]
    rfl
  have hh : hosts.image ext = allExt k q := by
    apply Finset.ext
    intro A
    simp only [hosts, allExt, Finset.mem_image, Finset.mem_univ, true_and, he]
    rfl
  have ht : hosts.image answers = allAnswers k q := by
    apply Finset.ext
    intro A
    simp only [hosts, allAnswers, Finset.mem_image, Finset.mem_univ, true_and, ha]
    rfl
  rw [ht, hh]
  exact counts k q hq
