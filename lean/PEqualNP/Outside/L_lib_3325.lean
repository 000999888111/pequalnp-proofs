import Mathlib
import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_3325

abbrev C := Fin 3
abbrev Port (k m : Nat) := Fin k ⊕ Fin m
abbrev Query (k m : Nat) := (Fin k → C) × (Fin m → C) × (Fin m → C)
abbrev Vert (k m n : Nat) := C ⊕ (Port k m ⊕ Fin n)

def Proper {V : Type} (G : SimpleGraph V) (c : V → C) : Prop :=
  ∀ a b, G.Adj a b → c a ≠ c b

def Anchors {k m n : Nat} (G : SimpleGraph (Vert k m n)) : Prop :=
  ∀ a b : C, a ≠ b → G.Adj (Sum.inl a) (Sum.inl b)

def Guard {k m n : Nat} (c : Vert k m n → C) : Prop :=
  c (Sum.inl 0) ≠ 1 ∧ c (Sum.inl 0) ≠ 2 ∧ c (Sum.inl 1) ≠ 2

def Fits {k m : Nat} (x : Port k m → C) (t : Query k m) : Prop :=
  (∀ i, x (Sum.inl i) ≠ t.1 i) ∧
  ∀ j, x (Sum.inr j) ≠ t.2.1 j ∧ x (Sum.inr j) ≠ t.2.2 j

def Yes {k m n : Nat} (G : SimpleGraph (Vert k m n)) (t : Query k m) : Prop :=
  ∃ c, Proper G c ∧ Guard c ∧ Fits (fun p => c (Sum.inr (Sum.inl p))) t

def Far {I : Type} (x y : I → C) : Prop := ∀ i, x i ≠ y i

theorem grid (f : C → C → C)
    (hf : ∀ a b x y, a ≠ b → x ≠ y → f a x ≠ f b y) :
    (∃ g : C → C, Function.Injective g ∧ ∀ a x, f a x = g a) ∨
    (∃ g : C → C, Function.Injective g ∧ ∀ a x, f a x = g x) := by
  classical
  by_cases hi : ∃ a, Function.Injective (f a)
  · obtain ⟨a, ha⟩ := hi
    refine Or.inr ⟨f a, ha, fun b y => ?_⟩
    by_cases hab : a = b
    · subst b
      rfl
    obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp ha (f b y)
    have he : x = y := by
      by_contra h
      exact hf a b x y hab h hx
    simpa [he] using hx.symm
  · push Not at hi
    have hd : ∀ a, ∃ d : C, (∃ x, f a x = d) ∧ ∀ b, a ≠ b → ∀ z, f b z ≠ d := by
      intro a
      obtain ⟨x, y, he, hn⟩ := Function.not_injective_iff.mp (hi a)
      refine ⟨f a x, ⟨x, rfl⟩, fun b hab z => ?_⟩
      by_cases hz : x = z
      · rw [he]
        exact (hf a b y z hab (fun hy => hn (hz.trans hy.symm))).symm
      · exact (hf a b x z hab hz).symm
    choose d hw hout using hd
    have hinj : Function.Injective d := by
      intro a b he
      by_contra hn
      obtain ⟨x, hx⟩ := hw b
      exact hout a b hn x (hx.trans he.symm)
    refine Or.inl ⟨d, hinj, fun a x => ?_⟩
    obtain ⟨b, hb⟩ := Finite.injective_iff_surjective.mp hinj (f a x)
    have hba : b = a := by
      by_contra hn
      exact hout b a hn x hb.symm
    simpa [hba] using hb.symm

def third (a b : C) : C := if a ≠ 0 ∧ b ≠ 0 then 0 else
  if a ≠ 1 ∧ b ≠ 1 then 1 else 2

theorem third_ne : ∀ a b : C, third a b ≠ a ∧ third a b ≠ b := by decide

theorem guard_fixed :
    ∀ f : C → C, Function.Injective f →
    f 0 ≠ 1 → f 0 ≠ 2 → f 1 ≠ 2 → ∀ a, f a = a := by decide

theorem third_unique :
    ∀ a b c d : C, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide


theorem rows {I : Type} (f : C → (I → C) → C)
    (hf : ∀ a b x y, a ≠ b → Far x y → f a x ≠ f b y)
    {x y : I → C} (hxy : Far x y) :
    (Function.Injective (fun a => f a x) ∧ ∀ a, f a x = f a y) ∨
    ((∀ a, f a x = f 0 x) ∧ ∀ a, f a y = f 0 y) := by
  let z : I → C := fun i => third (x i) (y i)
  let v : C → I → C := ![x, y, z]
  have hv : ∀ b d : C, b ≠ d → Far (v b) (v d) := by
    intro b d hbd i
    fin_cases b <;> fin_cases d <;>
      first | contradiction | exact hxy i | exact (hxy i).symm |
        exact (third_ne (x i) (y i)).1 | exact (third_ne (x i) (y i)).2 |
        exact (third_ne (x i) (y i)).1.symm | exact (third_ne (x i) (y i)).2.symm
  rcases grid (fun a b => f a (v b)) (fun a b x y hab hxy => hf a b _ _ hab (hv x y hxy)) with
    ⟨g, hg, h⟩ | ⟨g, _, h⟩
  · exact Or.inl ⟨fun a b e => hg ((h a 0).symm.trans (e.trans (h b 0))),
      fun a => (h a 0).trans (h a 1).symm⟩
  · exact Or.inr ⟨fun a => (h a 0).trans (h 0 0).symm, fun a => (h a 1).trans (h 0 1).symm⟩

theorem power_projection : ∀ n : Nat, ∀ f : (Fin n → C) → C,
    (∀ x y, Far x y → f x ≠ f y) →
    ∃ (i : Fin n) (g : C → C), Function.Injective g ∧ ∀ x, f x = g (x i) := by
  intro n
  induction n with
  | zero =>
    intro f h
    have hfar : Far (fun _ : Fin 0 => 0) (fun _ : Fin 0 => 0) := fun i => Fin.elim0 i
    exact (h _ _ hfar rfl).elim
  | succ n ih =>
    intro f hf
    let F : C → (Fin n → C) → C := fun a x => f (Fin.cons a x)
    have hF : ∀ a b x y, a ≠ b → Far x y → F a x ≠ F b y := by
      intro a b x y hab hxy
      apply hf
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hab
      · simpa using hxy j
    have not_const_inj (x : Fin n → C) (hx : ∀ a, F a x = F 0 x) :
        ¬Function.Injective (fun a => F a x) := by
      intro hi
      exact (by decide : (1 : C) ≠ 0) (hi (hx 1))
    have inj_step {x y : Fin n → C} (hxy : Far x y)
        (hx : Function.Injective (fun a => F a x)) :
        Function.Injective (fun a => F a y) ∧ ∀ a, F a x = F a y := by
      rcases rows F hF hxy with ⟨_, he⟩ | ⟨hc, _⟩
      · exact ⟨fun a b h => hx ((he a).trans (h.trans (he b).symm)), he⟩
      · exact (not_const_inj x hc hx).elim
    let x₀ : Fin n → C := fun _ => 0
    classical
    by_cases h₀ : Function.Injective (fun a => F a x₀)
    · have he (y : Fin n → C) (a : C) : F a x₀ = F a y := by
        let z : Fin n → C := fun i => third (x₀ i) (y i)
        have hxz : Far x₀ z := fun i => (third_ne (x₀ i) (y i)).1.symm
        have hzy : Far z y := fun i => (third_ne (x₀ i) (y i)).2
        exact ((inj_step hxz h₀).2 a).trans ((inj_step hzy (inj_step hxz h₀).1).2 a)
      refine ⟨0, fun a => F a x₀, h₀, fun x => ?_⟩
      have hcons : Fin.cons (x 0) (fun i : Fin n => x i.succ) = x := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      simpa only [F, hcons] using (he (fun i : Fin n => x i.succ) (x 0)).symm
    · have hc (y : Fin n → C) : ∀ a, F a y = F 0 y := by
        let z : Fin n → C := fun i => third (x₀ i) (y i)
        have hyz : Far y z := fun i => (third_ne (x₀ i) (y i)).2.symm
        have hzx : Far z x₀ := fun i => (third_ne (x₀ i) (y i)).1
        rcases rows F hF hyz with ⟨hy, _⟩ | ⟨hy, _⟩
        · exact (h₀ (inj_step hzx (inj_step hyz hy).1).1).elim
        · exact hy
      have hb : ∀ x y, Far x y → F 0 x ≠ F 0 y := by
        intro x y hxy
        simpa only [hc y 1] using hF 0 1 x y (by decide) hxy
      obtain ⟨i, g, hg, he⟩ := ih _ hb
      refine ⟨i.succ, g, hg, fun x => ?_⟩
      have hcons : Fin.cons (x 0) (fun i : Fin n => x i.succ) = x := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      simpa only [F, hcons] using (hc (fun i : Fin n => x i.succ) (x 0)).trans
        (he (fun i : Fin n => x i.succ))

theorem finite_projection {I : Type} [Fintype I] (f : (I → C) → C)
    (hf : ∀ x y, Far x y → f x ≠ f y) :
    ∃ (i : I) (g : C → C), Function.Injective g ∧ ∀ x, f x = g (x i) := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨i, g, hg, he⟩ := power_projection (Fintype.card I) (fun x => f (x ∘ e))
    (fun x y h => hf _ _ (fun j => h (e j)))
  exact ⟨e.symm i, g, hg, fun x => by
    simpa [Function.comp_def] using he (x ∘ e.symm)⟩

theorem realize {k m : Nat} {I : Type} [Fintype I] (words : I → Port k m → C) :
    ∃ (n : Nat) (G : SimpleGraph (Vert k m n)), Anchors G ∧
      ∀ t, Yes G t ↔ ∃ i, Fits (words i) t := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hI =>
    let := hI
    let G : SimpleGraph (Vert k m 1) := ⊤
    refine ⟨1, G, fun a b h => by simpa [G] using h, fun t => ?_⟩
    constructor
    · rintro ⟨c, hc, _, _⟩
      let emb : C ⊕ Fin 1 → Vert k m 1 := Sum.map id Sum.inr
      have he : Function.Injective emb :=
        Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩
      have h : Function.Injective (c ∘ emb) := by
        intro a b heq
        by_contra hab
        exact hc _ _ (by simpa [G] using (fun h => hab (he h) : emb a ≠ emb b)) heq
      have hc := Fintype.card_le_of_injective _ h
      simp at hc
    · rintro ⟨i, _⟩
      exact isEmptyElim i
  | inr hI =>
    let n := Fintype.card (I → C)
    let e : (I → C) ≃ Fin n := Fintype.equivFin _
    let node : (I → C) → Vert k m n := fun x => Sum.inr (Sum.inr (e x))
    let label : Vert k m n → I → C :=
      Sum.elim (fun a _ => a) (Sum.elim (fun p i => words i p) e.symm)
    have hn (x : I → C) : label (node x) = x := by simp [label, node]
    let G : SimpleGraph (Vert k m n) :=
      { Adj := fun a b => a ≠ b ∧ Far (label a) (label b)
        symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).symm⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have edge {a b : Vert k m n} (h : Far (label a) (label b)) : G.Adj a b :=
      ⟨fun he => by obtain ⟨i⟩ := hI; exact h i (congrFun (congrArg label he) i), h⟩
    refine ⟨n, G, fun a b h => edge (fun _ => h), fun t => ?_⟩
    constructor
    · rintro ⟨c, hc, hg, ht⟩
      have agrees (a : Vert k m n) : c a = c (node (label a)) := by
        let x := label a
        let y : I → C := fun i => third (x i) (x i)
        let z : I → C := fun i => third (x i) (y i)
        have hxy : Far x y := fun i => (third_ne (x i) (x i)).1.symm
        have hxz : Far x z := fun i => (third_ne (x i) (y i)).1.symm
        have hyz : Far y z := fun i => (third_ne (x i) (y i)).2.symm
        have h₁ := hc (node y) (node z) (edge (by simpa only [hn] using hyz))
        have h₂ := hc a (node y) (edge (by simpa only [hn] using hxy))
        have h₃ := hc a (node z) (edge (by simpa only [hn] using hxz))
        have h₄ := hc (node x) (node y) (edge (by simpa only [hn] using hxy))
        have h₅ := hc (node x) (node z) (edge (by simpa only [hn] using hxz))
        exact third_unique _ _ _ _ h₁ h₂ h₃ h₄ h₅
      obtain ⟨i, g, hgi, hproj⟩ := finite_projection (fun x => c (node x))
        (fun x y h => hc _ _ (edge (by simpa only [hn] using h)))
      have anchor (a : C) : c (Sum.inl a) = g a :=
        (agrees _).trans (hproj (fun _ => a))
      rcases hg with ⟨hg₀, hg₁, hg₂⟩
      have hid := guard_fixed g hgi (anchor 0 ▸ hg₀) (anchor 0 ▸ hg₁) (anchor 1 ▸ hg₂)
      have hp (p : Port k m) : c (Sum.inr (Sum.inl p)) = words i p :=
        (agrees _).trans ((hproj (fun j => words j p)).trans (hid _))
      exact ⟨i, by simpa only [hp] using ht⟩
    · rintro ⟨i, hi⟩
      exact ⟨fun a => label a i, fun a b h => h.2 i,
        (by decide : (0 : C) ≠ 1 ∧ (0 : C) ≠ 2 ∧ (1 : C) ≠ 2), hi⟩

abbrev Word (k m : Nat) := (Fin k → Fin 2) × (Fin m → C)

def bit (b : Fin 2) : C := if b = 0 then 0 else 1

def opposite (b : Fin 2) : C := if b = 0 then 1 else 0

def wordPorts {k m : Nat} (w : Word k m) : Port k m → C :=
  Sum.elim (fun i => bit (w.1 i)) w.2

def query {k m : Nat} (w : Word k m) : Query k m :=
  (fun i => opposite (w.1 i), fun j => w.2 j + 1, fun j => w.2 j + 2)

theorem opposite_inj : Function.Injective opposite := by decide

theorem next_inj : Function.Injective (fun a : C => a + 1) := by decide

theorem query_inj {k m : Nat} : Function.Injective (@query k m) := by
  intro v w h
  apply Prod.ext
  · exact funext (fun i => opposite_inj (congrArg (fun t : Query k m => t.1 i) h))
  · exact funext (fun j => next_inj (congrArg (fun t : Query k m => t.2.1 j) h))

theorem bit_test : ∀ a b : Fin 2, bit a ≠ opposite b ↔ a = b := by decide

theorem trit_test : ∀ a b : C, (a ≠ b + 1 ∧ a ≠ b + 2) ↔ a = b := by decide

theorem word_test {k m : Nat} (v w : Word k m) : Fits (wordPorts v) (query w) ↔ v = w := by
  change ((∀ i, bit (v.1 i) ≠ opposite (w.1 i)) ∧
    ∀ j, v.2 j ≠ w.2 j + 1 ∧ v.2 j ≠ w.2 j + 2) ↔ v = w
  simp only [bit_test, trit_test]
  exact ⟨fun h => Prod.ext (funext h.1) (funext h.2), fun h => by subst w; simp⟩

theorem word_card (k m : Nat) : Fintype.card (Word k m) = 2^k * 3^m := by
  simp [Word]

def Shatters {k m : Nat} (U : Finset (Query k m)) : Prop :=
  ∀ S ⊆ U, ∃ (n : Nat) (G : SimpleGraph (Vert k m n)), Anchors G ∧
    ∀ t ∈ U, Yes G t ↔ t ∈ S

theorem lower (k m r : Nat) (hr : r ≤ 2^k * 3^m) :
    ∃ U : Finset (Query k m), U.card = r ∧ Shatters U := by
  classical
  obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Word k m))) (by simpa [word_card] using hr)
  let e : Word k m ↪ Query k m := ⟨query, query_inj⟩
  refine ⟨T.map e, by simpa using hT, fun S _ => ?_⟩
  let I := {w : Word k m // query w ∈ S}
  obtain ⟨n, G, hG, h⟩ := realize (I := I) (fun i => wordPorts i.val)
  refine ⟨n, G, hG, ?_⟩
  intro t ht
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp ht
  rw [h]
  constructor
  · rintro ⟨i, hi⟩
    have he := (word_test i.val w).mp hi
    exact he ▸ i.property
  · intro hw
    exact ⟨⟨w, hw⟩, (word_test w w).mpr rfl⟩

def singleValue (x : C) (b : Fin 2) : ℚ := if b = 0 then 1 else x.val

def singleCoeff (t : C) (b : Fin 2) : ℚ := if b = 0 then -(t.val : ℚ) else 1

def doubleValue (x b : C) : ℚ := if b = x then 1 else 0

def doubleCoeff (u v b : C) : ℚ := if b ≠ u ∧ b ≠ v then 1 else 0

def feature {k m : Nat} (x : Port k m → C) (w : Word k m) : ℚ :=
  (∏ i, singleValue (x (Sum.inl i)) (w.1 i)) *
    ∏ j, doubleValue (x (Sum.inr j)) (w.2 j)

def coeff {k m : Nat} (t : Query k m) (w : Word k m) : ℚ :=
  (∏ i, singleCoeff (t.1 i) (w.1 i)) *
    ∏ j, doubleCoeff (t.2.1 j) (t.2.2 j) (w.2 j)

theorem single_sum (x t : C) :
    (∑ b, singleValue x b * singleCoeff t b) = (x.val : ℚ) - t.val := by
  simp [Fin.sum_univ_two, singleValue, singleCoeff]
  ring

theorem double_sum (x u v : C) :
    (∑ b, doubleValue x b * doubleCoeff u v b) = doubleCoeff u v x := by
  simp [doubleValue, ite_mul]

theorem pairing {k m : Nat} (x : Port k m → C) (t : Query k m) :
    (∑ w, feature x w * coeff t w) ≠ 0 ↔ Fits x t := by
  classical
  have hexpand : (∑ w, feature x w * coeff t w) =
      (∏ i, (((x (Sum.inl i)).val : ℚ) - (t.1 i).val)) *
      ∏ j, doubleCoeff (t.2.1 j) (t.2.2 j) (x (Sum.inr j)) := by
    calc
      _ = (∏ i, ∑ b, singleValue (x (Sum.inl i)) b * singleCoeff (t.1 i) b) *
          ∏ j, ∑ b, doubleValue (x (Sum.inr j)) b * doubleCoeff (t.2.1 j) (t.2.2 j) b := by
            simp only [Fintype.prod_sum]
            rw [Finset.sum_mul, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            simp only [feature, coeff, Finset.prod_mul_distrib]
            ring
      _ = _ := by simp only [single_sum, double_sum]
  rw [hexpand, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp [Fits, sub_ne_zero, Fin.ext_iff, doubleCoeff]

theorem feature_independent {k m : Nat} {I : Type} [Fintype I]
    (x : I → Port k m → C) (t : I → Query k m)
    (h : ∀ i j, Fits (x i) (t j) ↔ i = j) :
    LinearIndependent ℚ (fun i => feature (x i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have hzero : (∑ w, (∑ i, a i * feature (x i) w) * coeff (t j) w) = 0 := by
    have hz (w : Word k m) : (∑ i, a i * feature (x i) w) = 0 := by
      have hh := congrFun ha w
      simpa [Finset.sum_apply] using hh
    simp [hz]
  simp_rw [Finset.sum_mul, mul_assoc] at hzero
  rw [Finset.sum_comm] at hzero
  simp_rw [← Finset.mul_sum] at hzero
  have hvanish (i : I) (hne : i ≠ j) : (∑ w, feature (x i) w * coeff (t j) w) = 0 :=
    not_ne_iff.mp (fun hn => hne ((h i j).mp ((pairing _ _).mp hn)))
  rw [Finset.sum_eq_single j] at hzero
  · exact (mul_eq_zero.mp hzero).resolve_right ((pairing _ _).mpr ((h j j).mpr rfl))
  · intro i _ hij
    rw [hvanish i hij, mul_zero]
  · simp

theorem upper {k m : Nat} (U : Finset (Query k m)) (hU : Shatters U) :
    U.card ≤ 2^k * 3^m := by
  classical
  let I := {t // t ∈ U}
  have hw (i : I) : ∃ x : Port k m → C, ∀ j : I, Fits x j.val ↔ i = j := by
    have hs : {i.val} ⊆ U := Finset.singleton_subset_iff.mpr i.property
    obtain ⟨n, G, _, hG⟩ := hU {i.val} hs
    obtain ⟨c, hc, hg, hf⟩ := (hG i.val i.property).mpr (Finset.mem_singleton_self _)
    refine ⟨fun p => c (Sum.inr (Sum.inl p)), fun j => ?_⟩
    constructor
    · intro hj
      have hj' := (hG j.val j.property).mp ⟨c, hc, hg, hj⟩
      exact Subtype.ext (Finset.mem_singleton.mp hj').symm
    · rintro rfl
      exact hf
  choose x hx using hw
  have hr := (feature_independent x (fun i => i.val) hx).fintype_card_le_finrank
  rwa [Module.finrank_pi, word_card, Fintype.card_coe] at hr
end PEqualNP.Outside.L_lib_3325

open PEqualNP.Outside.L_lib_3325 in
theorem PEqualNP.Outside.L_lib_3325 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k m r : Nat,
  let X := Fin k → Fin 3
  let Z := Fin m → Fin 3
  let Q := X × Z × Z
  let V := fun n : Nat => Fin 3 ⊕ ((Fin k ⊕ Fin m) ⊕ Fin n)
  let clique := fun (n : Nat) (G : SimpleGraph (V n)) =>
    ∀ a b : Fin 3, a ≠ b → G.Adj (Sum.inl a) (Sum.inl b)
  let yes := fun (n : Nat) (G : SimpleGraph (V n)) (t : Q) =>
    ∃ c : V n → Fin 3, (∀ a b, G.Adj a b → c a ≠ c b) ∧
      c (Sum.inl 0) ≠ 1 ∧ c (Sum.inl 0) ≠ 2 ∧ c (Sum.inl 1) ≠ 2 ∧
      (∀ i, c (Sum.inr (Sum.inl (Sum.inl i))) ≠ t.1 i) ∧
      ∀ j, c (Sum.inr (Sum.inl (Sum.inr j))) ≠ t.2.1 j ∧
        c (Sum.inr (Sum.inl (Sum.inr j))) ≠ t.2.2 j
  (∃ U : Finset Q, U.card = r ∧ ∀ S ⊆ U,
      ∃ (n : Nat) (G : SimpleGraph (V n)), clique n G ∧
        ∀ t ∈ U, yes n G t ↔ t ∈ S) ↔ r ≤ 2^k*3^m) := by
  intro k m r
  have hmain : (∃ U : Finset (Query k m), U.card = r ∧ Shatters U) ↔ r ≤ 2^k * 3^m :=
    ⟨fun ⟨U, hU, h⟩ => hU ▸ upper U h, lower k m r⟩
  simpa only [Shatters, Anchors, Yes, Proper, Guard, Fits, and_assoc] using hmain
