import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5269

variable {p : ℕ}

def orb {A B : Type} (actA : ZMod p → A → A) (actB : ZMod p → B → B) (a : A) (b : B) :
    Set (A × B) :=
  {z | ∃ t : ZMod p, z = (actA t a, actB (-t) b)}

def shL {A B : Type} (actA : ZMod p → A → A) (s : ZMod p) (u : Set (A × B)) : Set (A × B) :=
  Set.image (fun z : A × B => (actA s z.1, z.2)) u

def tr {A B C : Type} (w : Set (Set (A × B) × C)) (a : B) (v : Set (A × C)) : Prop :=
  ∃ u l r, (u, r) ∈ w ∧ (l, a) ∈ u ∧ (l, r) ∈ v

lemma act_comm {A : Type} {act : ZMod p → A → A}
    (hadd : ∀ (s t : ZMod p) x, act (s + t) x = act s (act t x)) (s t : ZMod p) (x : A) :
    act s (act t x) = act t (act s x) := by
  rw [← hadd, ← hadd, add_comm]

lemma shL_add {A B : Type} {actA : ZMod p → A → A}
    (hadd : ∀ (s t : ZMod p) x, actA (s + t) x = actA s (actA t x)) (s t : ZMod p)
    (u : Set (A × B)) : shL actA (s + t) u = shL actA s (shL actA t u) := by
  simp only [shL, Set.image_image, hadd]

lemma shL_zero {A B : Type} {actA : ZMod p → A → A} (h0 : ∀ x, actA 0 x = x)
    (u : Set (A × B)) : shL actA 0 u = u := by
  simp [shL, h0]

lemma shL_inj {A B : Type} {actA : ZMod p → A → A} (h0 : ∀ x, actA 0 x = x)
    (hadd : ∀ (s t : ZMod p) x, actA (s + t) x = actA s (actA t x)) {s : ZMod p}
    {u1 u2 : Set (A × B)} (h : shL actA s u1 = shL actA s u2) : u1 = u2 := by
  have := congrArg (shL actA (-s)) h
  rwa [← shL_add hadd, ← shL_add hadd, neg_add_cancel, shL_zero h0, shL_zero h0] at this

lemma shL_orb {A B : Type} {actA : ZMod p → A → A} {actB : ZMod p → B → B}
    (hadd : ∀ (s t : ZMod p) x, actA (s + t) x = actA s (actA t x)) (s : ZMod p) (a : A)
    (b : B) : shL actA s (orb actA actB a b) = orb actA actB (actA s a) b := by
  ext z
  simp only [shL, orb, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z', ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by rw [act_comm hadd]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, by rw [act_comm hadd]⟩

lemma orb_eq_of_mem {A B : Type} {actA : ZMod p → A → A} {actB : ZMod p → B → B}
    (haddA : ∀ (s t : ZMod p) x, actA (s + t) x = actA s (actA t x))
    (haddB : ∀ (s t : ZMod p) x, actB (s + t) x = actB s (actB t x))
    {a a' : A} {b b' : B} (h : (a', b') ∈ orb actA actB a b) :
    orb actA actB a b = orb actA actB a' b' := by
  obtain ⟨t, ht⟩ := h
  simp only [Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl⟩ := ht
  ext z
  simp only [orb, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s - t, ?_⟩
    have e : -(s - t) + -t = -s := by ring
    rw [← haddA, ← haddB, sub_add_cancel, e]
  · rintro ⟨s, rfl⟩
    refine ⟨s + t, ?_⟩
    rw [← haddA, ← haddB, neg_add]

lemma mem_self {A B : Type} {actA : ZMod p → A → A} {actB : ZMod p → B → B}
    (h0A : ∀ x, actA 0 x = x) (h0B : ∀ x, actB 0 x = x) (a : A) (b : B) :
    (a, b) ∈ orb actA actB a b :=
  ⟨0, by rw [neg_zero, h0A, h0B]⟩

lemma pre_cancel {L X : Type} {actL : ZMod p → L → L} {actX : ZMod p → X → X}
    (l : L) (x : X) (d : ZMod p) :
    (actL d l, actX d x) ∈ orb actL (fun t y => actX (-t) y) l x :=
  ⟨d, by simp only [neg_neg]⟩

lemma pre_cancel_unique {L X : Type} {actL : ZMod p → L → L} {actX : ZMod p → X → X}
    (hXtr : ∀ x y, ∃! t : ZMod p, actX t x = y) {l l' : L} {x : X} {d : ZMod p}
    (h : (l', actX d x) ∈ orb actL (fun t y => actX (-t) y) l x) : l' = actL d l := by
  obtain ⟨t, ht⟩ := h
  simp only [Prod.mk.injEq, neg_neg] at ht
  obtain ⟨rfl, h2⟩ := ht
  have e : d = t := (hXtr x (actX d x)).unique rfl h2.symm
  rw [e]

lemma tr_iff {L X R : Type} {actL : ZMod p → L → L} {actX : ZMod p → X → X}
    {actR : ZMod p → R → R}
    (hLadd : ∀ (s t : ZMod p) x, actL (s + t) x = actL s (actL t x))
    (hXtr : ∀ x y, ∃! t : ZMod p, actX t x = y)
    {l0 : L} {x0 : X} {r0 : R} {d : ZMod p} {v : Set (L × R)} :
    tr (orb (shL actL) actR (orb actL (fun t y => actX (-t) y) l0 x0) r0) (actX d x0) v ↔
      ∃ t, (actL d (actL t l0), actR (-t) r0) ∈ v := by
  constructor
  · rintro ⟨u, l, r, ⟨t, ht⟩, hl, hv⟩
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [shL_orb hLadd] at hl
    have e := pre_cancel_unique hXtr hl
    subst e
    exact ⟨t, hv⟩
  · rintro ⟨t, ht⟩
    refine ⟨_, _, _, ⟨t, rfl⟩, ?_, ht⟩
    rw [shL_orb hLadd]
    exact pre_cancel _ _ _

lemma tr_res {L X R : Type} {actL : ZMod p → L → L} {actX : ZMod p → X → X}
    {actR : ZMod p → R → R} (hL0 : ∀ x, actL 0 x = x)
    (hLadd : ∀ (s t : ZMod p) x, actL (s + t) x = actL s (actL t x))
    (hXtr : ∀ x y, ∃! t : ZMod p, actX t x = y)
    (hR0 : ∀ x, actR 0 x = x) (hRadd : ∀ (s t : ZMod p) x, actR (s + t) x = actR s (actR t x))
    {l0 : L} {x0 : X} {r0 : R} {d : ZMod p} {l1 : L} {r1 : R} :
    tr (orb (shL actL) actR (orb actL (fun t y => actX (-t) y) l0 x0) r0) (actX d x0)
        (orb actL actR l1 r1) ↔
      orb actL actR l1 r1 = orb actL actR (actL d l0) r0 := by
  rw [tr_iff hLadd hXtr]
  constructor
  · rintro ⟨t, ht⟩
    rw [orb_eq_of_mem hLadd hRadd ht]
    symm
    apply orb_eq_of_mem hLadd hRadd
    exact ⟨t, by rw [act_comm hLadd]⟩
  · intro h
    refine ⟨0, ?_⟩
    rw [h, hL0, neg_zero, hR0]
    exact mem_self hL0 hR0 _ _

lemma orb_shift_iff {L R : Type} {actL : ZMod p → L → L} {actR : ZMod p → R → R}
    (hL0 : ∀ x, actL 0 x = x)
    (hLadd : ∀ (s t : ZMod p) x, actL (s + t) x = actL s (actL t x))
    (s : ZMod p) (l1 l2 : L) (r1 r2 : R) :
    orb actL actR (actL s l1) r1 = orb actL actR (actL s l2) r2 ↔
      orb actL actR l1 r1 = orb actL actR l2 r2 := by
  rw [← shL_orb hLadd, ← shL_orb hLadd]
  exact ⟨shL_inj hL0 hLadd, fun h => h ▸ rfl⟩

theorem main_key {L X R : Type} {actL : ZMod p → L → L} {actX : ZMod p → X → X}
    {actR : ZMod p → R → R} (hL0 : ∀ x, actL 0 x = x)
    (hLadd : ∀ (s t : ZMod p) x, actL (s + t) x = actL s (actL t x))
    (hXadd : ∀ (s t : ZMod p) x, actX (s + t) x = actX s (actX t x))
    (hXtr : ∀ x y, ∃! t : ZMod p, actX t x = y)
    (hR0 : ∀ x, actR 0 x = x) (hRadd : ∀ (s t : ZMod p) x, actR (s + t) x = actR s (actR t x)) :
    (∀ u : Set (L × X), (∃ l x, u = orb actL (fun t y => actX (-t) y) l x) →
      ∀ a, ∃! l, (l, a) ∈ u) ∧
    (∀ l x (d : ZMod p), (actL d l, actX d x) ∈ orb actL (fun t y => actX (-t) y) l x) ∧
    (∀ w, (∃ u r, (∃ l x, u = orb actL (fun t y => actX (-t) y) l x) ∧
        w = orb (shL actL) actR u r) →
      ∀ a, ∃! v, (∃ l r, v = orb actL actR l r) ∧ tr w a v) ∧
    (∀ l x r (d : ZMod p), tr (orb (shL actL) actR (orb actL (fun t y => actX (-t) y) l x) r)
      (actX d x) (orb actL actR (actL d l) r)) ∧
    (∀ w v a (s : ZMod p), (∃ u r, (∃ l x, u = orb actL (fun t y => actX (-t) y) l x) ∧
        w = orb (shL actL) actR u r) → (∃ l r, v = orb actL actR l r) →
      (∃ l r, shL actL s v = orb actL actR l r) ∧
      (∃ u r, (∃ l x, u = orb actL (fun t y => actX (-t) y) l x) ∧
        shL (shL actL) s w = orb (shL actL) actR u r) ∧
      (tr w (actX s a) (shL actL s v) ↔ tr w a v) ∧
      (tr (shL (shL actL) s w) a (shL actL s v) ↔ tr w a v)) := by
  refine ⟨?_, fun l x d => pre_cancel l x d, ?_, ?_, ?_⟩
  · rintro u ⟨l, x, rfl⟩ a
    obtain ⟨d, rfl, -⟩ := hXtr x a
    exact ⟨actL d l, pre_cancel l x d, fun l' h => pre_cancel_unique hXtr h⟩
  · rintro w ⟨u, r, ⟨l, x, rfl⟩, rfl⟩ a
    obtain ⟨d, rfl, -⟩ := hXtr x a
    refine ⟨orb actL actR (actL d l) r,
      ⟨⟨_, _, rfl⟩, (tr_res hL0 hLadd hXtr hR0 hRadd).2 rfl⟩, ?_⟩
    rintro v ⟨⟨l1, r1, rfl⟩, h⟩
    exact (tr_res hL0 hLadd hXtr hR0 hRadd).1 h
  · intro l x r d
    exact (tr_res hL0 hLadd hXtr hR0 hRadd).2 rfl
  · rintro w v a s ⟨u, r0, ⟨l0, x0, rfl⟩, rfl⟩ ⟨l1, r1, rfl⟩
    obtain ⟨d, rfl, -⟩ := hXtr x0 a
    rw [shL_orb hLadd, shL_orb (shL_add hLadd), shL_orb hLadd]
    refine ⟨⟨_, _, rfl⟩, ⟨_, _, ⟨_, _, rfl⟩, rfl⟩, ?_, ?_⟩
    · rw [← hXadd, tr_res hL0 hLadd hXtr hR0 hRadd, tr_res hL0 hLadd hXtr hR0 hRadd, hLadd]
      exact orb_shift_iff hL0 hLadd _ _ _ _ _
    · rw [tr_res hL0 hLadd hXtr hR0 hRadd, tr_res hL0 hLadd hXtr hR0 hRadd,
        act_comm hLadd d s]
      exact orb_shift_iff hL0 hLadd _ _ _ _ _

end PEqualNP.Outside.L_lib_5269

theorem PEqualNP.Outside.L_lib_5269 : (∀ (p : ℕ), 2 ≤ p →
  ∀ (L X R : Type), Finite L → Finite X → Finite R →
    ∀ (actL : ZMod p → L → L) (actX : ZMod p → X → X) (actR : ZMod p → R → R),
      let isTorsor {A : Type} (act : ZMod p → A → A) : Prop :=
        Nonempty A ∧
        (∀ x, act 0 x = x) ∧
        (∀ (s t : ZMod p) x, act (s + t) x = act s (act t x)) ∧
        (∀ x y, ∃! t : ZMod p, act t x = y)
      let orbit {A B : Type} (actA : ZMod p → A → A) (actB : ZMod p → B → B)
          (a : A) (b : B) : Set (A × B) :=
        {z | ∃ t : ZMod p, z = (actA t a, actB (-t) b)}
      let shiftLeft {A B : Type} (actA : ZMod p → A → A) (s : ZMod p)
          (u : Set (A × B)) : Set (A × B) :=
        Set.image (fun z : A × B => (actA s z.1, z.2)) u
      let prefixOrbit (l : L) (x : X) : Set (L × X) :=
        orbit actL (fun t y => actX (-t) y) l x
      let suffixOrbit (u : Set (L × X)) (r : R) : Set (Set (L × X) × R) :=
        orbit (shiftLeft actL) actR u r
      let resultOrbit (l : L) (r : R) : Set (L × R) :=
        orbit actL actR l r
      let isPrefixOrbit (u : Set (L × X)) : Prop := ∃ l x, u = prefixOrbit l x
      let isSuffixOrbit (w : Set (Set (L × X) × R)) : Prop :=
        ∃ u r, isPrefixOrbit u ∧ w = suffixOrbit u r
      let isResultOrbit (v : Set (L × R)) : Prop := ∃ l r, v = resultOrbit l r
      let cancelsTo (u : Set (L × X)) (a : X) (l : L) : Prop := (l, a) ∈ u
      let transportsTo (w : Set (Set (L × X) × R)) (a : X) (v : Set (L × R)) : Prop :=
        ∃ u l r, (u, r) ∈ w ∧ cancelsTo u a l ∧ (l, r) ∈ v
      isTorsor actL → isTorsor actX → isTorsor actR →
        (∀ u, isPrefixOrbit u → ∀ a, ∃! l, cancelsTo u a l) ∧
        (∀ l x (d : ZMod p), cancelsTo (prefixOrbit l x) (actX d x) (actL d l)) ∧
        (∀ w, isSuffixOrbit w → ∀ a, ∃! v, isResultOrbit v ∧ transportsTo w a v) ∧
        (∀ l x r (d : ZMod p),
          transportsTo (suffixOrbit (prefixOrbit l x) r) (actX d x) (resultOrbit (actL d l) r)) ∧
        (∀ w v a (s : ZMod p), isSuffixOrbit w → isResultOrbit v →
          let shiftedV := shiftLeft actL s v
          let shiftedW := shiftLeft (shiftLeft actL) s w
          isResultOrbit shiftedV ∧ isSuffixOrbit shiftedW ∧
            (transportsTo w (actX s a) shiftedV ↔ transportsTo w a v) ∧
            (transportsTo shiftedW a shiftedV ↔ transportsTo w a v))) := by
  intro p _ L X R _ _ _ actL actX actR isTorsor orbit shiftLeft prefixOrbit suffixOrbit
    resultOrbit isPrefixOrbit isSuffixOrbit isResultOrbit cancelsTo transportsTo hL hX hR
  obtain ⟨_, hL0, hLadd, -⟩ := hL
  obtain ⟨_, -, hXadd, hXtr⟩ := hX
  obtain ⟨_, hR0, hRadd, -⟩ := hR
  exact PEqualNP.Outside.L_lib_5269.main_key hL0 hLadd hXadd hXtr hR0 hRadd
