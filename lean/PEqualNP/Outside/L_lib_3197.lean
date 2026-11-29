import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3197

open Finset Module

variable {k : ℕ}

abbrev E (k : ℕ) := Fin k → ZMod 2

def bz (b : Bool) : ZMod 2 := if b then 1 else 0

lemma z2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma bz_dec (x : ZMod 2) {i : Decidable (x = 1)} : bz (@decide (x = 1) i) = x := by
  unfold bz
  rcases z2 x with r | r
  · have : ¬ x = 1 := by rw [r]; decide
    rw [decide_eq_false this, r]; rfl
  · rw [decide_eq_true r, r]; rfl

lemma bz_inj (a b : Bool) : bz a = bz b ↔ a = b := by
  cases a <;> cases b <;> decide

lemma bz_xor (a b : Bool) : bz (Bool.xor a b) = bz a + bz b := by
  cases a <;> cases b <;> decide

def phi (k : ℕ) : (Fin k → Bool) ≃ E k where
  toFun x i := bz (x i)
  invFun z i := decide (z i = 1)
  left_inv x := by
    funext i
    show decide (bz (x i) = 1) = x i
    cases x i <;> decide
  right_inv z := by
    funext i
    exact bz_dec (z i)

lemma bz_dot (x y : Fin k → Bool) (F : Finset (Fin k))
    (hF : ∀ i, i ∈ F ↔ x i = true ∧ y i = true) {inst : Decidable (F.card % 2 = 1)} :
    bz (@decide (F.card % 2 = 1) inst) = dotProduct (phi k x) (phi k y) := by
  have h1 : dotProduct (phi k x) (phi k y) = (F.card : ZMod 2) := by
    have : F = univ.filter (fun i => x i = true ∧ y i = true) := by
      ext i; rw [hF, mem_filter]; simp
    rw [this, card_filter, Nat.cast_sum]
    refine sum_congr rfl (fun i _ => ?_)
    show bz (x i) * bz (y i) = _
    cases x i <;> cases y i <;> simp [bz]
  rw [h1, ← ZMod.natCast_mod F.card 2]
  rcases Nat.mod_two_eq_zero_or_one F.card with q | q
  · have : ¬ F.card % 2 = 1 := by rw [q]; decide
    rw [decide_eq_false this, q]; rfl
  · rw [decide_eq_true q, q]; rfl

lemma two (v : E k) : v + v = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (v i)

lemma cancel (x y : E k) : x + y + y = x := by rw [add_assoc, two, add_zero]

def perp (A : Submodule (ZMod 2) (E k)) : Submodule (ZMod 2) (E k) :=
  { carrier := {y | ∀ x ∈ A, dotProduct x y = 0}
    zero_mem' := fun x _ => dotProduct_zero x, add_mem' := fun {a b} ha hb x hx => by
      rw [dotProduct_add, ha x hx, hb x hx, add_zero]
    smul_mem' := fun s a ha x hx => by
      rw [dotProduct_smul, ha x hx, smul_zero] }

def pairing (A : Submodule (ZMod 2) (E k)) : E k →ₗ[ZMod 2] Dual (ZMod 2) A where
  toFun y :=
    { toFun := fun x => dotProduct x.1 y
      map_add' := fun u v => add_dotProduct _ _ _
      map_smul' := fun s u => smul_dotProduct _ _ _ }
  map_add' u v := by
    ext x
    show dotProduct x.1 (u + v) = dotProduct x.1 u + dotProduct x.1 v
    exact dotProduct_add _ _ _
  map_smul' s u := by
    ext x
    show dotProduct x.1 (s • u) = s * dotProduct x.1 u
    rw [dotProduct_smul, smul_eq_mul]

lemma perp_dim (A : Submodule (ZMod 2) (E k)) :
    finrank (ZMod 2) (perp A) + finrank (ZMod 2) A = k := by
  have hker : LinearMap.ker (pairing A) = perp A := by
    ext y
    rw [LinearMap.mem_ker]
    constructor
    · intro h x hx
      exact LinearMap.congr_fun h ⟨x, hx⟩
    · intro h
      ext x
      exact h x.1 x.2
  have hsur : Function.Surjective (pairing A) := by
    intro f
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    refine ⟨fun i => g (Pi.single i 1), ?_⟩
    ext x
    show dotProduct x.1 (fun i => g (Pi.single i 1)) = f x
    rw [← hg]
    show _ = g x.1
    conv_rhs => rw [pi_eq_sum_univ' x.1]
    rw [map_sum]
    exact sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
  have := LinearMap.finrank_range_add_finrank_ker (pairing A)
  rw [LinearMap.range_eq_top.2 hsur, finrank_top, Subspace.dual_finrank_eq, hker,
    finrank_fin_fun] at this
  omega

lemma ncard2 (A : Submodule (ZMod 2) (E k)) : Nat.card A = 2 ^ finrank (ZMod 2) A := by
  rw [natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

def sp {n : ℕ} (m : E k → Fin n) (P : Submodule (ZMod 2) (E k)) : Submodule (ZMod 2) (E k) :=
  Submodule.span (ZMod 2) {z | ∃ x ∈ P, ∃ x' ∈ P, m x = m x' ∧ z = x + x'}

lemma sp_le {n : ℕ} (m : E k → Fin n) (P : Submodule (ZMod 2) (E k)) : sp m P ≤ P := by
  rw [sp, Submodule.span_le]
  rintro z ⟨x, hx, x', hx', -, rfl⟩
  exact P.add_mem hx hx'

lemma enc {n : ℕ} (m : E k → Fin n) (P : Submodule (ZMod 2) (E k)) :
    ∃ f : P → Fin n × sp m P, Function.Injective f ∧
      ∃ rep : Fin n → E k, (∀ x : P, (f x).1 = m x.1 ∧ (f x).2.1 = x.1 + rep (m x.1)) := by
  classical
  let rep : Fin n → E k := fun i => if h : ∃ x ∈ P, m x = i then h.choose else 0
  have hr : ∀ x : P, rep (m x.1) ∈ P ∧ m (rep (m x.1)) = m x.1 := by
    intro x
    have h : ∃ y ∈ P, m y = m x.1 := ⟨x.1, x.2, rfl⟩
    simp only [rep, dif_pos h]
    exact h.choose_spec
  have mem : ∀ x : P, x.1 + rep (m x.1) ∈ sp m P := fun x =>
    Submodule.subset_span ⟨x.1, x.2, _, (hr x).1, (hr x).2.symm, rfl⟩
  refine ⟨fun x => (m x.1, ⟨_, mem x⟩), ?_, rep, fun x => ⟨rfl, rfl⟩⟩
  intro x y h
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact Subtype.ext (add_right_cancel h2)

lemma sp_dim {c : ℕ} (m : E k → Fin (2^c)) (P : Submodule (ZMod 2) (E k)) :
    finrank (ZMod 2) P ≤ c + finrank (ZMod 2) (sp m P) := by
  obtain ⟨f, hf, -⟩ := enc m P
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fin, ncard2, ncard2, ← pow_add] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

lemma full {n : ℕ} (m : E k → Fin n) (hc : n * Nat.card (sp m ⊤) ≤ 2^k) (x x' : E k) :
    m x = m x' ↔ x + x' ∈ sp m ⊤ := by
  constructor
  · intro h
    exact Submodule.subset_span ⟨x, trivial, x', trivial, h, rfl⟩
  · intro h
    obtain ⟨f, hf, rep, hrep⟩ := enc m ⊤
    have hcard : Nat.card (⊤ : Submodule (ZMod 2) (E k)) = 2^k := by
      rw [ncard2, finrank_top, finrank_fin_fun]
    have bij : Function.Bijective f := by
      refine (Nat.bijective_iff_injective_and_card f).2 ⟨hf, le_antisymm ?_ ?_⟩
      · exact Nat.card_le_card_of_injective f hf
      · rw [Nat.card_prod, Nat.card_fin, hcard]
        exact hc
    have h1 := hrep ⟨x, trivial⟩
    have mem : x' + rep (m x) ∈ sp m ⊤ := by
      have e : x' + rep (m x) = (x + x') + (f ⟨x, trivial⟩).2.1 := by
        rw [h1.2]
        show _ = x + x' + (x + rep (m x))
        rw [show x + x' + (x + rep (m x)) = x' + rep (m x) + (x + x) by abel, two, add_zero]
      rw [e]
      exact Submodule.add_mem _ h (f ⟨x, trivial⟩).2.2
    obtain ⟨z, hz⟩ := bij.2 (m x, ⟨_, mem⟩)
    have h2 := hrep z
    rw [hz] at h2
    have a : m x = m z.1 := h2.1
    have b : x' + rep (m x) = z.1 + rep (m z.1) := h2.2
    rw [← a] at b
    rw [add_right_cancel b]
    exact a

lemma orth (M : E k →ₗ[ZMod 2] E k) {n n' : ℕ} (m : E k → Fin n) (m' : E k → Fin n')
    (P Q : Submodule (ZMod 2) (E k))
    (h : ∀ x ∈ P, ∀ x' ∈ P, ∀ y ∈ Q, ∀ y' ∈ Q, m x = m x' → m' y = m' y' →
      dotProduct (x + x') (M (y + y')) = 0) :
    ∀ u ∈ sp m P, ∀ v ∈ sp m' Q, dotProduct u (M v) = 0 := by
  intro u hu v hv
  have gen : ∀ x ∈ P, ∀ x' ∈ P, m x = m x' → dotProduct (x + x') (M v) = 0 := by
    intro x hx x' hx' e
    have : sp m' Q ≤ LinearMap.ker ((pairing ⊤).flip ⟨x + x', trivial⟩ ∘ₗ M) := by
      rw [sp, Submodule.span_le]
      rintro z ⟨y, hy, y', hy', e', rfl⟩
      exact h x hx x' hx' y hy y' hy' e e'
    exact this hv
  have : sp m P ≤ perp (Submodule.span (ZMod 2) {M v}) := by
    rw [sp, Submodule.span_le]
    rintro z ⟨x, hx, x', hx', e, rfl⟩ w hw
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [smul_dotProduct, dotProduct_comm, gen x hx x' hx' e, smul_zero]
  have := this hu (M v) (Submodule.mem_span_singleton_self _)
  rwa [dotProduct_comm] at this

lemma corners (M : E k →ₗ[ZMod 2] E k) {α β : Type} (L : E k → α) (R : E k → β)
    (p : E k → β → ZMod 2) (q : E k → α → ZMod 2) (x x' y y' : E k)
    (e1 : p x (R y) + q y (L x) = dotProduct x (M y))
    (e2 : p x (R y') + q y' (L x) = dotProduct x (M y'))
    (e3 : p x' (R y) + q y (L x') = dotProduct x' (M y))
    (e4 : p x' (R y') + q y' (L x') = dotProduct x' (M y'))
    (hL : L x = L x') (hR : R y = R y') : dotProduct (x + x') (M (y + y')) = 0 := by
  rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add, ← e1, ← e2, ← e3, ← e4, hL, hR]
  generalize p x (R y') = a
  generalize p x' (R y') = b
  generalize q y (L x') = c
  generalize q y' (L x') = d
  revert a b c d
  decide

lemma structure_thm (a b : ℕ) (hab : a + b = k) (L : E k → Fin (2^a)) (R : E k → Fin (2^b))
    (p : E k → Fin (2^b) → ZMod 2) (q : E k → Fin (2^a) → ZMod 2)
    (h : ∀ x y, p x (R y) + q y (L x) = dotProduct x y) :
    ∃ V : Submodule (ZMod 2) (E k), finrank (ZMod 2) V = a ∧
      (∀ y z, R y = R z ↔ y + z ∈ V) ∧ (∀ x z, L x = L z ↔ x + z ∈ perp V) ∧
      (∀ x, x ∈ perp V → ∀ v ∈ V, dotProduct x v = 0) := by
  let A := sp L ⊤
  let B := sp R ⊤
  have o : ∀ u ∈ A, ∀ v ∈ B, dotProduct u v = 0 := by
    refine orth LinearMap.id L R ⊤ ⊤ (fun x _ x' _ y _ y' _ e e' => ?_)
    exact corners LinearMap.id L R p q x x' y y' (h _ _) (h _ _) (h _ _) (h _ _) e e'
  have top : finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (E k)) = k := by
    rw [finrank_top, finrank_fin_fun]
  have dA := sp_dim L ⊤
  have dB := sp_dim R ⊤
  rw [top] at dA dB
  have BA : B ≤ perp A := fun v hv u hu => o u hu v hv
  have AB : A ≤ perp B := fun u hu v hv => by rw [dotProduct_comm]; exact o u hu v hv
  have h1 := Submodule.finrank_mono BA
  have pa := perp_dim A
  have pb := perp_dim B
  change k ≤ a + finrank (ZMod 2) A at dA
  change k ≤ b + finrank (ZMod 2) B at dB
  have fa : finrank (ZMod 2) A = b := by omega
  have fb : finrank (ZMod 2) B = a := by omega
  have eA : A = perp B := Submodule.eq_of_le_of_finrank_eq AB (by omega)
  refine ⟨B, fb, ?_, ?_, ?_⟩
  · refine full R (le_of_eq ?_)
    change 2^b * Nat.card B = 2^k
    rw [ncard2, fb, ← pow_add, add_comm, hab]
  · intro x z
    rw [← eA]
    refine full L (le_of_eq ?_) x z
    change 2^a * Nat.card A = 2^k
    rw [ncard2, fa, ← pow_add, hab]
  · intro x hx v hv
    rw [dotProduct_comm]
    exact hx v hv

variable (V : Submodule (ZMod 2) (E k)) (T : E k →ₗ[ZMod 2] E k)

lemma perp_perp : perp (perp V) = V := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (fun v hv x hx => ?_) ?_
  · rw [dotProduct_comm]
    exact hx v hv
  · have h1 := perp_dim V
    have h2 := perp_dim (perp V)
    omega

lemma lower_bound (c d : ℕ) (mL : E k → Fin (2^c)) (mR : E k → Fin (2^d))
    (oL : E k → Fin (2^d) → ZMod 2) (oR : E k → Fin (2^c) → ZMod 2)
    (h : ∀ x ∈ perp V, ∀ y ∈ V, oL x (mR y) + oR y (mL x) = dotProduct x (T y)) :
    finrank (ZMod 2) V ≤ c + d + finrank (ZMod 2) (V ⊓ V.comap T : Submodule (ZMod 2) (E k)) := by
  let A := perp V
  let A' := sp mL A
  let B' := sp mR V
  have o : ∀ u ∈ A', ∀ v ∈ B', dotProduct u (T v) = 0 := by
    refine orth T mL mR A V (fun x hx x' hx' y hy y' hy' e e' => ?_)
    exact corners T mL mR oL oR x x' y y' (h x hx y hy) (h x hx y' hy') (h x' hx' y hy)
      (h x' hx' y' hy') e e'
  have dA : finrank (ZMod 2) A ≤ c + finrank (ZMod 2) A' := sp_dim mL A
  have dB : finrank (ZMod 2) V ≤ d + finrank (ZMod 2) B' := sp_dim mR V
  let g := pairing A ∘ₗ T
  let A'' := A'.comap A.subtype
  have hA'' : finrank (ZMod 2) A'' = finrank (ZMod 2) A' :=
    (Submodule.comapSubtypeEquivOfLe (sp_le mL A)).finrank_eq
  have BV : B' ≤ V := sp_le mR V
  have rk : B'.map g ≤ A''.dualAnnihilator := by
    rintro f ⟨v, hv, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    exact o u.1 hu v hv
  have ann := Subspace.finrank_add_finrank_dualAnnihilator_eq A''
  have r1 := Submodule.finrank_mono rk
  let e := (finBasis (ZMod 2) B').equivFun.symm
  let dd := (finBasis (ZMod 2) (Dual (ZMod 2) A)).equivFun
  let φ := dd.toLinearMap ∘ₗ g ∘ₗ B'.subtype ∘ₗ e.toLinearMap
  have inK : ∀ v : LinearMap.ker φ, (e v.1).1 ∈ (V ⊓ V.comap T : Submodule (ZMod 2) (E k)) := by
    intro v
    have z : g (e v.1).1 = 0 := by
      apply dd.injective
      rw [map_zero]
      exact v.2
    refine ⟨BV (e v.1).2, ?_⟩
    have q : T (e v.1).1 ∈ perp (perp V) := fun x hx => LinearMap.congr_fun z ⟨x, hx⟩
    rwa [perp_perp] at q
  have r3 : Nat.card (LinearMap.ker φ)
      ≤ Nat.card (V ⊓ V.comap T : Submodule (ZMod 2) (E k)) := by
    refine Nat.card_le_card_of_injective (fun v => ⟨_, inK v⟩) (fun u v q => ?_)
    have := congrArg Subtype.val q
    exact Subtype.ext (e.injective (Subtype.ext this))
  rw [natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker φ), Nat.card_zmod, ncard2] at r3
  have r3' := (Nat.pow_le_pow_iff_right (by norm_num)).1 r3
  have rg : LinearMap.range φ = (B'.map g).map dd.toLinearMap := by
    have : LinearMap.range (B'.subtype ∘ₗ e.toLinearMap) = B' := by
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    show LinearMap.range (dd.toLinearMap ∘ₗ g ∘ₗ (B'.subtype ∘ₗ e.toLinearMap)) = _
    rw [LinearMap.range_comp, LinearMap.range_comp, this]
  have rn := LinearMap.finrank_range_add_finrank_ker φ
  rw [rg, LinearEquiv.finrank_map_eq, finrank_fin_fun] at rn
  omega

lemma lifts (K : Submodule (ZMod 2) (E k)) (n : ℕ)
    (h : finrank (ZMod 2) V ≤ n + finrank (ZMod 2) (V ⊓ K : Submodule (ZMod 2) (E k))) :
    ∃ (e : Fin n → E k) (g : E k → Fin n → ZMod 2), (∀ i, e i ∈ V) ∧
      ∀ y ∈ V, y + ∑ i, g y i • e i ∈ K := by
  classical
  let K' : Submodule (ZMod 2) V := K.comap V.subtype
  have hK : finrank (ZMod 2) K' = finrank (ZMod 2) (V ⊓ K : Submodule (ZMod 2) (E k)) := by
    have : K' = (V ⊓ K).comap V.subtype := by
      ext x; exact ⟨fun q => ⟨x.2, q⟩, fun q => q.2⟩
    rw [this]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  have hq := Submodule.finrank_quotient_add_finrank K'
  have le : finrank (ZMod 2) (V ⧸ K') ≤ n := by omega
  let bs := finBasis (ZMod 2) (V ⧸ K')
  let f : Fin n → V ⧸ K' := fun i => if q : i.1 < finrank (ZMod 2) (V ⧸ K') then bs ⟨i.1, q⟩ else 0
  have sur : Submodule.span (ZMod 2) (Set.range f) = ⊤ := by
    rw [eq_top_iff, ← bs.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    refine ⟨⟨j.1, lt_of_lt_of_le j.2 le⟩, ?_⟩
    simp only [f, dif_pos j.2, Fin.eta]
  choose u hu using fun i => Submodule.Quotient.mk_surjective K' (f i)
  have co : ∀ y : V, ∃ s : Fin n → ZMod 2, ∑ i, s i • f i = Submodule.Quotient.mk y := by
    intro y
    rw [← Submodule.mem_span_range_iff_exists_fun, sur]
    trivial
  choose s hs using co
  refine ⟨fun i => (u i).1, fun y => if q : y ∈ V then s ⟨y, q⟩ else 0, fun i => (u i).2,
    fun y hy => ?_⟩
  have : (Submodule.Quotient.mk (∑ i, s ⟨y, hy⟩ i • u i) : V ⧸ K')
      = Submodule.Quotient.mk ⟨y, hy⟩ := by
    rw [← hs ⟨y, hy⟩, ← Submodule.mkQ_apply, map_sum]
    exact sum_congr rfl (fun i _ => by rw [map_smul, Submodule.mkQ_apply, hu])
  have m := (Submodule.Quotient.eq K').1 this
  have m' : (∑ i, s ⟨y, hy⟩ i • (u i).1) - y ∈ K := by
    simpa [K', Submodule.mem_comap] using m
  simp only [dif_pos hy]
  have e : y + ∑ i, s ⟨y, hy⟩ i • (u i).1 = (∑ i, s ⟨y, hy⟩ i • (u i).1) - y := by
    rw [sub_eq_add_neg, add_comm]
    congr 1
    exact (neg_eq_of_add_eq_zero_left (two y)).symm
  rw [e]
  exact m'

lemma upper_bound (L : E k → ℕ) (R : E k → ℕ)
    (hR : ∀ y z, R y = R z ↔ y + z ∈ V) (hL : ∀ x z, L x = L z ↔ x + z ∈ perp V)
    (c d : ℕ)
    (h : finrank (ZMod 2) V ≤ c + d + finrank (ZMod 2) (V ⊓ V.comap T : Submodule (ZMod 2) (E k))) :
    ∃ (sL : E k → ℕ → Fin c → ZMod 2) (sR : E k → ℕ → Fin d → ZMod 2)
      (oL : E k → ℕ → (Fin d → ZMod 2) → ZMod 2) (oR : E k → ℕ → (Fin c → ZMod 2) → ZMod 2),
      ∀ x y, oL x (R y) (sR y (L x)) + oR y (L x) (sL x (R y)) = dotProduct x (T y) := by
  obtain ⟨e, g, he, hg⟩ := lifts V (V.comap T) (c+d) h
  let rL := Function.invFun L
  let rR := Function.invFun R
  refine ⟨fun x _ i => dotProduct (x + rL (L x)) (T (e (Fin.castAdd d i))),
    fun y _ i => g (y + rR (R y)) (Fin.natAdd c i),
    fun x j m => dotProduct x (T (rR j))
      + ∑ i, dotProduct (x + rL (L x)) (T (e (Fin.natAdd c i))) * m i,
    fun y i m => dotProduct (rL i) (T (y + rR (R y)))
      + ∑ t, m t * g (y + rR (R y)) (Fin.castAdd d t), fun x y => ?_⟩
  have a1 : x + rL (L x) ∈ perp V :=
    (hL _ _).1 (Function.invFun_eq (f := L) ⟨x, rfl⟩).symm
  have b1 : y + rR (R y) ∈ V :=
    (hR _ _).1 (Function.invFun_eq (f := R) ⟨y, rfl⟩).symm
  have key : dotProduct (x + rL (L x)) (T (y + rR (R y)))
      = ∑ t, g (y + rR (R y)) t * dotProduct (x + rL (L x)) (T (e t)) := by
    set α := x + rL (L x)
    set β := y + rR (R y)
    have k1 : T (β + ∑ i, g β i • e i) ∈ V := hg β b1
    have k2 : dotProduct α (T (β + ∑ i, g β i • e i)) = 0 := by
      rw [dotProduct_comm]
      exact a1 _ k1
    rw [map_add, dotProduct_add, map_sum, dotProduct_sum] at k2
    simp only [map_smul, dotProduct_smul, smul_eq_mul] at k2
    have := CharTwo.add_eq_zero.1 k2
    exact this
  rw [Fin.sum_univ_add] at key
  have s1 : ∑ i, dotProduct (x + rL (L x)) (T (e (Fin.natAdd c i))) * g (y + rR (R y)) (Fin.natAdd c i)
      = ∑ i, g (y + rR (R y)) (Fin.natAdd c i) * dotProduct (x + rL (L x)) (T (e (Fin.natAdd c i))) :=
    sum_congr rfl (fun i _ => mul_comm _ _)
  have s2 : ∑ t, dotProduct (x + rL (L x)) (T (e (Fin.castAdd d t))) * g (y + rR (R y)) (Fin.castAdd d t)
      = ∑ t, g (y + rR (R y)) (Fin.castAdd d t) * dotProduct (x + rL (L x)) (T (e (Fin.castAdd d t))) :=
    sum_congr rfl (fun i _ => mul_comm _ _)
  dsimp only
  rw [s1, s2]
  have fin : dotProduct x (T y) = dotProduct x (T (rR (R y)))
      + dotProduct (rL (L x)) (T (y + rR (R y)))
      + dotProduct (x + rL (L x)) (T (y + rR (R y))) := by
    have ex : x = rL (L x) + (x + rL (L x)) := by
      rw [add_comm x, ← add_assoc, two, zero_add]
    have ey : y = rR (R y) + (y + rR (R y)) := by
      rw [add_comm y, ← add_assoc, two, zero_add]
    calc dotProduct x (T y) = dotProduct x (T (rR (R y) + (y + rR (R y)))) := by rw [← ey]
      _ = dotProduct x (T (rR (R y))) + dotProduct x (T (y + rR (R y))) := by
          rw [map_add, dotProduct_add]
      _ = dotProduct x (T (rR (R y)))
            + dotProduct (rL (L x) + (x + rL (L x))) (T (y + rR (R y))) := by rw [← ex]
      _ = _ := by rw [add_dotProduct, add_assoc]
  rw [fin, key]
  ring

end PEqualNP.Outside.L_lib_3197

open PEqualNP.Outside.L_lib_3197 Finset Module in
theorem PEqualNP.Outside.L_lib_3197 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k a b : ℕ, a+b = k →
  let W := Fin k → Bool
  let plus := fun (x y : W) (i : Fin k) => Bool.xor (x i) (y i)
  let dot := fun (x y : W) => decide
    (((Finset.univ.filter (fun i : Fin k => x i = true ∧ y i = true)).card % 2) = 1)
  ∀ (L : W → Fin (2^a)) (R : W → Fin (2^b)),
    (∃ (p : W → Fin (2^b) → Bool) (q : W → Fin (2^a) → Bool),
      ∀ x y, Bool.xor (p x (R y)) (q y (L x)) = dot x y) →
    let V := Finset.univ.filter (fun v : W => ∀ y : W, R (plus y v) = R y)
    V.card = 2^a ∧
    (∀ y z, R y = R z ↔ plus y z ∈ V) ∧
    (∀ x z, L x = L z ↔ ∀ v ∈ V, dot (plus x z) v = false) ∧
    ∀ T : W → W, (∀ x y, T (plus x y) = plus (T x) (T y)) →
      ∀ c d : ℕ,
      (∃ (sendL : W → Fin (2^b) → Fin (2^c)) (sendR : W → Fin (2^a) → Fin (2^d))
         (outL : W → Fin (2^b) → Fin (2^d) → Bool)
         (outR : W → Fin (2^a) → Fin (2^c) → Bool),
         ∀ x y, Bool.xor (outL x (R y) (sendR y (L x)))
                          (outR y (L x) (sendL x (R y))) = dot x (T y)) ↔
      V.card ≤ 2^(c+d)*(V.filter (fun v => T v ∈ V)).card) := by
  intro k a b hab W plus dot L R ⟨p, q, hpq⟩ V
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hdot : ∀ x y : W, bz (dot x y) = dotProduct (phi k x) (phi k y) := by
    intro x y
    exact bz_dot x y _ (fun i => by rw [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩)
  have hplus : ∀ x y : W, phi k (plus x y) = phi k x + phi k y := by
    intro x y
    funext i
    exact bz_xor (x i) (y i)
  have splus : ∀ x y : E k, (phi k).symm (x + y) = plus ((phi k).symm x) ((phi k).symm y) := by
    intro x y
    apply (phi k).injective
    rw [hplus]
    simp only [Equiv.apply_symm_apply]
  obtain ⟨S, fS, hR, hL, hperp⟩ := structure_thm a b hab (fun x => L ((phi k).symm x))
    (fun y => R ((phi k).symm y)) (fun x j => bz (p ((phi k).symm x) j))
    (fun y i => bz (q ((phi k).symm y) i)) (fun x y => by
      have := congrArg bz (hpq ((phi k).symm x) ((phi k).symm y))
      rw [bz_xor, hdot] at this
      simpa only [Equiv.apply_symm_apply] using this)
  have hR' : ∀ y z : W, R y = R z ↔ phi k y + phi k z ∈ S := by
    intro y z
    simpa only [Equiv.symm_apply_apply] using hR (phi k y) (phi k z)
  have hL' : ∀ x z : W, L x = L z ↔ phi k x + phi k z ∈ perp S := by
    intro x z
    simpa only [Equiv.symm_apply_apply] using hL (phi k x) (phi k z)
  have hV : ∀ v : W, v ∈ V ↔ phi k v ∈ S := by
    intro v
    have key : ∀ y : W, R (plus y v) = R y ↔ phi k v ∈ S := by
      intro y
      rw [hR', hplus]
      rw [show phi k y + phi k v + phi k y = phi k v + (phi k y + phi k y) by abel, two, add_zero]
    rw [mem_filter]
    exact ⟨fun h => (key v).1 (h.2 v), fun h => ⟨mem_univ _, fun y => (key y).2 h⟩⟩
  have cnt : ∀ (U : Submodule (ZMod 2) (E k)) (F : Finset W), (∀ v, v ∈ F ↔ phi k v ∈ U) →
      F.card = 2 ^ finrank (ZMod 2) U := by
    intro U F hF
    rw [← ncard2, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr ((phi k).subtypeEquiv hF)
  have cV : V.card = 2^a := by rw [cnt S V hV, fS]
  refine ⟨cV, fun y z => ?_, fun x z => ?_, fun T hT c d => ?_⟩
  · rw [hV, hplus, hR']
  · rw [hL']
    have conv : ∀ v : W, dot (plus x z) v = false
        ↔ dotProduct (phi k x + phi k z) (phi k v) = 0 := by
      intro v
      rw [← hplus, ← hdot, ← bz_inj]
      exact Iff.rfl
    constructor
    · intro h v hv
      exact (conv v).2 (hperp _ h _ ((hV v).1 hv))
    · intro h u hu
      have := (conv ((phi k).symm u)).1 (h _ ((hV _).2 (by rwa [Equiv.apply_symm_apply])))
      rw [Equiv.apply_symm_apply] at this
      rwa [dotProduct_comm]
  · let T0 : E k →+ E k := AddMonoidHom.mk' (fun z => phi k (T ((phi k).symm z))) (fun x y => by
      simp only [splus, hT, hplus])
    let T' : E k →ₗ[ZMod 2] E k := T0.toZModLinearMap 2
    have hT' : ∀ y : W, T' (phi k y) = phi k (T y) := by
      intro y
      show phi k (T ((phi k).symm (phi k y))) = _
      rw [Equiv.symm_apply_apply]
    have cK := cnt (S ⊓ S.comap T') (V.filter (fun v => T v ∈ V)) (fun v => by
      rw [mem_filter, hV, hV, Submodule.mem_inf, Submodule.mem_comap, hT'])
    have iff1 : V.card ≤ 2^(c+d)*(V.filter (fun v => T v ∈ V)).card ↔
        finrank (ZMod 2) S ≤ c + d + finrank (ZMod 2) (S ⊓ S.comap T' : Submodule (ZMod 2) (E k)) := by
      rw [cK, cV, fS, ← pow_add]
      exact Nat.pow_le_pow_iff_right (Nat.lt_succ_self 1)
    refine Iff.trans ?_ iff1.symm
    constructor
    · rintro ⟨sL, sR, oL, oR, h⟩
      refine lower_bound S T' c d (fun x => sL ((phi k).symm x) (R ((phi k).symm 0)))
        (fun y => sR ((phi k).symm y) (L ((phi k).symm 0)))
        (fun x m => bz (oL ((phi k).symm x) (R ((phi k).symm 0)) m))
        (fun y m => bz (oR ((phi k).symm y) (L ((phi k).symm 0)) m)) (fun x hx y hy => ?_)
      have e1 : L ((phi k).symm x) = L ((phi k).symm 0) :=
        (hL x 0).2 (by rwa [add_zero])
      have e2 : R ((phi k).symm y) = R ((phi k).symm 0) :=
        (hR y 0).2 (by rwa [add_zero])
      have := congrArg bz (h ((phi k).symm x) ((phi k).symm y))
      rw [bz_xor, hdot, ← hT', e1, e2] at this
      simpa only [Equiv.apply_symm_apply] using this
    · intro h
      obtain ⟨sL, sR, oL, oR, hp⟩ := upper_bound S T' (fun x => (L ((phi k).symm x)).val)
        (fun y => (R ((phi k).symm y)).val)
        (fun y z => by rw [← hR y z]; exact Fin.val_inj)
        (fun x z => by rw [← hL x z]; exact Fin.val_inj) c d h
      let ec : (Fin c → ZMod 2) ≃ Fin (2^c) := finFunctionFinEquiv
      let ed : (Fin d → ZMod 2) ≃ Fin (2^d) := finFunctionFinEquiv
      refine ⟨fun x j => ec (sL (phi k x) j.val), fun y i => ed (sR (phi k y) i.val),
        fun x j m => decide (oL (phi k x) j.val (ed.symm m) = 1),
        fun y i m => decide (oR (phi k y) i.val (ec.symm m) = 1), fun x y => ?_⟩
      rw [← bz_inj, bz_xor, bz_dec, bz_dec, hdot, ← hT']
      simp only [Equiv.symm_apply_apply]
      have := hp (phi k x) (phi k y)
      simpa only [Equiv.symm_apply_apply] using this
