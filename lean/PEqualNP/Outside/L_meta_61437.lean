import Mathlib

namespace PEqualNP.Outside.L_meta_61437

abbrev Point := Fin 5 × Fin 5
abbrev Wire := Set Point
abbrev Gate := Wire × Wire × Bool

def Row (s : Wire) : Prop := ∃ a : Set (Fin 5), s = {p | p.1 ∈ a}
def Col (s : Wire) : Prop := ∃ a : Set (Fin 5), s = {p | p.2 ∈ a}
def inputs : Set Wire := {s | Row s ∨ Col s}

def op (b : Bool) (x y : Wire) : Wire := if b then x ∩ y else x ∪ y

def step (A : Set Wire) (g : Gate) : Set Wire :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = op g.2.2 g.1 g.2.1}

def Pres (S : Finset Wire) (p q : Point) : Prop := ∀ t ∈ S, p ∈ t → q ∈ t

lemma op_pres {x y : Wire} (b : Bool) {p q : Point}
    (hx : p ∈ x → q ∈ x) (hy : p ∈ y → q ∈ y) : p ∈ op b x y → q ∈ op b x y := by
  cases b
  · exact fun h => h.imp hx hy
  · exact fun h => ⟨hx h.1, hy h.2⟩

-- The frontier and Boolean cube arguments adapt 266b689b33d331bb5304fff14a4c188dfa472e01,
-- lean/PEqualNP/Outside/L_meta_61291.lean and lean/PEqualNP/Outside/L_meta_61281.lean.
lemma pullStep (A : Set Wire) (g : Gate) (S : Finset Wire)
    (hS : ∀ t ∈ S, t ∈ step A g) :
    ∃ T : Finset Wire, (∀ t ∈ T, t ∈ A) ∧ T.card ≤ S.card + 1 ∧
      ∀ p q, Pres T p q → Pres S p q := by
  classical
  by_cases h : ∀ t ∈ S, t ∈ A
  · exact ⟨S, h, Nat.le_succ _, fun _ _ hp => hp⟩
  push Not at h
  obtain ⟨w, hw, hwa⟩ := h
  have hg := hS w hw
  change w ∈ A ∨ (g.1 ∈ A ∧ g.2.1 ∈ A ∧ w = op g.2.2 g.1 g.2.1) at hg
  obtain ⟨h₁, h₂, hwv⟩ := hg.resolve_left hwa
  let T := insert g.1 (insert g.2.1 (S.erase w))
  refine ⟨T, ?_, ?_, ?_⟩
  · intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_erase] at ht
    rcases ht with rfl | rfl | ⟨htw, htS⟩
    · exact h₁
    · exact h₂
    · have hx := hS t htS
      change t ∈ A ∨ (g.1 ∈ A ∧ g.2.1 ∈ A ∧ t = op g.2.2 g.1 g.2.1) at hx
      exact hx.elim id (fun h => (htw (h.2.2.trans hwv.symm)).elim)
  · calc
      T.card ≤ (insert g.2.1 (S.erase w)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((S.erase w).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ = S.card + 1 := by rw [Finset.card_erase_add_one hw]
  · intro p q hp t ht
    by_cases htw : t = w
    · rw [htw, hwv]
      exact op_pres _ (hp _ (by simp [T])) (hp _ (by simp [T]))
    · exact hp t (by simp [T, htw, ht])

lemma pull (gs : List Gate) (A : Set Wire) (S : Finset Wire)
    (hS : ∀ t ∈ S, t ∈ gs.foldl step A) :
    ∃ T : Finset Wire, (∀ t ∈ T, t ∈ A) ∧ T.card ≤ S.card + gs.length ∧
      ∀ p q, Pres T p q → Pres S p q := by
  induction gs generalizing A S with
  | nil => exact ⟨S, hS, by simp, fun _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨U, hu, huc, hup⟩ := ih (step A g) S hS
    obtain ⟨T, ht, htc, htp⟩ := pullStep A g U hu
    refine ⟨T, ht, ?_, fun p q h => hup p q (htp p q h)⟩
    simp only [List.length_cons]
    omega

lemma cube_incomp : ∀ c : Fin 3 → Bool,
    (Finset.univ.filter (fun d : Fin 3 → Bool =>
      ¬ (∀ i, d i = true → c i = true) ∧ ¬ (∀ i, c i = true → d i = true))).card ≤ 3 := by
  decide +kernel

lemma four_le {ι : Type} [Fintype ι] (M : Fin 5 → Fin 5 → Bool) (z : Fin 5)
    (hinc : ∀ a, a ≠ z → ¬ (∀ y, M a y = true → M z y = true) ∧
      ¬ (∀ y, M z y = true → M a y = true))
    (hdist : ∀ a b, (∀ y, M a y = true → M b y = true) →
      (∀ y, M b y = true → M a y = true) → a = b)
    (sig : Fin 5 → ι → Bool)
    (hsig : ∀ a b, (∀ i, sig a i = true → sig b i = true) →
      ∀ y, M a y = true → M b y = true) :
    4 ≤ Fintype.card ι := by
  classical
  by_contra hlt
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin 3) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  let s : Fin 5 → Fin 3 → Bool := fun a j => decide (∃ i, e i = j ∧ sig a i = true)
  have hs : ∀ a i, s a (e i) = true ↔ sig a i = true := by
    intro a i
    simp only [s, decide_eq_true_eq]
    constructor
    · rintro ⟨i', hi', h⟩
      rw [e.injective hi'] at h
      exact h
    · intro h
      exact ⟨i, rfl, h⟩
  have hle : ∀ a b, (∀ j, s a j = true → s b j = true) → ∀ y, M a y = true → M b y = true := by
    intro a b h
    apply hsig
    intro i hi
    exact (hs b i).mp (h (e i) ((hs a i).mpr hi))
  have hinj : Function.Injective s := by
    intro a b h
    exact hdist a b (hle a b (fun j hj => h ▸ hj)) (hle b a (fun j hj => h.symm ▸ hj))
  have hsub : (Finset.univ.erase z).image s ⊆
      Finset.univ.filter (fun d : Fin 3 → Bool =>
        ¬ (∀ i, d i = true → s z i = true) ∧ ¬ (∀ i, s z i = true → d i = true)) := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    have haz : a ≠ z := (Finset.mem_erase.mp ha).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro h
      exact (hinc a haz).1 (hle a z h)
    · intro h
      exact (hinc a haz).2 (hle z a h)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ z),
    Finset.card_univ, Fintype.card_fin] at h1
  have h2 := cube_incomp (s z)
  omega

def tab (x y : Fin 5) : Bool := Nat.testBit 29046881 (5 * x.val + y.val)
def target : Wire := {p | tab p.1 p.2 = true}

lemma row_inc : ∀ a : Fin 5, a ≠ 2 → ¬ (∀ y, tab a y = true → tab 2 y = true) ∧
    ¬ (∀ y, tab 2 y = true → tab a y = true) := by
  decide +kernel

lemma row_dist : ∀ a b : Fin 5, (∀ y, tab a y = true → tab b y = true) →
    (∀ y, tab b y = true → tab a y = true) → a = b := by
  decide +kernel

lemma col_inc : ∀ a : Fin 5, a ≠ 0 → ¬ (∀ x, tab x a = true → tab x 0 = true) ∧
    ¬ (∀ x, tab x 0 = true → tab x a = true) := by
  decide +kernel

lemma col_dist : ∀ a b : Fin 5, (∀ x, tab x a = true → tab x b = true) →
    (∀ x, tab x b = true → tab x a = true) → a = b := by
  decide +kernel

lemma needEight (F : Finset Wire) (hF : ∀ t ∈ F, t ∈ inputs)
    (hp : ∀ p q, Pres F p q → p ∈ target → q ∈ target) : 8 ≤ F.card := by
  classical
  let R := F.filter Row
  let C := F.filter (fun t => ¬ Row t)
  have hsplit : R.card + C.card = F.card := Finset.card_filter_add_card_filter_not Row
  have hCol : ∀ u ∈ F, ¬ Row u → Col u := fun u hu h => (hF u hu).resolve_left h
  have hR : 4 ≤ Fintype.card R := by
    refine four_le tab 2 row_inc row_dist (fun x u => decide ((x, (0 : Fin 5)) ∈ u.1)) ?_
    intro a b hab y h
    apply hp (a, y) (b, y) ?_ h
    intro u hu hmem
    by_cases hr : Row u
    · have hm : u ∈ R := Finset.mem_filter.mpr ⟨hu, hr⟩
      have h' := hab ⟨u, hm⟩
      simp only [decide_eq_true_eq] at h'
      obtain ⟨c, rfl⟩ := hr
      exact h' hmem
    · obtain ⟨c, rfl⟩ := hCol u hu hr
      exact hmem
  have hC : 4 ≤ Fintype.card C := by
    refine four_le (fun y x => tab x y) 0 col_inc col_dist
      (fun y u => decide (((0 : Fin 5), y) ∈ u.1)) ?_
    intro a b hab x h
    apply hp (x, a) (x, b) ?_ h
    intro u hu hmem
    by_cases hr : Row u
    · obtain ⟨c, rfl⟩ := hr
      exact hmem
    · have hm : u ∈ C := Finset.mem_filter.mpr ⟨hu, hr⟩
      have h' := hab ⟨u, hm⟩
      simp only [decide_eq_true_eq] at h'
      obtain ⟨c, rfl⟩ := hCol u hu hr
      exact h' hmem
  rw [Fintype.card_coe] at hR hC
  omega

-- If no backward frontier step loses a leaf, the remaining computation is a tree.
lemma treePull (Form : ℕ → Wire → Prop)
    (hleaf : ∀ w ∈ inputs, Form 1 w)
    (hjoin : ∀ i j u v b, Form i u → Form j v → Form (i + j) (op b u v))
    (gs : List Gate) (W : Finset Wire) (hW : ∀ w ∈ W, w ∈ gs.foldl step inputs) :
    (∃ V : Finset Wire, (∀ v ∈ V, v ∈ inputs) ∧ V.card < W.card + gs.length ∧
        ∀ p q, Pres V p q → Pres W p q) ∨
      (∃ f : Wire → ℕ, (∑ w ∈ W, f w) = W.card + gs.length ∧ ∀ w ∈ W, Form (f w) w) := by
  classical
  induction gs using List.reverseRecOn generalizing W with
  | nil =>
    exact Or.inr ⟨fun _ => 1, by simp, fun w hw => hleaf w (hW w hw)⟩
  | append_singleton gs g ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hW
    simp only [List.length_append, List.length_singleton]
    let A := gs.foldl step inputs
    by_cases hold : ∀ w ∈ W, w ∈ A
    · obtain ⟨V, hv, hc, hp⟩ := pull gs inputs W hold
      exact Or.inl ⟨V, hv, by omega, hp⟩
    push Not at hold
    obtain ⟨w, hw, hwa⟩ := hold
    have hnew := hW w hw
    change w ∈ A ∨ (g.1 ∈ A ∧ g.2.1 ∈ A ∧ w = op g.2.2 g.1 g.2.1) at hnew
    obtain ⟨hx, hy, how⟩ := hnew.resolve_left hwa
    let U := W.erase w
    let T := insert g.1 (insert g.2.1 U)
    have hT : ∀ t ∈ T, t ∈ A := by
      intro t ht
      simp only [T, U, Finset.mem_insert, Finset.mem_erase] at ht
      rcases ht with rfl | rfl | ⟨hne, hm⟩
      · exact hx
      · exact hy
      · exact (hW t hm).elim id (fun h => (hne (h.2.2.trans how.symm)).elim)
    have hpT : ∀ p q, Pres T p q → Pres W p q := by
      intro p q hp z hz
      by_cases he : z = w
      · rw [he, how]
        exact op_pres _ (hp _ (by simp [T])) (hp _ (by simp [T]))
      · exact hp z (by simp [T, U, he, hz])
    have hUW : U.card + 1 = W.card := Finset.card_erase_add_one hw
    have hTle : T.card ≤ W.card + 1 := by
      have h1 := Finset.card_insert_le g.1 (insert g.2.1 U)
      have h2 := Finset.card_insert_le g.2.1 U
      change T.card ≤ _ at h1
      omega
    rcases ih T hT with ⟨V, hv, hc, hp⟩ | ⟨f, hf, hform⟩
    · exact Or.inl ⟨V, hv, by omega, fun p q h => hpT p q (hp p q h)⟩
    by_cases hstrict : T.card < W.card + 1
    · obtain ⟨V, hv, hc, hp⟩ := pull gs inputs T hT
      exact Or.inl ⟨V, hv, by omega, fun p q h => hpT p q (hp p q h)⟩
    have hcard : T.card = W.card + 1 := by omega
    have hny : g.2.1 ∉ U := by
      intro hu
      have ht : T = insert g.1 U := by simp [T, Finset.insert_eq_of_mem hu]
      have hc := Finset.card_insert_le g.1 U
      rw [← ht] at hc
      omega
    have hnx : g.1 ∉ insert g.2.1 U := by
      intro hu
      have ht : T = insert g.2.1 U := Finset.insert_eq_of_mem hu
      have hc := Finset.card_insert_le g.2.1 U
      rw [← ht] at hc
      omega
    let f' := fun u => if u = w then f g.1 + f g.2.1 else f u
    have hwu : w ∉ U := Finset.notMem_erase _ _
    have hwi : insert w U = W := Finset.insert_erase hw
    have hfu : ∑ z ∈ U, f' z = ∑ z ∈ U, f z := by
      apply Finset.sum_congr rfl
      intro z hz
      simp [f', (Finset.mem_erase.mp hz).1]
    refine Or.inr ⟨f', ?_, ?_⟩
    · have hCardExpr : (insert g.1 (insert g.2.1 U)).card = W.card + 1 := hcard
      rw [← hwi, Finset.sum_insert hwu, hfu, hwi]
      rw [show T = insert g.1 (insert g.2.1 U) from rfl,
        Finset.sum_insert hnx, Finset.sum_insert hny, hCardExpr] at hf
      simp only [f', ite_eq_left rfl]
      omega
    · intro z hz
      by_cases hzw : z = w
      · subst z
        simp only [f', ite_eq_left rfl]
        rw [how]
        exact hjoin _ _ _ _ _ (hform _ (by simp [T])) (hform _ (by simp [T]))
      · simp only [f', ite_eq_right hzw]
        exact hform z (by simp [T, U, hzw, hz])

lemma exactTree (Form : ℕ → Wire → Prop)
    (hleaf : ∀ w ∈ inputs, Form 1 w)
    (hjoin : ∀ i j u v b, Form i u → Form j v → Form (i + j) (op b u v))
    (gs : List Gate) (hlen : gs.length ≤ 7) (h : target ∈ gs.foldl step inputs) :
    Form 8 target := by
  classical
  have hW : ∀ w ∈ ({target} : Finset Wire), w ∈ gs.foldl step inputs := by simpa using h
  obtain ⟨V, hv, hc, hp⟩ := pull gs inputs {target} hW
  have h8 := needEight V hv (fun p q h => hp p q h target (by simp))
  simp only [Finset.card_singleton] at hc
  have hs : gs.length = 7 := by omega
  rcases treePull Form hleaf hjoin gs {target} hW with ⟨U, hu, hc', hp'⟩ | ⟨f, hf, hm⟩
  · have h8' := needEight U hu (fun p q h => hp' p q h target (by simp))
    simp only [Finset.card_singleton, hs] at hc'
    omega
  · norm_num [hs] at hf
    simpa only [hf] using hm target (by simp)


def ix (p : Point) : Nat := 5 * p.1.val + p.2.val

lemma ix_lt (p : Point) : ix p < 25 := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  unfold ix
  omega

lemma ix_inj : Function.Injective ix := by
  intro p q h
  have ha := p.2.isLt
  have hb := q.2.isLt
  unfold ix at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def bitmap : List Nat → Nat
  | [] => 0
  | i :: is => 2 ^ i ||| bitmap is

lemma bitmap_bit (is : List Nat) (i : Nat) : (bitmap is).testBit i = true ↔ i ∈ is := by
  induction is with
  | nil => simp [bitmap]
  | cons j js ih =>
    simp only [bitmap, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def fit (w : Wire) (P N : Nat) : Prop :=
  (∀ p, P.testBit (ix p) = true → p ∈ w) ∧
  (∀ p, N.testBit (ix p) = true → p ∉ w)

def axis (vertical : Bool) (p : Point) : Fin 5 := if vertical then p.1 else p.2
def point (vertical : Bool) (i j : Fin 5) : Point := if vertical then (i, j) else (j, i)

def slice (vertical : Bool) (P : Nat) (i : Fin 5) : Nat :=
  if vertical then (P >>> (5 * i.val)) &&& 31 else (P >>> i.val) &&& 1082401

lemma slice_bit (vertical : Bool) (P : Nat) (i j : Fin 5) :
    (slice vertical P i).testBit (if vertical then j.val else 5 * j.val) =
      P.testBit (ix (point vertical i j)) := by
  have hr : (31 : Nat).testBit j.val = true := by
    fin_cases j <;> decide
  have hc : (1082401 : Nat).testBit (5 * j.val) = true := by
    fin_cases j <;> decide
  cases vertical <;> simp [slice, point, ix, hr, hc, Nat.add_comm]

lemma slice_witness (vertical : Bool) (P N : Nat) (i j : Fin 5)
    (h : slice vertical P i &&& slice vertical N j ≠ 0) :
    ∃ k : Fin 5, P.testBit (ix (point vertical i k)) = true ∧
      N.testBit (ix (point vertical j k)) = true := by
  obtain ⟨n, hn⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [Nat.testBit_and, Bool.and_eq_true] at hn
  have matrix :
      ∀ m : Fin 21, (1082401 : Nat).testBit m.val = true →
        ∃ k : Fin 5, m.val = 5 * k.val := by decide +kernel
  cases vertical
  · have hn0 := hn.1
    simp only [slice, Bool.false_eq_true, ite_false, Nat.testBit_and, Bool.and_eq_true] at hn0
    have hn21 : n < 21 := by
      by_contra hge
      have hf : (1082401 : Nat).testBit n = false := by
        apply Nat.testBit_eq_false_of_lt
        exact lt_of_lt_of_le (by decide : 1082401 < 2 ^ 21) (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hf] at hn0
    obtain ⟨k, hk⟩ := matrix ⟨n, hn21⟩ hn0.2
    change n = 5 * k.val at hk
    have h₁ := slice_bit false P i k
    have h₂ := slice_bit false N j k
    simp only [Bool.false_eq_true, ite_false] at h₁ h₂
    rw [hk, h₁, h₂] at hn
    exact ⟨k, hn⟩
  · have hn0 := hn.1
    simp only [slice, ite_true, Nat.testBit_and, Bool.and_eq_true] at hn0
    have hn5 : n < 5 := by
      have hn' := hn0.2
      rwa [show (31 : Nat) = 2 ^ 5 - 1 by decide, Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq] at hn'
    exact ⟨⟨n, hn5⟩, by simpa only [← slice_bit true, ite_true] using hn⟩

def pairBits (p : Fin 5 → Fin 5 → Bool) : Nat :=
  bitmap ((List.finRange 5).flatMap fun i =>
    ((List.finRange 5).filter (p i)).map fun j => ix (i, j))

lemma pairBits_bit (p : Fin 5 → Fin 5 → Bool) (i j : Fin 5) :
    (pairBits p).testBit (ix (i, j)) = p i j := by
  apply Bool.eq_iff_iff.mpr
  rw [pairBits, bitmap_bit, List.mem_flatMap]
  constructor
  · rintro ⟨a, _, ha⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
    have hpair : (a, b) = (i, j) := ix_inj he
    have ha' : a = i := congrArg Prod.fst hpair
    have hb' : b = j := congrArg Prod.snd hpair
    subst a
    subst b
    exact (List.mem_filter.mp hb).2
  · intro h
    exact ⟨i, List.mem_finRange _, List.mem_map.mpr
      ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, h⟩, rfl⟩⟩

lemma pairBits_subset {p q : Fin 5 → Fin 5 → Bool}
    (h : ∀ i j, p i j = true → q i j = true) :
    pairBits p &&& pairBits q = pairBits p := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and]
  cases hbit : (pairBits p).testBit n
  · simp
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ((bitmap_bit _ _).mp hbit)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rw [pairBits_bit] at hbit
    rw [pairBits_bit, h i j hbit]
    simp

def req (vertical : Bool) (P N : Nat) : Nat :=
  pairBits (fun i j => slice vertical P i &&& slice vertical N j != 0)

def maskCut (r : Fin 32) : Nat :=
  (#[0x0, 0x1e, 0x3a0, 0x39c, 0x6c00, 0x681a, 0x6720, 0x6318,
     0xb8000, 0xb0016, 0xa82a0, 0xa0294, 0x9cc00, 0x94812, 0x8c620, 0x84210,
     0xf00000, 0xe0000e, 0xd001a0, 0xc0018c, 0xb02c00, 0xa0280a, 0x902520, 0x802108,
     0x738000, 0x630006, 0x5280a0, 0x420084, 0x318c00, 0x210802, 0x108420, 0x0]
       : Array Nat)[r.val]!

lemma maskCut_eval : ∀ r : Fin 32,
    maskCut r = pairBits (fun i j => r.val.testBit i.val && !(r.val.testBit j.val)) := by
  decide +kernel

def joinCut (rs : List (Fin 32)) : Nat :=
  rs.foldr (fun r c => maskCut r ||| c) 0

lemma joinCut_bit (rs : List (Fin 32)) (i j : Fin 5) :
    (joinCut rs).testBit (ix (i, j)) = (rs.any fun r =>
      r.val.testBit i.val && !(r.val.testBit j.val)) := by
  induction rs with
  | nil => simp [joinCut]
  | cons r rs ih =>
    change (maskCut r ||| joinCut rs).testBit (ix (i, j)) = _
    simp only [Nat.testBit_or, maskCut_eval, pairBits_bit, ih, List.any_cons]

def admits (rs cs : List (Fin 32)) (p q : Point) : Prop :=
  (∀ r ∈ rs, r.val.testBit p.1.val = true → r.val.testBit q.1.val = true) ∧
  (∀ c ∈ cs, c.val.testBit p.2.val = true → c.val.testBit q.2.val = true)

def supported (rs cs : List (Fin 32)) (w : Wire) : Prop :=
  ∀ p q, admits rs cs p q → p ∈ w → q ∈ w

lemma req_subset {rs cs : List (Fin 32)} {w : Wire} (hs : supported rs cs w)
    {P N : Nat} (hf : fit w P N) (b : Bool) :
    req b P N &&& joinCut (if b then rs else cs) = req b P N := by
  apply Nat.eq_of_testBit_eq
  intro n
  simp only [Nat.testBit_and]
  cases hn : (req b P N).testBit n
  · simp
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ((bitmap_bit _ _).mp hn)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    rw [req, pairBits_bit] at hn
    have hne : slice b P i &&& slice b N j ≠ 0 := by simpa using hn
    obtain ⟨k, hp, hq⟩ := slice_witness b P N i j hne
    rw [joinCut_bit]
    have hm := hf.1 _ hp
    have hnm := hf.2 _ hq
    have hsep : ¬ admits rs cs (point b i k) (point b j k) :=
      fun ha => hnm (hs _ _ ha hm)
    have hsep' : ¬ ∀ r ∈ (if b then rs else cs),
        r.val.testBit i.val = true → r.val.testBit j.val = true := by
      intro h
      apply hsep
      cases b
      · exact ⟨fun _ _ h => h, h⟩
      · exact ⟨h, fun _ _ h => h⟩
    have he : (List.any (if b then rs else cs) (fun r =>
        r.val.testBit i.val && !(r.val.testBit j.val))) = true := by
      push Not at hsep'
      obtain ⟨r, hr, h₁, h₂⟩ := hsep'
      exact List.any_eq_true.mpr ⟨r, hr, by simp [h₁, show r.val.testBit j.val = false by simpa using h₂]⟩
    simp [he]

lemma axisMask (s : Set (Fin 5)) : ∃ r : Fin 32, ∀ i : Fin 5,
    r.val.testBit i.val = true ↔ i ∈ s := by
  classical
  let l := ((List.finRange 5).filter fun i => i ∈ s).map Fin.val
  have hl : bitmap l < 32 := by
    change bitmap l < 2 ^ 5
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    apply Bool.eq_false_iff.mpr
    intro h
    have hm := (bitmap_bit l i).mp h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
    exact Nat.not_le_of_lt k.isLt hi
  refine ⟨⟨bitmap l, hl⟩, fun i => ?_⟩
  change (bitmap l).testBit i.val = true ↔ i ∈ s
  rw [bitmap_bit]
  simp only [l, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, he⟩ => (Fin.ext he) ▸ hj, fun h => ⟨i, h, rfl⟩⟩

def cap1 : List (Nat × Nat) := [
  (1, 0x4189228),
  (2, 0x81a1281),
  (3, 0x101a800b),
  (4, 0x9002ab),
  (5, 0x2244914),
  (7, 0x8260981),
  (8, 0x10264007),
  (9, 0xa00197),
  (10, 0x2414454),
  (11, 0x4418468),
  (13, 0x1041c00e),
  (14, 0xc0007e),
  (15, 0x3002d50),
  (16, 0x5003660),
  (17, 0x9003b80),
  (19, 0x18003f0),
  (20, 0x22056c00),
  (21, 0x2409b400),
  (22, 0x280e3800),
  (23, 0x300fc000)]

def cap2 : List (Nat × Nat) := [
  (1, 0x14474b885c5fff800400ebf86211dfc2a17fb22fc22f5d9abe2a794f4574edf6a3d8f86),
  (2, 0x18784ba0687fff839fe0010068135fcbf851c43fcf84673adf3c489f54b65bf1ed61e2d),
  (3, 0x1f804b014d7fff869fe1abf8ff00080228431e9246a6ffa2fe7cf983111d77e3c78b2db),
  (4, 0x9092cba8052604900da40971ea500f1aab53febfcfafff000f6ac9d355fff016ad7b3ff),
  (5, 0x2225d5449a90017ffc02760fd124f07e54acfd48be59db4f31d517a4fa6abd7e52f4dc6),
  (7, 0x28791560b0b073ffffe004081826b17ff8b14459ff912e2f69fc0c95f8ce571fdf211eb),
  (8, 0x2f81150193b0d3ffffe3561fff00204018870d90d4d3bf6973fc9f81321bda3fc47765d),
  (9, 0xa0939564032201b029a4143b996023785ebf4dd9ffdbff000bd59cb53afff1605fa7e7f),
  (10, 0x422ce6162ac00809f05fff07c58f40a557ccfd64397cf355d087b7a8afa3bae97cf4c3d),
  (11, 0x444f261a34c13e00405ffff8068f8485a7ff3267217f3c95e40bfb4a8fc5e68fbf981bb),
  (13, 0x4f88260327c1ae0d707fffffff08008438061b8631e2bfd4724fff82231fac223ffe6d6),
  (14, 0xc09aa61c07020c1060ec187387c806b5ff0e3be739ffff0006cfb36aa3fff0efc09efd7),
  (15, 0x10324f857c808006e821ba08615fff83f47e8fff83e7cc0e78091267cffe937c9528f9fb),
  (16, 0x10547389bd00dd040021bc0c426ffffc187ffa3ffc07f00f98422627fcff1ca9da05ff3d),
  (17, 0x1097838e3e00de06f0310008438fffffff830c3ffff8000fe0930447ffcfe0d103b6ffe6),
  (19, 0x18192b8fc000e0070039c00e73ff00739c738e3ffffffc0000db3667cccfff1ddfbf0927),
  (20, 0x1f224c0fffff0007ffc1fff07c0fff83e07c0fc00000000fff1c387f0ff000e1e3c7f1f8),
  (21, 0x1f44700ffffffff80001ffff800ffffc007ff0000000000fffe03f87f0f000fe03f8fe38),
  (22, 0x1f87800ffffffffffffe0000000fffffff8000000000000fffffc007ff0000fffc00ffc0),
  (23, 0x1ff8000ffffffffffffffffffff00000000000000000000ffffffff8000000ffffff0000)]

def cap3 : List (Nat × Nat) := [
  (1, 0xabfc0f5a3ff7ff7ffff8012218fffedd47fffb77ffdf7be1e3dfe3711fff591ffcffffffc3f3ff188fe9dfffefd91dfdffffddbafffffbe8fff7f3df57f7a3fffffdff5ffe7eb5fdefa8f7fde8f),
  (2, 0x4aafde05a5ffefbfffffb1fffc00910de4bfffffdbbebfe867cffebbf4d1bea37dfefffffd5fc6fffa3f77c727fea36bffff76fff6fa8ffffffcfdfe1fff1ef7ffff3fd3bfbfe7ffeb8fd5ffc7bd),
  (3, 0xa2eb4aada9ff6fffffffb2fffd97fffff0042435d9f7dbfea37644773cd3ffffc3fffffffecd4ffffd5ab7fff97fdf47bc0fbfedff7c33c63d1bffffffffffffffff497fff8abfffc7b9ffffebd7),
  (4, 0x12e2ddeff802146db7fe794fbed27dfbdf53fe777fbffffff5d8bff5bfa7fcbdf42f79457c0bfbff39e3f7fcf6fffffc7bc3ffffffff9518f57fd2c5c73ffaf5c6ad6ffffffffffffffffffffffff),
  (5, 0x155e395ede5fbfee0048ffffe2f97f7ebbcbfdfaff7feef99e3c37fec3befd8cffdb87e7ffffffec61ebcefbfffd8cfdeff7ffdedbfffefbeaefffa7ecbdffabbfebfffffff55f2f7ff66aef7fea),
  (7, 0x5556fe12de9ffdbec7fffffffc402262ebd3ffffefaebff079f2bbfff7278f269fff2bfa5ffffffffbc5fbdff19b26b6fddbfffffdd877ffff3ffefb3b97ffccf7cdffffffde7ff3ff9df3a5fff3),
  (8, 0xa5726b3adf1fbdfecbfffffffefa7ffff2004989ede7ddfba95e7644ef2f9ffffc3fd9aafffffffffdb2ebe5ffffdfb87eff03f77fe98d61f3fc9ffffffffffd19ffffffff99f5e5ffc7fff3fffc),
  (9, 0x13654ff7f900294dc53efdff9ee7c6ff6fbe3ebebffeffffdd7a35bfffbc97fdfac3d97f7fca2be0e77c5fffff3bbfff87fff0ffffffe0875fc47fcc38fcffff3ffff24fa7fffffffffffffffffff),
  (10, 0x1d98835cf7fe4fbee20116f2ff7ffff1f3ffc9efefe7fef79e6cd8daafffc7ee87f7eec5dff55f36ffffffff09ffee87f77fddb7ffeffee79fff6d7ffceebd5ffdd7fb68fdbffffffffe77cdaf57f),
  (11, 0x1d99185f37fe8ff77bcbf880457ffffe35ffd1fdf7ff9f7de78f1ab8d7fffe370b7ff6abf2f62fdf7fffffffffc4770bfbb6effbfffdff79e7fbbebfff372e7fee63ffb3fe7fffffffff9bf1cb9ff),
  (13, 0x1e1e127ab7ff0fb7fbd3fef4ffffffffffc0012ddc4f3f9ff80ffcdcdfc0e73ffffe1f339bf99d9f8ffffffffffffff3fc3bfeff81fb7f81f80ffff0fffffffff0ff3c3fccdfffffffffe3fff3e7f),
  (14, 0x1fe01b7ffe000d2793e37cf8dff7fcfb77ffe13fff6fbffffff01f1f18fffffff3ba1fc5fffe2fffffe057c38de67ffffc3fffff87fffffe000c303fffc7cf9ffffffffffffe198ffffffffffffff),
  (15, 0x1fffe39cc7fff0381c0007ff69bffb4dfbffffc7ebf5ffe7ffffe01fe0ff07c7fc3deffedc3fc63bf7ff9877eff8fffffffc0ffefff7fffffff03f3f3ff80fffff7bdfc2f76fe1ebaf57fffffffff),
  (16, 0x1ffffc1f07fff1c01ffda70001bffb8fbdfffff8f3ffd7f9ffffffe000fff807ffc1f7f8e37ff7c1fbffe0bbf1ff7fffffffff037ffeffffffffc03fcffff01fff83effcfbb7fe0dcb9ffffffffff),
  (17, 0x1fffffe007fffe001ffdc7ff71f8000dbefffffffc79e7fe7fffffffff000007fffe07ff03bff81dfc7fff03feffbffffffffffff81b7fffffffffc00fffffe03ffc0fff03c7fff1f3e7fffffffff),
  (19, 0x1ffffffff80000001ffe07ff81fffc0ffffffe36fb7df7fffffffffffffffff8000007fffc3fffe1ffffffc3fffffffc003f0fc3fe1ffffffffffffff00000003ffffffffffffffffffffc01fffff),
  (20, 0x1fffffffffffffffe00007fffe3ffff1c0ffffc70381f8007ffffffffffffffffffff800003ffffe007ffffc00ffc7ffffc00ffc7fe3ffffffffffffffffffffc0000ffffc07fffe03fffffe03fff),
  (21, 0x1ffffffffffffffffffff800003ffffe00fffff803fe00007fffffffffffffffffffffffffc00000007fffffff0007fffffff0007ffc7ffffffffffffffffffffffff0000007fffffc07fffffc07f),
  (22, 0x1fffffffffffffffffffffffffc0000000fffffffc0000007fffffffffffffffffffffffffffffffff800000000007ffffffffff80007ffffffffffffffffffffffffffffff800000007fffffff80),
  (23, 0x1fffffffffffffffffffffffffffffffff000000000000007ffffffffffffffffffffffffffffffffffffffffffff8000000000000007ffffffffffffffffffffffffffffffffffffff8000000000)]

-- Columns of the cover tables are indexed by a directed separation.
-- A set bit in their intersection represents a candidate cover.
def filterCovers (q : Nat) (cs : List (Nat × Nat)) : Nat :=
  cs.foldr (fun (i, m) acc => if q.testBit i then m &&& acc else acc)
    0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def canCover (cs : List (Nat × Nat)) (q : Nat) : Bool := filterCovers q cs != 0

lemma filter_mono {q r : Nat} (h : ∀ i, q.testBit i = true → r.testBit i = true)
    (cs : List (Nat × Nat)) (k : Nat) :
    (filterCovers r cs).testBit k = true → (filterCovers q cs).testBit k = true := by
  induction cs with
  | nil => exact id
  | cons c cs ih =>
    obtain ⟨i, m⟩ := c
    simp only [filterCovers, List.foldr_cons]
    by_cases hq : q.testBit i = true
    · simp only [hq, h i hq, ite_true, Nat.testBit_and, Bool.and_eq_true]
      exact fun h₁ => ⟨h₁.1, ih h₁.2⟩
    · rw [ite_eq_right hq]
      by_cases hr : r.testBit i = true
      · simp only [hr, ite_true, Nat.testBit_and, Bool.and_eq_true]
        exact fun h₁ => ih h₁.2
      · rw [ite_eq_right hr]
        exact ih

lemma canCover_of {xs : List (Nat × Nat)} {q r : Nat} (h : q &&& r = q)
    (hc : canCover xs r = true) : canCover xs q = true := by
  have h₁ : filterCovers r xs ≠ 0 := by simpa [canCover] using hc
  obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h₁
  have hqr (i : Nat) (hi : q.testBit i = true) : r.testBit i = true := by
    have hh := congrArg (fun x => Nat.testBit x i) h
    simpa only [Nat.testBit_and, hi, Bool.true_and] using hh
  have h₂ := filter_mono hqr xs k hk
  have hn : filterCovers q xs ≠ 0 := by
    intro he
    rw [he] at h₂
    simp only [Nat.zero_testBit, Bool.false_eq_true] at h₂
  simpa [canCover] using hn

set_option maxHeartbeats 50000 in
lemma cap1_ok : ∀ a : Fin 32, canCover cap1 (joinCut [a]) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000 in
lemma cap2_ok : ∀ a b : Fin 32, canCover cap2 (joinCut [a, b]) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000 in
lemma cap3_ordered : ∀ a b c : Fin 32, a ≤ b → b ≤ c →
    canCover cap3 (joinCut [a, b, c]) = true := by
  decide +kernel

lemma cap3_ok (a b c : Fin 32) : canCover cap3 (joinCut [a, b, c]) = true := by
  rcases le_total a b with h | h
  · rcases le_total b c with h' | h'
    · exact cap3_ordered a b c h h'
    · rcases le_total a c with h'' | h''
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered a c b h'' h'
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered c a b h'' h
  · rcases le_total a c with h' | h'
    · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered b a c h h'
    · rcases le_total b c with h'' | h''
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered b c a h'' h'
      · simpa [joinCut, Nat.or_assoc, Nat.or_left_comm, Nat.or_comm] using cap3_ordered c b a h'' h

def axisCost (q : Nat) : Nat :=
  if q = 0 then 0 else if canCover cap1 q then 1 else
    if canCover cap2 q then 2 else if canCover cap3 q then 3 else 4

lemma axisCost_sound {q : Nat} {xs : List (Fin 32)} (h : q &&& joinCut xs = q) :
    axisCost q ≤ xs.length := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, xs⟩⟩⟩⟩
  · have hq : q = 0 := by simpa [joinCut, eq_comm] using h
    simp [axisCost, hq]
  · have h₁ := canCover_of h (cap1_ok a)
    simp [axisCost, h₁]
    split <;> omega
  · have h₂ := canCover_of h (cap2_ok a b)
    unfold axisCost
    simp only [h₂, ite_true, List.length_cons, List.length_nil]
    split_ifs <;> omega
  · have h₃ := canCover_of h (cap3_ok a b c)
    unfold axisCost
    simp only [h₃, ite_true, List.length_cons, List.length_nil]
    split_ifs <;> omega
  · unfold axisCost
    split_ifs <;> simp only [List.length_cons] <;> omega

def lower (P N : Nat) : Nat :=
  max 1 (axisCost (req true P N) + axisCost (req false P N))

lemma lower_sound {rs cs : List (Fin 32)} {w : Wire} (hs : supported rs cs w)
    {P N : Nat} (hf : fit w P N) (hpos : 0 < rs.length + cs.length) :
    lower P N ≤ rs.length + cs.length := by
  have hr := axisCost_sound (req_subset hs hf true)
  have hc := axisCost_sound (req_subset hs hf false)
  exact max_le (by omega) (Nat.add_le_add hr hc)

-- Split the required positives of an OR, or the required negatives of an AND.
def cuts (p : Nat) : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | n + 1 =>
    if p.testBit n then
      (cuts p n).flatMap fun (a, b) => [(a ||| 2 ^ n, b), (a, b ||| 2 ^ n)]
    else cuts p n

lemma findCut (p : Nat) (s : Nat → Prop) (n : Nat) :
    ∃ ab ∈ cuts p n, ∀ i,
      (ab.1.testBit i = true ↔ i < n ∧ p.testBit i = true ∧ s i) ∧
      (ab.2.testBit i = true ↔ i < n ∧ p.testBit i = true ∧ ¬ s i) := by
  classical
  induction n with
  | zero => exact ⟨(0, 0), by simp [cuts], fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨⟨a, b⟩, hab, h⟩ := ih
    by_cases hp : p.testBit n = true
    · by_cases hs : s n
      · refine ⟨(a ||| 2 ^ n, b), ?_, ?_⟩
        · simp only [cuts, hp, ite_true, List.mem_flatMap]
          exact ⟨(a, b), hab, by simp⟩
        · intro i
          rcases eq_or_ne n i with rfl | hi
          · simp [(h n).2, hp, hs]
          · have hle : i < n + 1 ↔ i < n := by omega
            simp [Nat.testBit_or, hi, (h i).1, (h i).2, hle]
      · refine ⟨(a, b ||| 2 ^ n), ?_, ?_⟩
        · simp only [cuts, hp, ite_true, List.mem_flatMap]
          exact ⟨(a, b), hab, by simp⟩
        · intro i
          rcases eq_or_ne n i with rfl | hi
          · simp [(h n).1, hp, hs]
          · have hle : i < n + 1 ↔ i < n := by omega
            simp [Nat.testBit_or, hi, (h i).1, (h i).2, hle]
    · refine ⟨(a, b), by simpa [cuts, hp] using hab, fun i => ?_⟩
      rcases eq_or_ne n i with rfl | hi
      · simp [(h n).1, (h n).2, hp]
      · have hle : i < n + 1 ↔ i < n := by omega
        simp [(h i).1, (h i).2, hle]

lemma wireCut (p : Nat) (w : Wire) :
    ∃ ab ∈ cuts p 25, ∀ x : Point,
      (ab.1.testBit (ix x) = true ↔ p.testBit (ix x) = true ∧ x ∈ w) ∧
      (ab.2.testBit (ix x) = true ↔ p.testBit (ix x) = true ∧ x ∉ w) := by
  obtain ⟨ab, hab, h⟩ := findCut p (fun i => ∃ x ∈ w, ix x = i) 25
  refine ⟨ab, hab, fun x => ?_⟩
  have he : (∃ y ∈ w, ix y = ix x) ↔ x ∈ w :=
    ⟨fun ⟨y, hy, h⟩ => ix_inj h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  simpa only [ix_lt x, true_and, he] using h (ix x)

lemma bit_mono {a b : Nat} (h : a &&& b = a) (k : Nat) (hk : a.testBit k = true) :
    b.testBit k = true := by
  have h' := congrArg (fun x : Nat => x.testBit k) h
  simpa only [Nat.testBit_and, hk, Bool.true_and] using h'

lemma req_mono (b : Bool) {P P' N N' : Nat} (hp : P &&& P' = P) (hn : N &&& N' = N) :
    req b P N &&& req b P' N' = req b P N := by
  apply pairBits_subset
  intro i j hij
  have hne : slice b P i &&& slice b N j ≠ 0 := by simpa using hij
  obtain ⟨k, hk, hk'⟩ := slice_witness b P N i j hne
  have hbut : slice b P' i &&& slice b N' j ≠ 0 := by
    intro h
    have h' := congrArg (fun x : Nat => x.testBit (if b then k.val else 5 * k.val)) h
    simp only [Nat.testBit_and, slice_bit, bit_mono hp _ hk, bit_mono hn _ hk',
      Bool.and_self, Nat.zero_testBit] at h'
    contradiction
  simpa using hbut

set_option maxHeartbeats 100000 in
lemma axisCost_mono {q r : Nat} (h : q &&& r = q) : axisCost q ≤ axisCost r := by
  have h0 : r = 0 → q = 0 := by intro hr; simpa [hr, eq_comm] using h
  have h1 : canCover cap1 r = true → canCover cap1 q = true := canCover_of h
  have h2 : canCover cap2 r = true → canCover cap2 q = true := canCover_of h
  have h3 : canCover cap3 r = true → canCover cap3 q = true := canCover_of h
  unfold axisCost
  split_ifs <;> grind

lemma lower_mono {P P' N N' : Nat} (hp : P &&& P' = P) (hn : N &&& N' = N) :
    lower P N ≤ lower P' N' := by
  apply max_le_max le_rfl
  exact Nat.add_le_add (axisCost_mono (req_mono true hp hn)) (axisCost_mono (req_mono false hp hn))

def pruned (p : Nat) (ok : Nat → Nat → Bool) : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | n + 1 =>
    if p.testBit n then
      (pruned p ok n).flatMap fun (a, b) =>
        [(a ||| 2 ^ n, b), (a, b ||| 2 ^ n)].filter fun (c, d) => ok c d
    else pruned p ok n

lemma or_contains_left (a b : Nat) : a &&& (a ||| b) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> simp

lemma mem_pruned {p n a b : Nat} {ok : Nat → Nat → Bool}
    (hmon : ∀ a b c d, a &&& c = a → b &&& d = b → ok c d = true → ok a b = true)
    (hab : (a, b) ∈ cuts p n) (hok : ok a b = true) : (a, b) ∈ pruned p ok n := by
  induction n generalizing a b with
  | zero => simpa only [pruned, cuts] using hab
  | succ n ih =>
    by_cases hp : p.testBit n = true
    · simp only [cuts, hp, ite_true, List.mem_flatMap] at hab
      obtain ⟨⟨c, d⟩, hcd, hor⟩ := hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hor
      simp only [pruned, hp, ite_true, List.mem_flatMap]
      have hok' : ok c d = true := by
        rcases hor with h | h
        · cases h
          exact hmon _ _ _ _ (or_contains_left _ _) (Nat.and_self _) hok
        · cases h
          exact hmon _ _ _ _ (Nat.and_self _) (or_contains_left _ _) hok
      exact ⟨(c, d), ih hcd hok', List.mem_filter.mpr ⟨by simpa using hor, hok⟩⟩
    · simp only [cuts, pruned, ite_eq_right hp] at hab ⊢
      exact ih hab hok

def okCut (k P N : Nat) (b : Bool) (a c : Nat) : Bool :=
  if b then decide (lower P c + lower P a ≤ k) else decide (lower a N + lower c N ≤ k)

lemma okCut_mono (k P N : Nat) (b : Bool) (a c a' c' : Nat)
    (ha : a &&& a' = a) (hc : c &&& c' = c) :
    okCut k P N b a' c' = true → okCut k P N b a c = true := by
  cases b <;> simp only [okCut, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq]
  · have h₁ := lower_mono ha (Nat.and_self N)
    have h₂ := lower_mono hc (Nat.and_self N)
    omega
  · have h₁ := lower_mono (Nat.and_self P) ha
    have h₂ := lower_mono (Nat.and_self P) hc
    omega

lemma pairBits_at (f : Fin 5 → Fin 5 → Bool) (n : Nat) :
    (pairBits f).testBit n = true ↔ ∃ i j, ix (i, j) = n ∧ f i j = true := by
  rw [pairBits, bitmap_bit, List.mem_flatMap]
  constructor
  · rintro ⟨i, _, h⟩
    obtain ⟨j, hj, he⟩ := List.mem_map.mp h
    exact ⟨i, j, he, (List.mem_filter.mp hj).2⟩
  · rintro ⟨i, j, he, hj⟩
    exact ⟨i, List.mem_finRange _, List.mem_map.mpr
      ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, hj⟩, he⟩⟩

lemma pairBits_or (f g : Fin 5 → Fin 5 → Bool) :
    pairBits (fun i j => f i j || g i j) = pairBits f ||| pairBits g := by
  apply Nat.eq_of_testBit_eq
  intro n
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or, Bool.or_eq_true, pairBits_at]
  constructor
  · rintro ⟨i, j, h, hf | hg⟩
    · exact Or.inl ⟨i, j, h, hf⟩
    · exact Or.inr ⟨i, j, h, hg⟩
  · rintro (⟨i, j, h, hf⟩ | ⟨i, j, h, hg⟩)
    · exact ⟨i, j, h, Or.inl hf⟩
    · exact ⟨i, j, h, Or.inr hg⟩

lemma slice_or (b : Bool) (x y : Nat) (i : Fin 5) :
    slice b (x ||| y) i = slice b x i ||| slice b y i := by
  cases b <;> simp [slice, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]

lemma req_or_left (b : Bool) (P Q N : Nat) :
    req b (P ||| Q) N = req b P N ||| req b Q N := by
  unfold req
  rw [← pairBits_or]
  congr
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [slice_or, Nat.and_or_distrib_right, Nat.or_eq_zero_iff]
  tauto

lemma req_or_right (b : Bool) (P N M : Nat) :
    req b P (N ||| M) = req b P N ||| req b P M := by
  unfold req
  rw [← pairBits_or]
  congr
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [slice_or, Nat.and_or_distrib_left, Nat.or_eq_zero_iff]
  tauto

abbrev CutState := Nat × Nat × Nat

def packSide (b : Bool) (P N s : Nat) : CutState :=
  if b then (s, req true P s, req false P s) else (s, req true s N, req false s N)

def addSide (x y : CutState) : CutState :=
  (x.1 ||| y.1, x.2.1 ||| y.2.1, x.2.2 ||| y.2.2)

def sideCost (x : CutState) : Nat := max 1 (axisCost x.2.1 + axisCost x.2.2)

lemma pack_zero (b : Bool) (P N : Nat) : packSide b P N 0 = (0, 0, 0) := by
  have hnil (l : List (Fin 5)) : l.flatMap (fun _ => ([] : List Nat)) = [] := by
    induction l <;> simp [*]
  cases b <;> simp [packSide, req, slice, pairBits, hnil, bitmap]

lemma pack_or (b : Bool) (P N a x : Nat) :
    addSide (packSide b P N a) (packSide b P N x) = packSide b P N (a ||| x) := by
  cases b <;> simp [packSide, addSide, req_or_left, req_or_right]

lemma packed_ok (b : Bool) (k P N a c : Nat) :
    (decide (sideCost (packSide b P N a) + sideCost (packSide b P N c) ≤ k)) =
      okCut k P N b a c := by
  cases b <;> simp [sideCost, packSide, okCut, lower, Nat.add_comm]

-- The two local axis requirements only gain bits as the cut grows.
-- Compute each next cell's contribution once and reuse it in both extensions.
def packedCuts (k P N : Nat) (b : Bool) : Nat → List (CutState × CutState)
  | 0 => [((0, 0, 0), (0, 0, 0))]
  | n + 1 =>
    if (if b then N else P).testBit n then
      let z := packSide b P N (2 ^ n)
      (packedCuts k P N b n).flatMap fun (a, c) =>
        [(addSide a z, c), (a, addSide c z)].filter fun (x, y) =>
          decide (sideCost x + sideCost y ≤ k)
    else packedCuts k P N b n

lemma packedCuts_eq (k P N : Nat) (b : Bool) (n : Nat) :
    packedCuts k P N b n =
      (pruned (if b then N else P) (okCut k P N b) n).map
        fun (a, c) => (packSide b P N a, packSide b P N c) := by
  induction n with
  | zero => simp [packedCuts, pruned, pack_zero]
  | succ n ih =>
    by_cases h : (if b then N else P).testBit n = true
    · simp only [packedCuts, pruned, h, ite_true, ih]
      rw [List.flatMap_map, List.map_flatMap]
      congr 1
      funext q
      obtain ⟨a, c⟩ := q
      let f := fun (p : Nat × Nat) => (packSide b P N p.1, packSide b P N p.2)
      have hmap : [(addSide (packSide b P N a) (packSide b P N (2 ^ n)), packSide b P N c),
          (packSide b P N a, addSide (packSide b P N c) (packSide b P N (2 ^ n)))] =
          [(a ||| 2 ^ n, c), (a, c ||| 2 ^ n)].map f := by
        simp [f, pack_or]
      rw [hmap, List.filter_map]
      have hpred : (fun (x : CutState × CutState) => decide (sideCost x.1 + sideCost x.2 ≤ k)) ∘ f =
          (fun x : Nat × Nat => okCut k P N b x.1 x.2) := by
        funext x
        exact packed_ok b k P N x.1 x.2
      rw [hpred]
    · simp only [packedCuts, pruned, h, Bool.false_eq_true, ite_false, ih]

def fastPruned (k P N : Nat) (b : Bool) : List (Nat × Nat) :=
  (packedCuts k P N b 25).map fun (a, c) => (a.1, c.1)

lemma fastPruned_eq (k P N : Nat) (b : Bool) :
    fastPruned k P N b = pruned (if b then N else P) (okCut k P N b) 25 := by
  rw [fastPruned, packedCuts_eq, List.map_map]
  apply List.map_id''
  rintro ⟨a, c⟩
  cases b <;> rfl

def tryPair (k : Nat) (sub : Nat → Nat → Nat → Bool) (X Y X' Y' : Nat) : Bool :=
  let lo := lower X Y
  let hi := lower X' Y'
  (List.range (k + 1 - (lo + hi))).any fun off =>
    let i := lo + off
    sub i X Y && sub (k - i) X' Y'

lemma tryPair_no {i j X Y X' Y' : Nat} {sub : Nat → Nat → Nat → Bool}
    (hlo : lower X Y = i) (hhi : lower X' Y' = j)
    (hfail : sub i X Y = false ∨ sub j X' Y' = false) :
    tryPair (i + j) sub X Y X' Y' = false := by
  have hs : i + j + 1 - (i + j) = 1 := by omega
  have hj : i + j - i = j := by omega
  simp only [tryPair, hlo, hhi, hs, List.range_one, List.any_cons, List.any_nil,
    Nat.add_zero, hj, Bool.or_false]
  exact Bool.and_eq_false_iff.mpr hfail

def tryCuts (k P N : Nat) (b : Bool)
    (sub : Nat → Nat → Nat → Bool) : Bool :=
  (fastPruned k P N b).any fun (a, c) =>
    let X := if b then P else a
    let Y := if b then c else N
    let X' := if b then P else c
    let Y' := if b then a else N
    tryPair k sub X Y X' Y'

def feasible : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | d + 1, k, P, N =>
    let lo := lower P N
    if k < lo then false else
    if lo ≤ 1 then true else
      tryCuts k P N false (feasible d) || tryCuts k P N true (feasible d)

def Form (k : Nat) (w : Wire) : Prop :=
  ∃ rs cs : List (Fin 32), rs.length + cs.length = k ∧ 0 < k ∧ supported rs cs w ∧
    ∀ d P N, k ≤ d → fit w P N → feasible d k P N = true

lemma formLeaf (w : Wire) (hw : w ∈ inputs) : Form 1 w := by
  have finish (rs cs : List (Fin 32)) (hn : rs.length + cs.length = 1)
      (hs : supported rs cs w) : Form 1 w := by
    refine ⟨rs, cs, hn, by decide, hs, ?_⟩
    intro d P N hd hf
    have hle : lower P N ≤ 1 := by
      simpa only [hn] using lower_sound hs hf (by omega)
    cases d with
    | zero => omega
    | succ d => simp [feasible, Nat.not_lt.mpr hle, hle]
  rcases hw with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · obtain ⟨r, hr⟩ := axisMask s
    refine finish [r] [] rfl (fun p q h hp => (hr _).mp ?_)
    exact h.1 r (by simp) ((hr _).mpr hp)
  · obtain ⟨c, hc⟩ := axisMask s
    refine finish [] [c] rfl (fun p q h hp => (hc _).mp ?_)
    exact h.2 c (by simp) ((hc _).mpr hp)

lemma formJoin (i j : Nat) (u v : Wire) (b : Bool)
    (hu : Form i u) (hv : Form j v) : Form (i + j) (op b u v) := by
  obtain ⟨rs, cs, hlen, hi, hs, hfu⟩ := hu
  obtain ⟨rt, ct, hlen', hj, ht, hfv⟩ := hv
  have hn : (rs ++ rt).length + (cs ++ ct).length = i + j := by
    simp only [List.length_append]
    omega
  have hall : supported (rs ++ rt) (cs ++ ct) (op b u v) := by
    intro p q hp
    apply op_pres
    · exact hs p q ⟨fun r hr => hp.1 r (List.mem_append_left _ hr),
        fun c hc => hp.2 c (List.mem_append_left _ hc)⟩
    · exact ht p q ⟨fun r hr => hp.1 r (List.mem_append_right _ hr),
        fun c hc => hp.2 c (List.mem_append_right _ hc)⟩
  refine ⟨rs ++ rt, cs ++ ct, hn, by omega, hall, ?_⟩
  intro d P N hd hf
  have hle : lower P N ≤ i + j := by
    simpa only [hn] using lower_sound hall hf (by omega)
  cases d with
  | zero => omega
  | succ d =>
    rw [feasible]
    simp only [Nat.not_lt.mpr hle, ite_false]
    split
    · rfl
    have hc (a c : Nat) (hab : (a, c) ∈ cuts (if b then N else P) 25)
        (ha : fit u (if b then P else a) (if b then c else N))
        (hc : fit v (if b then P else c) (if b then a else N)) :
        tryCuts (i + j) P N b (feasible d) = true := by
      have hlow : lower (if b then P else a) (if b then c else N) ≤ i := by
        simpa only [hlen] using lower_sound hs ha (by omega)
      have hhigh : lower (if b then P else c) (if b then a else N) ≤ j := by
        simpa only [hlen'] using lower_sound ht hc (by omega)
      unfold tryCuts
      apply List.any_eq_true.mpr
      have hok : okCut (i + j) P N b a c = true := by
        cases b <;> simp [okCut] at hlow hhigh ⊢ <;> omega
      refine ⟨(a, c), ?_, ?_⟩
      · rw [fastPruned_eq]
        exact mem_pruned (okCut_mono _ _ _ _) hab hok
      unfold tryPair
      apply List.any_eq_true.mpr
      let lo := lower (if b then P else a) (if b then c else N)
      refine ⟨i - lo, List.mem_range.mpr (by dsimp [lo]; omega), ?_⟩
      have he : lo + (i - lo) = i := by dsimp [lo]; omega
      change (feasible d (lo + (i - lo)) _ _ && feasible d (i + j - (lo + (i - lo))) _ _) = true
      rw [he, show i + j - i = j by omega, Bool.and_eq_true]
      exact ⟨hfu _ _ _ (by omega) ha, hfv _ _ _ (by omega) hc⟩
    cases b
    · obtain ⟨⟨a, c⟩, hab, h⟩ := wireCut P u
      apply Bool.or_eq_true_iff.mpr
      left
      apply hc a c hab
      · exact ⟨fun x hx => ((h x).1.mp hx).2, fun x hx hu => hf.2 x hx (Or.inl hu)⟩
      · refine ⟨fun x hx => ?_, fun x hx hv => hf.2 x hx (Or.inr hv)⟩
        obtain ⟨hx, hn⟩ := (h x).2.mp hx
        exact (hf.1 x hx : x ∈ u ∨ x ∈ v).resolve_left hn
    · obtain ⟨⟨c, a⟩, hab, h⟩ := wireCut N u
      apply Bool.or_eq_true_iff.mpr
      right
      apply hc c a hab
      · exact ⟨fun x hx => (hf.1 x hx).1, fun x hx => ((h x).2.mp hx).2⟩
      · refine ⟨fun x hx => (hf.1 x hx).2, fun x hx hv => ?_⟩
        obtain ⟨hn, hu⟩ := (h x).1.mp hx
        exact hf.2 x hn ⟨hu, hv⟩

lemma targetFit : fit target 29046881 4507550 := by
  constructor
  · exact fun _ h => h
  · rintro ⟨i, j⟩
    change _ → tab i j ≠ true
    fin_cases i <;> fin_cases j <;> decide

-- Each checked cut list is complete. Subsequent blocks only replay one impossible
-- child per cut, sharing subproblems and avoiding recursive recomputation.
lemma excludeByCuts (d k P N : Nat) (hlo : ¬ lower P N ≤ 1)
    (ho : tryCuts k P N false (feasible d) = false)
    (ha : tryCuts k P N true (feasible d) = false) : feasible (d + 1) k P N = false := by
  rw [feasible]
  simp only [hlo, ite_false, ho, ha, Bool.or_self, ite_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block0Cutsfalse : fastPruned 4 28391521 4457374 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block0Cutstrue : fastPruned 4 28391521 4457374 true =
    [] := by
  decide +kernel

lemma block0 (fuel : Nat) : feasible fuel 4 28391521 4457374 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block0Cutsfalse, List.any_nil]
    · simp only [tryCuts, block0Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block1Cutsfalse : fastPruned 6 28391521 4507550 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block1Cutstrue : fastPruned 6 28391521 4507550 true =
    [(4457374, 50176), (50176, 4457374)] := by
  decide +kernel

lemma block1 (fuel : Nat) : feasible fuel 6 28391521 4507550 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block1Cutsfalse, List.any_nil]
    · simp only [tryCuts, ite_true, block1Cutstrue]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28391521) (Y := 50176) (X' := 28391521) (Y' := 4457374) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block0 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28391521) (Y := 4457374) (X' := 28391521) (Y' := 50176) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block0 d)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block2Cutsfalse : fastPruned 4 28311649 4507550 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block2Cutstrue : fastPruned 4 28311649 4507550 true =
    [] := by
  decide +kernel

lemma block2 (fuel : Nat) : feasible fuel 4 28311649 4507550 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block2Cutsfalse, List.any_nil]
    · simp only [tryCuts, block2Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block3Cutsfalse : fastPruned 4 28325985 4457374 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block3Cutstrue : fastPruned 4 28325985 4457374 true =
    [] := by
  decide +kernel

lemma block3 (fuel : Nat) : feasible fuel 4 28325985 4457374 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block3Cutsfalse, List.any_nil]
    · simp only [tryCuts, block3Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block4Cutsfalse : fastPruned 6 28325985 4507550 false =
    [(28311649, 14336), (14336, 28311649)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block4Cutstrue : fastPruned 6 28325985 4507550 true =
    [(4457374, 50176), (50176, 4457374)] := by
  decide +kernel

lemma block4 (fuel : Nat) : feasible fuel 6 28325985 4507550 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, Bool.false_eq_true, ite_false, block4Cutsfalse]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28311649) (Y := 4507550) (X' := 14336) (Y' := 4507550) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block2 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 14336) (Y := 4507550) (X' := 28311649) (Y' := 4507550) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block2 d)))
    · simp only [tryCuts, ite_true, block4Cutstrue]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28325985) (Y := 50176) (X' := 28325985) (Y' := 4457374) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block3 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28325985) (Y := 4457374) (X' := 28325985) (Y' := 50176) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block3 d)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block5Cutsfalse : fastPruned 4 29034593 4211614 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block5Cutstrue : fastPruned 4 29034593 4211614 true =
    [] := by
  decide +kernel

lemma block5 (fuel : Nat) : feasible fuel 4 29034593 4211614 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block5Cutsfalse, List.any_nil]
    · simp only [tryCuts, block5Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block6Cutsfalse : fastPruned 6 29034593 4507550 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block6Cutstrue : fastPruned 6 29034593 4507550 true =
    [(4211614, 295936), (295936, 4211614)] := by
  decide +kernel

lemma block6 (fuel : Nat) : feasible fuel 6 29034593 4507550 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block6Cutsfalse, List.any_nil]
    · simp only [tryCuts, ite_true, block6Cutstrue]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29034593) (Y := 295936) (X' := 29034593) (Y' := 4211614) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block5 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29034593) (Y := 4211614) (X' := 29034593) (Y' := 295936) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block5 d)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block7Cutsfalse : fastPruned 4 29032545 4211614 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block7Cutstrue : fastPruned 4 29032545 4211614 true =
    [] := by
  decide +kernel

lemma block7 (fuel : Nat) : feasible fuel 4 29032545 4211614 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block7Cutsfalse, List.any_nil]
    · simp only [tryCuts, block7Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block8Cutsfalse : fastPruned 6 29032545 4507550 false =
    [(28311649, 720896), (720896, 28311649)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block8Cutstrue : fastPruned 6 29032545 4507550 true =
    [(4211614, 295936), (295936, 4211614)] := by
  decide +kernel

lemma block8 (fuel : Nat) : feasible fuel 6 29032545 4507550 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, Bool.false_eq_true, ite_false, block8Cutsfalse]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28311649) (Y := 4507550) (X' := 720896) (Y' := 4507550) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block2 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 720896) (Y := 4507550) (X' := 28311649) (Y' := 4507550) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block2 d)))
    · simp only [tryCuts, ite_true, block8Cutstrue]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29032545) (Y := 295936) (X' := 29032545) (Y' := 4211614) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block7 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29032545) (Y := 4211614) (X' := 29032545) (Y' := 295936) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block7 d)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block9Cutsfalse : fastPruned 6 27998272 4507550 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block9Cutstrue : fastPruned 6 27998272 4507550 true =
    [] := by
  decide +kernel

lemma block9 (fuel : Nat) : feasible fuel 6 27998272 4507550 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block9Cutsfalse, List.any_nil]
    · simp only [tryCuts, block9Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block10Cutsfalse : fastPruned 6 29046848 4507550 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block10Cutstrue : fastPruned 6 29046848 4507550 true =
    [] := by
  decide +kernel

lemma block10 (fuel : Nat) : feasible fuel 6 29046848 4507550 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block10Cutsfalse, List.any_nil]
    · simp only [tryCuts, block10Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block11Cutsfalse : fastPruned 4 28901473 4212638 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block11Cutstrue : fastPruned 4 28901473 4212638 true =
    [] := by
  decide +kernel

lemma block11 (fuel : Nat) : feasible fuel 4 28901473 4212638 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block11Cutsfalse, List.any_nil]
    · simp only [tryCuts, block11Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block12Cutsfalse : fastPruned 4 28835937 4212638 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block12Cutstrue : fastPruned 4 28835937 4212638 true =
    [] := by
  decide +kernel

lemma block12 (fuel : Nat) : feasible fuel 4 28835937 4212638 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block12Cutsfalse, List.any_nil]
    · simp only [tryCuts, block12Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block13Cutsfalse : fastPruned 4 29046881 4195230 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block13Cutstrue : fastPruned 4 29046881 4195230 true =
    [] := by
  decide +kernel

lemma block13 (fuel : Nat) : feasible fuel 4 29046881 4195230 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block13Cutsfalse, List.any_nil]
    · simp only [tryCuts, block13Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block14Cutsfalse : fastPruned 6 29046881 4212638 false =
    [(28901473, 145408), (28835937, 210944), (210944, 28835937), (145408, 28901473)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block14Cutstrue : fastPruned 6 29046881 4212638 true =
    [(4195230, 17408), (17408, 4195230)] := by
  decide +kernel

lemma block14 (fuel : Nat) : feasible fuel 6 29046881 4212638 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, Bool.false_eq_true, ite_false, block14Cutsfalse]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28901473) (Y := 4212638) (X' := 145408) (Y' := 4212638) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block11 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28835937) (Y := 4212638) (X' := 210944) (Y' := 4212638) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block12 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 210944) (Y := 4212638) (X' := 28835937) (Y' := 4212638) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block12 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 145408) (Y := 4212638) (X' := 28901473) (Y' := 4212638) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block11 d)))
    · simp only [tryCuts, ite_true, block14Cutstrue]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 17408) (X' := 29046881) (Y' := 4195230) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block13 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 4195230) (X' := 29046881) (Y' := 17408) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block13 d)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block15Cutsfalse : fastPruned 6 29046881 4473758 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block15Cutstrue : fastPruned 6 29046881 4473758 true =
    [] := by
  decide +kernel

lemma block15 (fuel : Nat) : feasible fuel 6 29046881 4473758 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block15Cutsfalse, List.any_nil]
    · simp only [tryCuts, block15Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block16Cutsfalse : fastPruned 4 28321889 4490142 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block16Cutstrue : fastPruned 4 28321889 4490142 true =
    [] := by
  decide +kernel

lemma block16 (fuel : Nat) : feasible fuel 4 28321889 4490142 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block16Cutsfalse, List.any_nil]
    · simp only [tryCuts, block16Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block17Cutsfalse : fastPruned 4 28319841 4490142 false =
    [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block17Cutstrue : fastPruned 4 28319841 4490142 true =
    [] := by
  decide +kernel

lemma block17 (fuel : Nat) : feasible fuel 4 28319841 4490142 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, block17Cutsfalse, List.any_nil]
    · simp only [tryCuts, block17Cutstrue, List.any_nil]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block18Cutsfalse : fastPruned 6 29046881 4490142 false =
    [(28321889, 724992), (28319841, 727040), (727040, 28319841), (724992, 28321889)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block18Cutstrue : fastPruned 6 29046881 4490142 true =
    [(4195230, 294912), (294912, 4195230)] := by
  decide +kernel

lemma block18 (fuel : Nat) : feasible fuel 6 29046881 4490142 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, Bool.false_eq_true, ite_false, block18Cutsfalse]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28321889) (Y := 4490142) (X' := 724992) (Y' := 4490142) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block16 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28319841) (Y := 4490142) (X' := 727040) (Y' := 4490142) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block17 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 727040) (Y := 4490142) (X' := 28319841) (Y' := 4490142) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block17 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 724992) (Y := 4490142) (X' := 28321889) (Y' := 4490142) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block16 d)))
    · simp only [tryCuts, ite_true, block18Cutstrue]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 294912) (X' := 29046881) (Y' := 4195230) (i := 2) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block13 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 4195230) (X' := 29046881) (Y' := 294912) (i := 4) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block13 d)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block19Cutsfalse : fastPruned 8 29046881 4507550 false =
    [(28391521, 655360), (28325985, 720896), (29034593, 12288), (29032545, 14336), (28311649, 735232), (1048609, 27998272), (33, 29046848), (29046848, 33), (27998272, 1048609), (735232, 28311649), (14336, 29032545), (12288, 29034593), (720896, 28325985), (655360, 28391521)] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000 in
lemma block19Cutstrue : fastPruned 8 29046881 4507550 true =
    [(4212638, 294912), (4473758, 33792), (4490142, 17408), (4195230, 312320), (312320, 4195230), (17408, 4490142), (33792, 4473758), (294912, 4212638)] := by
  decide +kernel

lemma block19 (fuel : Nat) : feasible fuel 8 29046881 4507550 = false := by
  cases fuel with
  | zero => rfl
  | succ d =>
    apply excludeByCuts _ _ _ _ (by decide +kernel)
    · simp only [tryCuts, Bool.false_eq_true, ite_false, block19Cutsfalse]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28391521) (Y := 4507550) (X' := 655360) (Y' := 4507550) (i := 6) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block1 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28325985) (Y := 4507550) (X' := 720896) (Y' := 4507550) (i := 6) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block4 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29034593) (Y := 4507550) (X' := 12288) (Y' := 4507550) (i := 6) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block6 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29032545) (Y := 4507550) (X' := 14336) (Y' := 4507550) (i := 6) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block8 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 28311649) (Y := 4507550) (X' := 735232) (Y' := 4507550) (i := 4) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inl (block2 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 1048609) (Y := 4507550) (X' := 27998272) (Y' := 4507550) (i := 2) (j := 6)
          (by decide +kernel) (by decide +kernel) (Or.inr (block9 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 33) (Y := 4507550) (X' := 29046848) (Y' := 4507550) (i := 2) (j := 6)
          (by decide +kernel) (by decide +kernel) (Or.inr (block10 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046848) (Y := 4507550) (X' := 33) (Y' := 4507550) (i := 6) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block10 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 27998272) (Y := 4507550) (X' := 1048609) (Y' := 4507550) (i := 6) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block9 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 735232) (Y := 4507550) (X' := 28311649) (Y' := 4507550) (i := 4) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block2 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 14336) (Y := 4507550) (X' := 29032545) (Y' := 4507550) (i := 2) (j := 6)
          (by decide +kernel) (by decide +kernel) (Or.inr (block8 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 12288) (Y := 4507550) (X' := 29034593) (Y' := 4507550) (i := 2) (j := 6)
          (by decide +kernel) (by decide +kernel) (Or.inr (block6 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 720896) (Y := 4507550) (X' := 28325985) (Y' := 4507550) (i := 2) (j := 6)
          (by decide +kernel) (by decide +kernel) (Or.inr (block4 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 655360) (Y := 4507550) (X' := 28391521) (Y' := 4507550) (i := 2) (j := 6)
          (by decide +kernel) (by decide +kernel) (Or.inr (block1 d)))
    · simp only [tryCuts, ite_true, block19Cutstrue]
      apply List.any_eq_false.mpr
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 294912) (X' := 29046881) (Y' := 4212638) (i := 2) (j := 6)
          (by decide +kernel) (by decide +kernel) (Or.inr (block14 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 33792) (X' := 29046881) (Y' := 4473758) (i := 2) (j := 6)
          (by decide +kernel) (by decide +kernel) (Or.inr (block15 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 17408) (X' := 29046881) (Y' := 4490142) (i := 2) (j := 6)
          (by decide +kernel) (by decide +kernel) (Or.inr (block18 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 312320) (X' := 29046881) (Y' := 4195230) (i := 4) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inr (block13 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 4195230) (X' := 29046881) (Y' := 312320) (i := 4) (j := 4)
          (by decide +kernel) (by decide +kernel) (Or.inl (block13 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 4490142) (X' := 29046881) (Y' := 17408) (i := 6) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block18 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 4473758) (X' := 29046881) (Y' := 33792) (i := 6) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block15 d)))
      · exact Bool.eq_false_iff.mp (tryPair_no (sub := feasible d)
          (X := 29046881) (Y := 4212638) (X' := 29046881) (Y' := 294912) (i := 6) (j := 2)
          (by decide +kernel) (by decide +kernel) (Or.inl (block14 d)))

lemma excluded : feasible 8 8 29046881 4507550 = false := block19 8

lemma impossible (excluded : feasible 8 8 29046881 4507550 = false)
    (gs : List Gate) (hlen : gs.length ≤ 7)
    (h : target ∈ gs.foldl step inputs) : False := by
  obtain ⟨_, _, _, _, _, hf⟩ := exactTree Form formLeaf formJoin gs hlen h
  have he := hf 8 29046881 4507550 (by decide) targetFit
  exact (by decide : (false : Bool) ≠ true) (excluded.symm.trans he)
end PEqualNP.Outside.L_meta_61437

theorem PEqualNP.Outside.L_meta_61437 :
    ¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
      gs.length ≤ 7 ∧
      {p : Fin 5 × Fin 5 | Nat.testBit 29046881 (5 * p.1.val + p.2.val) = true} ∈
        gs.foldl
          (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
            A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
          {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}) := by
  rintro ⟨gs, hlen, h⟩
  exact PEqualNP.Outside.L_meta_61437.impossible PEqualNP.Outside.L_meta_61437.excluded gs hlen h

