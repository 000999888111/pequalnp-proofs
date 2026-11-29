import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1863_aux
open Finset
open Classical

def nx (N : ℕ) : Equiv.Perm (Fin N) := finRotate N

theorem rot_val (N : ℕ) (x : Fin N) : ((nx N) x).val = (x.val + 1) % N := by
  rcases N with _ | N
  · exact x.elim0
  · rw [nx, coe_finRotate]
    split_ifs with hx
    · subst hx; simp
    · have h1 : x.val ≠ N := fun h => hx (Fin.ext h)
      have h2 := x.isLt
      rw [Nat.mod_eq_of_lt (by omega)]

theorem nx_cases {m : ℕ} (i : Fin m) :
    (i.val + 1 < m ∧ (nx m i).val = i.val + 1) ∨
    (i.val + 1 = m ∧ (nx m i).val = 0) := by
  have := i.isLt
  rw [rot_val]
  by_cases h : i.val + 1 < m
  · left; exact ⟨h, Nat.mod_eq_of_lt h⟩
  · right; have h' : i.val + 1 = m := by omega
    exact ⟨h', by rw [h', Nat.mod_self]⟩

theorem pv_cases {m : ℕ} (i : Fin m) :
    (0 < i.val ∧ ((nx m).symm i).val + 1 = i.val) ∨
    (i.val = 0 ∧ ((nx m).symm i).val + 1 = m) := by
  have h := nx_cases ((nx m).symm i)
  rw [Equiv.apply_symm_apply] at h
  omega

def B {m : ℕ} (I : Finset (Fin m)) : Finset (Fin m) :=
  univ.filter (fun i => ¬ (((nx m).symm i ∈ I) ↔ (i ∈ I)))

def X {m : ℕ} (A : Finset (Fin m)) : Finset (Fin m) :=
  univ.filter (fun i => ¬ ((i ∈ A) ↔ (nx m i ∈ A)))

theorem card_xor {α : Type*} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    (univ.filter (fun a => ¬ (p a ↔ q a))).card + 2 * (univ.filter (fun a => p a ∧ q a)).card
      = (univ.filter p).card + (univ.filter q).card := by
  simp only [card_filter]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro a _
  by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]

theorem par {m : ℕ} (I A : Finset (Fin m)) : (A ∩ B I).card % 2 = (I ∩ X A).card % 2 := by
  rw [← ZMod.natCast_eq_natCast_iff']
  have h1 : A ∩ B I = univ.filter (fun i => i ∈ A ∧ ¬ (((nx m).symm i ∈ I) ↔ (i ∈ I))) := by
    ext i; simp [B]
  have h2 : I ∩ X A = univ.filter (fun i => i ∈ I ∧ ¬ ((i ∈ A) ↔ (nx m i ∈ A))) := by
    ext i; simp [X]
  rw [h1, h2, card_filter, card_filter]
  push_cast
  have hL : (∑ x, if x ∈ A ∧ ¬((nx m).symm x ∈ I ↔ x ∈ I) then (1 : ZMod 2) else 0) =
      ∑ x, ((if x ∈ A then 1 else 0) * (if (nx m).symm x ∈ I then 1 else 0) +
        (if x ∈ A then 1 else 0) * (if x ∈ I then 1 else 0)) := by
    apply sum_congr rfl; intro x _
    by_cases ha : x ∈ A <;> by_cases hb : (nx m).symm x ∈ I <;> by_cases hc : x ∈ I <;>
      simp [ha, hb, hc] <;> decide
  have hR : (∑ x, if x ∈ I ∧ ¬(x ∈ A ↔ (nx m) x ∈ A) then (1 : ZMod 2) else 0) =
      ∑ x, ((if x ∈ I then 1 else 0) * (if x ∈ A then 1 else 0) +
        (if x ∈ I then 1 else 0) * (if (nx m) x ∈ A then 1 else 0)) := by
    apply sum_congr rfl; intro x _
    by_cases ha : x ∈ I <;> by_cases hb : x ∈ A <;> by_cases hc : (nx m) x ∈ A <;>
      simp [ha, hb, hc] <;> decide
  rw [hL, hR, sum_add_distrib, sum_add_distrib]
  have re : ∑ i : Fin m, ((if i ∈ A then 1 else 0 : ZMod 2) *
      (if (nx m).symm i ∈ I then 1 else 0)) =
      ∑ i : Fin m, ((if i ∈ I then 1 else 0 : ZMod 2) * (if nx m i ∈ A then 1 else 0)) := by
    rw [← Equiv.sum_comp (nx m)]; simp [mul_comm]
  rw [re]
  have : ∀ i : Fin m, ((if i ∈ A then 1 else 0 : ZMod 2) * (if i ∈ I then 1 else 0)) =
      (if i ∈ I then 1 else 0) * (if i ∈ A then 1 else 0) := fun i => mul_comm _ _
  simp only [this]; ring

theorem runs_eq {m : ℕ} (f : Fin m → Prop) [DecidablePred f] :
    (univ.filter (fun i => f i ∧ ¬ f (nx m i))).card =
    (univ.filter (fun i => ¬ f i ∧ f (nx m i))).card := by
  rw [card_filter, card_filter]
  have e1 : ∑ i : Fin m, (if f i then 1 else 0 : ℕ) = ∑ i, ((if f i ∧ f (nx m i) then 1 else 0 : ℕ)
      + (if f i ∧ ¬ f (nx m i) then 1 else 0)) := by
    apply sum_congr rfl; intro i _
    by_cases a : f i <;> by_cases b : f (nx m i) <;> simp [a, b]
  have e2 : ∑ i : Fin m, (if f (nx m i) then 1 else 0 : ℕ) =
      ∑ i, ((if f i ∧ f (nx m i) then 1 else 0 : ℕ)
      + (if ¬ f i ∧ f (nx m i) then 1 else 0)) := by
    apply sum_congr rfl; intro i _
    by_cases a : f i <;> by_cases b : f (nx m i) <;> simp [a, b]
  have e3 : ∑ i : Fin m, (if f (nx m i) then 1 else 0 : ℕ) =
      ∑ i : Fin m, (if f i then 1 else 0 : ℕ) :=
    Equiv.sum_comp (nx m) (fun i => if f i then 1 else 0)
  rw [sum_add_distrib] at e1 e2
  omega

theorem X_even {m : ℕ} (A : Finset (Fin m)) : (X A).card % 2 = 0 := by
  have h : (univ.filter (fun i => i ∈ A ∧ ¬ (nx m i ∈ A))).card = (univ.filter (fun i => ¬ i ∈ A ∧ (nx m i ∈ A))).card := runs_eq (fun i => i ∈ A)
  have : (X A).card = (univ.filter (fun i => i ∈ A ∧ ¬ (nx m i ∈ A))).card +
      (univ.filter (fun i => ¬ i ∈ A ∧ (nx m i ∈ A))).card := by
    rw [X, card_filter, card_filter, card_filter, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    by_cases a : i ∈ A <;> by_cases b : nx m i ∈ A <;> simp [a, b]
  omega

theorem X_ne {m : ℕ} (A : Finset (Fin m)) (hA : A.Nonempty) (hA' : A ≠ univ) :
    (X A).Nonempty := by
  by_contra hX
  rw [Finset.not_nonempty_iff_eq_empty] at hX
  have hc : ∀ i, i ∈ A ↔ nx m i ∈ A := by
    intro i; by_contra hi
    have : i ∈ X A := by simp [X, hi]
    rw [hX] at this; simp at this
  obtain ⟨a, ha⟩ := hA
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have key : ∀ t (ht : t < m), (⟨t, ht⟩ : Fin m) ∈ A ↔ (⟨0, hm⟩ : Fin m) ∈ A := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [← ih (by omega), hc ⟨t, by omega⟩]
      have : nx m ⟨t, by omega⟩ = ⟨t+1, ht⟩ := by
        apply Fin.ext; rw [rot_val]; exact Nat.mod_eq_of_lt ht
      rw [this]
  have h0 : (⟨0, hm⟩ : Fin m) ∈ A := (key a.val a.isLt).mp ha
  apply hA'
  ext i; simp only [mem_univ, iff_true]
  exact (key i.val i.isLt).mpr h0

section gaps
variable {n m : ℕ}

def inGap' (pos : Fin m → Fin n) (i : Fin m) (x : Fin n) : Prop :=
  if pos i < pos (nx m i) then pos i < x ∧ x ≤ pos (nx m i) else pos i < x ∨ x ≤ pos (nx m i)

theorem ig_iff (pos : Fin m → Fin n) (hpos : StrictMono pos) (i : Fin m) (x : Fin n) :
    inGap' pos i x ↔ (i.val + 1 < m ∧ (pos i).val < x.val ∧ x.val ≤ (pos (nx m i)).val) ∨
      (i.val + 1 = m ∧ ((pos i).val < x.val ∨ x.val ≤ (pos (nx m i)).val)) := by
  unfold inGap'
  rcases nx_cases i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hlt : pos i < pos (nx m i) := hpos (by rw [Fin.lt_def, h2]; omega)
    rw [if_pos hlt]; simp only [Fin.lt_def, Fin.le_iff_val_le_val]
    constructor
    · intro h; left; exact ⟨h1, h⟩
    · intro h; omega
  · have hle : ¬ pos i < pos (nx m i) :=
      not_lt.mpr (hpos.monotone (by rw [Fin.le_iff_val_le_val, h2]; omega))
    rw [if_neg hle]; simp only [Fin.lt_def, Fin.le_iff_val_le_val]
    constructor
    · intro h; right; exact ⟨h1, h⟩
    · intro h; omega

def gapOf (pos : Fin m → Fin n) (hm : 0 < m) (x : Fin n) : Fin m :=
  if h : (univ.filter (fun i => pos i < x)).Nonempty then (univ.filter (fun i => pos i < x)).max' h
  else ⟨m - 1, by omega⟩

theorem gap_exist (pos : Fin m → Fin n) (hpos : StrictMono pos) (hm : 0 < m) (x : Fin n) :
    inGap' pos (gapOf pos hm x) x := by
  unfold gapOf
  split_ifs with hne
  · have hg : pos ((univ.filter (fun i => pos i < x)).max' hne) < x := by
      have := max'_mem _ hne; simpa using this
    have hmax : ∀ i, pos i < x → i ≤ (univ.filter (fun i => pos i < x)).max' hne :=
      fun i hi => le_max' _ i (by simpa using hi)
    generalize (univ.filter (fun i => pos i < x)).max' hne = g at hg hmax
    rw [ig_iff pos hpos]
    rw [Fin.lt_def] at hg
    rcases nx_cases g with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · left; refine ⟨a1, hg, ?_⟩
      by_contra hc; push_neg at hc
      have := hmax (nx m g) (Fin.lt_def.mpr hc)
      rw [Fin.le_iff_val_le_val] at this; omega
    · right; exact ⟨a1, Or.inl hg⟩
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    rw [ig_iff pos hpos]
    right
    refine ⟨by simp; omega, Or.inr ?_⟩
    have := hne (mem_univ (nx m ⟨m-1, by omega⟩))
    rw [not_lt, Fin.le_iff_val_le_val] at this; exact this

theorem gap_unique (pos : Fin m → Fin n) (hpos : StrictMono pos) (i j : Fin m) (x : Fin n)
    (hi : inGap' pos i x) (hj : inGap' pos j x) : i = j := by
  have mono : ∀ a b : Fin m, a.val ≤ b.val → (pos a).val ≤ (pos b).val :=
    fun a b h => hpos.monotone (Fin.le_iff_val_le_val.mpr h)
  have key : ∀ a b : Fin m, a.val < b.val → inGap' pos a x → inGap' pos b x → False := by
    intro a b hab ha hb
    rw [ig_iff pos hpos] at ha hb
    have hb' := b.isLt
    rcases nx_cases a with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have m1 := mono (nx m a) b (by omega)
      rcases nx_cases b with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · omega
      · have m2 := mono (nx m b) a (by omega)
        omega
    · omega
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (key i j h hi hj).elim
  · exact Fin.ext h
  · exact (key j i h hj hi).elim

theorem gap_iff (pos : Fin m → Fin n) (hpos : StrictMono pos) (hm : 0 < m) (i : Fin m) (x : Fin n) :
    gapOf pos hm x = i ↔ inGap' pos i x := by
  constructor
  · rintro rfl; exact gap_exist pos hpos hm x
  · intro h; exact gap_unique pos hpos _ _ x (gap_exist pos hpos hm x) h

theorem gap_after (pos : Fin m → Fin n) (hpos : StrictMono pos) (hm : 0 < m) (i : Fin m) :
    gapOf pos hm (nx n (pos i)) = i := by
  rw [gap_iff pos hpos, ig_iff pos hpos]
  have hv := rot_val n (pos i)
  have hb := (pos (nx m i)).isLt
  rcases nx_cases i with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · have := hpos (show i < nx m i from by rw [Fin.lt_def]; omega)
    rw [Fin.lt_def] at this
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    left; omega
  · right; refine ⟨a1, ?_⟩
    have hb2 := (pos i).isLt
    by_cases h : (pos i).val + 1 < n
    · rw [Nat.mod_eq_of_lt h] at hv; left; omega
    · have : (pos i).val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; right; omega

theorem gap_at (pos : Fin m → Fin n) (hpos : StrictMono pos) (hm : 0 < m) (i : Fin m) :
    gapOf pos hm (pos i) = (nx m).symm i := by
  rw [gap_iff pos hpos, ig_iff pos hpos, Equiv.apply_symm_apply]
  have h := nx_cases ((nx m).symm i)
  rw [Equiv.apply_symm_apply] at h
  rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · have := hpos (show (nx m).symm i < i from by rw [Fin.lt_def]; omega)
    rw [Fin.lt_def] at this
    left; omega
  · right; omega

theorem gap_step (pos : Fin m → Fin n) (hpos : StrictMono pos) (hm : 0 < m) (x : Fin n)
    (hx : ∀ i, pos i ≠ x) : gapOf pos hm (nx n x) = gapOf pos hm x := by
  have hg := gap_exist pos hpos hm x
  generalize gapOf pos hm x = g at hg
  rw [gap_iff pos hpos]
  rw [ig_iff pos hpos] at hg ⊢
  have hv := rot_val n x
  have hb := (pos (nx m g)).isLt
  have hxb := x.isLt
  have hne : (pos (nx m g)).val ≠ x.val := fun h => hx _ (Fin.ext h)
  rcases hg with ⟨a1, a2, a3⟩ | ⟨a1, a2 | a2⟩
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; left; omega
  · by_cases h : x.val + 1 < n
    · rw [Nat.mod_eq_of_lt h] at hv; right; omega
    · have : x.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; right; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; right; omega

def D (P : Finset (Fin n)) : Finset (Fin n) := univ.filter (fun x => ¬ (x ∈ P ↔ nx n x ∈ P))

def PI (pos : Fin m → Fin n) (hm : 0 < m) (I : Finset (Fin m)) : Finset (Fin n) :=
  univ.filter (fun x => gapOf pos hm x ∈ I)

theorem map_filter_eq (U P : Finset (Fin n)) :
    (U.filter (fun y => nx n y ∈ P)).map (nx n).toEmbedding = U.map (nx n).toEmbedding ∩ P := by
  ext b; simp [Finset.mem_map_equiv]

theorem par_shift (U P : Finset (Fin n)) :
    (U ∩ D P).card % 2 = ((U ∩ P).card + (U.map (nx n).toEmbedding ∩ P).card) % 2 := by
  rw [← map_filter_eq, card_map]
  have h := card_xor (fun x => x ∈ U ∧ x ∈ P) (fun x => x ∈ U ∧ nx n x ∈ P)
  have e1 : U ∩ D P = univ.filter (fun x => ¬ ((x ∈ U ∧ x ∈ P) ↔ (x ∈ U ∧ nx n x ∈ P))) := by
    ext x; simp only [D, mem_inter, mem_filter, mem_univ, true_and]; tauto
  have e2 : U ∩ P = univ.filter (fun x => x ∈ U ∧ x ∈ P) := by ext x; simp
  have e3 : U.filter (fun y => nx n y ∈ P) = univ.filter (fun x => x ∈ U ∧ nx n x ∈ P) := by
    ext x; simp
  rw [e1, e2, e3]; omega

theorem card_D (P : Finset (Fin n)) : (D P).card = 2 * (P \ P.map (nx n).toEmbedding).card := by
  have h : (univ.filter (fun i => i ∈ P ∧ ¬ (nx n i ∈ P))).card =
      (univ.filter (fun i => ¬ i ∈ P ∧ (nx n i ∈ P))).card := runs_eq (fun i => i ∈ P)
  have e1 : (D P).card = (univ.filter (fun i => i ∈ P ∧ ¬ (nx n i ∈ P))).card +
      (univ.filter (fun i => ¬ i ∈ P ∧ (nx n i ∈ P))).card := by
    rw [D, card_filter, card_filter, card_filter, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    by_cases a : i ∈ P <;> by_cases b : nx n i ∈ P <;> simp [a, b]
  have e2 : (univ.filter (fun i => ¬ i ∈ P ∧ (nx n i ∈ P))).map (nx n).toEmbedding =
      P \ P.map (nx n).toEmbedding := by
    ext b; simp [Finset.mem_map_equiv]; tauto
  rw [← e2, card_map]; omega

theorem DPI (pos : Fin m → Fin n) (hpos : StrictMono pos) (hm : 0 < m) (I : Finset (Fin m))
    (U : Finset (Fin n)) :
    U ∩ D (PI pos hm I) = ((univ.filter (fun i => pos i ∈ U)) ∩ B I).map ⟨pos, hpos.injective⟩ := by
  ext x
  simp only [mem_inter, D, PI, mem_filter, mem_univ, true_and, mem_map, B,
    Function.Embedding.coeFn_mk]
  by_cases hx : ∃ i, pos i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [gap_at pos hpos hm, gap_after pos hpos hm]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨i, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨a, ⟨h1, h2⟩, ha⟩
      have := hpos.injective ha; subst this; exact ⟨h1, h2⟩
  · push_neg at hx
    rw [gap_step pos hpos hm x hx]
    constructor
    · rintro ⟨_, h2⟩; exact absurd Iff.rfl h2
    · rintro ⟨a, _, ha⟩; exact absurd ha (hx a)

theorem chain (pos : Fin m → Fin n) (hpos : StrictMono pos) (hm : 0 < m) (I : Finset (Fin m))
    (U : Finset (Fin n)) :
    ((U ∩ PI pos hm I).card % 2 ≠ (U.map (nx n).toEmbedding ∩ PI pos hm I).card % 2) ↔
    (I ∩ X (univ.filter (fun i => pos i ∈ U))).card % 2 = 1 := by
  have h1 := par_shift U (PI pos hm I)
  rw [DPI pos hpos hm, card_map, par] at h1
  omega

theorem walk (pos : Fin m → Fin n) (hpos : StrictMono pos) (hm : 2 ≤ m) (Q : Fin n → Prop)
    (hQ : ∀ x, (∀ i, pos i ≠ x) → (Q x ↔ Q (nx n x))) (x : Fin n) :
    Q x ↔ Q (nx n (pos (gapOf pos (by omega) x))) := by
  have hm0 : 0 < m := by omega
  let F : Fin n → Prop := fun x => Q x ↔ Q (nx n (pos (gapOf pos hm0 x)))
  have step : ∀ y, (∀ i, pos i ≠ y) → F y → F (nx n y) := by
    intro y hy hF
    show Q (nx n y) ↔ Q (nx n (pos (gapOf pos hm0 (nx n y))))
    rw [gap_step pos hpos hm0 y hy, ← hQ y hy]; exact hF
  have base : ∀ i, F (nx n (pos i)) := by
    intro i; show _ ↔ _; rw [gap_after pos hpos hm0]
  let z0 : Fin m := ⟨0, hm0⟩
  let z1 : Fin m := ⟨1, by omega⟩
  have h01 : (pos z0).val < (pos z1).val := hpos (show z0 < z1 from by
    rw [Fin.lt_def]; simp [z0, z1])
  have hnb := (pos z1).isLt

  have succ : ∀ t (ht : t + 1 < n), nx n ⟨t, by omega⟩ = ⟨t+1, ht⟩ := by
    intro t ht; apply Fin.ext; rw [rot_val]; exact Nat.mod_eq_of_lt ht
  have ph1 : ∀ t, ∀ y : Fin n, y.val = t → (pos z0).val < t → F y := by
    intro t
    induction t with
    | zero => intro y _ h; omega
    | succ t ih =>
      intro y hy ht
      have hyn := y.isLt
      have hyeq : y = nx n ⟨t, by omega⟩ := by rw [succ t (by omega)]; exact Fin.ext hy
      by_cases hm' : ∃ i, pos i = ⟨t, by omega⟩
      · obtain ⟨i, hi⟩ := hm'; rw [hyeq, ← hi]; exact base i
      · push_neg at hm'
        have : (pos z0).val ≠ t := fun h => hm' z0 (Fin.ext h)
        rw [hyeq]; exact step _ hm' (ih _ rfl (by omega))
  have hn : 0 < n := by omega
  have ph2 : F ⟨0, hn⟩ := by
    have hyeq : (⟨0, hn⟩ : Fin n) = nx n ⟨n - 1, by omega⟩ := by
      apply Fin.ext; rw [rot_val]; simp only
      rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    by_cases hm' : ∃ i, pos i = ⟨n - 1, by omega⟩
    · obtain ⟨i, hi⟩ := hm'; rw [hyeq, ← hi]; exact base i
    · push_neg at hm'
      have : (pos z0).val ≠ n - 1 := fun h => hm' z0 (Fin.ext h)
      rw [hyeq]; exact step _ hm' (ph1 (n-1) _ rfl (by omega))
  have ph3 : ∀ t, ∀ y : Fin n, y.val = t → t ≤ (pos z0).val → F y := by
    intro t
    induction t with
    | zero => intro y hy _; have : y = ⟨0, hn⟩ := Fin.ext hy
              rw [this]; exact ph2
    | succ t ih =>
      intro y hy ht
      have hyn := y.isLt
      have hyeq : y = nx n ⟨t, by omega⟩ := by rw [succ t (by omega)]; exact Fin.ext hy
      by_cases hm' : ∃ i, pos i = ⟨t, by omega⟩
      · obtain ⟨i, hi⟩ := hm'; rw [hyeq, ← hi]; exact base i
      · push_neg at hm'
        rw [hyeq]; exact step _ hm' (ih _ rfl (by omega))
  by_cases hx : (pos z0).val < x.val
  · exact ph1 _ x rfl hx
  · exact ph3 _ x rfl (by omega)

end gaps

section comb
variable {m : ℕ}

theorem nx_ne (hm : 2 ≤ m) (i : Fin m) : nx m i ≠ i := by
  intro h; have := congrArg Fin.val h; rcases nx_cases i with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

theorem sel (hm : 2 ≤ m) (c : Fin m → ℕ) (π : ℕ) (e : Fin m) (he : c e = π) (t : ℕ)
    (hR : t + 1 ≤ (univ.filter (fun i => c i = π ∧ c (nx m i) ≠ π)).card) :
    ∃ S : Finset (Fin m), e ∉ S ∧ S.card = t ∧ (∀ i ∈ S, c i = π) ∧
      (∀ i ∈ insert e S, ∀ j ∈ insert e S, j ≠ nx m i) := by
  set R := univ.filter (fun i => c i = π ∧ c (nx m i) ≠ π) with hRdef
  set T := (R.erase e).erase (nx m e) with hT
  have hTc : t ≤ T.card := by
    by_cases heR : e ∈ R
    · have h1 : nx m e ∉ R.erase e := by
        intro h; have h' := (mem_erase.mp h).2
        rw [hRdef, mem_filter] at heR h'
        exact heR.2.2 h'.2.1
      rw [hT, erase_eq_of_notMem h1, card_erase_of_mem heR]; omega
    · rw [hT, erase_eq_of_notMem heR]
      have := pred_card_le_card_erase (s := R) (a := nx m e)
      omega
  obtain ⟨S, hST, hS⟩ := exists_subset_card_eq hTc
  have hSR : ∀ i ∈ S, i ∈ R ∧ i ≠ e ∧ i ≠ nx m e := by
    intro i hi; have := hST hi
    simp only [hT, mem_erase] at this
    exact ⟨this.2.2, this.2.1, this.1⟩
  refine ⟨S, fun h => (hSR e h).2.1 rfl, hS, fun i hi => ?_, ?_⟩
  · have := (hSR i hi).1; rw [hRdef, mem_filter] at this; exact this.2.1
  · intro i hi j hj hji
    have cj : c j = π := by
      rcases mem_insert.mp hj with rfl | hj
      · exact he
      · have := (hSR j hj).1; rw [hRdef, mem_filter] at this; exact this.2.1
    rcases mem_insert.mp hi with rfl | hi
    · rcases mem_insert.mp hj with rfl | hj
      · exact nx_ne hm _ hji.symm
      · exact (hSR j hj).2.2 hji
    · have := (hSR i hi).1; rw [hRdef, mem_filter] at this
      rw [hji] at cj
      exact this.2.2 cj

theorem nec_comb (k h : ℕ) (hm : 2 ≤ m) (I : Fin h → Finset (Fin m))
    (hB : ∀ j, (B (I j)).card ≤ 2)
    (hconn : ∀ A : Finset (Fin m), A.Nonempty → A ≠ univ →
      2*k+1 ≤ (univ.filter (fun j => (I j ∩ X A).card % 2 = 1)).card) :
    (2*k+1)*m ≤ 2*h ∧ ∃ (e : Fin m) (p : ℕ) (S : Finset (Fin m)), p ≤ k ∧ e ∉ S ∧
      S.card = (k+1)*m-1-h ∧ (∀ i ∈ insert e S, ∀ j ∈ insert e S, j ≠ nx m i) ∧
      ∀ i, (if i = e then p else 2*k+1-p+(if i ∈ S then 1 else 0)) ≤
        (univ.filter (fun j => i ∈ I j)).card := by
  set L : Fin m → ℕ := fun i => (univ.filter (fun j => i ∈ I j)).card with hL
  set deg : Fin m → ℕ := fun i => (univ.filter (fun j => i ∈ B (I j))).card with hdeg
  have hdeg_ge : ∀ i, 2*k+1 ≤ deg i := by
    intro i
    have hne : ({i} : Finset (Fin m)) ≠ univ := by
      intro h; have := congrArg Finset.card h
      rw [card_singleton, card_univ, Fintype.card_fin] at this; omega
    have := hconn {i} (singleton_nonempty i) hne
    convert this using 2
    ext j; simp only [mem_filter, mem_univ, true_and]
    rw [← par]
    by_cases hi : i ∈ B (I j)
    · rw [singleton_inter_of_mem hi]; simp [hi]
    · rw [singleton_inter_of_notMem hi]; simp [hi]
  have hsum : ∑ i, deg i ≤ 2*h := by
    have : ∑ i, deg i = ∑ j, (B (I j)).card := by
      simp only [hdeg, card_filter]
      rw [sum_comm]
      apply sum_congr rfl; intro j _
      rw [← card_filter]; congr 1; ext; simp
    rw [this]
    calc ∑ j, (B (I j)).card ≤ ∑ _j : Fin h, 2 := sum_le_sum (fun j _ => hB j)
      _ = 2*h := by simp [mul_comm]
  have hpar : ∀ i, deg i % 2 = (L ((nx m).symm i) + L i) % 2 := by
    intro i
    have := card_xor (fun j => (nx m).symm i ∈ I j) (fun j => i ∈ I j)
    have e : deg i = (univ.filter (fun j => ¬ ((nx m).symm i ∈ I j ↔ i ∈ I j))).card := by
      simp only [hdeg, B, mem_filter, mem_univ, true_and]
    rw [e]; simp only [hL]; omega
  have hA : (2*k+1)*m ≤ 2*h := by
    have : ∑ _i : Fin m, (2*k+1) ≤ ∑ i, deg i := sum_le_sum (fun i _ => hdeg_ge i)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    linarith
  have hN1 : ∀ a b : Fin m, a ≠ b → 2*k+1 ≤ L a + L b := by
    have key : ∀ a b : Fin m, a.val < b.val → 2*k+1 ≤ L a + L b := by
      intro a b hab
      set A := univ.filter (fun i : Fin m => a.val < i.val ∧ i.val ≤ b.val) with hAdef
      have hAne : A.Nonempty := ⟨b, by simp only [hAdef, mem_filter, mem_univ, true_and]; omega⟩
      have hAu : A ≠ univ := by
        intro h; have : a ∈ A := h ▸ mem_univ a; simp [hAdef] at this
      have hX : X A = {a, b} := by
        ext i
        simp only [X, hAdef, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        have hb := b.isLt
        rcases nx_cases i with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]; constructor
          · intro h; by_contra hc; push_neg at hc
            have : i.val ≠ a.val := fun h' => hc.1 (Fin.ext h')
            have : i.val ≠ b.val := fun h' => hc.2 (Fin.ext h')
            apply h; constructor
            · intro h3; omega
            · intro h3; omega
          · rintro (rfl | rfl)
            · intro h'; have := h'.mpr ⟨by omega, by omega⟩; omega
            · intro h'; have := h'.mp ⟨hab, le_refl _⟩; omega
        · rw [h2]; constructor
          · intro h; right; apply Fin.ext
            by_contra hc; apply h; constructor
            · intro h3; omega
            · intro h3; omega
          · rintro (rfl | rfl)
            · omega
            · intro h'; have := h'.mp ⟨hab, le_refl _⟩; omega
      have := hconn A hAne hAu
      rw [hX] at this
      refine le_trans this (le_trans (card_le_card ?_) (card_union_le _ _))
      intro j; simp only [mem_filter, mem_univ, true_and, mem_union]
      intro hj; by_contra hc; push_neg at hc
      have : I j ∩ {a, b} = ∅ := by
        ext i; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨hi, rfl | rfl⟩
        · exact hc.1 hi
        · exact hc.2 hi
      rw [this] at hj; simp at hj
    intro a b hab
    rcases lt_or_gt_of_ne (fun h : a.val = b.val => hab (Fin.ext h)) with h | h
    · exact key a b h
    · have := key b a h; omega
  set c : Fin m → ℕ := fun i => L i % 2 with hc
  have hO : (2*k+1)*m + (univ.filter (fun i => c ((nx m).symm i) = c i)).card ≤ 2*h := by
    have : ∀ i, 2*k+1 + (if c ((nx m).symm i) = c i then 1 else 0) ≤ deg i := by
      intro i; have h1 := hdeg_ge i; have h2 := hpar i
      split_ifs with hh
      · simp only [hc] at hh; omega
      · omega
    have := sum_le_sum (fun i (_ : i ∈ univ) => this i)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← card_filter] at this
    linarith
  have hR : ∀ π, π < 2 → 2 * (univ.filter (fun i => c i = π ∧ c (nx m i) ≠ π)).card =
      (univ.filter (fun i => ¬ (c ((nx m).symm i) = c i))).card := by
    intro π hπ
    have r1 : (univ.filter (fun i => ¬ (c ((nx m).symm i) = c i))).card =
        (univ.filter (fun i => ¬ (c i = c (nx m i)))).card := by
      rw [card_filter, card_filter, ← Equiv.sum_comp (nx m)]
      simp only [Equiv.symm_apply_apply]
    have r2 : (univ.filter (fun i => ¬ (c i = c (nx m i)))).card =
        (univ.filter (fun i => c i = π ∧ ¬ c (nx m i) = π)).card +
        (univ.filter (fun i => ¬ c i = π ∧ c (nx m i) = π)).card := by
      rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
      apply sum_congr rfl; intro i _
      have h1 : c i < 2 := Nat.mod_lt _ (by norm_num)
      have h2 : c (nx m i) < 2 := Nat.mod_lt _ (by norm_num)
      split_ifs <;> omega
    have r3 : (univ.filter (fun i => c i = π ∧ ¬ c (nx m i) = π)).card =
        (univ.filter (fun i => ¬ c i = π ∧ c (nx m i) = π)).card := runs_eq (fun i => c i = π)
    rw [r1, r2, ← r3]; ring
  refine ⟨hA, ?_⟩
  have hOc := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
    (fun i => c ((nx m).symm i) = c i)
  rw [card_univ, Fintype.card_fin] at hOc
  have hbig : ∀ π, π < 2 → 1 ≤ (k+1)*m-1-h →
      (k+1)*m-1-h + 1 ≤ (univ.filter (fun i => c i = π ∧ c (nx m i) ≠ π)).card := by
    intro π hπ hq
    have := hR π hπ
    have e1 : (2*k+1)*m = 2*(k*m) + m := by ring
    have e2 : (k+1)*m = k*m + m := by ring
    rw [e1] at hO; rw [e2] at hq ⊢
    omega
  by_cases hcase : ∃ e, L e ≤ k
  · obtain ⟨e, he⟩ := hcase
    by_cases hq : (k+1)*m-1-h = 0
    · refine ⟨e, L e, ∅, he, notMem_empty _, by simp [hq], ?_, ?_⟩
      · intro i hi j hj; simp at hi hj; subst hi; subst hj; exact (nx_ne hm _).symm
      · intro i; change _ ≤ L i
        by_cases hie : i = e
        · rw [if_pos hie, hie]
        · rw [if_neg hie, if_neg (notMem_empty i)]
          have := hN1 e i (Ne.symm hie); omega
    · obtain ⟨S, heS, hS, hSc, hind⟩ := sel hm c (L e % 2) e rfl ((k+1)*m-1-h)
        (hbig _ (Nat.mod_lt _ (by norm_num)) (by omega))
      refine ⟨e, L e, S, he, heS, hS, hind, ?_⟩
      intro i; change _ ≤ L i
      by_cases hie : i = e
      · rw [if_pos hie, hie]
      · rw [if_neg hie]
        have h1 := hN1 e i (Ne.symm hie)
        by_cases hiS : i ∈ S
        · rw [if_pos hiS]; have h2 := hSc i hiS; simp only [hc] at h2; omega
        · rw [if_neg hiS]; omega
  · push_neg at hcase
    by_cases hq : (k+1)*m-1-h = 0
    · refine ⟨⟨0, by omega⟩, k, ∅, le_refl _, notMem_empty _, by simp [hq], ?_, ?_⟩
      · intro i hi j hj; simp at hi hj; subst hi; subst hj; exact (nx_ne hm _).symm
      · intro i; change _ ≤ L i; have := hcase i
        by_cases hie : i = ⟨0, by omega⟩
        · rw [if_pos hie]; omega
        · rw [if_neg hie, if_neg (notMem_empty i)]; omega
    · have hb := hbig (k % 2) (Nat.mod_lt _ (by norm_num)) (by omega)
      obtain ⟨e, he⟩ : (univ.filter (fun i => c i = k % 2 ∧ c (nx m i) ≠ k % 2)).Nonempty := by
        rw [← card_pos]; omega
      have he' : c e = k % 2 := (mem_filter.mp he).2.1
      obtain ⟨S, heS, hS, hSc, hind⟩ := sel hm c (k % 2) e he' ((k+1)*m-1-h) hb
      refine ⟨e, k, S, le_refl _, heS, hS, hind, ?_⟩
      intro i; change _ ≤ L i; have := hcase i
      by_cases hie : i = e
      · rw [if_pos hie]; omega
      · rw [if_neg hie]
        by_cases hiS : i ∈ S
        · rw [if_pos hiS]; have h2 := hSc i hiS; simp only [hc] at h2; omega
        · rw [if_neg hiS]; omega

end comb

section suf
variable {m : ℕ}

theorem pad {E : Type} [Fintype E] (h : ℕ) (hE : Fintype.card E ≤ h) (J : E → Finset (Fin m)) :
    ∃ I : Fin h → Finset (Fin m), (∀ j, I j = ∅ ∨ ∃ ε, I j = J ε) ∧
    ∀ (Q : Finset (Fin m) → Prop) [DecidablePred Q], ¬ Q ∅ →
      (univ.filter (fun j => Q (I j))).card = (univ.filter (fun ε => Q (J ε))).card := by
  obtain ⟨ι⟩ : Nonempty (E ↪ Fin h) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hE)
  refine ⟨fun j => if hj : ∃ ε, ι ε = j then J hj.choose else ∅, ?_, ?_⟩
  · intro j
    by_cases hj : ∃ ε, ι ε = j
    · right; exact ⟨hj.choose, by dsimp only; rw [dif_pos hj]⟩
    · left; dsimp only; rw [dif_neg hj]
  · intro Q _ hQ
    rw [← card_map ι]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hj
      by_cases h' : ∃ ε, ι ε = j
      · refine ⟨h'.choose, ?_, h'.choose_spec⟩
        rw [dif_pos h'] at hj; exact hj
      · rw [dif_neg h'] at hj; exact absurd hj hQ
    · rintro ⟨ε, hε, rfl⟩
      have h' : ∃ ε', ι ε' = ι ε := ⟨ε, rfl⟩
      have : h'.choose = ε := ι.injective h'.choose_spec
      rw [dif_pos h', this]; exact hε

theorem B_le (I : Finset (Fin m)) (l u : Fin m)
    (h1 : ∀ i ∈ I, (nx m).symm i ∉ I → i = l)
    (h2 : ∀ i ∉ I, (nx m).symm i ∈ I → i = nx m u) : (B I).card ≤ 2 := by
  have : B I ⊆ {l, nx m u} := by
    intro i hi
    simp only [B, mem_filter, mem_univ, true_and] at hi
    simp only [mem_insert, mem_singleton]
    by_cases hiI : i ∈ I
    · left; exact h1 i hiI (fun h => hi ⟨fun _ => hiI, fun _ => h⟩)
    · right; refine h2 i hiI ?_
      by_contra h; exact hi ⟨fun h' => absurd h' h, fun h' => absurd h' hiI⟩
  exact le_trans (card_le_card this) card_le_two

theorem B_single (i : Fin m) : (B {i}).card ≤ 2 := by
  apply B_le {i} i i
  · intro x hx _; simpa using hx
  · intro x _ hx
    have : (nx m).symm x = i := by simpa using hx
    rw [← this, Equiv.apply_symm_apply]

theorem B_erase (i : Fin m) : B (univ.erase i) = B {i} := by
  ext x
  simp only [B, mem_filter, mem_univ, true_and, mem_erase, mem_singleton, ne_eq, and_true]
  tauto

def ch (S : Finset (Fin m)) (g : Fin m) : Finset (Fin m) :=
  insert g (S.filter (fun s => s = (nx m).symm g ∨ s = nx m g))

theorem mem_ch (S : Finset (Fin m)) (g x : Fin m) :
    x ∈ ch S g ↔ x = g ∨ (x ∈ S ∧ (x = (nx m).symm g ∨ x = nx m g)) := by
  simp [ch]

theorem B_ch (S : Finset (Fin m)) (g : Fin m) : (B (ch S g)).card ≤ 2 := by
  apply B_le (ch S g) (if (nx m).symm g ∈ S then (nx m).symm g else g)
    (if nx m g ∈ S then nx m g else g)
  · intro i hi hpi
    rw [mem_ch] at hi hpi
    rcases hi with rfl | ⟨hiS, rfl | rfl⟩
    · have : (nx m).symm i ∉ S := fun h => hpi (Or.inr ⟨h, Or.inl rfl⟩)
      rw [if_neg this]
    · rw [if_pos hiS]
    · exact absurd (Or.inl (Equiv.symm_apply_apply _ _)) hpi
  · intro i hi hpi
    rw [mem_ch] at hi hpi
    rcases hpi with h | ⟨hS, h | h⟩
    · have hi' : i = nx m g := by rw [← h, Equiv.apply_symm_apply]
      subst hi'
      have : nx m g ∉ S := fun h' => hi (Or.inr ⟨h', Or.inr rfl⟩)
      rw [if_neg this]
    · have : i = g := (nx m).symm.injective h
      exact absurd (Or.inl this) hi
    · have hi' : i = nx m (nx m g) := by rw [← h, Equiv.apply_symm_apply]
      rw [h] at hS
      rw [if_pos hS, hi']

theorem pv_ne_nx (hm : 2 ≤ m) (e s : Fin m) (hes : e ≠ s) (h1 : e ≠ nx m s) (h2 : s ≠ nx m e) :
    (nx m).symm s ≠ nx m s := by
  intro h
  have h3 : nx m (nx m s) = s := by rw [← h, Equiv.apply_symm_apply]
  have v1 := congrArg Fin.val h3
  have he := e.isLt
  have e2 : (nx m e).val ≠ s.val := fun h' => h2 (Fin.ext h'.symm)
  have e1 : e.val ≠ (nx m s).val := fun h' => h1 (Fin.ext h')
  have e0 : e.val ≠ s.val := fun h' => hes (Fin.ext h')
  rcases nx_cases s with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases nx_cases (nx m s) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases nx_cases e with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> omega

theorem four (hm : 2 ≤ m) (a b e : Fin m) (hab : a ≠ b) (hb : b = nx m (nx m a))
    (ha : a = nx m (nx m b)) (hea : e ≠ a) (heb : e ≠ b) (h1 : e ≠ nx m a) (h2 : a ≠ nx m e) :
    False := by
  have v1 := congrArg Fin.val hb
  have v2 := congrArg Fin.val ha
  have e0 : a.val ≠ b.val := fun h' => hab (Fin.ext h')
  have e1 : e.val ≠ a.val := fun h' => hea (Fin.ext h')
  have e2 : e.val ≠ b.val := fun h' => heb (Fin.ext h')
  have e3 : e.val ≠ (nx m a).val := fun h' => h1 (Fin.ext h')
  have e4 : a.val ≠ (nx m e).val := fun h' => h2 (Fin.ext h')
  have := e.isLt
  rcases nx_cases a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases nx_cases (nx m a) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases nx_cases b with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases nx_cases (nx m b) with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
    rcases nx_cases e with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> omega

theorem cnt_lt (k p : ℕ) : ∑ x ∈ range k, (if x < p then 1 else 0) = min k p := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; split_ifs <;> omega

end suf

section suf2
variable {m : ℕ}

theorem cnt2 (k p : ℕ) : ∑ x ∈ range k, (if x < p then 1 else 2) = min k p + 2 * (k - min k p) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; split_ifs <;> omega

def tr (p : ℕ) (e : Fin m) (t : ℕ) (i : Fin m) : Finset (Fin m) :=
  if t < p ∨ i ≠ e then {i} else univ.erase i

theorem tour_odd (p : ℕ) (e : Fin m) (t : ℕ) (i : Fin m) (Y : Finset (Fin m))
    (hY : Y.card % 2 = 0) : ((tr p e t i ∩ Y).card % 2 = 1) ↔ i ∈ Y := by
  unfold tr
  split_ifs
  · by_cases hi : i ∈ Y
    · rw [singleton_inter_of_mem hi]; simp [hi]
    · rw [singleton_inter_of_notMem hi]; simp [hi]
  · have : univ.erase i ∩ Y = Y.erase i := by ext x; simp
    rw [this]
    by_cases hi : i ∈ Y
    · rw [card_erase_of_mem hi]; have := card_pos.mpr ⟨i, hi⟩
      simp only [hi, iff_true]; omega
    · rw [erase_eq_of_notMem hi]; simp only [hi, iff_false]; omega

theorem tour_load (p : ℕ) (e : Fin m) (t : ℕ) (i : Fin m) :
    (univ.filter (fun i' => i ∈ tr p e t i')).card =
      if t < p then 1 else (if i = e then 0 else 2) := by
  by_cases ht : t < p
  · rw [if_pos ht]
    have : univ.filter (fun i' => i ∈ tr p e t i') = {i} := by
      ext x; simp [tr, ht, eq_comm]
    rw [this, card_singleton]
  · rw [if_neg ht]
    by_cases hie : i = e
    · rw [if_pos hie, card_eq_zero, filter_eq_empty_iff]
      intro x _ hx
      unfold tr at hx
      split_ifs at hx with hc
      · rw [mem_singleton] at hx
        rcases hc with h | h
        · exact ht h
        · exact h (hx ▸ hie)
      · rw [mem_erase] at hx; push_neg at hc; exact hx.1 (hie.trans hc.2.symm)
    · rw [if_neg hie]
      have : univ.filter (fun i' => i ∈ tr p e t i') = {i, e} := by
        ext x; rw [mem_filter]; simp only [mem_univ, true_and, mem_insert, mem_singleton]
        unfold tr
        by_cases hx : x = e
        · subst hx
          rw [if_neg (by push_neg; exact ⟨by omega, rfl⟩), mem_erase]
          simp [hie]
        · rw [if_pos (Or.inr hx), mem_singleton]
          constructor
          · rintro rfl; left; rfl
          · rintro (h | h)
            · exact h.symm
            · exact absurd h hx
      rw [this, card_pair hie]

theorem suf_comb (k h : ℕ) (hm : 2 ≤ m) (hk : 0 < k) (e : Fin m) (p : ℕ) (S : Finset (Fin m))
    (hp : p ≤ k) (heS : e ∉ S) (hS : S.card = (k+1)*m-1-h)
    (hind : ∀ i ∈ insert e S, ∀ j ∈ insert e S, j ≠ nx m i) :
    ∃ I : Fin h → Finset (Fin m), (∀ j, (B (I j)).card ≤ 2) ∧
      (∀ i, (univ.filter (fun j => i ∈ I j)).card =
        (if i = e then p else 2*k+1-p+(if i ∈ S then 1 else 0))) ∧
      ∀ A : Finset (Fin m), A.Nonempty → A ≠ univ →
        2*k+1 ≤ (univ.filter (fun j => (I j ∩ X A).card % 2 = 1)).card := by
  set T := insert e S with hT
  let E := (Fin k × Fin m) ⊕ {g : Fin m // g ∉ T}
  let J : E → Finset (Fin m) := Sum.elim (fun x => tr p e x.1.val x.2) (fun g => ch S g.1)
  have hTc : T.card = S.card + 1 := card_insert_of_notMem heS
  have hcardsub : Fintype.card {g : Fin m // g ∉ T} = m - T.card := by
    rw [Fintype.card_subtype]
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun g => g ∈ T)
    rw [card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter] at this
    omega
  have hTm : T.card ≤ m := by simpa using card_le_univ T
  have hE : Fintype.card E ≤ h := by
    simp only [E, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcardsub]
    have e2 : (k+1)*m = k*m + m := by ring
    rw [e2] at hS; omega
  obtain ⟨I, hI0, hIc⟩ := pad h hE J
  have hcount : ∀ (Q : Finset (Fin m) → Prop) [DecidablePred Q], ¬ Q ∅ →
      (univ.filter (fun j => Q (I j))).card =
      (∑ t : Fin k, (univ.filter (fun i => Q (tr p e t.val i))).card) +
      (univ.filter (fun g => g ∉ T ∧ Q (ch S g))).card := by
    intro Q _ hQ
    rw [hIc Q hQ, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [J, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · apply sum_congr rfl; intro t _; rw [card_filter]; rfl
    · have key : ∀ f : Fin m → ℕ, ∑ a : {g : Fin m // g ∉ T}, f a.1 = ∑ i, if i ∉ T then f i else 0 := by
        intro f
        have h1 : ∑ i ∈ univ.filter (fun g : Fin m => g ∉ T), f i = ∑ a : {g : Fin m // g ∉ T}, f a.1 :=
          sum_subtype (p := fun g : Fin m => g ∉ T) _ (fun x => by simp) f
        rw [← h1, sum_filter]
      rw [card_filter]
      convert key (fun g => if Q (ch S g) then 1 else 0) using 1
      all_goals first
        | rfl
        | (apply sum_congr rfl; intro g _; by_cases hg : g ∉ T <;> simp [hg])
  have hnxT : ∀ s ∈ T, nx m s ∉ T := fun s hs h => hind s hs _ h rfl
  have hpvT : ∀ s ∈ T, (nx m).symm s ∉ T :=
    fun s hs h => hind _ h s hs (by rw [Equiv.apply_symm_apply])
  have hpn : ∀ s ∈ S, (nx m).symm s ≠ nx m s := by
    intro s hs
    apply pv_ne_nx hm e s (fun h => heS (h ▸ hs))
    · exact hind s (mem_insert_of_mem hs) e (mem_insert_self e S)
    · exact hind e (mem_insert_self e S) s (mem_insert_of_mem hs)
  have sep_aux : ∀ a b, a ≠ b → a ∉ T → ∃ g, g ∉ T ∧ ¬ (a ∈ ch S g ↔ b ∈ ch S g) := by
    intro a b hab ha
    have haS : a ∉ S := fun h => ha (mem_insert_of_mem h)
    by_cases hb : b ∈ ch S a
    · rw [mem_ch] at hb
      rcases hb with hb | ⟨hbS, hb | hb⟩
      · exact absurd hb.symm hab
      · have ha' : a = nx m b := by rw [hb, Equiv.apply_symm_apply]
        refine ⟨(nx m).symm b, hpvT b (mem_insert_of_mem hbS), ?_⟩
        rw [mem_ch, mem_ch]
        intro hiff
        have : b = (nx m).symm b ∨ (b ∈ S ∧ (b = (nx m).symm ((nx m).symm b) ∨
            b = nx m ((nx m).symm b))) :=
          Or.inr ⟨hbS, Or.inr (by rw [Equiv.apply_symm_apply])⟩
        rcases hiff.mpr this with h | ⟨h, _⟩
        · exact hpn b hbS (h.symm.trans ha')
        · exact haS h
      · have ha' : a = (nx m).symm b := by rw [hb, Equiv.symm_apply_apply]
        refine ⟨nx m b, hnxT b (mem_insert_of_mem hbS), ?_⟩
        rw [mem_ch, mem_ch]
        intro hiff
        have : b = nx m b ∨ (b ∈ S ∧ (b = (nx m).symm (nx m b) ∨ b = nx m (nx m b))) :=
          Or.inr ⟨hbS, Or.inl (by rw [Equiv.symm_apply_apply])⟩
        rcases hiff.mpr this with h | ⟨h, _⟩
        · exact hpn b hbS (ha'.symm.trans h)
        · exact haS h
    · exact ⟨a, ha, fun hiff => hb (hiff.mp ((mem_ch S a a).mpr (Or.inl rfl)))⟩
  have sep : ∀ a b, a ≠ b → ∃ g, g ∉ T ∧ ¬ (a ∈ ch S g ↔ b ∈ ch S g) := by
    intro a b hab
    by_cases ha : a ∈ T
    · by_cases hb : b ∈ T
      · rcases mem_insert.mp ha with rfl | haS
        · have hbS : b ∈ S := by
            rcases mem_insert.mp hb with h | h
            · exact absurd h.symm hab
            · exact h
          refine ⟨nx m b, hnxT b hb, ?_⟩
          rw [mem_ch, mem_ch]; intro hiff
          have : b = nx m b ∨ (b ∈ S ∧ (b = (nx m).symm (nx m b) ∨ b = nx m (nx m b))) :=
            Or.inr ⟨hbS, Or.inl (by rw [Equiv.symm_apply_apply])⟩
          rcases hiff.mpr this with h | ⟨h, _⟩
          · exact hind b hb a ha h
          · exact heS h
        · by_cases h1 : b ∈ ch S (nx m a)
          · by_cases h2 : b ∈ ch S ((nx m).symm a)
            · exfalso
              rw [mem_ch] at h1 h2
              have hb1 : b ∈ S ∧ b = nx m (nx m a) := by
                rcases h1 with h | ⟨hbS, h | h⟩
                · exact absurd (h ▸ hb) (hnxT a ha)
                · rw [Equiv.symm_apply_apply] at h; exact absurd h (Ne.symm hab)
                · exact ⟨hbS, h⟩
              have hb2 : a = nx m (nx m b) := by
                rcases h2 with h | ⟨_, h | h⟩
                · exact absurd (h ▸ hb) (hpvT a ha)
                · rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                · rw [Equiv.apply_symm_apply] at h; exact absurd h (Ne.symm hab)
              exact four hm a b e hab hb1.2 hb2 (fun h => heS (h ▸ haS))
                (fun h => heS (h ▸ hb1.1)) (hind a ha e (mem_insert_self e S))
                (hind e (mem_insert_self e S) a ha)
            · refine ⟨(nx m).symm a, hpvT a ha, fun hiff => h2 (hiff.mp ?_)⟩
              rw [mem_ch]; exact Or.inr ⟨haS, Or.inr (by rw [Equiv.apply_symm_apply])⟩
          · refine ⟨nx m a, hnxT a ha, fun hiff => h1 (hiff.mp ?_)⟩
            rw [mem_ch]; exact Or.inr ⟨haS, Or.inl (by rw [Equiv.symm_apply_apply])⟩
      · obtain ⟨g, hg, hne⟩ := sep_aux b a (Ne.symm hab) hb
        exact ⟨g, hg, fun h => hne h.symm⟩
    · exact sep_aux a b hab ha
  have hch : ∀ i, (univ.filter (fun g => g ∉ T ∧ i ∈ ch S g)).card =
      if i = e then 0 else if i ∈ S then 2 else 1 := by
    intro i
    by_cases hie : i = e
    · rw [if_pos hie, card_eq_zero, filter_eq_empty_iff]
      rintro g _ ⟨hg, hi⟩; rw [mem_ch] at hi
      rcases hi with h | ⟨h, _⟩
      · exact hg (h ▸ hie ▸ mem_insert_self e S)
      · exact heS (hie ▸ h)
    · rw [if_neg hie]
      by_cases hiS : i ∈ S
      · rw [if_pos hiS]
        have : univ.filter (fun g => g ∉ T ∧ i ∈ ch S g) = {nx m i, (nx m).symm i} := by
          ext g; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mem_ch]
          constructor
          · rintro ⟨hg, h | ⟨_, h | h⟩⟩
            · exact absurd (h ▸ mem_insert_of_mem hiS) hg
            · left; rw [h, Equiv.apply_symm_apply]
            · right; rw [h, Equiv.symm_apply_apply]
          · rintro (rfl | rfl)
            · exact ⟨hnxT i (mem_insert_of_mem hiS),
                Or.inr ⟨hiS, Or.inl (Equiv.symm_apply_apply _ _).symm⟩⟩
            · exact ⟨hpvT i (mem_insert_of_mem hiS),
                Or.inr ⟨hiS, Or.inr (Equiv.apply_symm_apply _ _).symm⟩⟩
        rw [this, card_pair (Ne.symm (hpn i hiS))]
      · rw [if_neg hiS]
        have hiT : i ∉ T := by
          intro h; rcases mem_insert.mp h with h | h
          · exact hie h
          · exact hiS h
        have : univ.filter (fun g => g ∉ T ∧ i ∈ ch S g) = {i} := by
          ext g; simp only [mem_filter, mem_univ, true_and, mem_singleton, mem_ch]
          constructor
          · rintro ⟨_, h | ⟨h, _⟩⟩
            · exact h.symm
            · exact absurd h hiS
          · rintro rfl; exact ⟨hiT, Or.inl rfl⟩
        rw [this, card_singleton]
  refine ⟨I, ?_, ?_, ?_⟩
  · intro j
    rcases hI0 j with h0 | ⟨ε, hε⟩
    · rw [h0]; simp [B]
    · rw [hε]; rcases ε with ⟨t, i⟩ | g
      · simp only [J, Sum.elim_inl, tr]; split_ifs
        · exact B_single i
        · rw [B_erase]; exact B_single i
      · exact B_ch S g.1
  · intro i
    have hc := hcount (fun s => i ∈ s) (notMem_empty i)
    beta_reduce at hc
    rw [hc, hch i]
    have ht : ∑ t : Fin k, (univ.filter (fun i' => i ∈ tr p e t.val i')).card =
        (if i = e then p else 2*k - p) := by
      simp only [tour_load]
      rw [Fin.sum_univ_eq_sum_range (fun x => if x < p then 1 else (if i = e then 0 else 2)) k]
      by_cases hie : i = e
      · simp only [if_pos hie]
        rw [cnt_lt]; omega
      · simp only [if_neg hie]
        rw [cnt2]; omega
    rw [ht]
    by_cases hie : i = e
    · simp only [if_pos hie, add_zero]
    · simp only [if_neg hie]; split_ifs <;> omega
  · intro A hA hA'
    have hXe := X_even A
    have hXn := X_ne A hA hA'
    have hc := hcount (fun s => (s ∩ X A).card % 2 = 1) (by simp)
    beta_reduce at hc
    rw [hc]
    have ht : ∀ t : Fin k, (univ.filter (fun i => (tr p e t.val i ∩ X A).card % 2 = 1)).card
        = (X A).card := by
      intro t; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
      exact tour_odd p e t.val i (X A) hXe
    simp only [ht, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hX1 := card_pos.mpr hXn
    by_cases h4 : 4 ≤ (X A).card
    · nlinarith
    · have h2 : (X A).card = 2 := by omega
      obtain ⟨a, b, hab, hXab⟩ := card_eq_two.mp h2
      obtain ⟨g, hg, hne⟩ := sep a b hab
      have : 1 ≤ (univ.filter (fun g => g ∉ T ∧ (ch S g ∩ X A).card % 2 = 1)).card := by
        apply card_pos.mpr; refine ⟨g, ?_⟩
        simp only [mem_filter, mem_univ, true_and]; refine ⟨hg, ?_⟩
        rw [hXab]
        by_cases ha : a ∈ ch S g
        · have hb : b ∉ ch S g := fun hb => hne ⟨fun _ => hb, fun _ => ha⟩
          have : ch S g ∩ {a, b} = {a} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hx, rfl | rfl⟩
              · rfl
              · exact absurd hx hb
            · rintro rfl; exact ⟨ha, Or.inl rfl⟩
          rw [this, card_singleton]
        · have hb : b ∈ ch S g := by
            by_contra hb; exact hne ⟨fun h => absurd h ha, fun h => absurd h hb⟩
          have : ch S g ∩ {a, b} = {b} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hx, rfl | rfl⟩
              · exact absurd hx ha
              · rfl
            · rintro rfl; exact ⟨hb, Or.inr rfl⟩
          rw [this, card_singleton]
      rw [h2]; omega

end suf2

theorem main_aux (n m k h : Nat) (pos : Fin m → Fin n) (cap : Fin n → Nat)
    (hm : 2 ≤ m) (hk : 0 < k) (hpos : StrictMono pos) :
    (∃ P : Fin h → Finset (Fin n),
      (∀ j, ((P j) \ (Finset.univ.filter (fun x : Fin n =>
        ∃ y ∈ P j, x.val = (y.val+1) % n))).card ≤ 1) ∧
      (∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ cap x) ∧
      ∀ U : Finset (Fin n),
        if (∀ i j : Fin m, (pos i ∈ U ↔ pos j ∈ U)) then
          (Finset.univ.filter (fun j => (U ∩ P j).card % 2 ≠
            ((Finset.univ.filter (fun x : Fin n => ∃ y ∈ U, x.val = (y.val+1) % n)) ∩ P j).card % 2)).card = 0
        else 2*k+1 ≤ (Finset.univ.filter (fun j => (U ∩ P j).card % 2 ≠
            ((Finset.univ.filter (fun x : Fin n => ∃ y ∈ U, x.val = (y.val+1) % n)) ∩ P j).card % 2)).card) ↔
    (2*k+1)*m ≤ 2*h ∧ ∃ (e : Fin m) (p : Nat) (S : Finset (Fin m)), p ≤ k ∧ e ∉ S ∧
      S.card = (k+1)*m-1-h ∧ (∀ i ∈ insert e S, ∀ j ∈ insert e S, ¬ (j.val = (i.val+1) % m)) ∧
      ∀ i x, (∃ j : Fin m, j.val = (i.val+1) % m ∧
        (if pos i < pos j then pos i < x ∧ x ≤ pos j else pos i < x ∨ x ≤ pos j)) →
        (if i = e then p else 2*k+1-p+(if i ∈ S then 1 else 0)) ≤ cap x := by
  have hm0 : 0 < m := by omega
  have hshift : ∀ U : Finset (Fin n), Finset.univ.filter (fun x : Fin n =>
      ∃ y ∈ U, x.val = (y.val+1) % n) = U.map (nx n).toEmbedding := by
    intro U; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, hx⟩; exact ⟨y, hy, Fin.ext (by rw [rot_val]; exact hx.symm)⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rot_val n y⟩
  simp only [hshift]
  have hnext : ∀ i j : Fin m, (j.val = (i.val+1) % m) ↔ j = nx m i := by
    intro i j; rw [Fin.ext_iff, rot_val]
  have hinGap : ∀ i x, (∃ j : Fin m, j.val = (i.val+1) % m ∧
      (if pos i < pos j then pos i < x ∧ x ≤ pos j else pos i < x ∨ x ≤ pos j)) ↔
      gapOf pos hm0 x = i := by
    intro i x
    rw [gap_iff pos hpos hm0]
    simp only [inGap']
    constructor
    · rintro ⟨j, hj, hx⟩; rw [hnext] at hj; subst hj; exact hx
    · intro hx; exact ⟨nx m i, (hnext i _).mpr rfl, hx⟩
  have hchain : ∀ (U : Finset (Fin n)) (I : Finset (Fin m)),
      ((U ∩ PI pos hm0 I).card % 2 ≠ (U.map (nx n).toEmbedding ∩ PI pos hm0 I).card % 2) ↔
      (I ∩ X (Finset.univ.filter (fun i => pos i ∈ U))).card % 2 = 1 := by
    intro U I; exact chain pos hpos hm0 I U
  have hsd : ∀ P : Finset (Fin n), (P \ P.map (nx n).toEmbedding).card * 2 = (D P).card := by
    intro P; rw [card_D]; ring
  have hDB : ∀ I : Finset (Fin m), (D (PI pos hm0 I)).card = (B I).card := by
    intro I
    have h3 := congrArg Finset.card (DPI pos hpos hm0 I Finset.univ)
    rw [Finset.univ_inter, Finset.card_map] at h3
    rw [h3]; congr 1; ext i; simp
  have hXhid : ∀ U : Finset (Fin n), (∀ i j : Fin m, (pos i ∈ U ↔ pos j ∈ U)) →
      X (Finset.univ.filter (fun i => pos i ∈ U)) = ∅ := by
    intro U hU; ext i
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_not]
    exact hU i (nx m i)
  have hnhid : ∀ U : Finset (Fin n), ¬ (∀ i j : Fin m, (pos i ∈ U ↔ pos j ∈ U)) →
      (Finset.univ.filter (fun i => pos i ∈ U)).Nonempty ∧
      Finset.univ.filter (fun i => pos i ∈ U) ≠ Finset.univ := by
    intro U hU
    simp only [not_forall] at hU
    obtain ⟨i, j, hij⟩ := hU
    by_cases hi : pos i ∈ U
    · have hj : pos j ∉ U := fun hj => hij ⟨fun _ => hj, fun _ => hi⟩
      refine ⟨⟨i, by simp [hi]⟩, fun h => ?_⟩
      have : j ∈ Finset.univ.filter (fun i => pos i ∈ U) := by rw [h]; exact Finset.mem_univ j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact hj this
    · have hj : pos j ∈ U := by
        by_contra hj; exact hij ⟨fun h => absurd h hi, fun h => absurd h hj⟩
      refine ⟨⟨j, by simp [hj]⟩, fun h => ?_⟩
      have : i ∈ Finset.univ.filter (fun i => pos i ∈ U) := by rw [h]; exact Finset.mem_univ i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact hi this
  constructor
  · rintro ⟨P, hstart, hcapP, hcol⟩
    have hconst : ∀ j x, (∀ i, pos i ≠ x) → (x ∈ P j ↔ nx n x ∈ P j) := by
      intro j x hx
      have hU : ∀ i i' : Fin m, (pos i ∈ ({x} : Finset (Fin n)) ↔ pos i' ∈ ({x} : Finset (Fin n))) := by
        intro i i'; simp only [Finset.mem_singleton]
        exact ⟨fun h => absurd h (hx i), fun h => absurd h (hx i')⟩
      have h0 := hcol {x}
      rw [if_pos hU, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      have h2 := h0 (Finset.mem_univ j)
      rw [not_not] at h2
      have h3 := par_shift {x} (P j)
      by_contra hxD
      have hxD' : x ∈ D (P j) := by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]; exact hxD
      rw [Finset.singleton_inter_of_mem hxD', Finset.card_singleton] at h3
      omega
    set I : Fin h → Finset (Fin m) := fun j => Finset.univ.filter (fun i => nx n (pos i) ∈ P j)
      with hI
    have hPI : ∀ j, P j = PI pos hm0 (I j) := by
      intro j; ext x
      simp only [PI, hI, Finset.mem_filter, Finset.mem_univ, true_and]
      exact walk pos hpos hm (fun y => y ∈ P j) (hconst j) x
    have hB : ∀ j, (B (I j)).card ≤ 2 := by
      intro j
      have h1 := hsd (P j); have h2 := hstart j
      rw [hPI j] at h1 h2
      rw [hDB] at h1
      omega
    have hconn : ∀ A : Finset (Fin m), A.Nonempty → A ≠ Finset.univ →
        2*k+1 ≤ (Finset.univ.filter (fun j => (I j ∩ X A).card % 2 = 1)).card := by
      intro A hA hA'
      set U : Finset (Fin n) := A.map ⟨pos, hpos.injective⟩ with hUdef
      have hAU : Finset.univ.filter (fun i => pos i ∈ U) = A := by
        ext i; simp [hUdef, hpos.injective.eq_iff]
      have hU : ¬ (∀ i j : Fin m, (pos i ∈ U ↔ pos j ∈ U)) := by
        intro hU
        obtain ⟨a, ha⟩ := hA
        obtain ⟨b, hb⟩ : ∃ b, b ∉ A := by
          by_contra hc; push_neg at hc; exact hA' (Finset.eq_univ_iff_forall.mpr hc)
        have h1 : pos a ∈ U := by simp [hUdef, ha]
        have h2 := (hU a b).mp h1
        have h3 : b ∈ Finset.univ.filter (fun i => pos i ∈ U) := by simp [h2]
        rw [hAU] at h3; exact hb h3
      have h0 := hcol U
      rw [if_neg hU] at h0
      refine le_of_le_of_eq h0 ?_
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hPI j, hchain, hAU]
    obtain ⟨hA, e, p, S, hp, heS, hS, hind, hL⟩ := nec_comb k h hm I hB hconn
    refine ⟨hA, e, p, S, hp, heS, hS, ?_, ?_⟩
    · intro i hi j hj hn; rw [hnext] at hn; exact hind i hi j hj hn
    · intro i x hx
      rw [hinGap] at hx
      refine le_trans (hL i) (le_trans (le_of_eq ?_) (hcapP x))
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hPI j]; simp [PI, hx]
  · rintro ⟨hA, e, p, S, hp, heS, hS, hind, hcap⟩
    obtain ⟨I, hB, hL, hconn⟩ := suf_comb k h hm hk e p S hp heS hS
      (fun i hi j hj hn => hind i hi j hj ((hnext i j).mpr hn))
    refine ⟨fun j => PI pos hm0 (I j), ?_, ?_, ?_⟩
    · intro j
      have h1 := hsd (PI pos hm0 (I j))
      rw [hDB] at h1
      have := hB j; beta_reduce; omega
    · intro x
      have := hcap (gapOf pos hm0 x) x ((hinGap _ x).mpr rfl)
      refine le_trans (le_of_eq ?_) this
      rw [← hL (gapOf pos hm0 x)]
      congr 1; ext j; simp [PI]
    · intro U
      by_cases hU : ∀ i j : Fin m, (pos i ∈ U ↔ pos j ∈ U)
      · rw [if_pos hU, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        rw [hchain, hXhid U hU]; simp
      · rw [if_neg hU]
        obtain ⟨hne, hnu⟩ := hnhid U hU
        refine le_of_le_of_eq (hconn _ hne hnu) ?_
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hchain U (I j)).symm

end PEqualNP.Outside.L_lib_1863_aux

theorem PEqualNP.Outside.L_lib_1863 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n m k h : Nat) (pos : Fin m → Fin n) (cap : Fin n → Nat),
  2 ≤ m → 0 < k → StrictMono pos →
  let Col := Finset (Fin n)
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let hidden := fun U : Col => ∀ i j : Fin m, (pos i ∈ U ↔ pos j ∈ U)
  let next := fun i j : Fin m => j.val = (i.val+1) % m
  let inGap := fun (i : Fin m) (x : Fin n) => ∃ j : Fin m, next i j ∧
    (if pos i < pos j then pos i < x ∧ x ≤ pos j else pos i < x ∨ x ≤ pos j)
  let r := 2*k+1
  let q := (k+1)*m-1-h
  (∃ P : Fin h → Col, (∀ j, ((P j) \ shift (P j)).card ≤ 1) ∧
    (∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ cap x) ∧
    ∀ U : Col, let d := (Finset.univ.filter (fun j =>
      (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card
    if hidden U then d = 0 else r ≤ d) ↔
    r*m ≤ 2*h ∧ ∃ (e : Fin m) (p : Nat) (S : Finset (Fin m)), p ≤ k ∧ e ∉ S ∧
      S.card = q ∧ (∀ i ∈ insert e S, ∀ j ∈ insert e S, ¬ next i j) ∧
      ∀ i x, inGap i x → (if i = e then p else r-p+(if i ∈ S then 1 else 0)) ≤ cap x) := by
  intro n m k h pos cap hm hk hpos
  convert PEqualNP.Outside.L_lib_1863_aux.main_aux n m k h pos cap hm hk hpos
