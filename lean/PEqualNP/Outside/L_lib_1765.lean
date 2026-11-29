import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1765

open PEqualNP.CircuitLowerBounds

theorem wires_spec (gate : ℕ → Gate) (out : ℕ) (x : List Bool) :
    ∀ G : ℕ, (∀ j < G, ∀ i ∈ (gate j).inputs, i < x.length + j) →
      ((Circuit.mk ((List.range G).map gate) out).wires x).length = x.length + G ∧
      (∀ i < x.length, ((Circuit.mk ((List.range G).map gate) out).wires x).getD i false
        = x.getD i false) ∧
      ∀ j < G, ((Circuit.mk ((List.range G).map gate) out).wires x).getD (x.length + j) false =
        (gate j).op.eval ((gate j).inputs.map fun i =>
          ((Circuit.mk ((List.range G).map gate) out).wires x).getD i false) := by
  intro G
  induction G with
  | zero => intro _; simp [Circuit.wires]
  | succ G ih =>
    intro hrb
    obtain ⟨hl, h1, h2⟩ := ih (fun j hj => hrb j (Nat.lt_succ_of_lt hj))
    have hw : (Circuit.mk ((List.range (G+1)).map gate) out).wires x =
        (Circuit.mk ((List.range G).map gate) out).wires x ++
          [(gate G).op.eval ((gate G).inputs.map fun i =>
            ((Circuit.mk ((List.range G).map gate) out).wires x).getD i false)] := by
      simp [Circuit.wires, List.range_succ, List.foldl_append]
    rw [hw]
    generalize (Circuit.mk ((List.range G).map gate) out).wires x = W at hl h1 h2 ⊢
    have hpre : ∀ (v : Bool) (i : ℕ), i < x.length + G → (W ++ [v]).getD i false = W.getD i false := by
      intro v i hi
      exact List.getD_append W [v] false i (by omega)
    have hmap : ∀ (v : Bool) (j : ℕ), j ≤ G → (∀ i ∈ (gate j).inputs, i < x.length + j) →
        ((gate j).inputs.map fun i => (W ++ [v]).getD i false) =
        ((gate j).inputs.map fun i => W.getD i false) := by
      intro v j hj hin
      apply List.map_congr_left
      intro i hi
      exact hpre v i (by have := hin i hi; omega)
    refine ⟨by simp [hl]; omega, ?_, ?_⟩
    · intro i hi
      rw [hpre _ i (by omega)]
      exact h1 i hi
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
      · rw [hpre _ _ (by omega), hmap _ j (by omega) (hrb j hj)]
        exact h2 j hj'
      · subst hj'
        rw [hmap _ j (le_refl _) (hrb j hj)]
        rw [List.getD_append_right W _ false _ (by omega)]
        simp [hl]

def np (e : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≠ b) && !(e a b)
  | t+1, a, b => np e t a b && (np e t a t || np e t t b)

inductive Pth (e : ℕ → ℕ → Bool) (t : ℕ) : ℕ → ℕ → Prop
  | refl (a : ℕ) : Pth e t a a
  | edge (a b : ℕ) : e a b = true → Pth e t a b
  | via (a b c : ℕ) : c < t → Pth e t a c → Pth e t c b → Pth e t a b

theorem pth_mono (e : ℕ → ℕ → Bool) (t a b : ℕ) (h : Pth e t a b) : Pth e (t+1) a b := by
  induction h with
  | refl a => exact Pth.refl a
  | edge a b h => exact Pth.edge a b h
  | via a b c hc _ _ ih1 ih2 => exact Pth.via a b c (Nat.lt_succ_of_lt hc) ih1 ih2

theorem pth_split (e : ℕ → ℕ → Bool) (t a b : ℕ) (h : Pth e (t+1) a b) :
    Pth e t a b ∨ (Pth e t a t ∧ Pth e t t b) := by
  induction h with
  | refl a => exact Or.inl (Pth.refl a)
  | edge a b h => exact Or.inl (Pth.edge a b h)
  | via a b c hc _ _ ih1 ih2 =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
    · rcases ih1 with h1 | ⟨h1, h1'⟩ <;> rcases ih2 with h2 | ⟨h2, h2'⟩
      · exact Or.inl (Pth.via a b c hc h1 h2)
      · exact Or.inr ⟨Pth.via a t c hc h1 h2, h2'⟩
      · exact Or.inr ⟨h1, Pth.via t b c hc h1' h2⟩
      · exact Or.inr ⟨h1, h2'⟩
    · rw [hc] at ih1 ih2
      have ha : Pth e t a t := by rcases ih1 with h1 | ⟨h1, _⟩ <;> exact h1
      have hb : Pth e t t b := by rcases ih2 with h2 | ⟨_, h2⟩ <;> exact h2
      exact Or.inr ⟨ha, hb⟩

theorem np_false_iff (e : ℕ → ℕ → Bool) : ∀ t a b, np e t a b = false ↔ Pth e t a b := by
  intro t
  induction t with
  | zero =>
    intro a b
    constructor
    · intro h
      by_cases hab : a = b
      · subst hab; exact Pth.refl a
      · have he : e a b = true := by
          cases hh : e a b
          · simp [np, hab, hh] at h
          · rfl
        exact Pth.edge a b he
    · intro h
      induction h with
      | refl a => simp [np]
      | edge a b h => simp [np, h]
      | via a b c hc _ _ _ _ => exact absurd hc (Nat.not_lt_zero c)
  | succ t ih =>
    intro a b
    constructor
    · intro h
      simp only [np, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at h
      rcases h with h | ⟨h1, h2⟩
      · exact pth_mono e t a b ((ih a b).mp h)
      · exact Pth.via a b t (Nat.lt_succ_self t) (pth_mono e t a t ((ih a t).mp h1))
          (pth_mono e t t b ((ih t b).mp h2))
    · intro h
      rcases pth_split e t a b h with h | ⟨h1, h2⟩
      · simp [np, (ih a b).mpr h]
      · simp [np, (ih a t).mpr h1, (ih t b).mpr h2]

theorem pth_closed (e : ℕ → ℕ → Bool) (S : ℕ → Prop) (hS : ∀ a b, e a b = true → S a → S b)
    (t a b : ℕ) (h : Pth e t a b) : S a → S b := by
  induction h with
  | refl a => exact id
  | edge a b h => exact hS a b h
  | via a b c _ _ _ ih1 ih2 => exact fun ha => ih2 (ih1 ha)

theorem np_true_of_closed (e : ℕ → ℕ → Bool) (S : ℕ → Prop)
    (hS : ∀ a b, e a b = true → S a → S b) (t a b : ℕ) (ha : S a) (hb : ¬ S b) :
    np e t a b = true := by
  cases hh : np e t a b
  · exact absurd (pth_closed e S hS t a b ((np_false_iff e t a b).mp hh) ha) hb
  · rfl

def dl (a b : ℕ) : ℤ := if (a + 1) % 3 = b then 1 else -1

theorem dl_sq : ∀ a b c d : Fin 3, a ≠ b → b ≠ c → a ≠ d → d ≠ c →
    dl a.val b.val + dl b.val c.val = dl a.val d.val + dl d.val c.val := by
  decide

theorem dl_step (g : ℤ) (a b : ℕ) (ha : a < 3) (hb : b < 3) (hab : a ≠ b) (hg : g % 3 = a) :
    (g + dl a b) % 3 = b ∧ g - 1 ≤ g + dl a b ∧ g + dl a b ≤ g + 1 ∧
      (g + dl a b) % 2 = (g + 1) % 2 := by
  unfold dl
  split_ifs with h1 <;> omega

def row0 (c : ℤ) (F : ℕ → ℕ → ℕ) : ℕ → ℤ
  | 0 => c
  | j+1 => row0 c F j + dl (F 0 j) (F 0 (j+1))

def hgt (c : ℤ) (F : ℕ → ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0, j => row0 c F j
  | i+1, j => hgt c F i j + dl (F i j) (F (i+1) j)

theorem lift (h l : ℕ) (F : ℕ → ℕ → ℕ) (hF : ∀ i j, i ≤ h → j ≤ l → F i j < 3)
    (hH : ∀ i j, i ≤ h → j + 1 ≤ l → F i j ≠ F i (j+1))
    (hV : ∀ i j, i + 1 ≤ h → j ≤ l → F i j ≠ F (i+1) j) :
    ∃ Hn : ℕ → ℕ → ℕ, ∀ i j, i ≤ h → j ≤ l →
      Hn i j < 2*(h+l)+6 ∧ Hn i j % 2 = (i+j) % 2 ∧ Hn i j % 3 = F i j ∧
      (j + 1 ≤ l → Hn i j ≤ Hn i (j+1) + 1 ∧ Hn i (j+1) ≤ Hn i j + 1) ∧
      (i + 1 ≤ h → Hn i j ≤ Hn (i+1) j + 1 ∧ Hn (i+1) j ≤ Hn i j + 1) := by
  obtain ⟨c, hc3, hc2, hclo, hchi⟩ : ∃ c : ℕ, c % 3 = F 0 0 ∧ c % 2 = 0 ∧ h + l ≤ c ∧ c < h + l + 6 := by
    have h00 := hF 0 0 (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨h + l + ((4 * F 0 0 + 6 - (h+l) % 6) % 6), ?_, ?_, ?_, ?_⟩ <;> omega
  have hrow : ∀ j, j ≤ l → row0 c F j % 3 = F 0 j ∧ row0 c F j % 2 = ((c:ℤ) + j) % 2 ∧
      (c:ℤ) - j ≤ row0 c F j ∧ row0 c F j ≤ c + j := by
    intro j
    induction j with
    | zero => intro _; simp only [row0]; omega
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      have := dl_step (row0 c F j) (F 0 j) (F 0 (j+1)) (hF 0 j (Nat.zero_le _) (by omega))
        (hF 0 (j+1) (Nat.zero_le _) hj) (hH 0 j (Nat.zero_le _) hj) i1
      simp only [row0]
      push_cast
      omega
  have hall : ∀ i, i ≤ h → ∀ j, j ≤ l → hgt c F i j % 3 = F i j ∧
      hgt c F i j % 2 = ((c:ℤ) + i + j) % 2 ∧
      (c:ℤ) - i - j ≤ hgt c F i j ∧ hgt c F i j ≤ c + i + j := by
    intro i
    induction i with
    | zero =>
      intro _ j hj
      have := hrow j hj
      simp only [hgt]
      push_cast
      omega
    | succ i ih =>
      intro hi j hj
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega) j hj
      have := dl_step (hgt c F i j) (F i j) (F (i+1) j) (hF i j (by omega) hj)
        (hF (i+1) j hi hj) (hV i j hi hj) i1
      simp only [hgt]
      push_cast
      omega
  have hhor : ∀ i, i ≤ h → ∀ j, j + 1 ≤ l →
      hgt c F i (j+1) = hgt c F i j + dl (F i j) (F i (j+1)) := by
    intro i
    induction i with
    | zero => intro _ j _; simp only [hgt, row0]
    | succ i ih =>
      intro hi j hj
      have e1 := ih (by omega) j hj
      have sq := dl_sq ⟨F i j, hF i j (by omega) (by omega)⟩ ⟨F i (j+1), hF i (j+1) (by omega) hj⟩
        ⟨F (i+1) (j+1), hF (i+1) (j+1) hi hj⟩ ⟨F (i+1) j, hF (i+1) j hi (by omega)⟩
        (by simpa [Fin.ext_iff] using hH i j (by omega) hj)
        (by simpa [Fin.ext_iff] using hV i (j+1) hi hj)
        (by simpa [Fin.ext_iff] using hV i j hi (by omega))
        (by simpa [Fin.ext_iff] using hH (i+1) j hi hj)
      simp only at sq
      simp only [hgt]
      rw [e1]
      omega
  refine ⟨fun i j => (hgt c F i j).toNat, ?_⟩
  intro i j hi hj
  beta_reduce
  obtain ⟨a1, a2, a3, a4⟩ := hall i hi j hj
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · intro hj'
    obtain ⟨b1, b2, b3, b4⟩ := hall i hi (j+1) hj'
    have e1 := hhor i hi j hj'
    have := dl_step (hgt c F i j) (F i j) (F i (j+1)) (hF i j hi hj)
        (hF i (j+1) hi hj') (hH i j hi hj') a1
    push_cast at b3 b4
    omega
  · intro hi'
    obtain ⟨b1, b2, b3, b4⟩ := hall (i+1) hi' j hj
    have e1 : hgt c F (i+1) j = hgt c F i j + dl (F i j) (F (i+1) j) := by simp only [hgt]
    have := dl_step (hgt c F i j) (F i j) (F (i+1) j) (hF i j hi hj)
        (hF (i+1) j hi' hj) (hV i j hi' hj) a1
    push_cast at b3 b4
    omega

def eg (L K N : ℕ) (ab : ℕ → ℕ → Bool) (a b : ℕ) : Bool :=
  decide ((a = N*K ∧ b < N*K ∧ b % K = 0) ∨
    (a < N*K ∧ b = N*K+1 ∧ a % K + 1 = K) ∨
    (a < N*K ∧ b < N*K ∧ b % K + 1 = a % K ∧ (b / K = a / K ∨
      (a / K / L = b / K / L ∧ (a / K % L + 1 = b / K % L ∨ b / K % L + 1 = a / K % L)) ∨
      (a / K % L = b / K % L ∧ (a / K / L + 1 = b / K / L ∨ b / K / L + 1 = a / K / L)))) ∨
    (a < N*K ∧ b < N*K ∧ b / K = a / K ∧ b % K = a % K + 1 ∧
      ¬(a % K % 2 = (a / K / L + a / K % L) % 2 ∧ ab (a / K) (a % K % 3) = true)))

def adjI (L w w' : ℕ) : Prop :=
  (w / L = w' / L ∧ (w % L + 1 = w' % L ∨ w' % L + 1 = w % L)) ∨
  (w % L = w' % L ∧ (w / L + 1 = w' / L ∨ w' / L + 1 = w / L))

def Valid (L K N : ℕ) (ab : ℕ → ℕ → Bool) (H : ℕ → ℕ) : Prop :=
  ∀ w, w < N → H w + 1 < K ∧ H w % 2 = (w / L + w % L) % 2 ∧ ab w (H w % 3) = true ∧
    ∀ w', w' < N → adjI L w w' → H w ≤ H w' + 1

theorem dec_div (K w j : ℕ) (hj : j < K) : (w*K+j)/K = w := by
  have hK : 0 < K := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hj, Nat.zero_add]

theorem dec_mod (K w j : ℕ) (hj : j < K) : (w*K+j) % K = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem lt_NK (K N w j : ℕ) (hw : w < N) (hj : j < K) : w*K+j < N*K := by
  have h1 : (w+1)*K ≤ N*K := Nat.mul_le_mul_right K hw
  have h2 : (w+1)*K = w*K + K := by ring
  omega

theorem div_lt_N (K N a : ℕ) (ha : a < N*K) : a / K < N :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

theorem eg_lt (L K N : ℕ) (ab : ℕ → ℕ → Bool) (a b : ℕ) (he : eg L K N ab a b = true) :
    a < N*K+2 := by
  simp only [eg, decide_eq_true_eq] at he
  omega

theorem sound_closed (L K N : ℕ) (ab : ℕ → ℕ → Bool) (H : ℕ → ℕ) (hv : Valid L K N ab H) :
    ∀ a b, eg L K N ab a b = true →
      (a = N*K ∨ (a < N*K ∧ a % K ≤ H (a / K))) →
      (b = N*K ∨ (b < N*K ∧ b % K ≤ H (b / K))) := by
  intro a b he hs
  simp only [eg, decide_eq_true_eq] at he
  rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
  · right; exact ⟨h2, by omega⟩
  · exfalso
    rcases hs with hs | ⟨_, hs⟩
    · omega
    · have := (hv (a / K) (div_lt_N K N a h1)).1
      omega
  · rcases hs with hs | ⟨_, hs⟩
    · omega
    · right
      refine ⟨h2, ?_⟩
      rcases h4 with h4 | h4
      · rw [h4]; omega
      · have := (hv (a / K) (div_lt_N K N a h1)).2.2.2 (b / K) (div_lt_N K N b h2) h4
        omega
  · rcases hs with hs | ⟨_, hs⟩
    · omega
    · right
      refine ⟨h2, ?_⟩
      obtain ⟨_, v2, v3, _⟩ := hv (a / K) (div_lt_N K N a h1)
      rw [h3]
      by_contra hc
      have heq : a % K = H (a / K) := by omega
      apply h5
      rw [heq]
      exact ⟨v2, v3⟩

theorem thr (p : ℕ → Prop) (hd : ∀ j, p (j+1) → p j) :
    ∀ n, p 0 → ¬ p n → ∃ m, m < n ∧ ∀ j, p j ↔ j ≤ m := by
  have desc : ∀ j, p j → ∀ i, i ≤ j → p i := by
    intro j
    induction j with
    | zero =>
      intro h i hi
      have h0 : i = 0 := by omega
      subst h0; exact h
    | succ j ih =>
      intro h i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with h' | h'
      · exact ih (hd j h) i (by omega)
      · subst h'; exact h
  intro n
  induction n with
  | zero => intro h0 hn; exact absurd h0 hn
  | succ n ih =>
    intro h0 hn
    by_cases hp : p n
    · refine ⟨n, by omega, fun j => ⟨fun hj => ?_, fun hj => desc n hp j hj⟩⟩
      by_contra hc
      exact hn (desc j hj (n+1) (by omega))
    · obtain ⟨m, hm, hmm⟩ := ih h0 hp
      exact ⟨m, by omega, hmm⟩

theorem complete (L K N : ℕ) (ab : ℕ → ℕ → Bool) (S : ℕ → Prop) (hK : 2 ≤ K)
    (hS : ∀ a b, eg L K N ab a b = true → S a → S b) (hs : S (N*K)) (ht : ¬ S (N*K+1)) :
    ∃ H : ℕ → ℕ, Valid L K N ab H ∧ ∀ w, w < N → ∀ j, j < K → (S (w*K+j) ↔ j ≤ H w) := by
  have key : ∀ w, ∃ m, w < N → m + 1 < K ∧ ∀ j, (j < K ∧ S (w*K+j)) ↔ j ≤ m := by
    intro w
    by_cases hw : w < N
    · have h0 : (0 < K ∧ S (w*K+0)) := by
        refine ⟨by omega, hS (N*K) (w*K+0) ?_ hs⟩
        simp only [eg, decide_eq_true_eq]
        left
        exact ⟨trivial, lt_NK K N w 0 hw (by omega), dec_mod K w 0 (by omega)⟩
      have hn : ¬ (K - 1 < K ∧ S (w*K+(K-1))) := by
        rintro ⟨_, hh⟩
        apply ht
        refine hS (w*K+(K-1)) (N*K+1) ?_ hh
        simp only [eg, decide_eq_true_eq]
        right; left
        refine ⟨lt_NK K N w (K-1) hw (by omega), trivial, ?_⟩
        rw [dec_mod K w (K-1) (by omega)]; omega
      have hd : ∀ j, (j + 1 < K ∧ S (w*K+(j+1))) → (j < K ∧ S (w*K+j)) := by
        rintro j ⟨hj, hh⟩
        refine ⟨by omega, hS (w*K+(j+1)) (w*K+j) ?_ hh⟩
        simp only [eg, decide_eq_true_eq]
        right; right; left
        refine ⟨lt_NK K N w (j+1) hw hj, lt_NK K N w j hw (by omega), ?_, Or.inl ?_⟩
        · rw [dec_mod K w j (by omega), dec_mod K w (j+1) hj]
        · rw [dec_div K w j (by omega), dec_div K w (j+1) hj]
      obtain ⟨m, hm, hmm⟩ := thr (fun j => j < K ∧ S (w*K+j)) hd (K-1) h0 hn
      exact ⟨m, fun _ => ⟨by omega, hmm⟩⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose H hH using key
  have hiff : ∀ w, w < N → ∀ j, j < K → (S (w*K+j) ↔ j ≤ H w) := by
    intro w hw j hj
    have h3 := (hH w hw).2 j
    constructor
    · intro h; exact h3.mp ⟨hj, h⟩
    · intro h; exact (h3.mpr h).2
  refine ⟨H, ?_, hiff⟩
  intro w hw
  have hb := (hH w hw).1
  have hpar : H w % 2 = (w / L + w % L) % 2 ∧ ab w (H w % 3) = true := by
    by_contra hc
    have h1 : S (w*K + H w) := (hiff w hw (H w) (by omega)).mpr (le_refl _)
    have h2 : S (w*K + (H w + 1)) := by
      refine hS (w*K + H w) (w*K + (H w + 1)) ?_ h1
      simp only [eg, decide_eq_true_eq]
      right; right; right
      refine ⟨lt_NK K N w _ hw (by omega), lt_NK K N w _ hw hb, ?_, ?_, ?_⟩
      · rw [dec_div K w _ hb, dec_div K w (H w) (by omega)]
      · rw [dec_mod K w _ hb, dec_mod K w (H w) (by omega)]
      · rw [dec_div K w (H w) (by omega), dec_mod K w (H w) (by omega)]; exact hc
    have h3 := (hiff w hw (H w + 1) hb).mp h2
    omega
  refine ⟨hb, hpar.1, hpar.2, ?_⟩
  intro w' hw' hadj
  by_contra hc
  have hpos : H w' + 1 < H w := by omega
  have h1 : S (w*K + H w) := (hiff w hw (H w) (by omega)).mpr (le_refl _)
  have h2 : S (w'*K + (H w - 1)) := by
    refine hS (w*K + H w) (w'*K + (H w - 1)) ?_ h1
    simp only [eg, decide_eq_true_eq]
    right; right; left
    refine ⟨lt_NK K N w _ hw (by omega), lt_NK K N w' _ hw' (by omega), ?_, Or.inr ?_⟩
    · rw [dec_mod K w' _ (by omega), dec_mod K w (H w) (by omega)]; omega
    · rw [dec_div K w' _ (by omega), dec_div K w (H w) (by omega)]; exact hadj
  have h3 := (hiff w' hw' (H w - 1) (by omega)).mp h2
  omega

def sel (s0 s1 s2 : ℕ) (i : ℕ) : ℕ := if i = 0 then s0 else if i = 1 then s1 else s2

theorem comb_plain (L K N : ℕ) (ab : ℕ → ℕ → Bool) (hK : 2 ≤ K) :
    np (eg L K N ab) (N*K+2) (N*K) (N*K+1) = true ↔ ∃ H, Valid L K N ab H := by
  constructor
  · intro hnp
    obtain ⟨H, hv, _⟩ := complete L K N ab (fun c => Pth (eg L K N ab) (N*K+2) (N*K) c) hK
      (fun a b he ha => Pth.via _ _ a (eg_lt L K N ab a b he) ha (Pth.edge a b he))
      (Pth.refl _)
      (fun hp => by
        have h1 := (np_false_iff (eg L K N ab) (N*K+2) (N*K) (N*K+1)).mpr hp
        rw [hnp] at h1; exact Bool.noConfusion h1)
    exact ⟨H, hv⟩
  · rintro ⟨H, hv⟩
    exact np_true_of_closed (eg L K N ab)
      (fun c => c = N*K ∨ (c < N*K ∧ c % K ≤ H (c / K))) (sound_closed L K N ab H hv) _ _ _
      (Or.inl rfl) (by omega)

theorem comb_pins (L K N : ℕ) (ab : ℕ → ℕ → Bool) (hK : 2 ≤ K) (wu wv x y : ℕ)
    (hwu : wu < N) (hwv : wv < N) (hx : x + 1 < K) (hy : y + 1 < K) :
    (∀ i, i < 3 → ∀ j, j < 3 → np (eg L K N ab) (N*K+2)
      (sel (N*K) (wu*K+x) (wv*K+y) i) (sel (N*K+1) (wu*K+(x+1)) (wv*K+(y+1)) j) = true) ↔
    ∃ H, Valid L K N ab H ∧ H wu = x ∧ H wv = y := by
  constructor
  · intro hnp
    obtain ⟨H, hv, hiff⟩ := complete L K N ab
      (fun c => ∃ i, i < 3 ∧ Pth (eg L K N ab) (N*K+2) (sel (N*K) (wu*K+x) (wv*K+y) i) c) hK
      (fun a b he ⟨i, hi, ha⟩ => ⟨i, hi, Pth.via _ _ a (eg_lt L K N ab a b he) ha (Pth.edge a b he)⟩)
      ⟨0, by omega, Pth.refl _⟩
      (fun ⟨i, hi, hp⟩ => by
        have h1 := (np_false_iff (eg L K N ab) (N*K+2) _ (N*K+1)).mpr hp
        have h2 := hnp i hi 0 (by omega)
        simp only [sel, ite_true] at h2 h1
        rw [h2] at h1; exact Bool.noConfusion h1)
    refine ⟨H, hv, ?_, ?_⟩
    · have h1 : x ≤ H wu := (hiff wu hwu x (by omega)).mp ⟨1, by omega, Pth.refl _⟩
      have h2 : ¬ (x + 1 ≤ H wu) := by
        intro hc
        obtain ⟨i, hi, hp⟩ := (hiff wu hwu (x+1) hx).mpr hc
        have h1 := (np_false_iff (eg L K N ab) (N*K+2) _ _).mpr hp
        have h2 := hnp i hi 1 (by omega)
        rw [show sel (N*K+1) (wu*K+(x+1)) (wv*K+(y+1)) 1 = wu*K+(x+1) from rfl] at h2
        rw [h2] at h1; exact Bool.noConfusion h1
      omega
    · have h1 : y ≤ H wv := (hiff wv hwv y (by omega)).mp ⟨2, by omega, Pth.refl _⟩
      have h2 : ¬ (y + 1 ≤ H wv) := by
        intro hc
        obtain ⟨i, hi, hp⟩ := (hiff wv hwv (y+1) hy).mpr hc
        have h1 := (np_false_iff (eg L K N ab) (N*K+2) _ _).mpr hp
        have h2 := hnp i hi 2 (by omega)
        rw [show sel (N*K+1) (wu*K+(x+1)) (wv*K+(y+1)) 2 = wv*K+(y+1) from rfl] at h2
        rw [h2] at h1; exact Bool.noConfusion h1
      omega
  · rintro ⟨H, hv, hu, hw⟩ i hi j hj
    have hsu : ∀ (w z : ℕ), w < N → z < K → z ≤ H w →
        (w*K+z = N*K ∨ (w*K+z < N*K ∧ (w*K+z) % K ≤ H ((w*K+z) / K))) := by
      intro w z hw hz hle
      right
      refine ⟨lt_NK K N w z hw hz, ?_⟩
      rw [dec_mod K w z hz, dec_div K w z hz]; exact hle
    have htu : ∀ (w z : ℕ), w < N → z < K → ¬ z ≤ H w →
        ¬ (w*K+z = N*K ∨ (w*K+z < N*K ∧ (w*K+z) % K ≤ H ((w*K+z) / K))) := by
      intro w z hw hz hle hc
      rcases hc with hc | ⟨_, hc⟩
      · have := lt_NK K N w z hw hz; omega
      · rw [dec_mod K w z hz, dec_div K w z hz] at hc; exact hle hc
    apply np_true_of_closed (eg L K N ab)
      (fun c => c = N*K ∨ (c < N*K ∧ c % K ≤ H (c / K))) (sound_closed L K N ab H hv)
    · unfold sel
      split_ifs
      · exact Or.inl rfl
      · exact hsu wu x hwu (by omega) (by omega)
      · exact hsu wv y hwv (by omega) (by omega)
    · unfold sel
      split_ifs
      · intro hc; omega
      · exact htu wu (x+1) hwu hx (by omega)
      · exact htu wv (y+1) hwv hy (by omega)

theorem bridge (h l : ℕ) (A : Fin (h+1) × Fin (l+1) → Fin 3 → Bool) (ab : ℕ → ℕ → Bool)
    (hab : ∀ (v : Fin (h+1) × Fin (l+1)) (c : Fin 3),
      ab (v.1.val*(l+1)+v.2.val) c.val = A v c)
    (u v : Fin (h+1) × Fin (l+1)) (a b : Fin 3) :
    (∃ H, Valid (l+1) (2*(h+l)+7) ((h+1)*(l+1)) ab H ∧
      H (u.1.val*(l+1)+u.2.val) % 3 = a.val ∧ H (v.1.val*(l+1)+v.2.val) % 3 = b.val) ↔
    ∃ f : Fin (h+1) × Fin (l+1) → Fin 3,
      ((∀ p q : Fin (h+1) × Fin (l+1),
        ((p.1 = q.1 ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) ∨
         (p.2 = q.2 ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val))) → f p ≠ f q) ∧
        ∀ w, A w (f w) = true) ∧ f u = a ∧ f v = b := by
  have hlt : ∀ p : Fin (h+1) × Fin (l+1), p.1.val*(l+1)+p.2.val < (h+1)*(l+1) :=
    fun p => lt_NK (l+1) (h+1) p.1.val p.2.val p.1.isLt p.2.isLt
  have hdv : ∀ p : Fin (h+1) × Fin (l+1), (p.1.val*(l+1)+p.2.val) / (l+1) = p.1.val :=
    fun p => dec_div (l+1) p.1.val p.2.val p.2.isLt
  have hmd : ∀ p : Fin (h+1) × Fin (l+1), (p.1.val*(l+1)+p.2.val) % (l+1) = p.2.val :=
    fun p => dec_mod (l+1) p.1.val p.2.val p.2.isLt
  constructor
  · rintro ⟨H, hv, hu, hw⟩
    refine ⟨fun p => ⟨H (p.1.val*(l+1)+p.2.val) % 3, Nat.mod_lt _ (by norm_num)⟩, ⟨?_, ?_⟩,
      Fin.ext hu, Fin.ext hw⟩
    · intro p q hadj heq
      have heq' : H (p.1.val*(l+1)+p.2.val) % 3 = H (q.1.val*(l+1)+q.2.val) % 3 :=
        congrArg Fin.val heq
      obtain ⟨_, pp, _, lp⟩ := hv _ (hlt p)
      obtain ⟨_, pq, _, lq⟩ := hv _ (hlt q)
      rw [hdv, hmd] at pp pq
      have hadj' : (p.1.val = q.1.val ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) ∨
         (p.2.val = q.2.val ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val)) := by
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Fin.val h1, h2⟩
        · exact Or.inr ⟨congrArg Fin.val h1, h2⟩
      have l1 := lp _ (hlt q) (by unfold adjI; rw [hdv, hmd, hdv, hmd]; exact hadj')
      have l2 := lq _ (hlt p) (by unfold adjI; rw [hdv, hmd, hdv, hmd]; omega)
      omega
    · intro w
      obtain ⟨_, _, aw, _⟩ := hv _ (hlt w)
      have := hab w ⟨H (w.1.val*(l+1)+w.2.val) % 3, Nat.mod_lt _ (by norm_num)⟩
      rw [← this]; exact aw
  · rintro ⟨f, ⟨hprop, hall⟩, hu, hw⟩
    obtain ⟨Hn, hHn⟩ := lift h l
      (fun i j => if hh : i < h+1 ∧ j < l+1 then (f (⟨i, hh.1⟩, ⟨j, hh.2⟩)).val else 0)
      (by
        intro i j hi hj
        rw [dif_pos (⟨by omega, by omega⟩ : i < h+1 ∧ j < l+1)]
        exact (f _).isLt)
      (by
        intro i j hi hj
        rw [dif_pos (⟨by omega, by omega⟩ : i < h+1 ∧ j < l+1),
          dif_pos (⟨by omega, by omega⟩ : i < h+1 ∧ j + 1 < l+1)]
        intro heq
        exact hprop (⟨i, by omega⟩, ⟨j, by omega⟩) (⟨i, by omega⟩, ⟨j+1, by omega⟩) (Or.inl ⟨rfl, Or.inl rfl⟩) (Fin.ext heq))
      (by
        intro i j hi hj
        rw [dif_pos (⟨by omega, by omega⟩ : i < h+1 ∧ j < l+1),
          dif_pos (⟨by omega, by omega⟩ : i + 1 < h+1 ∧ j < l+1)]
        intro heq
        exact hprop (⟨i, by omega⟩, ⟨j, by omega⟩) (⟨i+1, by omega⟩, ⟨j, by omega⟩) (Or.inr ⟨rfl, Or.inl rfl⟩) (Fin.ext heq))
    have hval : ∀ p : Fin (h+1) × Fin (l+1), Hn p.1.val p.2.val % 3 = (f p).val := by
      intro p
      have h3 := (hHn p.1.val p.2.val (by have := p.1.isLt; omega) (by have := p.2.isLt; omega)).2.2.1
      rw [dif_pos (⟨p.1.isLt, p.2.isLt⟩ : p.1.val < h+1 ∧ p.2.val < l+1)] at h3
      exact h3
    refine ⟨fun w => Hn (w / (l+1)) (w % (l+1)), ?_, ?_, ?_⟩
    · intro w hw
      have hi : w / (l+1) < h+1 := div_lt_N (l+1) (h+1) w hw
      have hj : w % (l+1) < l+1 := Nat.mod_lt _ (by omega)
      obtain ⟨s1, s2, s3, s4, s5⟩ := hHn (w / (l+1)) (w % (l+1)) (by omega) (by omega)
      refine ⟨?_, s2, ?_, ?_⟩
      · show Hn (w / (l+1)) (w % (l+1)) + 1 < 2*(h+l)+7
        omega
      · have h4 := hval (⟨w / (l+1), hi⟩, ⟨w % (l+1), hj⟩)
        have h5 := hab (⟨w / (l+1), hi⟩, ⟨w % (l+1), hj⟩) (f (⟨w / (l+1), hi⟩, ⟨w % (l+1), hj⟩))
        simp only [Nat.div_add_mod'] at h5 h4
        show ab w (Hn (w / (l+1)) (w % (l+1)) % 3) = true
        rw [h4, h5]
        exact hall _
      · intro w' hw' hadj
        have hi' : w' / (l+1) < h+1 := div_lt_N (l+1) (h+1) w' hw'
        have hj' : w' % (l+1) < l+1 := Nat.mod_lt _ (by omega)
        obtain ⟨t1, t2, t3, t4, t5⟩ := hHn (w' / (l+1)) (w' % (l+1)) (by omega) (by omega)
        show Hn (w / (l+1)) (w % (l+1)) ≤ Hn (w' / (l+1)) (w' % (l+1)) + 1
        rcases hadj with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩
        · rw [← e1, ← e2]; exact (s4 (by omega)).1
        · rw [e1, ← e2]; exact (t4 (by omega)).2
        · rw [← e1, ← e2]; exact (s5 (by omega)).1
        · rw [e1, ← e2]; exact (t5 (by omega)).2
    · show Hn ((u.1.val*(l+1)+u.2.val) / (l+1)) ((u.1.val*(l+1)+u.2.val) % (l+1)) % 3 = a.val
      rw [hdv, hmd, hval u, hu]
    · show Hn ((v.1.val*(l+1)+v.2.val) / (l+1)) ((v.1.val*(l+1)+v.2.val) % (l+1)) % 3 = b.val
      rw [hdv, hmd, hval v, hw]

def w0f (L K N : ℕ) (a b : ℕ) : ℕ :=
  if a = b then 3*N
  else if (a = N*K ∧ b < N*K ∧ b % K = 0) ∨
    (a < N*K ∧ b = N*K+1 ∧ a % K + 1 = K) ∨
    (a < N*K ∧ b < N*K ∧ b % K + 1 = a % K ∧ (b / K = a / K ∨
      (a / K / L = b / K / L ∧ (a / K % L + 1 = b / K % L ∨ b / K % L + 1 = a / K % L)) ∨
      (a / K % L = b / K % L ∧ (a / K / L + 1 = b / K / L ∨ b / K / L + 1 = a / K / L)))) then 3*N
  else if a < N*K ∧ b < N*K ∧ b / K = a / K ∧ b % K = a % K + 1 then
    (if a % K % 2 = (a / K / L + a / K % L) % 2 then 3 * (a / K) + a % K % 3 else 3*N)
  else 3*N+1

theorem w0_lt (L K N : ℕ) (a b : ℕ) : w0f L K N a b < 3*N+2 := by
  unfold w0f
  split_ifs with h1 h2 h3 h4
  · omega
  · omega
  · have := div_lt_N K N a h3.1
    omega
  · omega
  · omega

theorem w0_sem (L K N : ℕ) (Wd : ℕ → Bool) (hF : Wd (3*N) = false) (hT : Wd (3*N+1) = true)
    (a b : ℕ) : Wd (w0f L K N a b) = np (eg L K N (fun w c => Wd (3*w+c))) 0 a b := by
  have key : Wd (w0f L K N a b) = true ↔ (a ≠ b ∧ ¬ ((a = N*K ∧ b < N*K ∧ b % K = 0) ∨
    (a < N*K ∧ b = N*K+1 ∧ a % K + 1 = K) ∨
    (a < N*K ∧ b < N*K ∧ b % K + 1 = a % K ∧ (b / K = a / K ∨
      (a / K / L = b / K / L ∧ (a / K % L + 1 = b / K % L ∨ b / K % L + 1 = a / K % L)) ∨
      (a / K % L = b / K % L ∧ (a / K / L + 1 = b / K / L ∨ b / K / L + 1 = a / K / L)))) ∨
    (a < N*K ∧ b < N*K ∧ b / K = a / K ∧ b % K = a % K + 1 ∧
      ¬(a % K % 2 = (a / K / L + a / K % L) % 2 ∧ Wd (3 * (a / K) + a % K % 3) = true)))) := by
    unfold w0f
    split_ifs with h1 h2 h3 h4
    · rw [hF]; simp only [Bool.false_eq_true, false_iff]
      exact fun h => h.1 h1
    · rw [hF]; simp only [Bool.false_eq_true, false_iff]
      intro h
      apply h.2
      rcases h2 with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h2))
    · constructor
      · intro hw
        refine ⟨h1, ?_⟩
        rintro (hA | hB | hC | ⟨_, _, _, _, hD⟩)
        · exact h2 (Or.inl hA)
        · exact h2 (Or.inr (Or.inl hB))
        · exact h2 (Or.inr (Or.inr hC))
        · exact hD ⟨h4, hw⟩
      · rintro ⟨_, hn⟩
        by_contra hw
        exact hn (Or.inr (Or.inr (Or.inr ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, fun hh => hw hh.2⟩)))
    · rw [hF]; simp only [Bool.false_eq_true, false_iff]
      intro h
      exact h.2 (Or.inr (Or.inr (Or.inr ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, fun hh => h4 hh.1⟩)))
    · rw [hT]
      refine ⟨fun _ => ⟨h1, ?_⟩, fun _ => rfl⟩
      rintro (hA | hB | hC | ⟨q1, q2, q3, q4, _⟩)
      · exact h2 (Or.inl hA)
      · exact h2 (Or.inr (Or.inl hB))
      · exact h2 (Or.inr (Or.inr hC))
      · exact h3 ⟨q1, q2, q3, q4⟩
  rw [Bool.eq_iff_iff, key]
  simp only [np, eg, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]

def wireW (n M : ℕ) (w0 : ℕ → ℕ → ℕ) (t a b : ℕ) : ℕ :=
  if t = 0 then w0 a b else n + (2 * (M * (M * (t-1) + a) + b) + 1)

def gateW (n M : ℕ) (w0 : ℕ → ℕ → ℕ) (k : ℕ) : Gate :=
  if k % 2 = 0 then
    ⟨GateOp.or, [wireW n M w0 (k / 2 / M / M) (k / 2 / M % M) (k / 2 / M / M),
      wireW n M w0 (k / 2 / M / M) (k / 2 / M / M) (k / 2 % M)]⟩
  else ⟨GateOp.and, [wireW n M w0 (k / 2 / M / M) (k / 2 / M % M) (k / 2 % M), n + (k - 1)]⟩

theorem q_dec (M t a b : ℕ) (ha : a < M) (hb : b < M) :
    (M * (M * t + a) + b) % M = b ∧ (M * (M * t + a) + b) / M % M = a ∧
    (M * (M * t + a) + b) / M / M = t := by
  have hM : 0 < M := by omega
  have h1 : (M * (M * t + a) + b) / M = M * t + a := by
    rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hb, Nat.add_zero]
  refine ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb], ?_, ?_⟩
  · rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  · rw [h1, Nat.mul_add_div hM, Nat.div_eq_of_lt ha, Nat.add_zero]

theorem q_lt (M t a b : ℕ) (ht : t < M) (ha : a < M) (hb : b < M) :
    M * (M * t + a) + b < M * (M * M) := by
  have h0 : M * (t+1) ≤ M * M := Nat.mul_le_mul_left M ht
  have h0' : M * (t+1) = M * t + M := by ring
  have h2 : M * (M * t + a + 1) ≤ M * (M * M) := Nat.mul_le_mul_left M (by omega)
  have h3 : M * (M * t + a + 1) = M * (M * t + a) + M := by ring
  omega

theorem semW (n M : ℕ) (w0 : ℕ → ℕ → ℕ) (e : ℕ → ℕ → Bool) (W : ℕ → Bool)
    (hW : ∀ k, k < 2 * (M * (M * M)) →
      W (n + k) = (gateW n M w0 k).op.eval ((gateW n M w0 k).inputs.map W))
    (h0 : ∀ a b, a < M → b < M → W (w0 a b) = np e 0 a b) :
    ∀ t, t ≤ M → ∀ a b, a < M → b < M → W (wireW n M w0 t a b) = np e t a b := by
  intro t
  induction t with
  | zero =>
    intro _ a b ha hb
    unfold wireW
    rw [if_pos rfl]
    exact h0 a b ha hb
  | succ t ih =>
    intro ht a b ha hb
    obtain ⟨d1, d2, d3⟩ := q_dec M t a b ha hb
    have hq := q_lt M t a b (by omega) ha hb
    have e1 : wireW n M w0 (t+1) a b = n + (2 * (M * (M * t + a) + b) + 1) := by
      unfold wireW
      rw [if_neg (by omega : ¬ (t + 1 = 0)), Nat.add_sub_cancel]
    rw [e1]
    generalize M * (M * t + a) + b = q at d1 d2 d3 hq ⊢
    have g1 : gateW n M w0 (2*q+1) = ⟨GateOp.and, [wireW n M w0 t a b, n + 2*q]⟩ := by
      unfold gateW
      rw [if_neg (by omega : ¬ ((2*q+1) % 2 = 0)), (by omega : (2*q+1)/2 = q), d1, d2, d3,
        Nat.add_sub_cancel]
    have g0 : gateW n M w0 (2*q) = ⟨GateOp.or, [wireW n M w0 t a t, wireW n M w0 t t b]⟩ := by
      unfold gateW
      rw [if_pos (by omega : (2*q) % 2 = 0), (by omega : (2*q)/2 = q), d1, d2, d3]
    rw [hW (2*q+1) (by omega), g1]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq,
      Bool.and_true]
    rw [hW (2*q) (by omega), g0]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq,
      Bool.or_false]
    rw [ih (by omega) a b ha hb, ih (by omega) a t ha (by omega), ih (by omega) t b (by omega) hb]
    simp only [np]

theorem wire_lt (n M : ℕ) (w0 : ℕ → ℕ → ℕ) (hw0 : ∀ a b, w0 a b < n) (k a b : ℕ)
    (ha : a < M) (hb : b < M) : wireW n M w0 (k / 2 / M / M) a b < n + k := by
  unfold wireW
  split_ifs with h0
  · have := hw0 a b; omega
  · have a1 : M * (k / 2 / M) ≤ k / 2 := Nat.mul_div_le _ _
    have a2 : M * (k / 2 / M / M) ≤ k / 2 / M := Nat.mul_div_le _ _
    have a3 : M * (M * (k / 2 / M / M)) ≤ M * (k / 2 / M) := Nat.mul_le_mul_left M a2
    generalize k / 2 / M / M = t at a2 a3 h0 ⊢
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have a4 : M * (M * s + a + 1) ≤ M * (M * (s + 1)) := Nat.mul_le_mul_left M (by
      have : M * (s+1) = M * s + M := by ring
      omega)
    have a5 : M * (M * s + a + 1) = M * (M * s + a) + M := by ring
    rw [Nat.add_sub_cancel]
    omega

theorem rbW (n M : ℕ) (w0 : ℕ → ℕ → ℕ) (hw0 : ∀ a b, w0 a b < n) (k : ℕ)
    (hk : k < 2 * (M * (M * M))) : ∀ i ∈ (gateW n M w0 k).inputs, i < n + k := by
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hk
    · exact h
  have hq : k / 2 < M * (M * M) := by omega
  have ht1 : k / 2 / M < M * M := Nat.div_lt_of_lt_mul hq
  have ht : k / 2 / M / M < M := Nat.div_lt_of_lt_mul ht1
  have hx : k / 2 / M % M < M := Nat.mod_lt _ hM
  have hy : k / 2 % M < M := Nat.mod_lt _ hM
  unfold gateW
  split_ifs with hpar
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl
    · exact wire_lt n M w0 hw0 k _ _ hx ht
    · exact wire_lt n M w0 hw0 k _ _ ht hy
  · intro i hi
    simp at hi
    rcases hi with rfl | rfl
    · exact wire_lt n M w0 hw0 k _ _ hx hy
    · omega

theorem wireM_lt (n M : ℕ) (w0 : ℕ → ℕ → ℕ) (a b : ℕ) (ha : a < M) (hb : b < M) :
    wireW n M w0 M a b < n + 2 * (M * (M * M)) := by
  unfold wireW
  rw [if_neg (by omega : ¬ (M = 0))]
  have := q_lt M (M-1) a b (by omega) ha hb
  omega

def cj (B : ℕ → Bool) : ℕ → Bool
  | 0 => B 0 && B 1
  | m+1 => cj B m && B (m+2)

theorem cj7 (B : ℕ → Bool) : cj B 7 = true ↔ ∀ e, e < 9 → B e = true := by
  have e : cj B 7 = ((((((((B 0 && B 1) && B 2) && B 3) && B 4) && B 5) && B 6) && B 7) && B 8) :=
    rfl
  rw [e]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ e he
    interval_cases e <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
      h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩, h 7 (by omega)⟩, h 8 (by omega)⟩

def accv (ok c : ℕ → Bool) : ℕ → Bool
  | 0 => ok 0 && c 0
  | z+1 => accv ok c z || (ok (z+1) && c (z+1))

theorem accv_iff (ok c : ℕ → Bool) :
    ∀ z, accv ok c z = true ↔ ∃ z', z' ≤ z ∧ ok z' = true ∧ c z' = true := by
  intro z
  induction z with
  | zero =>
    simp only [accv, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨0, le_refl _, h1, h2⟩
    · rintro ⟨z', hz, h1, h2⟩
      have h0 : z' = 0 := by omega
      subst h0; exact ⟨h1, h2⟩
  | succ z ih =>
    simp only [accv, Bool.or_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro (⟨z', hz, h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨z', by omega, h1, h2⟩
      · exact ⟨z+1, le_refl _, h1, h2⟩
    · rintro ⟨z', hz, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hz) with h' | h'
      · exact Or.inl ⟨z', by omega, h1, h2⟩
      · subst h'; exact Or.inr ⟨h1, h2⟩

def gateT (base Fw Q : ℕ) (bitw : ℕ → ℕ → ℕ → ℕ) (okz : ℕ → ℕ → Bool) (k : ℕ) : Gate :=
  if k % 9 = 0 then ⟨GateOp.and, [bitw (k / 9 / Q) (k / 9 % Q) 0, bitw (k / 9 / Q) (k / 9 % Q) 1]⟩
  else if k % 9 < 8 then
    ⟨GateOp.and, [base + (k - 1), bitw (k / 9 / Q) (k / 9 % Q) (k % 9 + 1)]⟩
  else ⟨GateOp.or, [if k / 9 % Q = 0 then Fw else base + (k - 9),
    if okz (k / 9 / Q) (k / 9 % Q) = true then base + (k - 1) else Fw]⟩

theorem semT (base Fw Q P : ℕ) (bitw : ℕ → ℕ → ℕ → ℕ) (okz : ℕ → ℕ → Bool) (W : ℕ → Bool)
    (hW : ∀ k, k < 9 * (P * Q) → W (base + k) =
      (gateT base Fw Q bitw okz k).op.eval ((gateT base Fw Q bitw okz k).inputs.map W))
    (hF : W Fw = false) :
    ∀ p, p < P → ∀ z, z < Q → W (base + (9 * (Q * p + z) + 8)) =
      accv (okz p) (fun z' => cj (fun e => W (bitw p z' e)) 7) z := by
  intro p hp
  have hdec : ∀ z, z < Q → (Q * p + z) / Q = p ∧ (Q * p + z) % Q = z ∧ Q * p + z < P * Q := by
    intro z hz
    have hQ : 0 < Q := by omega
    refine ⟨by rw [Nat.mul_add_div hQ, Nat.div_eq_of_lt hz, Nat.add_zero],
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hz], ?_⟩
    have h1 : Q * (p + 1) ≤ Q * P := Nat.mul_le_mul_left Q hp
    have h2 : Q * (p + 1) = Q * p + Q := by ring
    have h3 : Q * P = P * Q := Nat.mul_comm _ _
    omega
  have hchain : ∀ z, z < Q → ∀ m, m ≤ 7 →
      W (base + (9 * (Q * p + z) + m)) = cj (fun e => W (bitw p z e)) m := by
    intro z hz
    obtain ⟨d1, d2, d3⟩ := hdec z hz
    generalize Q * p + z = β at d1 d2 d3 ⊢
    intro m
    induction m with
    | zero =>
      intro _
      rw [hW _ (by omega)]
      unfold gateT
      rw [if_pos (by omega : (9 * β + 0) % 9 = 0), (by omega : (9 * β + 0) / 9 = β), d1, d2]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq,
        Bool.and_true, cj]
    | succ m ih =>
      intro hm
      rw [hW _ (by omega)]
      unfold gateT
      rw [if_neg (by omega : ¬ (9 * β + (m+1)) % 9 = 0),
        if_pos (by omega : (9 * β + (m+1)) % 9 < 8),
        (by omega : (9 * β + (m+1)) / 9 = β), (by omega : (9 * β + (m+1)) % 9 = m+1),
        (by omega : 9 * β + (m+1) - 1 = 9 * β + m), d1, d2]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq,
        Bool.and_true, cj]
      rw [ih (by omega)]
  intro z
  induction z with
  | zero =>
    intro hz
    have hc := hchain 0 hz 7 (le_refl _)
    obtain ⟨d1, d2, d3⟩ := hdec 0 hz
    generalize Q * p + 0 = β at d1 d2 d3 hc ⊢
    rw [hW _ (by omega)]
    unfold gateT
    rw [if_neg (by omega : ¬ (9 * β + 8) % 9 = 0), if_neg (by omega : ¬ (9 * β + 8) % 9 < 8),
      (by omega : (9 * β + 8) / 9 = β), (by omega : 9 * β + 8 - 1 = 9 * β + 7), d1, d2,
      if_pos rfl]
    cases hok : okz p 0 <;> simp [GateOp.eval, hF, hc, accv, hok]
  | succ z ih =>
    intro hz
    have hc := hchain (z+1) hz 7 (le_refl _)
    have ih' := ih (by omega)
    obtain ⟨d1, d2, d3⟩ := hdec (z+1) hz
    have hprev : 9 * (Q * p + (z+1)) + 8 - 9 = 9 * (Q * p + z) + 8 := by omega
    generalize Q * p + (z+1) = β at d1 d2 d3 hc hprev ⊢
    rw [hW _ (by omega)]
    unfold gateT
    rw [if_neg (by omega : ¬ (9 * β + 8) % 9 = 0), if_neg (by omega : ¬ (9 * β + 8) % 9 < 8),
      (by omega : (9 * β + 8) / 9 = β), (by omega : 9 * β + 8 - 1 = 9 * β + 7), d1, d2,
      if_neg (by omega : ¬ (z + 1 = 0)), hprev]
    cases hok : okz p (z+1) <;> simp [GateOp.eval, hF, hc, accv, hok, ih']

theorem rbT (base Fw Q P : ℕ) (bitw : ℕ → ℕ → ℕ → ℕ) (okz : ℕ → ℕ → Bool) (hFw : Fw < base)
    (hbit : ∀ p z e, p < P → z < Q → bitw p z e < base) (k : ℕ) (hk : k < 9 * (P * Q)) :
    ∀ i ∈ (gateT base Fw Q bitw okz k).inputs, i < base + k := by
  have hβ : k / 9 < Q * P := by rw [Nat.mul_comm]; omega
  have hp : k / 9 / Q < P := Nat.div_lt_of_lt_mul hβ
  have hQ : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · subst h; simp at hβ
    · exact h
  have hz : k / 9 % Q < Q := Nat.mod_lt _ hQ
  have b0 := hbit (k / 9 / Q) (k / 9 % Q) 0 hp hz
  have b1 := hbit (k / 9 / Q) (k / 9 % Q) 1 hp hz
  have b2 := hbit (k / 9 / Q) (k / 9 % Q) (k % 9 + 1) hp hz
  unfold gateT
  intro i hi
  split_ifs at hi <;> simp at hi <;> rcases hi with rfl | rfl <;> omega

def gateAll (n M : ℕ) (w0 : ℕ → ℕ → ℕ) (Fw Q : ℕ) (bitw : ℕ → ℕ → ℕ → ℕ) (okz : ℕ → ℕ → Bool)
    (k : ℕ) : Gate :=
  if k < 2 * (M * (M * M)) then gateW n M w0 k
  else gateT (n + 2 * (M * (M * M))) Fw Q bitw okz (k - 2 * (M * (M * M)))

theorem mono_all (n M : ℕ) (w0 : ℕ → ℕ → ℕ) (Fw Q : ℕ) (bitw : ℕ → ℕ → ℕ → ℕ)
    (okz : ℕ → ℕ → Bool) (k : ℕ) :
    (gateAll n M w0 Fw Q bitw okz k).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
    (gateAll n M w0 Fw Q bitw okz k).inputs.length ≤ 2 := by
  unfold gateAll gateW gateT
  split_ifs <;> simp

def srcF (N K R p z : ℕ) : ℕ → ℕ :=
  sel (N*K) ((p / (3*N) / 3)*K + z / R) ((p % (3*N) / 3)*K + z % R)

def tgtF (N K R p z : ℕ) : ℕ → ℕ :=
  sel (N*K+1) ((p / (3*N) / 3)*K + (z / R + 1)) ((p % (3*N) / 3)*K + (z % R + 1))

def bitF (n M : ℕ) (w0 : ℕ → ℕ → ℕ) (N K R p z e : ℕ) : ℕ :=
  wireW n M w0 M (srcF N K R p z (e / 3)) (tgtF N K R p z (e % 3))

def okF (N R p z : ℕ) : Bool :=
  decide (z / R % 3 = p / (3*N) % 3 ∧ z % R % 3 = p % (3*N) % 3)

theorem src_lt (N K R p z i : ℕ) (hK : K = R + 1) (hR : 0 < R) (hN : 0 < N)
    (hp : p < 3*N*(3*N)) (hz : z < R*R) :
    srcF N K R p z i < N*K+2 ∧ tgtF N K R p z i < N*K+2 := by
  have h1 : p / (3*N) < 3*N := Nat.div_lt_of_lt_mul hp
  have h2 : p % (3*N) < 3*N := Nat.mod_lt _ (by omega)
  have h3 : z / R < R := Nat.div_lt_of_lt_mul hz
  have h4 : z % R < R := Nat.mod_lt _ hR
  have a1 := lt_NK K N (p / (3*N) / 3) (z / R + 1) (by omega) (by omega)
  have a2 := lt_NK K N (p % (3*N) / 3) (z % R + 1) (by omega) (by omega)
  unfold srcF tgtF sel
  constructor <;> split_ifs <;> omega

def cN (L K N R : ℕ) : Circuit :=
  ⟨(List.range ((2*((N*K+2)*((N*K+2)*(N*K+2)))) + 9*((3*N*(3*N))*(R*R)))).map (gateAll (3*N+2) (N*K+2) (w0f L K N) (3*N) (R*R) (bitF (3*N+2) (N*K+2) (w0f L K N) N K R) (okF N R)),
   wireW (3*N+2) (N*K+2) (w0f L K N) (N*K+2) (N*K) (N*K+1)⟩

def tapN (N K R wu a wv b : ℕ) : ℕ :=
  ((3*N+2) + (2*((N*K+2)*((N*K+2)*(N*K+2))))) + (9*((R*R)*(3*N*(3*wu+a)+(3*wv+b)) + ((R*R)-1)) + 8)

theorem rb_cN (L K N R : ℕ) (hK : K = R + 1) (hR : 6 ≤ R) (hN : 0 < N) :
    ∀ k, k < ((2*((N*K+2)*((N*K+2)*(N*K+2)))) + 9*((3*N*(3*N))*(R*R))) → ∀ i ∈ ((gateAll (3*N+2) (N*K+2) (w0f L K N) (3*N) (R*R) (bitF (3*N+2) (N*K+2) (w0f L K N) N K R) (okF N R)) k).inputs, i < (3*N+2) + k := by
  intro k hk
  unfold gateAll
  split_ifs with hlt
  · exact rbW (3*N+2) (N*K+2) (w0f L K N) (w0_lt L K N) k hlt
  · intro i hi
    have h1 := rbT ((3*N+2) + (2*((N*K+2)*((N*K+2)*(N*K+2))))) (3*N) (R*R) (3*N*(3*N)) (bitF (3*N+2) (N*K+2) (w0f L K N) N K R) (okF N R) (by omega)
      (fun p z e hp hz => wireM_lt (3*N+2) (N*K+2) (w0f L K N) _ _
        (src_lt N K R p z (e / 3) hK (by omega) hN hp hz).1
        (src_lt N K R p z (e % 3) hK (by omega) hN hp hz).2)
      (k - (2*((N*K+2)*((N*K+2)*(N*K+2))))) (by omega) i hi
    omega

theorem size_bound (N K R : ℕ) (hK : K = R + 1) (hR : 6 ≤ R) (hN : 0 < N) :
    ((2*((N*K+2)*((N*K+2)*(N*K+2)))) + 9*((3*N*(3*N))*(R*R))) ≤ 12*(N*K+2)^3 := by
  have h7 : 1*7 ≤ N*K := Nat.mul_le_mul hN (by omega)
  have hNR : N*R ≤ N*K := Nat.mul_le_mul_left N (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = N*K+2 := ⟨_, rfl⟩
  rw [← hM]
  have hNR' : N*R ≤ M := by omega
  have e1 : (3*N*(3*N))*(R*R) = 9*((N*R)*(N*R)) := by ring
  have e2 : (N*R)*(N*R) ≤ M*M := Nat.mul_le_mul hNR' hNR'
  have e3 : 9*(M*M) ≤ M*(M*M) := Nat.mul_le_mul_right _ (by omega)
  have e4 : M^3 = M*(M*M) := by ring
  rw [e1, e4]
  omega

theorem circ_struct (L K N R : ℕ) (hK : K = R + 1) (hR : 6 ≤ R) (hN : 0 < N) :
    PEqualNP.MetaComplexity.Monotone2 (cN L K N R) ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*N+2) (cN L K N R) ∧
    (cN L K N R).size ≤ 12*(N*K+2)^3 ∧ (cN L K N R).output < 3*N+2 + (cN L K N R).size ∧
    ∀ wu a wv b, wu < N → a < 3 → wv < N → b < 3 →
      tapN N K R wu a wv b < 3*N+2 + (cN L K N R).size := by
  have hsize : (cN L K N R).size = ((2*((N*K+2)*((N*K+2)*(N*K+2)))) + 9*((3*N*(3*N))*(R*R))) := by simp [Circuit.size, cN]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [cN, List.mem_map, List.mem_range] at hg
    obtain ⟨k, _, rfl⟩ := hg
    exact mono_all _ _ _ _ _ _ _ k
  · intro j hj i hi
    have hj' : j < ((2*((N*K+2)*((N*K+2)*(N*K+2)))) + 9*((3*N*(3*N))*(R*R))) := by rw [← hsize]; exact hj
    have hga : PEqualNP.MetaComplexity.NestedCover.gateAt (cN L K N R) j = (gateAll (3*N+2) (N*K+2) (w0f L K N) (3*N) (R*R) (bitF (3*N+2) (N*K+2) (w0f L K N) N K R) (okF N R)) j := by
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, cN, List.getD_eq_getElem?_getD, hj']
    rw [hga] at hi
    exact rb_cN L K N R hK hR hN j hj' i hi
  · rw [hsize]; exact size_bound N K R hK hR hN
  · rw [hsize]
    have h7 : 1*7 ≤ N*K := Nat.mul_le_mul hN (by omega)
    have := wireM_lt (3*N+2) (N*K+2) (w0f L K N) (N*K) (N*K+1) (by omega) (by omega)
    show wireW (3*N+2) (N*K+2) (w0f L K N) (N*K+2) (N*K) (N*K+1) < _
    omega
  · intro wu a wv b hwu ha hwv hb
    rw [hsize]
    unfold tapN
    have h1 : 3*N*(3*wu+a+1) ≤ 3*N*(3*N) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 3*N*(3*wu+a+1) = 3*N*(3*wu+a) + 3*N := by ring
    have h3 : (R*R) * (3*N*(3*wu+a)+(3*wv+b) + 1) ≤ (R*R) * (3*N*(3*N)) := Nat.mul_le_mul_left _ (by omega)
    have h4 : (R*R) * (3*N*(3*wu+a)+(3*wv+b) + 1) = (R*R) * (3*N*(3*wu+a)+(3*wv+b)) + (R*R) := by ring
    have h5 : (R*R) * (3*N*(3*N)) = (3*N*(3*N)) * (R*R) := Nat.mul_comm _ _
    have h6 : 0 < (R*R) := Nat.mul_pos (by omega) (by omega)
    omega

theorem circ_sem (L K N R : ℕ) (hK : K = R + 1) (hR : 6 ≤ R) (hN : 0 < N) (x : List Bool)
    (hx : x.length = 3*N+2) (hxF : x.getD (3*N) false = false)
    (hxT : x.getD (3*N+1) false = true) :
    (((cN L K N R).wires x).getD (cN L K N R).output false = true ↔
      ∃ H, Valid L K N (fun w c => x.getD (3*w+c) false) H) ∧
    ∀ wu a wv b, wu < N → a < 3 → wv < N → b < 3 →
      (((cN L K N R).wires x).getD (tapN N K R wu a wv b) false = true ↔
        ∃ H, Valid L K N (fun w c => x.getD (3*w+c) false) H ∧ H wu % 3 = a ∧ H wv % 3 = b) := by
  have hrb := rb_cN L K N R hK hR hN
  have key := wires_spec (gateAll (3*N+2) (N*K+2) (w0f L K N) (3*N) (R*R) (bitF (3*N+2) (N*K+2) (w0f L K N) N K R) (okF N R)) (wireW (3*N+2) (N*K+2) (w0f L K N) (N*K+2) (N*K) (N*K+1)) x ((2*((N*K+2)*((N*K+2)*(N*K+2)))) + 9*((3*N*(3*N))*(R*R)))
    (by rw [hx]; exact hrb)
  rw [hx] at key
  obtain ⟨W, hWd⟩ : ∃ W : ℕ → Bool, W = fun i => ((cN L K N R).wires x).getD i false := ⟨_, rfl⟩
  have conv : ∀ i, ((cN L K N R).wires x).getD i false = W i := by
    subst hWd; intro i; rfl
  have hWall : ∀ k, k < ((2*((N*K+2)*((N*K+2)*(N*K+2)))) + 9*((3*N*(3*N))*(R*R))) → W ((3*N+2) + k) = ((gateAll (3*N+2) (N*K+2) (w0f L K N) (3*N) (R*R) (bitF (3*N+2) (N*K+2) (w0f L K N) N K R) (okF N R)) k).op.eval (((gateAll (3*N+2) (N*K+2) (w0f L K N) (3*N) (R*R) (bitF (3*N+2) (N*K+2) (w0f L K N) N K R) (okF N R)) k).inputs.map W) := by
    subst hWd; exact key.2.2
  have hWin : ∀ i, i < (3*N+2) → W i = x.getD i false := by
    subst hWd; exact key.2.1
  have h7 : 1*7 ≤ N*K := Nat.mul_le_mul hN (by omega)
  have hW1 : ∀ k, k < (2*((N*K+2)*((N*K+2)*(N*K+2)))) → W ((3*N+2) + k) =
      (gateW (3*N+2) (N*K+2) (w0f L K N) k).op.eval ((gateW (3*N+2) (N*K+2) (w0f L K N) k).inputs.map W) := by
    intro k hk
    have h1 := hWall k (by omega)
    unfold gateAll at h1
    rw [if_pos hk] at h1
    exact h1
  have hW2 : ∀ k, k < 9 * ((3*N*(3*N)) * (R*R)) → W (((3*N+2) + (2*((N*K+2)*((N*K+2)*(N*K+2))))) + k) =
      (gateT ((3*N+2) + (2*((N*K+2)*((N*K+2)*(N*K+2))))) (3*N) (R*R) (bitF (3*N+2) (N*K+2) (w0f L K N) N K R) (okF N R) k).op.eval
        ((gateT ((3*N+2) + (2*((N*K+2)*((N*K+2)*(N*K+2))))) (3*N) (R*R) (bitF (3*N+2) (N*K+2) (w0f L K N) N K R) (okF N R) k).inputs.map W) := by
    intro k hk
    have h1 := hWall ((2*((N*K+2)*((N*K+2)*(N*K+2)))) + k) (by omega)
    unfold gateAll at h1
    rw [if_neg (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc] at h1
    exact h1
  have hWF : W (3*N) = false := by rw [hWin _ (by omega)]; exact hxF
  have h0 : ∀ a b, a < (N*K+2) → b < (N*K+2) → W (w0f L K N a b) =
      np (eg L K N (fun w c => x.getD (3*w+c) false)) 0 a b := by
    intro a b _ _
    rw [hWin _ (w0_lt L K N a b)]
    exact w0_sem L K N (fun i => x.getD i false) hxF hxT a b
  have hsem := semW (3*N+2) (N*K+2) (w0f L K N) (eg L K N (fun w c => x.getD (3*w+c) false)) W hW1 h0
  constructor
  · rw [conv]
    show W (wireW (3*N+2) (N*K+2) (w0f L K N) (N*K+2) (N*K) (N*K+1)) = true ↔ _
    rw [hsem (N*K+2) (le_refl _) (N*K) (N*K+1) (by omega) (by omega)]
    exact comb_plain L K N _ (by omega)
  · intro wu a wv b hwu ha hwv hb
    rw [conv]
    unfold tapN
    have hpP : 3*N*(3*wu+a)+(3*wv+b) < (3*N*(3*N)) := by
      have h1 : 3*N*(3*wu+a+1) ≤ 3*N*(3*N) := Nat.mul_le_mul_left _ (by omega)
      have h2 : 3*N*(3*wu+a+1) = 3*N*(3*wu+a) + 3*N := by ring
      omega
    have hpd1 : (3*N*(3*wu+a)+(3*wv+b)) / (3*N) = 3*wu+a := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hpd2 : (3*N*(3*wu+a)+(3*wv+b)) % (3*N) = 3*wv+b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    generalize 3*N*(3*wu+a)+(3*wv+b) = p at hpP hpd1 hpd2 ⊢
    have hQ : 0 < (R*R) := Nat.mul_pos (by omega) (by omega)
    rw [semT ((3*N+2) + (2*((N*K+2)*((N*K+2)*(N*K+2))))) (3*N) (R*R) (3*N*(3*N)) (bitF (3*N+2) (N*K+2) (w0f L K N) N K R) (okF N R) W hW2 hWF p hpP ((R*R) - 1) (by omega), accv_iff]
    have hbitsem : ∀ z, z < (R*R) → (cj (fun e => W ((bitF (3*N+2) (N*K+2) (w0f L K N) N K R) p z e)) 7 = true ↔
        ∃ H, Valid L K N (fun w c => x.getD (3*w+c) false) H ∧ H wu = z / R ∧ H wv = z % R) := by
      intro z hz
      have h3 : z / R < R := Nat.div_lt_of_lt_mul hz
      have h4 : z % R < R := Nat.mod_lt _ (by omega)
      have hsrc : srcF N K R p z = sel (N*K) (wu*K + z / R) (wv*K + z % R) := by
        unfold srcF
        rw [hpd1, hpd2, (by omega : (3*wu+a)/3 = wu), (by omega : (3*wv+b)/3 = wv)]
      have htgt : tgtF N K R p z = sel (N*K+1) (wu*K + (z / R + 1)) (wv*K + (z % R + 1)) := by
        unfold tgtF
        rw [hpd1, hpd2, (by omega : (3*wu+a)/3 = wu), (by omega : (3*wv+b)/3 = wv)]
      rw [cj7, ← comb_pins L K N _ (by omega) wu wv (z / R) (z % R) hwu hwv (by omega) (by omega)]
      have hbit : ∀ e, W ((bitF (3*N+2) (N*K+2) (w0f L K N) N K R) p z e) = np (eg L K N (fun w c => x.getD (3*w+c) false)) (N*K+2)
          (sel (N*K) (wu*K + z / R) (wv*K + z % R) (e / 3))
          (sel (N*K+1) (wu*K + (z / R + 1)) (wv*K + (z % R + 1)) (e % 3)) := by
        intro e
        unfold bitF
        rw [hsem (N*K+2) (le_refl _) _ _ (src_lt N K R p z (e / 3) hK (by omega) hN hpP hz).1
          (src_lt N K R p z (e % 3) hK (by omega) hN hpP hz).2, hsrc, htgt]
      constructor
      · intro h i hi j hj
        have h1 := h (3*i+j) (by omega)
        rw [hbit, (by omega : (3*i+j)/3 = i), (by omega : (3*i+j) % 3 = j)] at h1
        exact h1
      · intro h e he
        rw [hbit]
        exact h (e / 3) (by omega) (e % 3) (by omega)
    constructor
    · rintro ⟨z, hz, hok, hcj⟩
      obtain ⟨H, hv, h1, h2⟩ := (hbitsem z (by omega)).mp hcj
      simp only [okF, decide_eq_true_eq, hpd1, hpd2] at hok
      exact ⟨H, hv, by omega, by omega⟩
    · rintro ⟨H, hv, h1, h2⟩
      have b1 := (hv wu hwu).1
      have b2 := (hv wv hwv).1
      have d1 : (R * H wu + H wv) / R = H wu := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have d2 : (R * H wu + H wv) % R = H wv := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have d3 : R * H wu + H wv < R * R := by
        have h5 : R * (H wu + 1) ≤ R * R := Nat.mul_le_mul_left R (by omega)
        have h6 : R * (H wu + 1) = R * H wu + R := by ring
        omega
      refine ⟨R * H wu + H wv, by omega, ?_, ?_⟩
      · simp only [okF, decide_eq_true_eq, hpd1, hpd2, d1, d2]
        omega
      · exact (hbitsem _ d3).mpr ⟨H, hv, d1.symm, d2.symm⟩

theorem flat_getD (m : ℕ) : ∀ (n : ℕ) (g : Fin n → List Bool), (∀ i, (g i).length = m) →
    ((List.ofFn g).flatten).length = n*m ∧
    ∀ (i : Fin n) (j : ℕ), j < m →
      ((List.ofFn g).flatten).getD (i.val*m + j) false = (g i).getD j false := by
  intro n
  induction n with
  | zero => intro g _; exact ⟨by simp, fun i => i.elim0⟩
  | succ n ih =>
    intro g hg
    obtain ⟨hl, hget⟩ := ih (fun i => g i.succ) (fun i => hg i.succ)
    rw [List.ofFn_succ, List.flatten_cons]
    refine ⟨by rw [List.length_append, hl, hg 0]; ring, ?_⟩
    intro i j hj
    refine Fin.cases ?_ ?_ i
    · rw [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
      exact List.getD_append _ _ _ _ (by rw [hg 0]; exact hj)
    · intro i'
      have e : (i'.succ).val * m + j = m + (i'.val * m + j) := by
        rw [Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega
      rw [e, List.getD_append_right _ _ _ _ (by rw [hg 0]; omega), hg 0, Nat.add_sub_cancel_left]
      exact hget i' j hj

theorem word_spec (h l : ℕ) (A : Fin (h+1) × Fin (l+1) → Fin 3 → Bool) :
    (((List.ofFn (fun i : Fin (h+1) => (List.ofFn (fun j : Fin (l+1) => List.ofFn (A (i,j)))).flatten)).flatten) ++ [false,true]).length = 3*((h+1)*(l+1))+2 ∧
    (((List.ofFn (fun i : Fin (h+1) => (List.ofFn (fun j : Fin (l+1) => List.ofFn (A (i,j)))).flatten)).flatten) ++ [false,true]).getD (3*((h+1)*(l+1))) false = false ∧
    (((List.ofFn (fun i : Fin (h+1) => (List.ofFn (fun j : Fin (l+1) => List.ofFn (A (i,j)))).flatten)).flatten) ++ [false,true]).getD (3*((h+1)*(l+1))+1) false = true ∧
    ∀ (v : Fin (h+1) × Fin (l+1)) (c : Fin 3),
      (((List.ofFn (fun i : Fin (h+1) => (List.ofFn (fun j : Fin (l+1) => List.ofFn (A (i,j)))).flatten)).flatten) ++ [false,true]).getD (3*(v.1.val*(l+1)+v.2.val)+c.val) false = A v c := by
  have inner := fun i : Fin (h+1) =>
    flat_getD 3 (l+1) (fun j : Fin (l+1) => List.ofFn (A (i,j))) (fun j => List.length_ofFn)
  obtain ⟨ol, og⟩ := flat_getD ((l+1)*3) (h+1)
    (fun i : Fin (h+1) => (List.ofFn (fun j : Fin (l+1) => List.ofFn (A (i,j)))).flatten)
    (fun i => (inner i).1)
  have hlen : ((List.ofFn (fun i : Fin (h+1) => (List.ofFn (fun j : Fin (l+1) => List.ofFn (A (i,j)))).flatten)).flatten).length = 3*((h+1)*(l+1)) := by rw [ol]; ring
  generalize ((List.ofFn (fun i : Fin (h+1) => (List.ofFn (fun j : Fin (l+1) => List.ofFn (A (i,j)))).flatten)).flatten) = fl at og hlen ⊢
  refine ⟨by rw [List.length_append, hlen]; rfl, ?_, ?_, ?_⟩
  · rw [List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self]; rfl
  · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]; rfl
  · intro v c
    have hv := lt_NK (l+1) (h+1) v.1.val v.2.val v.1.isLt v.2.isLt
    have hc := c.isLt
    have hv2 := v.2.isLt
    rw [List.getD_append _ _ _ _ (by rw [hlen]; omega)]
    have e : 3*(v.1.val*(l+1)+v.2.val)+c.val = v.1.val*((l+1)*3) + (v.2.val*3 + c.val) := by ring
    rw [e, og v.1 (v.2.val*3+c.val) (by omega), (inner v.1).2 v.2 c.val c.isLt]
    simp [List.getD_eq_getElem?_getD]
    fin_cases c <;> rfl

theorem main (h l : ℕ) :
    ∃ (C : Circuit) (tap : Fin (h+1) × Fin (l+1) → Fin 3 → Fin (h+1) × Fin (l+1) → Fin 3 → ℕ),
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (3*((h+1)*(l+1))+2) C ∧
      C.size ≤ 12*((h+1)*(l+1)*(2*(h+l)+7)+2)^3 ∧ C.output < 3*((h+1)*(l+1))+2+C.size ∧
      (∀ u a v b, tap u a v b < 3*((h+1)*(l+1))+2+C.size) ∧
      ∀ A : Fin (h+1) × Fin (l+1) → Fin 3 → Bool,
        ((C.wires (((List.ofFn (fun i : Fin (h+1) => (List.ofFn (fun j : Fin (l+1) => List.ofFn (A (i,j)))).flatten)).flatten) ++ [false,true])).getD C.output false = true ↔
          ∃ f : Fin (h+1) × Fin (l+1) → Fin 3, (∀ p q : Fin (h+1) × Fin (l+1),
        ((p.1 = q.1 ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) ∨
         (p.2 = q.2 ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val))) → f p ≠ f q) ∧ ∀ v, A v (f v) = true) ∧
        ∀ u a v b, ((C.wires (((List.ofFn (fun i : Fin (h+1) => (List.ofFn (fun j : Fin (l+1) => List.ofFn (A (i,j)))).flatten)).flatten) ++ [false,true])).getD (tap u a v b) false = true ↔
          ∃ f : Fin (h+1) × Fin (l+1) → Fin 3,
            ((∀ p q : Fin (h+1) × Fin (l+1),
        ((p.1 = q.1 ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) ∨
         (p.2 = q.2 ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val))) → f p ≠ f q) ∧ ∀ v, A v (f v) = true) ∧ f u = a ∧ f v = b) := by
  have hN : 0 < (h+1)*(l+1) := Nat.mul_pos (by omega) (by omega)
  have hlt : ∀ p : Fin (h+1) × Fin (l+1), p.1.val*(l+1)+p.2.val < (h+1)*(l+1) :=
    fun p => lt_NK (l+1) (h+1) p.1.val p.2.val p.1.isLt p.2.isLt
  obtain ⟨s1, s2, s3, s4, s5⟩ := circ_struct (l+1) (2*(h+l)+7) ((h+1)*(l+1)) (2*(h+l)+6)
    (by omega) (by omega) hN
  refine ⟨cN (l+1) (2*(h+l)+7) ((h+1)*(l+1)) (2*(h+l)+6),
    fun u a v b => tapN ((h+1)*(l+1)) (2*(h+l)+7) (2*(h+l)+6)
      (u.1.val*(l+1)+u.2.val) a.val (v.1.val*(l+1)+v.2.val) b.val,
    s1, s2, s3, s4, fun u a v b => s5 _ _ _ _ (hlt u) a.isLt (hlt v) b.isLt, ?_⟩
  intro A
  obtain ⟨w1, w2, w3, w4⟩ := word_spec h l A
  obtain ⟨c1, c2⟩ := circ_sem (l+1) (2*(h+l)+7) ((h+1)*(l+1)) (2*(h+l)+6)
    (by omega) (by omega) hN (((List.ofFn (fun i : Fin (h+1) => (List.ofFn (fun j : Fin (l+1) => List.ofFn (A (i,j)))).flatten)).flatten) ++ [false,true]) w1 w2 w3
  have hbr := bridge h l A (fun w c => (((List.ofFn (fun i : Fin (h+1) => (List.ofFn (fun j : Fin (l+1) => List.ofFn (A (i,j)))).flatten)).flatten) ++ [false,true]).getD (3*w+c) false) w4
  constructor
  · rw [c1]
    constructor
    · rintro ⟨H, hv⟩
      obtain ⟨f, hg, _, _⟩ := (hbr (0, 0) (0, 0)
        ⟨H (((0 : Fin (h+1)), (0 : Fin (l+1))).1.val*(l+1)+((0 : Fin (h+1)), (0 : Fin (l+1))).2.val) % 3,
          Nat.mod_lt _ (by norm_num)⟩
        ⟨H (((0 : Fin (h+1)), (0 : Fin (l+1))).1.val*(l+1)+((0 : Fin (h+1)), (0 : Fin (l+1))).2.val) % 3,
          Nat.mod_lt _ (by norm_num)⟩).mp ⟨H, hv, rfl, rfl⟩
      exact ⟨f, hg⟩
    · rintro ⟨f, hg⟩
      obtain ⟨H, hv, _, _⟩ := (hbr (0, 0) (0, 0) (f (0, 0)) (f (0, 0))).mpr ⟨f, hg, rfl, rfl⟩
      exact ⟨H, hv⟩
  · intro u a v b
    exact (c2 _ _ _ _ (hlt u) a.isLt (hlt v) b.isLt).trans (hbr u v a b)

end PEqualNP.Outside.L_lib_1765

theorem PEqualNP.Outside.L_lib_1765 : (∀ (h l : Nat),
  let I := Fin (h+1)
  let J := Fin (l+1)
  let V := I × J
  let N := (h+1)*(l+1)
  let adj := fun (a b : V) =>
    (a.1 = b.1 ∧ (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val)) ∨
    (a.2 = b.2 ∧ (a.1.val+1 = b.1.val ∨ b.1.val+1 = a.1.val))
  let proper := fun (f : V → Fin 3) => ∀ a b : V, adj a b → f a ≠ f b
  let S := N*(2*(h+l)+7)+2
  let inputs := 3*N+2
  let word := fun (A : V → Fin 3 → Bool) =>
    ((List.ofFn (fun i : I =>
      (List.ofFn (fun j : J => List.ofFn (A (i,j)))).flatten)).flatten) ++ [false,true]
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : V → Fin 3 → V → Fin 3 → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.size ≤ 12*S^3 ∧ C.output < inputs+C.size ∧
    (∀ u a v b, tap u a v b < inputs+C.size) ∧
    ∀ A : V → Fin 3 → Bool,
      let ws := C.wires (word A)
      let good := fun (f : V → Fin 3) => proper f ∧ ∀ v, A v (f v) = true
      (ws.getD C.output false = true ↔ ∃ f, good f) ∧
      ∀ u a v b, (ws.getD (tap u a v b) false = true ↔
        ∃ f, good f ∧ f u = a ∧ f v = b)) := by
  intro h l
  exact PEqualNP.Outside.L_lib_1765.main h l
