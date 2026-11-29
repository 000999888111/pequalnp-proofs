import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1990

private def Br (xs fc : Fin 3) (lg : Bool) (bn : Fin 3 → Fin 3) : Prop :=
  ∃ a b : Fin 3, a ≠ bn 0 ∧ b ≠ bn 1 ∧ xs ≠ a ∧ a ≠ b ∧
    (if lg then ∃ c : Fin 3, c ≠ bn 2 ∧ b ≠ c ∧ c ≠ fc else b ≠ fc)

private instance instBr (xs fc : Fin 3) (lg : Bool) (bn : Fin 3 → Fin 3) :
    Decidable (Br xs fc lg bn) := by
  unfold Br; infer_instance

private def gl (α β : Fin 3) : Bool := decide (α = β)

private def gb (α β : Fin 3) : Fin 3 → Fin 3 :=
  if α = β then ![α + 2, α, α + 1] else ![β, α, 0]

private theorem gad_spec : ∀ α β xs fc : Fin 3, β ≠ 2 → fc ≠ 2 →
    (Br xs fc (gl α β) (gb α β) ↔ ¬ (xs = α ∧ fc = β)) := by
  decide

private theorem triv_spec : ∀ xs fc : Fin 3, fc ≠ 2 → Br xs fc false ![2, 1, 0] := by
  decide

private theorem fin3_cases : ∀ v : Fin 3, v ≠ 0 → v ≠ 1 → v ≠ 2 → False := by
  decide

private abbrev Ctr (nb d : ℕ) : Type := Fin nb × (Fin d → Bool)

private abbrev Edg (k nb d : ℕ) : Type :=
  Fin nb × ((Fin d × (Fin d → Bool)) ⊕ (Fin k × Fin 3))

private def siteE {k nb d : ℕ} (lit : Fin nb × Fin d → Fin k × Fin 3) :
    Edg k nb d → Fin k
  | (B, Sum.inl (t, _)) => (lit (B, t)).1
  | (_, Sum.inr (j, _)) => j

private def centerE {k nb d : ℕ} (ok : Fin k → Fin 3 → Fin k → Fin 3 → Bool)
    (lit : Fin nb × Fin d → Fin k × Fin 3) : Edg k nb d → Ctr nb d
  | (B, Sum.inl (_, S)) => (B, S)
  | (B, Sum.inr (j, b)) => (B, fun t => !(ok (lit (B, t)).1 (lit (B, t)).2 j b))

private def longE {k nb d : ℕ} (lit : Fin nb × Fin d → Fin k × Fin 3) :
    Edg k nb d → Bool
  | (B, Sum.inl (t, S)) => if S t = true then gl (lit (B, t)).2 0 else false
  | (_, Sum.inr (_, b)) => gl b 1

private def banE {k nb d : ℕ} (lit : Fin nb × Fin d → Fin k × Fin 3) :
    Edg k nb d → Fin 3 → Fin 3
  | (B, Sum.inl (t, S)) => if S t = true then gb (lit (B, t)).2 0 else ![2, 1, 0]
  | (_, Sum.inr (_, b)) => gb b 1

private theorem core {k nb d : ℕ} (ok : Fin k → Fin 3 → Fin k → Fin 3 → Bool)
    (lit : Fin nb × Fin d → Fin k × Fin 3) (hl : Function.Surjective lit)
    (x : Fin k → Fin 3) :
    (∀ i j, ok i (x i) j (x j) = true) ↔
      ∃ F : Ctr nb d → Fin 3, (∀ h, F h ≠ 2) ∧
        ∀ e : Edg k nb d,
          Br (x (siteE lit e)) (F (centerE ok lit e)) (longE lit e) (banE lit e) := by
  constructor
  · intro hok
    let F : Ctr nb d → Fin 3 := fun c =>
      if ∃ t, c.2 t = true ∧ x (lit (c.1, t)).1 = (lit (c.1, t)).2 then 1 else 0
    have hF : ∀ h, F h ≠ 2 := by
      intro h
      show (if _ then (1 : Fin 3) else 0) ≠ 2
      split_ifs <;> decide
    refine ⟨F, hF, ?_⟩
    rintro ⟨B, (⟨t, S⟩ | ⟨j, b⟩)⟩
    · show Br (x (lit (B, t)).1) (F (B, S))
        (if S t = true then gl (lit (B, t)).2 0 else false)
        (if S t = true then gb (lit (B, t)).2 0 else ![2, 1, 0])
      by_cases hS : S t = true
      · rw [if_pos hS, if_pos hS, gad_spec _ _ _ _ (by decide) (hF _)]
        rintro ⟨h1, h2⟩
        have h3 : F (B, S) = 1 := if_pos ⟨t, hS, h1⟩
        rw [h3] at h2
        exact absurd h2 (by decide)
      · rw [if_neg hS, if_neg hS]
        exact triv_spec _ _ (hF _)
    · show Br (x j) (F (B, fun t => !(ok (lit (B, t)).1 (lit (B, t)).2 j b)))
        (gl b 1) (gb b 1)
      rw [gad_spec _ _ _ _ (by decide) (hF _)]
      rintro ⟨h1, h2⟩
      have h3 : F (B, fun t => !(ok (lit (B, t)).1 (lit (B, t)).2 j b)) = 0 := by
        refine if_neg ?_
        rintro ⟨t, ht, hx⟩
        have h4 := hok (lit (B, t)).1 j
        rw [hx, h1] at h4
        simp only [h4] at ht
        exact absurd ht (by decide)
      rw [h3] at h2
      exact absurd h2 (by decide)
  · rintro ⟨F, hF, hE⟩ i j
    by_contra hne
    obtain ⟨⟨B, t⟩, hBt⟩ := hl (i, x i)
    have hNt : (!(ok (lit (B, t)).1 (lit (B, t)).2 j (x j))) = true := by
      rw [hBt]
      simpa using hne
    have hleft := hE (B, Sum.inl (t, fun t' => !(ok (lit (B, t')).1 (lit (B, t')).2 j (x j))))
    have hright := hE (B, Sum.inr (j, x j))
    change Br (x (lit (B, t)).1)
        (F (B, fun t' => !(ok (lit (B, t')).1 (lit (B, t')).2 j (x j))))
        (if (!(ok (lit (B, t)).1 (lit (B, t)).2 j (x j))) = true
          then gl (lit (B, t)).2 0 else false)
        (if (!(ok (lit (B, t)).1 (lit (B, t)).2 j (x j))) = true
          then gb (lit (B, t)).2 0 else ![2, 1, 0]) at hleft
    rw [if_pos hNt, if_pos hNt, gad_spec _ _ _ _ (by decide) (hF _)] at hleft
    change Br (x j) (F (B, fun t' => !(ok (lit (B, t')).1 (lit (B, t')).2 j (x j))))
        (gl (x j) 1) (gb (x j) 1) at hright
    rw [gad_spec _ _ _ _ (by decide) (hF _)] at hright
    refine fin3_cases _ (fun h0 => hleft ⟨?_, h0⟩) (fun h1 => hright ⟨rfl, h1⟩) (hF _)
    rw [hBt]

private theorem transport {k : ℕ} (ok : Fin k → Fin 3 → Fin k → Fin 3 → Bool)
    {C E : Type} [Fintype C] [Fintype E]
    (site : E → Fin k) (center : E → C) (long : E → Bool) (ban : E → Fin 3 → Fin 3)
    (g m : ℕ) (hg : Fintype.card C = g) (hm : Fintype.card E = m)
    (hsz : (g + 7 * m + 1) * (Nat.log2 (k + 2) + 1) ≤ 4096 * (k + 1) ^ 2)
    (H : ∀ x : Fin k → Fin 3, (∀ i j, ok i (x i) j (x j) = true) ↔
      ∃ F : C → Fin 3, (∀ h, F h ≠ 2) ∧
        ∀ e : E, Br (x (site e)) (F (center e)) (long e) (ban e)) :
    ∃ (g m : Nat) (site : Fin m → Fin k) (center : Fin m → Fin g)
      (long : Fin m → Bool) (ban : Fin m → Fin 3 → Fin 3),
      (g + 7 * m + 1) * (Nat.log2 (k + 2) + 1) ≤ 4096 * (k + 1) ^ 2 ∧
      ∀ x : Fin k → Fin 3,
        (∀ i j, ok i (x i) j (x j) = true) ↔
        ∃ f : Fin g → Fin 3, (∀ h, f h ≠ 2) ∧
          ∀ e, Br (x (site e)) (f (center e)) (long e) (ban e) := by
  subst hg hm
  refine ⟨_, _, fun e => site ((Fintype.equivFin E).symm e),
    fun e => Fintype.equivFin C (center ((Fintype.equivFin E).symm e)),
    fun e => long ((Fintype.equivFin E).symm e),
    fun e => ban ((Fintype.equivFin E).symm e), hsz, fun x => ?_⟩
  rw [H x]
  constructor
  · rintro ⟨F, hF, hE⟩
    refine ⟨fun h => F ((Fintype.equivFin C).symm h), fun h => hF _, fun e => ?_⟩
    have h1 := hE ((Fintype.equivFin E).symm e)
    simpa only [Equiv.symm_apply_apply] using h1
  · rintro ⟨f, hf, hE⟩
    refine ⟨fun c => f (Fintype.equivFin C c), fun h => hf _, fun e => ?_⟩
    have h1 := hE (Fintype.equivFin E e)
    simpa only [Equiv.symm_apply_apply] using h1

private theorem size_ok (k d nb : ℕ) (hd : d = Nat.log2 (k + 2) / 2 + 1)
    (hnb : nb = 3 * k / d + 1) :
    (nb * 2 ^ d + 7 * (nb * (d * 2 ^ d + k * 3)) + 1) * (Nat.log2 (k + 2) + 1)
      ≤ 4096 * (k + 1) ^ 2 := by
  have h1 : 2 ^ Nat.log2 (k + 2) ≤ k + 2 := Nat.log2_self_le (by omega)
  generalize Nat.log2 (k + 2) = lg at *
  have hD : 2 ^ d * 2 ^ d ≤ 4 * (k + 2) := by
    have e1 : 2 ^ d * 2 ^ d = 4 * 2 ^ (2 * (lg / 2)) := by
      rw [hd, pow_mul']; ring
    have e2 : 2 ^ (2 * (lg / 2)) ≤ 2 ^ lg := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdD : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have hlg2 : lg + 1 ≤ 2 * d := by omega
  have hnbd : nb * d ≤ 3 * k + d := by
    rw [hnb, Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  generalize 2 ^ d = D at *
  have hdk : d ≤ k + 2 := by nlinarith
  have h7 : D + 7 * (d * D) ≤ 28 * (k + 2) := by nlinarith
  have hT : nb * D + 7 * (nb * (d * D + k * 3)) + 1 ≤ nb * (49 * k + 56) + 1 := by
    have h8 := Nat.mul_le_mul_left nb h7
    nlinarith
  calc (nb * D + 7 * (nb * (d * D + k * 3)) + 1) * (lg + 1)
      ≤ (nb * (49 * k + 56) + 1) * (2 * d) := Nat.mul_le_mul hT hlg2
    _ = 2 * (nb * d) * (49 * k + 56) + 2 * d := by ring
    _ ≤ 2 * (3 * k + d) * (49 * k + 56) + 2 * d := by gcongr
    _ ≤ 2 * (3 * k + (k + 2)) * (49 * k + 56) + 2 * (k + 2) := by gcongr
    _ ≤ 4096 * (k + 1) ^ 2 := by nlinarith

private theorem exists_lit (n d nb : ℕ) (hd : 0 < d) (hnb : nb = 3 * (n + 1) / d + 1) :
    ∃ lit : Fin nb × Fin d → Fin (n + 1) × Fin 3, Function.Surjective lit := by
  have hcard : Fintype.card (Fin (n + 1) × Fin 3) ≤ Fintype.card (Fin nb × Fin d) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have h1 := Nat.div_add_mod (3 * (n + 1)) d
    have h2 := Nat.mod_lt (3 * (n + 1)) hd
    have h3 : nb * d = d * (3 * (n + 1) / d) + d := by rw [hnb]; ring
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  haveI : Nonempty (Fin (n + 1) × Fin 3) := ⟨(0, 0)⟩
  exact ⟨Function.invFun ι, Function.invFun_surjective ι.injective⟩

private theorem card_ctr (nb d : ℕ) : Fintype.card (Ctr nb d) = nb * 2 ^ d := by
  simp [Fintype.card_prod, Fintype.card_fun]

private theorem card_edg (k nb d : ℕ) :
    Fintype.card (Edg k nb d) = nb * (d * 2 ^ d + k * 3) := by
  simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_fun]

end PEqualNP.Outside.L_lib_1990

theorem PEqualNP.Outside.L_lib_1990 : (∀ (k : Nat) (ok : Fin k → Fin 3 → Fin k → Fin 3 → Bool),
  ∃ (g m : Nat) (site : Fin m → Fin k) (center : Fin m → Fin g)
    (long : Fin m → Bool) (ban : Fin m → Fin 3 → Fin 3),
    (g+7*m+1)*(Nat.log2 (k+2)+1) ≤ 4096*(k+1)^2 ∧
    ∀ x : Fin k → Fin 3,
      (∀ i j, ok i (x i) j (x j) = true) ↔
      ∃ f : Fin g → Fin 3, (∀ h, f h ≠ 2) ∧ ∀ e,
        ∃ a b : Fin 3, a ≠ ban e 0 ∧ b ≠ ban e 1 ∧ x (site e) ≠ a ∧ a ≠ b ∧
          (if long e then
            ∃ c : Fin 3, c ≠ ban e 2 ∧ b ≠ c ∧ c ≠ f (center e)
          else b ≠ f (center e))) := by
  intro k ok
  rcases k with _ | n
  · have h1 : 2 ^ Nat.log2 (0 + 2) ≤ 0 + 2 := Nat.log2_self_le (by norm_num)
    have h2 : Nat.log2 (0 + 2) < 2 ^ Nat.log2 (0 + 2) := Nat.lt_two_pow_self
    refine ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, fun x => ?_⟩
    · have h3 : Nat.log2 (0 + 2) + 1 ≤ 2 := by omega
      calc (0 + 7 * 0 + 1) * (Nat.log2 (0 + 2) + 1) ≤ 1 * 2 := Nat.mul_le_mul (by norm_num) h3
        _ ≤ 4096 * (0 + 1) ^ 2 := by norm_num
    · exact ⟨fun _ => ⟨Fin.elim0, fun h => h.elim0, fun e => e.elim0⟩, fun _ i => i.elim0⟩
  · obtain ⟨lit, hl⟩ := PEqualNP.Outside.L_lib_1990.exists_lit n
      (Nat.log2 (n + 1 + 2) / 2 + 1) (3 * (n + 1) / (Nat.log2 (n + 1 + 2) / 2 + 1) + 1)
      (Nat.succ_pos _) rfl
    exact PEqualNP.Outside.L_lib_1990.transport ok
      (PEqualNP.Outside.L_lib_1990.siteE lit)
      (PEqualNP.Outside.L_lib_1990.centerE ok lit)
      (PEqualNP.Outside.L_lib_1990.longE lit)
      (PEqualNP.Outside.L_lib_1990.banE lit) _ _
      (PEqualNP.Outside.L_lib_1990.card_ctr _ _)
      (PEqualNP.Outside.L_lib_1990.card_edg _ _ _)
      (PEqualNP.Outside.L_lib_1990.size_ok (n + 1) _ _ rfl rfl)
      (fun x => PEqualNP.Outside.L_lib_1990.core ok lit hl x)
