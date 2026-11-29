import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66169_aux

namespace Meta66169Pin
variable {n q : Nat}
def pinAdj (z : Fin n → Fin q) : Sum (Fin q) (Fin n) → Sum (Fin q) (Fin n) → Prop
  | .inl a, .inl b => a ≠ b
  | .inl a, .inr i => a ≠ z i
  | .inr i, .inl a => z i ≠ a
  | .inr _, .inr _ => False

def pin (z : Fin n → Fin q) : SimpleGraph (Sum (Fin q) (Fin n)) where
  Adj := pinAdj z
  symm := ⟨by intro u v; cases u <;> cases v <;> simp [pinAdj, ne_comm]⟩
  loopless := ⟨by intro u; cases u <;> simp [pinAdj]⟩

theorem pin_anchored (z : Fin n → Fin q) :
    ∀ a b : Fin q, a ≠ b → (pin z).Adj (.inl a) (.inl b) := by
  intro a b h; exact h

theorem pin_valid_iff (z w : Fin n → Fin q) :
    (∀ u v, (pin z).Adj u v → Sum.elim (id : Fin q → Fin q) w u ≠ Sum.elim id w v) ↔ w = z := by
  constructor
  · intro h
    funext i
    by_contra hn
    have bad := h (.inl (w i)) (.inr i) hn
    exact bad rfl
  · rintro rfl u v h
    cases u <;> cases v <;> simpa [pin, pinAdj] using h

end Meta66169Pin

namespace Meta66169Hosts
open Meta66169Pin
variable {n q : Nat}
noncomputable def words (G : SimpleGraph (Sum (Fin q) (Fin n))) : Finset (Fin n → Fin q) := by
  classical
  exact Finset.univ.filter (fun z => ∀ u v, G.Adj u v → Sum.elim (id : Fin q → Fin q) z u ≠ Sum.elim id z v)

theorem mem_words (G : SimpleGraph (Sum (Fin q) (Fin n))) (z : Fin n → Fin q) :
    z ∈ words G ↔ ∀ u v, G.Adj u v → Sum.elim (id : Fin q → Fin q) z u ≠ Sum.elim id z v := by
  classical
  simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]

theorem words_pin (z : Fin n → Fin q) : words (pin z) = {z} := by
  classical
  ext w
  simp only [words, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact pin_valid_iff z w

theorem empty_anchored : ∀ a b : Fin q, a ≠ b →
    (⊤ : SimpleGraph (Sum (Fin q) (Fin n))).Adj (.inl a) (.inl b) := by
  intro a b h
  simpa using h

theorem words_empty (hn : 0 < n) : words (⊤ : SimpleGraph (Sum (Fin q) (Fin n))) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have h := (mem_words _ _).mp hw
  let i : Fin n := ⟨0, hn⟩
  have bad := h (.inl (w i)) (.inr i) (by simp)
  exact bad rfl

end Meta66169Hosts

namespace Meta66169Score
open Meta66169Pin Meta66169Hosts
variable {n q : Nat}
def dist (x z : Fin n → Fin q) : Nat := (Finset.univ.filter (fun i => x i ≠ z i)).card
noncomputable def score (G : SimpleGraph (Sum (Fin q) (Fin n))) (x : Fin n → Fin q) : ℚ :=
  (words G).sum (fun z => (2:ℚ)^(n-dist x z))
def err (n r : Nat) : ℚ := (2:ℚ)^(n-r-1)/2

theorem score_pin (x z : Fin n → Fin q) : score (pin z) x = (2:ℚ)^(n-dist x z) := by
  simp [score, words_pin]
theorem score_empty (hn : 0 < n) (x : Fin n → Fin q) :
    score (⊤ : SimpleGraph (Sum (Fin q) (Fin n))) x = 0 := by
  simp [score, words_empty hn]
theorem err_pos (n r : Nat) : 0 < err n r := by unfold err; positivity

def clipped (e s : ℚ) : ℚ := max e (s-e)
theorem clipped_valid {e s : ℚ} (he : 0 ≤ e) (hs : 0 ≤ s) : |clipped e s-s| ≤ e := by
  unfold clipped
  rw [abs_le]
  constructor
  · have h := le_max_right e (s-e); linarith
  · have h : max e (s-e) ≤ s+e := max_le (by linarith) (by linarith)
    linarith

theorem clipped_constant {e s : ℚ} (h : s ≤ 2*e) : clipped e s = e := by
  unfold clipped
  exact max_eq_left (by linarith)

theorem outside_score (r : Nat) (hr : r < n) (x z : Fin n → Fin q) (h : r < dist x z) :
    score (pin z) x ≤ 2*err n r := by
  rw [score_pin]
  have bound : n-dist x z ≤ n-r-1 := by omega
  have hp := pow_le_pow_right₀ (a := (2:ℚ)) (by norm_num : (1:ℚ) ≤ 2) bound
  unfold err
  linarith

theorem singleton_answer_valid (r : Nat) (x z : Fin n → Fin q) :
    |clipped (err n r) (score (pin z) x) - score (pin z) x| ≤ err n r := by
  apply clipped_valid (le_of_lt (err_pos n r))
  rw [score_pin]; positivity

theorem singleton_answer_outside (r : Nat) (hr : r < n) (x z : Fin n → Fin q)
    (h : r < dist x z) : clipped (err n r) (score (pin z) x) = err n r :=
  clipped_constant (outside_score r hr x z h)

end Meta66169Score

namespace Meta66169Transcript
open Meta66169Pin Meta66169Hosts Meta66169Score
variable {I : Type} [DecidableEq I]
abbrev Hist (I : Type) := List (I × ℚ)
def run (ask : Hist I → I) (ans : Hist I → I → ℚ) (d : Nat) : Hist I :=
  (List.range d).foldl (fun h _ => h ++ [(ask h, ans h (ask h))]) []

theorem run_succ (ask : Hist I → I) (ans : Hist I → I → ℚ) (d : Nat) :
    run ask ans (d+1) = run ask ans d ++ [(ask (run ask ans d), ans (run ask ans d) (ask (run ask ans d)))] := by
  simp [run, List.range_succ, List.foldl_append]

theorem run_same (ask : Hist I → I) (ans base : Hist I → I → ℚ) (d : Nat)
    (same : ∀ k < d, ans (run ask base k) (ask (run ask base k)) = base (run ask base k) (ask (run ask base k))) :
    run ask ans d = run ask base d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h := ih (fun k hk => same k (by omega))
    rw [run_succ, run_succ, h, same d (by omega)]

def bank (ask : Hist I → I) (e : ℚ) (d : Nat) : Finset I :=
  (Finset.range d).image (fun k => ask (run ask (fun _ _ => e) k))

theorem bank_card (ask : Hist I → I) (e : ℚ) (d : Nat) : (bank ask e d).card ≤ d := by
  exact (Finset.card_image_le).trans_eq (Finset.card_range d)

theorem query_mem_bank (ask : Hist I → I) (e : ℚ) (d k : Nat) (hk : k < d) :
    ask (run ask (fun _ _ => e) k) ∈ bank ask e d := by
  exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩

theorem singleton_same {n q : Nat} (r : Nat) (hr : r < n)
    (ask : Hist (Fin n → Fin q) → (Fin n → Fin q)) (d : Nat) (z : Fin n → Fin q)
    (outside : ∀ x ∈ bank ask (err n r) d, r < dist x z) :
    run ask (fun _ x => clipped (err n r) (score (pin z) x)) d = run ask (fun _ _ => err n r) d := by
  apply run_same
  intro k hk
  exact singleton_answer_outside r hr _ z (outside _ (query_mem_bank ask (err n r) d k hk))

end Meta66169Transcript

namespace Meta66169Count

theorem minimax_arithmetic {p S N R M : ℚ} (hS : 0 < S) (hMN : M ≤ N)
    (empty : p*S ≤ R) (singletons : p*S*N ≤ (S-R)*N+R*M) :
    p*(2*N-M) ≤ N := by
  have h := mul_nonneg (sub_nonneg.mpr empty) (sub_nonneg.mpr hMN)
  have scaled : S * (p*(2*N-M)) ≤ S*N := by nlinarith
  exact (mul_le_mul_iff_right₀ hS).mp scaled

theorem double_count {A W : Type} [Fintype W] (R : Finset A) (hit : A → W → Prop)
    [DecidablePred (fun a => a ∈ R)] [DecidableRel hit] (M : ℚ)
    (row_bound : ∀ a ∈ R, (∑ z : W, if hit a z then (1:ℚ) else 0) ≤ M) :
    (∑ z : W, ∑ a ∈ R, if hit a z then (1:ℚ) else 0) ≤ (R.card:ℚ)*M := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ a ∈ R, M := Finset.sum_le_sum row_bound
    _ = _ := by simp [nsmul_eq_mul]

theorem minimax_count {A W : Type} [Fintype W] (R : Finset A) (hit : A → W → Prop)
    [DecidablePred (fun a => a ∈ R)] [DecidableRel hit] (p S M : ℚ)
    (hS : 0 < S) (hMN : M ≤ Fintype.card W)
    (empty : p*S ≤ R.card)
    (singletons : ∀ z : W, p*S ≤ S-R.card + ∑ a ∈ R, if hit a z then (1:ℚ) else 0)
    (row_bound : ∀ a ∈ R, (∑ z : W, if hit a z then (1:ℚ) else 0) ≤ M) :
    p*(2*(Fintype.card W:ℚ)-M) ≤ Fintype.card W := by
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset W)) (fun z _ => singletons z)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hc := double_count R hit M row_bound
  apply minimax_arithmetic hS hMN empty
  nlinarith

end Meta66169Count

namespace Meta66169Success

theorem success_bound {A : Type} [Fintype A] [DecidableEq A]
    (R G : Finset A) (hit : A → Prop) [DecidablePred hit]
    (outside : ∀ a ∈ R, ¬ hit a → a ∉ G) :
    (G.card:ℚ) ≤ Fintype.card A - (R.card:ℚ) + ∑ a ∈ R, if hit a then (1:ℚ) else 0 := by
  have sub : G ⊆ (Finset.univ \ R) ∪ R.filter hit := by
    intro a ha
    by_cases hr : a ∈ R
    · have hh : hit a := by by_contra hn; exact outside a hr hn ha
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,hh⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,hr⟩)
  have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have he := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
  have hcq : (G.card:ℚ) ≤ ((Finset.univ \ R).card:ℚ) + ((R.filter hit).card:ℚ) := by exact_mod_cast hc
  have heq : ((Finset.univ \ R).card:ℚ) + (R.card:ℚ) = Fintype.card A := by exact_mod_cast he
  rw [Finset.sum_boole]
  linarith

end Meta66169Success

namespace Meta66169Model
open Meta66169Pin Meta66169Hosts Meta66169Score Meta66169Transcript
abbrev Word (n q : Nat) := Fin n → Fin q
noncomputable def covered {n q : Nat} (r : Nat) (C : Finset (Word n q)) : Finset (Word n q) := by
  classical
  exact Finset.univ.filter (fun z => ∃ x ∈ C, dist x z ≤ r)
noncomputable def maxCover (n q r d : Nat) : Nat := by
  classical
  exact ((Finset.univ : Finset (Finset (Word n q))).filter (fun C => C.card ≤ d)).sup (fun C => (covered r C).card)

theorem covered_le_max {n q r d : Nat} (C : Finset (Word n q)) (hc : C.card ≤ d) :
    (covered r C).card ≤ maxCover n q r d := by
  classical
  exact Finset.le_sup (f := fun C => (covered r C).card) (Finset.mem_filter.mpr ⟨Finset.mem_univ C,hc⟩)

theorem max_le_words (n q r d : Nat) : maxCover n q r d ≤ Fintype.card (Word n q) := by
  classical
  apply Finset.sup_le
  intro C _
  exact Finset.card_le_univ _

noncomputable def Wins (n q r d : Nat) (p : ℚ) : Prop := by
  classical
  exact ∃ S : Nat, 0 < S ∧ ∃ (ask : Fin S → Hist (Word n q) → Word n q)
    (accept : Fin S → Hist (Word n q) → Bool),
    ∀ G : SimpleGraph (Sum (Fin q) (Fin n)),
      (∀ a b : Fin q, a ≠ b → G.Adj (.inl a) (.inl b)) →
      ∀ ans : Hist (Word n q) → Word n q → ℚ,
      (∀ h x, |ans h x-score G x| ≤ err n r) →
      p*(S:ℚ) ≤ ((Finset.univ.filter (fun s => accept s (run (ask s) ans d) = decide (words G).Nonempty)).card:ℚ)

end Meta66169Model

namespace Meta66169Translate
open Meta66169Score Meta66169Model
variable {n q : Nat} [NeZero q]

theorem dist_add (a x z : Word n q) : dist (a+x) (a+z) = dist x z := by
  unfold Meta66169Score.dist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, ne_eq, add_left_cancel_iff]

theorem dist_shift (a x z : Word n q) : dist (a+x) z = dist x (z-a) := by
  have h := dist_add a x (z-a)
  have he : a+(z-a) = z := by abel
  simpa only [he] using h

theorem covered_shift (r : Nat) (C : Finset (Word n q)) (a z : Word n q) :
    z ∈ covered r (C.image (fun x => a+x)) ↔ z-a ∈ covered r C := by
  classical
  simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨y,⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,hx,by simpa only [dist_shift] using hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨a+x,⟨x,hx,rfl⟩,by simpa only [dist_shift] using hy⟩

theorem hits_card (r : Nat) (C : Finset (Word n q)) (z : Word n q) :
    (Finset.univ.filter (fun a => z ∈ covered r (C.image (fun x => a+x)))).card = (covered r C).card := by
  classical
  refine Finset.card_bij (fun a _ => z-a) ?_ ?_ ?_
  · intro a ha
    exact (covered_shift r C a z).mp (Finset.mem_filter.mp ha).2
  · intro a ha b hb hab
    exact sub_right_injective hab
  · intro w hw
    refine ⟨z-w, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply (covered_shift r C (z-w) z).mpr
      simpa only [sub_sub_cancel] using hw
    · abel

end Meta66169Translate

namespace Meta66169Detect
open Meta66169Pin Meta66169Hosts Meta66169Score Meta66169Transcript Meta66169Model
variable {n q : Nat}

theorem near_score (r : Nat) (hr : r < n) (G : SimpleGraph (Sum (Fin q) (Fin n)))
    (x z : Word n q) (hz : z ∈ words G) (near : dist x z ≤ r) : 2*err n r < score G x := by
  classical
  have term : (2:ℚ)^(n-dist x z) ≤ score G x := by
    unfold score
    exact Finset.single_le_sum (f := fun w => (2:ℚ)^(n-dist x w)) (fun w _ => by positivity) hz
  have exp : n-r-1 < n-dist x z := by omega
  have hp : (2:ℚ)^(n-r-1) < (2:ℚ)^(n-dist x z) := pow_lt_pow_right₀ (by norm_num) exp
  unfold err
  linarith

theorem near_answer (r : Nat) (hr : r < n) (G : SimpleGraph (Sum (Fin q) (Fin n)))
    (x z : Word n q) (hz : z ∈ words G) (near : dist x z ≤ r) (v : ℚ)
    (hv : |v-score G x| ≤ err n r) : err n r < v := by
  have hs := near_score r hr G x z hz near
  have hlo := (abs_le.mp hv).1
  linarith

theorem run_length {I : Type} [DecidableEq I] (ask : Hist I → I) (ans : Hist I → I → ℚ) (d : Nat) :
    (run ask ans d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [run_succ, ih]

theorem run_contains {I : Type} [DecidableEq I] (ask : Hist I → I) (ans : Hist I → I → ℚ)
    (d k : Nat) (hk : k < d) :
    (ask (run ask ans k), ans (run ask ans k) (ask (run ask ans k))) ∈ run ask ans d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [run_succ]
    by_cases h : k < d
    · exact List.mem_append_left _ (ih h)
    · have he : k = d := by omega
      subst k
      simp

theorem run_all {I : Type} [DecidableEq I] (ask : Hist I → I) (ans : Hist I → I → ℚ)
    (P : I × ℚ → Prop) (hP : ∀ h, P (ask h,ans h (ask h))) (d : Nat) :
    ∀ pair ∈ run ask ans d, P pair := by
  induction d with
  | zero => simp [run]
  | succ d ih =>
    intro pair hp
    rw [run_succ, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ih pair hp
    · simpa using (List.mem_singleton.mp hp ▸ hP (run ask ans d))

end Meta66169Detect

namespace Meta66169Scan
open Meta66169Pin Meta66169Hosts Meta66169Score Meta66169Transcript Meta66169Model Meta66169Detect Meta66169Translate
variable {n q : Nat} [NeZero q]
noncomputable def scan (C : Finset (Word n q)) (a : Word n q) (h : Hist (Word n q)) : Word n q :=
  a + C.toList.getD h.length 0
def detected (e : ℚ) (h : Hist (Word n q)) : Prop := ∃ pair ∈ h, e < pair.2

theorem best_bank (n q r d : Nat) : ∃ C : Finset (Word n q), C.card ≤ d ∧ (covered r C).card = maxCover n q r d := by
  classical
  let menus := (Finset.univ : Finset (Finset (Word n q))).filter (fun C => C.card ≤ d)
  have hn : menus.Nonempty := ⟨∅, by simp [menus]⟩
  obtain ⟨C,hC,he⟩ := Finset.exists_mem_eq_sup menus hn (fun C => (covered r C).card)
  exact ⟨C, (Finset.mem_filter.mp hC).2, he.symm⟩

theorem list_index (C : Finset (Word n q)) (x : Word n q) (hx : x ∈ C) :
    ∃ k < C.card, C.toList.getD k 0 = x := by
  classical
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx)
  refine ⟨k, by simpa using hk, ?_⟩
  simpa only [List.getD_eq_getElem C.toList 0 hk] using he

theorem scan_detect (r d : Nat) (hr : r < n) (C : Finset (Word n q)) (hc : C.card ≤ d)
    (a z : Word n q) (G : SimpleGraph (Sum (Fin q) (Fin n))) (hz : z ∈ words G)
    (hit : z ∈ covered r (C.image (fun x => a+x)))
    (ans : Hist (Word n q) → Word n q → ℚ)
    (valid : ∀ h x, |ans h x-score G x| ≤ err n r) :
    detected (err n r) (run (scan C a) ans d) := by
  classical
  obtain ⟨y,hy,hnear⟩ := (Finset.mem_filter.mp hit).2
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k,hk,hxk⟩ := list_index C x hx
  have eqask : scan C a (run (scan C a) ans k) = a+x := by
    simp only [scan, run_length, hxk]
  have hmem := run_contains (scan C a) ans d k (by omega)
  have hp := near_answer r hr G (a+x) z hz hnear
    (ans (run (scan C a) ans k) (a+x)) (valid _ _)
  refine ⟨_, hmem, ?_⟩
  simpa only [eqask] using hp

theorem empty_not_detect (r d : Nat) (C : Finset (Word n q)) (a : Word n q)
    (G : SimpleGraph (Sum (Fin q) (Fin n))) (hempty : words G = ∅)
    (ans : Hist (Word n q) → Word n q → ℚ)
    (valid : ∀ h x, |ans h x-score G x| ≤ err n r) :
    ¬ detected (err n r) (run (scan C a) ans d) := by
  rintro ⟨pair,hmem,hgt⟩
  have hall : ∀ h, (ans h (scan C a h)) ≤ err n r := by
    intro h
    have hv := (abs_le.mp (valid h (scan C a h))).2
    simpa [score,hempty] using hv
  have hp := run_all (scan C a) ans (fun pair => pair.2 ≤ err n r) hall d pair hmem
  exact (not_lt_of_ge hp) hgt

end Meta66169Scan

namespace Meta66169Seeds

theorem left_count {A : Type} [Fintype A] (N K : Nat) :
    ((Finset.univ.filter (fun s : A × (Fin N ⊕ Fin K) => s.2.isLeft)).card:ℚ) = (Fintype.card A:ℚ)*N := by
  classical
  rw [←Finset.sum_boole]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  simp [nsmul_eq_mul]

theorem hit_count {A : Type} [Fintype A] (N K : Nat) (hit : A → Prop) [DecidablePred hit] :
    ((Finset.univ.filter (fun s : A × (Fin N ⊕ Fin K) => hit s.1 ∨ s.2.isRight)).card:ℚ) =
      ((Finset.univ.filter hit).card:ℚ)*N+(Fintype.card A:ℚ)*K := by
  classical
  rw [←Finset.sum_boole]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true,
    or_false, Bool.true_eq, or_true, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_add_distrib]
  rw [←Finset.mul_sum]
  rw [Finset.sum_boole]
  ring

theorem filter_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (P : B → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a => P (e a))).card = (Finset.univ.filter P).card := by
  classical
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a ha b hb h; exact e.injective h
  · intro b hb
    refine ⟨e.symm b, ?_, by simp⟩
    simpa using hb

end Meta66169Seeds

namespace Meta66169Finite
open Meta66169Hosts Meta66169Score Meta66169Transcript Meta66169Model Meta66169Seeds

theorem win_of_finite {n q r d : Nat} {p : ℚ} {A : Type} [Fintype A] [Nonempty A]
    (ask : A → Hist (Word n q) → Word n q) (accept : A → Hist (Word n q) → Bool)
    (correct : ∀ G : SimpleGraph (Sum (Fin q) (Fin n)),
      (∀ a b : Fin q, a ≠ b → G.Adj (.inl a) (.inl b)) →
      ∀ ans : Hist (Word n q) → Word n q → ℚ,
      (∀ h x, |ans h x-score G x| ≤ err n r) →
      p*(Fintype.card A:ℚ) ≤ ((Finset.univ.filter (fun s => accept s (run (ask s) ans d) = decide (words G).Nonempty)).card:ℚ)) :
    Wins n q r d p := by
  classical
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  refine ⟨Fintype.card A, Fintype.card_pos, (fun s => ask (e s)), (fun s => accept (e s)), ?_⟩
  intro G hG ans hv
  have hc := filter_equiv e (fun s => accept s (run (ask s) ans d) = decide (words G).Nonempty)
  rw [hc]
  exact correct G hG ans hv

end Meta66169Finite

namespace Meta66169Lower
open Meta66169Pin Meta66169Hosts Meta66169Score Meta66169Transcript Meta66169Model Meta66169Count Meta66169Success

theorem lower {n q r d : Nat} {p : ℚ} (hr : r < n) (win : Wins n q r d p) :
    p*(2*(q^n:Nat)-maxCover n q r d) ≤ (q^n:Nat) := by
  classical
  obtain ⟨S,hS,ask,accept,hwin⟩ := win
  let R : Finset (Fin S) := Finset.univ.filter (fun s => accept s (run (ask s) (fun _ _ => err n r) d) = false)
  let hit : Fin S → Word n q → Prop := fun s z => z ∈ covered r (bank (ask s) (err n r) d)
  have empty_valid : ∀ (h : Hist (Word n q)) x, |err n r-score (⊤ : SimpleGraph (Sum (Fin q) (Fin n))) x| ≤ err n r := by
    intro h x
    rw [score_empty (by omega)]
    simpa only [sub_zero, abs_of_pos (err_pos n r)] using (le_refl (err n r))
  have he := hwin ⊤ empty_anchored (fun _ _ => err n r) empty_valid
  have empty : p*(S:ℚ) ≤ (R.card:ℚ) := by
    rw [words_empty (n := n) (q := q) (by omega)] at he
    simpa only [Finset.not_nonempty_empty, decide_false] using he
  have row_bound : ∀ s ∈ R, (∑ z : Word n q, if hit s z then (1:ℚ) else 0) ≤ (maxCover n q r d:ℚ) := by
    intro s _
    have hc := covered_le_max (r := r) (bank (ask s) (err n r) d) (bank_card _ _ _)
    simpa [hit] using (show ((covered r (bank (ask s) (err n r) d)).card:ℚ) ≤ maxCover n q r d from by exact_mod_cast hc)
  have singletons : ∀ z : Word n q, p*(S:ℚ) ≤ (S:ℚ)-R.card + ∑ s ∈ R, if hit s z then (1:ℚ) else 0 := by
    intro z
    let ans : Hist (Word n q) → Word n q → ℚ := fun _ x => clipped (err n r) (score (pin z) x)
    let G : Finset (Fin S) := Finset.univ.filter (fun s => accept s (run (ask s) ans d) = true)
    have hz := hwin (pin z) (pin_anchored z) ans (fun _ x => singleton_answer_valid r x z)
    have good : p*(S:ℚ) ≤ (G.card:ℚ) := by
      simpa only [words_pin, Finset.singleton_nonempty, decide_true] using hz
    have bound := success_bound R G (fun s => hit s z) (by
      intro s hs hmiss hgood
      have hb : accept s (run (ask s) (fun _ _ => err n r) d) = false := (Finset.mem_filter.mp hs).2
      have outside : ∀ x ∈ bank (ask s) (err n r) d, r < dist x z := by
        intro x hx
        by_contra hn
        exact hmiss (Finset.mem_filter.mpr ⟨Finset.mem_univ z, x,hx,by omega⟩)
      have eqhist := singleton_same r hr (ask s) d z outside
      have hg : accept s (run (ask s) ans d) = true := (Finset.mem_filter.mp hgood).2
      change accept s (run (ask s) (fun _ x => clipped (err n r) (score (pin z) x)) d) = true at hg
      rw [eqhist,hb] at hg
      contradiction)
    exact good.trans (by simpa using bound)
  have hn : Fintype.card (Word n q) = q^n := by simp [Word]
  have bound := minimax_count R hit p (S:ℚ) (maxCover n q r d:ℚ)
    (by exact_mod_cast hS) (by exact_mod_cast max_le_words n q r d) empty singletons row_bound
  simpa only [hn] using bound

end Meta66169Lower

namespace Meta66169Upper
open Meta66169Pin Meta66169Hosts Meta66169Score Meta66169Transcript Meta66169Model Meta66169Translate Meta66169Scan Meta66169Seeds Meta66169Finite

theorem upper {n q r d : Nat} {p : ℚ} (hq : 2 ≤ q) (hr : r < n)
    (hp : p*(2*(q^n:Nat)-maxCover n q r d) ≤ (q^n:Nat)) : Wins n q r d p := by
  classical
  letI : NeZero q := ⟨by omega⟩
  let N := q^n
  let M := maxCover n q r d
  let K := N-M
  have hN : 0 < N := pow_pos (by omega) _
  letI : NeZero N := ⟨by omega⟩
  let A := Word n q × (Fin N ⊕ Fin K)
  have hn : Fintype.card (Word n q) = N := by simp [Word,N]
  have hMN : M ≤ N := by simpa only [hn] using max_le_words n q r d
  have hKN : (K:ℚ)+(M:ℚ) = (N:ℚ) := by exact_mod_cast Nat.sub_add_cancel hMN
  have htotal : (Fintype.card A:ℚ) = (N:ℚ)*((N:ℚ)+K) := by
    simp only [A, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hn, Nat.cast_mul, Nat.cast_add]
  have budget : p*(Fintype.card A:ℚ) ≤ (N:ℚ)*N := by
    rw [htotal]
    have hh := mul_le_mul_of_nonneg_right hp (show (0:ℚ) ≤ N by positivity)
    change p*(2*(N:ℚ)-(M:ℚ))*(N:ℚ) ≤ (N:ℚ)*(N:ℚ) at hh
    have hkq : (K:ℚ) = (N:ℚ)-(M:ℚ) := by linarith
    calc
      p*((N:ℚ)*((N:ℚ)+K)) = p*(2*(N:ℚ)-(M:ℚ))*(N:ℚ) := by rw [hkq]; ring
      _ ≤ _ := hh
  obtain ⟨C,hC,hbest⟩ := best_bank n q r d
  let ask : A → Hist (Word n q) → Word n q := fun s => scan C s.1
  let accept : A → Hist (Word n q) → Bool := fun s h => decide (detected (err n r) h ∨ s.2.isRight)
  apply win_of_finite ask accept
  intro G hG ans valid
  by_cases hnonempty : (words G).Nonempty
  · obtain ⟨z,hz⟩ := hnonempty
    let hit : Word n q → Prop := fun a => z ∈ covered r (C.image (fun x => a+x))
    have hhit : (Finset.univ.filter hit).card = M := (hits_card r C z).trans hbest
    have hcount := hit_count (A := Word n q) N K hit
    have count_good : ((Finset.univ.filter (fun s : A => hit s.1 ∨ s.2.isRight)).card:ℚ) = (N:ℚ)*N := by
      rw [hhit,hn] at hcount
      calc
        _ = (M:ℚ)*N+(N:ℚ)*K := hcount
        _ = _ := by nlinarith
    have sub : (Finset.univ.filter (fun s : A => hit s.1 ∨ s.2.isRight)) ⊆
        Finset.univ.filter (fun s => accept s (run (ask s) ans d) = decide (words G).Nonempty) := by
      intro s hs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hy : detected (err n r) (run (ask s) ans d) ∨ s.2.isRight := by
        rcases (Finset.mem_filter.mp hs).2 with hh | hc
        · left
          exact scan_detect r d hr C hC s.1 z G hz hh ans valid
        · exact Or.inr hc
      simp [accept,hy,show (words G).Nonempty from ⟨z,hz⟩]
    have hc : ((Finset.univ.filter (fun s : A => hit s.1 ∨ s.2.isRight)).card:ℚ) ≤
        ((Finset.univ.filter (fun s => accept s (run (ask s) ans d) = decide (words G).Nonempty)).card:ℚ) := by
      exact_mod_cast Finset.card_le_card sub
    exact budget.trans (by simpa only [count_good] using hc)
  · have hempty : words G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    have eqsets : Finset.univ.filter (fun s : A => accept s (run (ask s) ans d) = decide (words G).Nonempty) =
        Finset.univ.filter (fun s : A => s.2.isLeft) := by
      ext s
      have hno := empty_not_detect r d C s.1 G hempty ans valid
      cases hc : s.2 <;> simp [accept,ask,hno,hnonempty,hc]
    rw [eqsets]
    have hc := left_count (A := Word n q) N K
    rw [hn] at hc
    exact budget.trans_eq hc.symm

end Meta66169Upper

namespace Meta66169Law
open Meta66169Model

theorem law {n q r d : Nat} (hq : 2 ≤ q) (hr : r < n) (p : ℚ) :
    Wins n q r d p ↔ p*(2*(q^n:Nat)-maxCover n q r d) ≤ (q^n:Nat) :=
  ⟨Meta66169Lower.lower hr, Meta66169Upper.upper hq hr⟩

end Meta66169Law

namespace Meta66169Geometry
open Meta66169Score Meta66169Model
variable {n q : Nat}
def ball (r : Nat) (x : Word n q) : Finset (Word n q) := Finset.univ.filter (fun z => Meta66169Score.dist x z ≤ r)

theorem dist_triangle (x y z : Word n q) : Meta66169Score.dist x z ≤ Meta66169Score.dist x y + Meta66169Score.dist y z :=
  hammingDist_triangle x y z

theorem dist_comm (x y : Word n q) : Meta66169Score.dist x y = Meta66169Score.dist y x := hammingDist_comm x y

theorem balls_meet (r : Nat) (x y : Word n q) : (ball r x ∩ ball r y).Nonempty ↔ Meta66169Score.dist x y ≤ 2*r := by
  classical
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hz
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have ht := dist_triangle x z y
    rw [dist_comm z y] at ht
    omega
  · intro h
    let D : Finset (Fin n) := Finset.univ.filter (fun i => x i ≠ y i)
    obtain ⟨S,hSD,hSc⟩ := Finset.exists_subset_card_eq (Nat.min_le_right r D.card)
    let z : Word n q := fun i => if i ∈ S then y i else x i
    have hleft : Finset.univ.filter (fun i => x i ≠ z i) = S := by
      ext i
      by_cases hi : i ∈ S
      · have hd := (Finset.mem_filter.mp (hSD hi)).2
        simp [z,hi,hd]
      · simp [z,hi]
    have hright : Finset.univ.filter (fun i => z i ≠ y i) = D \ S := by
      ext i
      by_cases hi : i ∈ S <;> simp [z,hi,D]
    have hl : Meta66169Score.dist x z = min r D.card := by
      unfold Meta66169Score.dist
      rw [hleft,hSc]
    have hr : Meta66169Score.dist z y = D.card-min r D.card := by
      unfold Meta66169Score.dist
      rw [hright,Finset.card_sdiff_of_subset hSD,hSc]
    have hd : D.card = Meta66169Score.dist x y := rfl
    refine ⟨z,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by rw [hl]; exact Nat.min_le_left _ _⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [dist_comm y z,hr]
      omega

end Meta66169Geometry

namespace Meta66169Support
open Meta66169Model Meta66169Geometry
variable {n q : Nat}
def support (x y : Word n q) : Finset (Fin n) := Finset.univ.filter (fun i => y i ≠ x i)

theorem support_card (x y : Word n q) : (support x y).card = Meta66169Score.dist x y := by
  simp only [support, Meta66169Score.dist, ne_comm]

noncomputable def fiberEquiv (x : Word n q) (S : Finset (Fin n)) :
    {y : Word n q // support x y = S} ≃ (∀ i : S, {a : Fin q // a ≠ x i}) := by
  classical
  refine
    { toFun := fun y i => ⟨y.1 i, ?_⟩
      invFun := fun g => ⟨fun i => if h : i ∈ S then (g ⟨i,h⟩).1 else x i, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hi : i.1 ∈ support x y.1 := y.2.symm ▸ i.2
    exact (Finset.mem_filter.mp hi).2
  · ext i
    by_cases hi : i ∈ S
    · simp [support,hi,(g ⟨i,hi⟩).2]
    · simp [support,hi]
  · intro y
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · simp [hi]
    · have he : y.1 i = x i := by
        by_contra hn
        have hm : i ∈ support x y.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
        exact hi (y.2 ▸ hm)
      simp [hi,he]
  · intro g
    funext i
    apply Subtype.ext
    simp [i.2]

theorem fiber_card (x : Word n q) (S : Finset (Fin n)) :
    Fintype.card {y : Word n q // support x y = S} = (q-1)^S.card := by
  classical
  rw [Fintype.card_congr (fiberEquiv x S), Fintype.card_pi]
  have hc (i : S) : Fintype.card {a : Fin q // a ≠ x i} = q-1 := by
    simpa using (Fintype.card_subtype_compl (fun a : Fin q => a = x i))
  simp_rw [hc]
  simp

end Meta66169Support

namespace Meta66169Volume
open Meta66169Model Meta66169Geometry Meta66169Support
variable {n q : Nat}
def vol (n q r : Nat) := (Finset.range (r+1)).sum (fun j => Nat.choose n j * (q-1)^j)

theorem fiber_filter_card (x : Word n q) (S : Finset (Fin n)) :
    (Finset.univ.filter (fun y => support x y = S)).card = (q-1)^S.card := by
  classical
  simpa only [Fintype.card_subtype] using fiber_card x S

theorem ball_fiber (r : Nat) (x : Word n q) (S : Finset (Fin n)) :
    ((ball r x).filter (fun y => support x y = S)).card = if S.card ≤ r then (q-1)^S.card else 0 := by
  classical
  by_cases hs : S.card ≤ r
  · rw [if_pos hs]
    have he : (ball r x).filter (fun y => support x y = S) = Finset.univ.filter (fun y => support x y = S) := by
      ext y
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rw [←support_card x y,h]
        exact hs
    rw [he,fiber_filter_card]
  · rw [if_neg hs]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hball,he⟩ := Finset.mem_filter.mp hy
    have hd := (Finset.mem_filter.mp hball).2
    rw [←support_card x y,he] at hd
    exact hs hd

theorem ball_card (r : Nat) (hr : r < n) (x : Word n q) : (ball r x).card = vol n q r := by
  classical
  have regroup := Finset.sum_fiberwise_of_maps_to
    (s := ball r x) (t := (Finset.univ : Finset (Fin n)).powerset) (g := support x)
    (fun y _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) (fun _ => (1:Nat))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at regroup
  have re : (ball r x).card = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      if S.card ≤ r then (q-1)^S.card else 0 := by
    rw [←regroup]
    exact Finset.sum_congr rfl (fun S _ => ball_fiber r x S)
  rw [re,Finset.sum_powerset_apply_card (fun j => if j ≤ r then (q-1)^j else 0)]
  simp only [Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  unfold vol
  calc
    (∑ j ∈ Finset.range (n+1), n.choose j * (if j ≤ r then (q-1)^j else 0)) =
        ∑ j ∈ Finset.range (r+1), n.choose j * (if j ≤ r then (q-1)^j else 0) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hjnot
      have hjr : ¬ j ≤ r := by simp only [Finset.mem_range] at hjnot; omega
      simp [hjr]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_pos (by have := Finset.mem_range.mp hj; omega)]

theorem vol_pos (n q r : Nat) : 0 < vol n q r := by
  have h : 1 ≤ vol n q r := by
    have hs := Finset.single_le_sum (s := Finset.range (r+1))
      (f := fun j => Nat.choose n j * (q-1)^j) (fun j _ => Nat.zero_le _) (a := 0) (by simp)
    simpa [vol] using hs
  omega

end Meta66169Volume

namespace Meta66169Union

theorem union_eq_iff {A B : Type} [DecidableEq A] [DecidableEq B]
    (C : Finset A) (f : A → Finset B) :
    (C.biUnion f).card = ∑ a ∈ C, (f a).card ↔ (C : Set A).PairwiseDisjoint f := by
  constructor
  · intro he
    induction C using Finset.induction_on with
    | empty => simp
    | @insert a C ha ih =>
      have he' : ((f a) ∪ C.biUnion f).card = (f a).card + ∑ b ∈ C, (f b).card := by
        simpa only [Finset.biUnion_insert, Finset.sum_insert ha] using he
      have hc := Finset.card_biUnion_le (s := C) (t := f)
      have hu := Finset.card_union_add_card_inter (f a) (C.biUnion f)
      have hi0 : ((f a) ∩ C.biUnion f).card = 0 := by omega
      have hrest : (C.biUnion f).card = ∑ b ∈ C, (f b).card := by omega
      have hd : Disjoint (f a) (C.biUnion f) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi0)
      have hp := ih hrest
      intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_insert] at hi hj
      rcases hi with rfl | hi
      · rcases hj with rfl | hj
        · exact False.elim (hij rfl)
        · apply Finset.disjoint_left.mpr
          intro z hz hzj
          exact Finset.disjoint_left.mp hd hz (Finset.mem_biUnion.mpr ⟨j,hj,hzj⟩)
      · rcases hj with rfl | hj
        · apply Finset.disjoint_left.mpr
          intro z hzi hz
          exact Finset.disjoint_left.mp hd hz (Finset.mem_biUnion.mpr ⟨i,hi,hzi⟩)
        · exact hp hi hj hij
  · exact Finset.card_biUnion

end Meta66169Union

namespace Meta66169Packing
open Meta66169Model Meta66169Geometry Meta66169Volume Meta66169Union Meta66169Scan
variable {n q r d : Nat}

theorem covered_union (C : Finset (Word n q)) : covered r C = C.biUnion (ball r) := by
  classical
  ext z
  simp [covered,ball]

theorem covered_bound (hr : r < n) (C : Finset (Word n q)) : (covered r C).card ≤ C.card*vol n q r := by
  classical
  rw [covered_union]
  have h := Finset.card_biUnion_le (s := C) (t := ball r)
  simpa [ball_card r hr,nsmul_eq_mul] using h

theorem covered_eq_iff (hr : r < n) (C : Finset (Word n q)) :
    (covered r C).card = C.card*vol n q r ↔ (C : Set (Word n q)).PairwiseDisjoint (ball r) := by
  classical
  rw [covered_union]
  have h := union_eq_iff C (ball r)
  simpa [ball_card r hr,nsmul_eq_mul] using h

theorem disjoint_iff (x y : Word n q) : Disjoint (ball r x) (ball r y) ↔ 2*r < Meta66169Score.dist x y := by
  rw [Finset.disjoint_iff_inter_eq_empty, ←Finset.not_nonempty_iff_eq_empty, balls_meet]
  omega

theorem max_volume_bound (hr : r < n) : maxCover n q r d ≤ d*vol n q r := by
  classical
  apply Finset.sup_le
  intro C hC
  have hc := (Finset.mem_filter.mp hC).2
  exact (covered_bound hr C).trans (Nat.mul_le_mul_right _ hc)

theorem max_eq_iff (hr : r < n) : maxCover n q r d = d*vol n q r ↔
    ∃ C : Finset (Word n q), C.card = d ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2*r < Meta66169Score.dist x y := by
  classical
  constructor
  · intro he
    obtain ⟨C,hC,hbest⟩ := best_bank n q r d
    have hb := covered_bound hr C
    have hv := vol_pos n q r
    have hcard : C.card = d := by
      rw [hbest,he] at hb
      have hd : d ≤ C.card := Nat.le_of_mul_le_mul_right hb hv
      omega
    have hcov : (covered r C).card = C.card*vol n q r := by rw [hcard,hbest,he]
    have hp := (covered_eq_iff hr C).mp hcov
    refine ⟨C,hcard,?_⟩
    intro x hx y hy hxy
    exact (disjoint_iff x y).mp (hp hx hy hxy)
  · rintro ⟨C,hcard,hsep⟩
    have hp : (C : Set (Word n q)).PairwiseDisjoint (ball r) := by
      intro x hx y hy hxy
      exact (disjoint_iff x y).mpr (hsep x hx y hy hxy)
    have hcov := (covered_eq_iff hr C).mpr hp
    have hlo := covered_le_max (r := r) (d := d) C (by omega)
    rw [hcov,hcard] at hlo
    exact Nat.le_antisymm (max_volume_bound hr) hlo

end Meta66169Packing

namespace Meta66169Clause
open Meta66169Model Meta66169Volume Meta66169Packing Meta66169Law

theorem ratio_iff {n q r d : Nat} (hq : 2 ≤ q) (hr : r < n) (hb : d*vol n q r ≤ q^n) :
    Wins n q r d ((q^n:Nat)/(2*(q^n:Nat)-(d*vol n q r:Nat))) ↔
      ∃ C : Finset (Word n q), C.card = d ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2*r < Meta66169Score.dist x y := by
  have hn : (0:ℚ) < (q^n:Nat) := by exact_mod_cast (pow_pos (by omega : 0 < q) n)
  have hbq : ((d*vol n q r:Nat):ℚ) ≤ ((q^n:Nat):ℚ) := by exact_mod_cast hb
  have den : (0:ℚ) < 2*(q^n:Nat)-(d*vol n q r:Nat) := by linarith
  rw [law hq hr, ←max_eq_iff hr]
  constructor
  · intro hp
    rw [div_mul_eq_mul_div] at hp
    have hp' := (div_le_iff₀ den).mp hp
    have hm := max_volume_bound (n := n) (q := q) (d := d) hr
    have hmq : (maxCover n q r d:ℚ) ≤ (d*vol n q r:Nat) := by exact_mod_cast hm
    have hrev : (d*vol n q r:Nat) ≤ (maxCover n q r d:ℚ) := by
      have hc : (2*(q^n:Nat)-(maxCover n q r d:Nat):ℚ) ≤ 2*(q^n:Nat)-(d*vol n q r:Nat) :=
        (mul_le_mul_iff_right₀ hn).mp hp'
      linarith
    exact_mod_cast le_antisymm hmq hrev
  · intro he
    rw [he,div_mul_cancel₀ _ (ne_of_gt den)]

end Meta66169Clause

end PEqualNP.Outside.L_meta_66169_aux

open PEqualNP.Outside.L_meta_66169_aux



theorem PEqualNP.Outside.L_meta_66169 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q r d : Nat), 2 ≤ q → r < n →
    let W := Fin n → Fin q
    let I := W
    let V := Sum (Fin q) (Fin n)
    let anchored := fun (G : SimpleGraph V) =>
      ∀ a b : Fin q, a ≠ b → G.Adj (Sum.inl a) (Sum.inl b)
    let words := fun (G : SimpleGraph V) =>
      (Finset.univ : Finset W).filter (fun z =>
        ∀ u v, G.Adj u v → Sum.elim (id : Fin q → Fin q) z u ≠ Sum.elim id z v)
    let dist := fun (x z : W) => ((Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ z v)).card
    let score := fun (G : SimpleGraph V) (x : W) => (words G).sum (fun z => (2:ℚ)^(n-dist x z))
    let err := fun (_ : I) => (2:ℚ)^(n-r-1)/2
    let H := List (I × ℚ)
    let win := fun (p : ℚ) =>
      ∃ S : Nat, 0 < S ∧ ∃ (ask : Fin S → H → I) (accept : Fin S → H → Bool),
        ∀ (G : SimpleGraph V), anchored G → ∀ ans : H → I → ℚ,
          (∀ h i, |ans h i - score G i| ≤ err i) →
          let hist := fun s : Fin S => (List.range d).foldl
            (fun (h : H) _ => h ++ [(ask s h, ans h (ask s h))]) ([] : H)
          p*(S : ℚ) ≤ (((Finset.univ : Finset (Fin S)).filter (fun s =>
            accept s (hist s) = decide (words G).Nonempty)).card : ℚ)
    let N := q^n
    let vol := (Finset.range (r+1)).sum (fun j => Nat.choose n j * (q-1)^j)
    let M := ((Finset.univ : Finset (Finset W)).filter (fun C => C.card ≤ d)).sup (fun C =>
      ((Finset.univ : Finset W).filter (fun z => ∃ x ∈ C, dist x z ≤ r)).card)
    (∀ p : ℚ, 0 ≤ p → p ≤ 1 → (win p ↔ p*(2*(N : ℚ)-(M : ℚ)) ≤ (N : ℚ))) ∧
    (d*vol ≤ N → (win ((N : ℚ)/(2*(N : ℚ)-(d*vol : Nat))) ↔
      ∃ C : Finset W, C.card = d ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2*r < dist x y))) := by
  classical
  dsimp only
  intro n q r d hq hr
  have eq_decide (b : Bool) (P : Prop) [Decidable P] : (b = decide P) ↔ (b = true ↔ P) := by
    cases b <;> simp
  constructor
  · intro p hp0 hp1
    convert Meta66169Law.law (d := d) hq hr p using 1 <;>
      dsimp only [Meta66169Model.Wins, Meta66169Model.maxCover, Meta66169Model.covered, Meta66169Score.score, Meta66169Score.dist, Meta66169Score.err, Meta66169Hosts.words, Meta66169Transcript.run] <;>
      congr! <;> funext s <;> ext x <;> simp [eq_decide, Finset.filter_nonempty_iff]
  · intro hb
    convert Meta66169Clause.ratio_iff (d := d) hq hr hb using 1 <;>
      dsimp only [Meta66169Model.Wins, Meta66169Score.score, Meta66169Score.dist, Meta66169Score.err, Meta66169Hosts.words, Meta66169Transcript.run, Meta66169Volume.vol] <;>
      congr! <;> funext s <;> ext x <;> simp [eq_decide, Finset.filter_nonempty_iff]

