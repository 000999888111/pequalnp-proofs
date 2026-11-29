import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2717
open Finset

abbrev Gt := Bool × ℕ × ℕ
abbrev In (k : ℕ) := Fin k → Bool → ℕ

def wires (gates : List Gt) (inputs : List ℕ) : List ℕ :=
  gates.foldl (fun (ws : List ℕ) (g : Gt) => ws ++ [if g.1 then ws.getD g.2.1 0 * ws.getD g.2.2 0 else ws.getD g.2.1 0 + ws.getD g.2.2 0]) inputs

theorem wires_snoc (gs : List Gt) (g : Gt) (i : List ℕ) : wires (gs ++ [g]) i = wires gs i ++
    [if g.1 then (wires gs i).getD g.2.1 0 * (wires gs i).getD g.2.2 0 else (wires gs i).getD g.2.1 0 + (wires gs i).getD g.2.2 0] := by
  simp [wires, List.foldl_append]

theorem wires_len (gs : List Gt) (i : List ℕ) : (wires gs i).length = i.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires]
  | append_singleton gs g ih => rw [wires_snoc, List.length_append, ih]; simp; omega

theorem wires_pre (gs ext : List Gt) (i : List ℕ) : wires gs i <+: wires (gs ++ ext) i := by
  induction ext using List.reverseRecOn with
  | nil => simp
  | append_singleton ext g ih =>
    rw [← List.append_assoc, wires_snoc]
    exact ih.trans (List.prefix_append _ _)

theorem getD_pre {l l' : List ℕ} (h : l <+: l') {i : ℕ} (hi : i < l.length) : l'.getD i 0 = l.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

section Build
variable {k m : ℕ} (inp : In k → List ℕ) (hinp : ∀ W, (inp W).length = m)

def Ok (m : ℕ) (gs : List Gt) : Prop := ∀ j : Fin gs.length, (gs.get j).2.1 < m + j.val ∧ (gs.get j).2.2 < m + j.val

def Wr (m : ℕ) (gs : List Gt) (f : In k → ℕ) : Prop := ∃ i < m + gs.length, ∀ W, (wires gs (inp W)).getD i 0 = f W

include hinp in
theorem Wr.mono {gs gs' : List Gt} (h : gs <+: gs') {f : In k → ℕ} (hf : Wr inp m gs f) : Wr inp m gs' f := by
  obtain ⟨i, hi, hv⟩ := hf
  obtain ⟨t, rfl⟩ := h
  refine ⟨i, by rw [List.length_append]; omega, fun W => ?_⟩
  rw [getD_pre (wires_pre gs t _) (by rw [wires_len, hinp]; exact hi)]
  exact hv W

def Bd (m : ℕ) (gs : List Gt) (c : ℕ) (Q : List Gt → Prop) : Prop :=
  ∃ gs', gs <+: gs' ∧ gs'.length ≤ gs.length + c ∧ Ok m gs' ∧ Q gs'

theorem Bd.pure {gs : List Gt} {Q : List Gt → Prop} (hok : Ok m gs) (h : Q gs) : Bd m gs 0 Q := ⟨gs, List.prefix_refl _, by omega, hok, h⟩

theorem Bd.bind {gs : List Gt} {c d : ℕ} {Q Q' : List Gt → Prop} (h : Bd m gs c Q)
    (h' : ∀ gs', gs <+: gs' → Ok m gs' → Q gs' → Bd m gs' d Q') : Bd m gs (c + d) Q' := by
  obtain ⟨g1, a1, a2, a3, a4⟩ := h
  obtain ⟨g2, b1, b2, b3, b4⟩ := h' g1 a1 a3 a4
  exact ⟨g2, a1.trans b1, by omega, b3, b4⟩

theorem Bd.le {gs : List Gt} {c d : ℕ} {Q : List Gt → Prop} (h : Bd m gs c Q) (hcd : c ≤ d) : Bd m gs d Q := by
  obtain ⟨g1, a1, a2, a3, a4⟩ := h
  exact ⟨g1, a1, by omega, a3, a4⟩

theorem Bd.imp {gs : List Gt} {c : ℕ} {Q Q' : List Gt → Prop} (h : Bd m gs c Q) (hQ : ∀ gs', gs <+: gs' → Q gs' → Q' gs') : Bd m gs c Q' := by
  obtain ⟨g1, a1, a2, a3, a4⟩ := h
  exact ⟨g1, a1, a2, a3, hQ _ a1 a4⟩

theorem Bd.all {ι : Type} (s : Finset ι) (c : ℕ) (Q : ι → List Gt → Prop) (mono : ∀ x gs gs', gs <+: gs' → Q x gs → Q x gs')
    {gs : List Gt} (hok : Ok m gs) (h : ∀ x ∈ s, ∀ gs', gs <+: gs' → Ok m gs' → Bd m gs' c (Q x)) :
    Bd m gs (s.card * c) (fun gs' => ∀ x ∈ s, Q x gs') := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.pure hok (by simp)
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, Nat.add_mul, one_mul]
    refine (ih fun x hx => h x (mem_insert_of_mem hx)).bind fun g1 p1 ok1 q1 => ?_
    refine (h a (mem_insert_self _ _) g1 p1 ok1).imp fun g2 p2 q2 x hx => ?_
    rcases mem_insert.1 hx with e | e
    · subst e; exact q2
    · exact mono x _ _ p2 (q1 x e)

include hinp in
theorem gate {gs : List Gt} (hok : Ok m gs) {f g : In k → ℕ} (hf : Wr inp m gs f) (hg : Wr inp m gs g) (b : Bool) :
    Bd m gs 1 (fun gs' => Wr inp m gs' (fun W => if b then f W * g W else f W + g W)) := by
  obtain ⟨i, hi, vi⟩ := hf
  obtain ⟨j, hj, vj⟩ := hg
  refine ⟨gs ++ [(b, i, j)], List.prefix_append _ _, by simp, ?_, m + gs.length, by simp, fun W => ?_⟩
  · intro t
    have ht : t.val < gs.length + 1 := lt_of_lt_of_eq t.isLt (by simp)
    by_cases h : t.val < gs.length
    · have : (gs ++ [(b, i, j)]).get t = gs.get ⟨t.val, h⟩ := by
        simp only [List.get_eq_getElem]; rw [List.getElem_append_left h]
      rw [this]; exact hok ⟨t.val, h⟩
    · have e : t.val = gs.length := by omega
      have : (gs ++ [(b, i, j)]).get t = (b, i, j) := by
        simp only [List.get_eq_getElem, e]; simp
      rw [this, e]; exact ⟨hi, hj⟩
  · rw [wires_snoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [wires_len, hinp])]
    rw [wires_len, hinp, Nat.sub_self]
    dsimp only
    rw [vi, vj]; simp

include hinp in
theorem wsum {ι : Type} (s : Finset ι) (f : ι → In k → ℕ) {gs : List Gt} (hok : Ok m gs) (h0 : Wr inp m gs (fun _ => 0))
    (hf : ∀ x ∈ s, Wr inp m gs (f x)) : Bd m gs s.card (fun gs' => Wr inp m gs' (fun W => ∑ x ∈ s, f x W)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.pure hok h0
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha]
    refine (ih fun x hx => hf x (mem_insert_of_mem hx)).bind fun g1 p1 ok1 q1 => ?_
    refine (gate inp hinp ok1 (Wr.mono inp hinp p1 (hf a (mem_insert_self _ _))) q1 false).imp fun g2 p2 q2 => ?_
    simpa [sum_insert ha] using q2

variable (r : ℕ)
open Polynomial in

def Has (m : ℕ) (gs : List Gt) (P : In k → ℕ[X]) : Prop :=
  (∀ W, P W = 0) ∨ ∃ ν : ℕ, (∀ W, ∀ n < ν, (P W).coeff n = 0) ∧ (P fun _ _ => 1).coeff ν ≠ 0 ∧
    ∀ j ≤ r, Wr inp m gs (fun W => (P W).coeff (ν + j))

include hinp in
theorem Has.mono {gs gs' : List Gt} (h : gs <+: gs') {P : In k → Polynomial ℕ} (hP : Has inp r m gs P) : Has inp r m gs' P := by
  rcases hP with h0 | ⟨ν, a, b, c⟩
  · exact Or.inl h0
  · exact Or.inr ⟨ν, a, b, fun j hj => Wr.mono inp hinp h (c j hj)⟩

include hinp in
theorem Has.mul {gs : List Gt} (hok : Ok m gs) (h0 : Wr inp m gs (fun _ => 0)) {P Q : In k → Polynomial ℕ} (hP : Has inp r m gs P) (hQ : Has inp r m gs Q) :
    Bd m gs (2 * (r + 1) ^ 2) (fun gs' => Has inp r m gs' (fun W => P W * Q W)) := by
  rcases hP with hP | ⟨ν, a, b, c⟩
  · exact (Bd.pure hok (Or.inl fun W => by dsimp only; rw [hP]; simp)).le (by omega)
  rcases hQ with hQ | ⟨μ, a', b', c'⟩
  · exact (Bd.pure hok (Or.inl fun W => by dsimp only; rw [hQ]; simp)).le (by omega)
  have low : ∀ W, ∀ j, (P W * Q W).coeff (ν + μ + j) = ∑ i ∈ range (j + 1), (P W).coeff (ν + i) * (Q W).coeff (μ + (j - i)) := by
    intro W j
    rw [Polynomial.coeff_mul]
    symm
    refine sum_of_injOn (fun i => (ν + i, μ + (j - i))) ?_ ?_ ?_ ?_
    · intro i _ i' _ e; simp only [Prod.mk.injEq] at e; omega
    · intro i hi
      have : i < j + 1 := by simpa using hi
      simp only [mem_coe, HasAntidiagonal.mem_antidiagonal]; omega
    · rintro ⟨x, y⟩ hxy hne
      rw [HasAntidiagonal.mem_antidiagonal] at hxy
      dsimp only at hxy ⊢
      by_cases hx : x < ν
      · rw [a W x hx, zero_mul]
      · by_cases hy : y < μ
        · rw [a' W y hy, mul_zero]
        · exact absurd ⟨x - ν, by simp; omega, by simp; omega⟩ hne
    · intro i _; rfl
  have main : Bd m gs ((range (r + 1)).card * (2 * (r + 1))) (fun gs' => ∀ j ∈ range (r + 1), Wr inp m gs' (fun W => (P W * Q W).coeff (ν + μ + j))) := by
    refine Bd.all (range (r + 1)) (2 * (r + 1)) (fun j g => Wr inp m g (fun W => (P W * Q W).coeff (ν + μ + j))) (fun j g g' p h => Wr.mono inp hinp p h) hok fun j hj g1 p1 ok1 => ?_
    have hj' : j ≤ r := by rw [mem_range] at hj; omega
    have s1 : Bd m g1 ((range (j + 1)).card * 1) (fun g2 => ∀ i ∈ range (j + 1), Wr inp m g2 (fun W => (P W).coeff (ν + i) * (Q W).coeff (μ + (j - i)))) := by
      refine Bd.all (range (j + 1)) 1 (fun i g => Wr inp m g (fun W => (P W).coeff (ν + i) * (Q W).coeff (μ + (j - i)))) (fun j g g' p h => Wr.mono inp hinp p h) ok1 fun i hi g2 p2 ok2 => ?_
      rw [mem_range] at hi
      exact (gate inp hinp ok2 (Wr.mono inp hinp (p1.trans p2) (c i (by omega))) (Wr.mono inp hinp (p1.trans p2) (c' (j - i) (by omega))) true).imp fun _ _ q => by simpa using q
    rw [card_range] at s1
    refine ((s1.bind fun g2 p2 ok2 q2 => wsum inp hinp (range (j + 1)) _ ok2 (Wr.mono inp hinp (p1.trans p2) h0) q2).imp fun g3 _ q3 => ?_).le (by rw [card_range]; omega)
    simp only [low]; exact q3
  rw [card_range] at main
  refine (main.imp fun g _ q => Or.inr ⟨ν + μ, fun W n hn => ?_, ?_, fun j hj => q j (by rw [mem_range]; omega)⟩).le (le_of_eq (by ring))
  · rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h : x.1 < ν
    · rw [a W _ h, zero_mul]
    · rw [a' W _ (by omega), mul_zero]
  · have := low (fun _ _ => 1) 0
    rw [add_zero] at this
    rw [this]
    simpa using ⟨b, b'⟩

include hinp in
theorem Has.sum {ι : Type} (s : Finset ι) {gs : List Gt} (hok : Ok m gs) (h0 : Wr inp m gs (fun _ => 0)) (P : ι → In k → Polynomial ℕ)
    (hP : ∀ x ∈ s, Has inp r m gs (P x)) : Bd m gs (s.card * (r + 1)) (fun gs' => Has inp r m gs' (fun W => ∑ x ∈ s, P x W)) := by
  classical
  by_cases hz : ∀ x ∈ s, ∀ W, P x W = 0
  · exact (Bd.pure hok (Or.inl fun W => sum_eq_zero fun x hx => hz x hx W)).le (by omega)
  · have hfull : ∀ x ∈ s, ∃ ν : ℕ, (∀ W, ∀ n < ν, (P x W).coeff n = 0) ∧ ((∀ W, P x W = 0) ∨ ((P x fun _ _ => 1).coeff ν ≠ 0 ∧ ∀ j ≤ r, Wr inp m gs (fun W => (P x W).coeff (ν + j)))) := by
      intro x hx
      rcases hP x hx with h | ⟨ν, a, b, c⟩
      · exact ⟨0, fun W n hn => by omega, Or.inl h⟩
      · exact ⟨ν, a, Or.inr ⟨b, c⟩⟩
    choose! ν a bc using hfull
    let s' := s.filter fun x => ¬ ∀ W, P x W = 0
    have hne : s'.Nonempty := by
      push Not at hz
      obtain ⟨x, hx, W, hW⟩ := hz
      exact ⟨x, mem_filter.2 ⟨hx, fun h => hW (h W)⟩⟩
    obtain ⟨x0, hx0, hmin⟩ := exists_min_image s' ν hne
    have hx0s := (mem_filter.1 hx0).1
    have bc' : ∀ x ∈ s', (P x fun _ _ => 1).coeff (ν x) ≠ 0 ∧ ∀ j ≤ r, Wr inp m gs (fun W => (P x W).coeff (ν x + j)) := fun x hx =>
      (bc x (mem_filter.1 hx).1).resolve_left (mem_filter.1 hx).2
    have each : ∀ x ∈ s, ∀ j ≤ r, Wr inp m gs (fun W => (P x W).coeff (ν x0 + j)) := by
      intro x hx j hj
      by_cases hx' : x ∈ s'
      · have := hmin x hx'
        by_cases hlt : ν x0 + j < ν x
        · have : (fun W => (P x W).coeff (ν x0 + j)) = fun _ => 0 := funext fun W => a x hx W _ hlt
          rw [this]; exact h0
        · have e : ν x0 + j = ν x + (ν x0 + j - ν x) := by omega
          rw [e]; exact (bc' x hx').2 _ (by omega)
      · have hz : ∀ W, P x W = 0 := by
          by_contra h; exact hx' (mem_filter.2 ⟨hx, h⟩)
        have : (fun W => (P x W).coeff (ν x0 + j)) = fun _ => 0 := funext fun W => by rw [hz]; simp
        rw [this]; exact h0
    have main : Bd m gs ((range (r + 1)).card * s.card) (fun gs' => ∀ j ∈ range (r + 1), Wr inp m gs' (fun W => ∑ x ∈ s, (P x W).coeff (ν x0 + j))) := by
      refine Bd.all (range (r + 1)) s.card (fun j g => Wr inp m g (fun W => ∑ x ∈ s, (P x W).coeff (ν x0 + j))) (fun j g g' p h => Wr.mono inp hinp p h) hok fun j hj g1 p1 ok1 => ?_
      rw [mem_range] at hj
      exact wsum inp hinp s _ ok1 (Wr.mono inp hinp p1 h0) fun x hx => Wr.mono inp hinp p1 (each x hx j (by omega))
    rw [card_range] at main
    refine (main.imp fun g _ q => Or.inr ⟨ν x0, fun W n hn => ?_, ?_, fun j hj => ?_⟩).le (le_of_eq (by ring))
    · rw [Polynomial.finsetSum_coeff]
      refine sum_eq_zero fun x hx => ?_
      by_cases hx' : x ∈ s'
      · exact a x hx W n (lt_of_lt_of_le hn (hmin x hx'))
      · have hz : ∀ W, P x W = 0 := by
          by_contra h; exact hx' (mem_filter.2 ⟨hx, h⟩)
        rw [hz]; simp
    · rw [Polynomial.finsetSum_coeff]
      intro h
      exact (bc' x0 hx0).1 ((sum_eq_zero_iff.1 h) x0 hx0s)
    · have := q j (by rw [mem_range]; omega)
      simpa only [Polynomial.finsetSum_coeff] using this

include hinp in
theorem Has.smul {gs : List Gt} (hok : Ok m gs) (j : Fin k) (b : Bool) (hw : Wr inp m gs (fun W => W j b)) {P : In k → Polynomial ℕ} (hP : Has inp r m gs P) :
    Bd m gs (r + 1) (fun gs' => Has inp r m gs' (fun W => P W * Polynomial.C (W j b))) := by
  rcases hP with hP | ⟨ν, a, d, c⟩
  · exact (Bd.pure hok (Or.inl fun W => by dsimp only; rw [hP]; simp)).le (by omega)
  have main : Bd m gs ((range (r + 1)).card * 1) (fun gs' => ∀ i ∈ range (r + 1), Wr inp m gs' (fun W => (P W * Polynomial.C (W j b)).coeff (ν + i))) := by
    refine Bd.all (range (r + 1)) 1 (fun i g => Wr inp m g (fun W => (P W * Polynomial.C (W j b)).coeff (ν + i))) (fun j g g' p h => Wr.mono inp hinp p h) hok fun i hi g1 p1 ok1 => ?_
    rw [mem_range] at hi
    refine (gate inp hinp ok1 (Wr.mono inp hinp p1 (c i (by omega))) (Wr.mono inp hinp p1 hw) true).imp fun _ _ q => ?_
    simpa [Polynomial.coeff_mul_C] using q
  rw [card_range, mul_one] at main
  refine main.imp fun g _ q => Or.inr ⟨ν, fun W n hn => ?_, ?_, fun i hi => q i (by rw [mem_range]; omega)⟩
  · rw [Polynomial.coeff_mul_C, a W n hn, zero_mul]
  · rw [Polynomial.coeff_mul_C]; simpa using d

include hinp in
theorem Has.dot {ι : Type} (s : Finset ι) {gs : List Gt} (hok : Ok m gs) (h0 : Wr inp m gs (fun _ => 0)) (P Q : ι → In k → Polynomial ℕ)
    (hP : ∀ x ∈ s, Has inp r m gs (P x)) (hQ : ∀ x ∈ s, Has inp r m gs (Q x)) :
    Bd m gs (s.card * (3 * (r + 1) ^ 2)) (fun gs' => Has inp r m gs' (fun W => ∑ x ∈ s, P x W * Q x W)) := by
  have s1 : Bd m gs (s.card * (2 * (r + 1) ^ 2)) (fun g => ∀ x ∈ s, Has inp r m g (fun W => P x W * Q x W)) :=
    Bd.all s (2 * (r + 1) ^ 2) (fun x g => Has inp r m g (fun W => P x W * Q x W)) (fun x g g' p h => Has.mono inp hinp r p h) hok fun x hx g1 p1 ok1 =>
      Has.mul inp hinp r ok1 (Wr.mono inp hinp p1 h0) (Has.mono inp hinp r p1 (hP x hx)) (Has.mono inp hinp r p1 (hQ x hx))
  refine (s1.bind fun g1 p1 ok1 q1 => Has.sum inp hinp r s ok1 (Wr.mono inp hinp p1 h0) _ q1).le ?_
  have : r + 1 ≤ (r + 1) ^ 2 := by nlinarith
  nlinarith

end Build
end PEqualNP.Outside.L_lib_2717

namespace PEqualNP.Outside.L_lib_2717
open Finset

section Tree
variable {S : Type} [Fintype S] [DecidableEq S] {R : Type} [CommSemiring R] (q : ℕ → ℕ) (E : ℕ → S → S → R)

abbrev St (S R : Type) := ℕ → S → R
def del (s : S) : S → R := fun s' => if s' = s then 1 else 0
def msg (n : ℕ) (v : S → R) (s' : S) : R := ∑ s, E n s' s * v s
def stp (n : ℕ) (A : St S R) : St S R := Function.update A (q n) (fun s => A (q n) s * msg E n (A n) s)

def Tt : ℕ → St S R → R
  | 0, A => ∑ s, E 0 s s * A 0 s
  | n + 1, A => Tt n (stp q E (n + 1) A)
def adj (n : ℕ) (A : St S R) (i : ℕ) (s : S) : R := Tt q E n (Function.update A i (del s))

omit [DecidableEq S] in
theorem Tt_congr (hq : ∀ n, 0 < n → q n < n) (n : ℕ) : ∀ A A' : St S R, (∀ i ≤ n, A i = A' i) → Tt q E n A = Tt q E n A' := by
  induction n with
  | zero => intro A A' h; simp only [Tt, h 0 le_rfl]
  | succ n ih =>
    intro A A' h
    simp only [Tt]
    apply ih
    intro i hi
    unfold stp
    have hqn := hq (n + 1) (by omega)
    by_cases e : i = q (n + 1)
    · subst e; rw [Function.update_self, Function.update_self, h _ (by omega), h (n + 1) le_rfl]
    · rw [Function.update_of_ne e, Function.update_of_ne e, h i (by omega)]

theorem vec_eq (v : S → R) : v = fun s' => ∑ s, v s * del s s' := by
  funext s'; unfold del; simp

theorem Tt_lin (hq : ∀ n, 0 < n → q n < n) (n : ℕ) : ∀ (A : St S R) (i : ℕ), i ≤ n → ∀ {ι : Type} (T : Finset ι) (c : ι → R) (v : ι → S → R),
    Tt q E n (Function.update A i (fun s => ∑ x ∈ T, c x * v x s)) = ∑ x ∈ T, c x * Tt q E n (Function.update A i (v x)) := by
  induction n with
  | zero =>
    intro A i hi ι T c v
    have : i = 0 := by omega
    subst this
    simp only [Tt, Function.update_self]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring
  | succ n ih =>
    intro A i hi ι T c v
    simp only [Tt]
    have hqn := hq (n + 1) (by omega)
    by_cases h1 : i = n + 1
    · subst h1
      have hne : q (n + 1) ≠ n + 1 := by omega
      have e : ∀ u : S → R, Tt q E n (stp q E (n + 1) (Function.update A (n + 1) u)) = Tt q E n (Function.update A (q (n + 1)) (fun s => A (q (n + 1)) s * msg E (n + 1) u s)) := by
        intro u
        apply Tt_congr q E hq
        intro j hj
        unfold stp
        rw [Function.update_self, Function.update_of_ne hne]
        by_cases ej : j = q (n + 1)
        · rw [ej, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne ej, Function.update_of_ne ej, Function.update_of_ne (by omega)]
      rw [e]
      have e2 : (fun s => A (q (n + 1)) s * msg E (n + 1) (fun s => ∑ x ∈ T, c x * v x s) s) = fun s => ∑ x ∈ T, c x * (A (q (n + 1)) s * msg E (n + 1) (v x) s) := by
        funext s
        unfold msg
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring
      rw [e2, ih A (q (n + 1)) (by omega)]
      exact sum_congr rfl fun x _ => by rw [e]
    · have hin : i ≤ n := by omega
      by_cases h2 : i = q (n + 1)
      · have e : ∀ u : S → R, stp q E (n + 1) (Function.update A i u) = Function.update A i (fun s => u s * msg E (n + 1) (A (n + 1)) s) := by
          intro u
          unfold stp
          rw [← h2, Function.update_self, Function.update_of_ne (fun e => h1 e.symm), Function.update_idem]
        rw [e]
        have e2 : (fun s => (∑ x ∈ T, c x * v x s) * msg E (n + 1) (A (n + 1)) s) = fun s => ∑ x ∈ T, c x * (v x s * msg E (n + 1) (A (n + 1)) s) := by
          funext s; rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
        rw [e2, ih A i hin]
        exact sum_congr rfl fun x _ => by rw [e]
      · have e : ∀ u : S → R, stp q E (n + 1) (Function.update A i u) = Function.update (stp q E (n + 1) A) i u := by
          intro u
          unfold stp
          rw [Function.update_of_ne (fun e => h2 e.symm), Function.update_of_ne (fun e => h1 e.symm)]
          exact Function.update_comm (fun e => h2 e) _ _ _
        rw [e, ih _ i hin]
        exact sum_congr rfl fun x _ => by rw [e]

theorem Tt_adj (hq : ∀ n, 0 < n → q n < n) (n : ℕ) (A : St S R) (i : ℕ) (hi : i ≤ n) (v : S → R) :
    Tt q E n (Function.update A i v) = ∑ s, v s * adj q E n A i s := by
  conv_lhs => rw [vec_eq v]
  exact Tt_lin q E hq n A i hi univ v del

theorem adj_zero (A : St S R) (s : S) : adj q E 0 A 0 s = E 0 s s := by
  simp [adj, Tt, del]

theorem adj_other (hq : ∀ n, 0 < n → q n < n) (n : ℕ) (A : St S R) (i : ℕ) (hi : i ≤ n) (h2 : i ≠ q (n + 1)) (s : S) :
    adj q E (n + 1) A i s = adj q E n (stp q E (n + 1) A) i s := by
  unfold adj
  simp only [Tt]
  congr 1
  unfold stp
  rw [Function.update_of_ne (fun e => h2 e.symm), Function.update_of_ne (by omega)]
  exact Function.update_comm (fun e => h2 e) _ _ _

theorem adj_par (hq : ∀ n, 0 < n → q n < n) (n : ℕ) (A : St S R) (s : S) :
    adj q E (n + 1) A (q (n + 1)) s = msg E (n + 1) (A (n + 1)) s * adj q E n (stp q E (n + 1) A) (q (n + 1)) s := by
  have hqn := hq (n + 1) (by omega)
  have e : adj q E (n + 1) A (q (n + 1)) s = Tt q E n (Function.update (stp q E (n + 1) A) (q (n + 1)) (fun s' => del s s' * msg E (n + 1) (A (n + 1)) s')) := by
    unfold adj
    simp only [Tt]
    congr 1
    unfold stp
    rw [Function.update_self, Function.update_of_ne (show n + 1 ≠ q (n + 1) by omega), Function.update_idem, Function.update_idem]
  rw [e, Tt_adj q E hq n _ _ (by omega)]
  simp [del]

theorem adj_last (hq : ∀ n, 0 < n → q n < n) (n : ℕ) (A : St S R) (s : S) :
    adj q E (n + 1) A (n + 1) s = ∑ s', E (n + 1) s' s * (A (q (n + 1)) s' * adj q E n (stp q E (n + 1) A) (q (n + 1)) s') := by
  have hqn := hq (n + 1) (by omega)
  have hne : q (n + 1) ≠ n + 1 := by omega
  have e : adj q E (n + 1) A (n + 1) s = Tt q E n (Function.update (stp q E (n + 1) A) (q (n + 1)) (fun s' => A (q (n + 1)) s' * E (n + 1) s' s)) := by
    unfold adj
    simp only [Tt]
    apply Tt_congr q E hq
    intro j hj
    unfold stp
    rw [Function.update_self, Function.update_of_ne hne]
    by_cases ej : j = q (n + 1)
    · rw [ej, Function.update_self, Function.update_self]
      funext s'
      simp [msg, del]
    · rw [Function.update_of_ne ej, Function.update_of_ne ej, Function.update_of_ne (by omega), Function.update_of_ne ej]
  rw [e, Tt_adj q E hq n _ _ (by omega)]
  exact sum_congr rfl fun s' _ => by ring

theorem Tt_sum (hq : ∀ n, 0 < n → q n < n) (hq0 : q 0 = 0) (n : ℕ) : ∀ A : St S R,
    Tt q E n A = ∑ s : Fin (n + 1) → S, ∏ i : Fin (n + 1), (E i.val (s ⟨q i.val, by
      rcases Nat.eq_zero_or_pos i.val with h | h
      · rw [h, hq0]; omega
      · have := hq _ h; omega⟩) (s i) * A i.val (s i)) := by
  induction n with
  | zero =>
    intro A
    simp only [Tt]
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) S).symm]
    refine sum_congr rfl fun s _ => ?_
    simp
  | succ n ih =>
    intro A
    simp only [Tt]
    rw [ih]
    have hqn := hq (n + 1) (by omega)
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 2) => S)), Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    let p : Fin (n + 1) := ⟨q (n + 1), hqn⟩
    have e1 : ∀ i : Fin (n + 1), (E i.val (s ⟨q i.val, by
        rcases Nat.eq_zero_or_pos i.val with h | h
        · rw [h, hq0]; omega
        · have := hq _ h; omega⟩) (s i) * stp q E (n + 1) A i.val (s i)) =
        (E i.val (s ⟨q i.val, by
        rcases Nat.eq_zero_or_pos i.val with h | h
        · rw [h, hq0]; omega
        · have := hq _ h; omega⟩) (s i) * A i.val (s i)) * (if i = p then msg E (n + 1) (A (n + 1)) (s p) else 1) := by
      intro i
      have key : ∀ j x, stp q E (n + 1) A j x = A j x * (if j = q (n + 1) then msg E (n + 1) (A (n + 1)) x else 1) := by
        intro j x
        unfold stp
        by_cases hj : j = q (n + 1)
        · subst hj; rw [Function.update_self, if_pos rfl]
        · rw [Function.update_of_ne hj, if_neg hj, mul_one]
      rw [key, ← mul_assoc]
      congr 1
      by_cases hi : i = p
      · subst hi; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hi, if_neg (fun e => hi (Fin.ext e))]
    rw [prod_congr rfl fun i _ => e1 i, prod_mul_distrib, prod_ite_eq' univ p (fun _ => msg E (n + 1) (A (n + 1)) (s p))]
    simp only [mem_univ, if_true]
    unfold msg
    rw [mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [Fin.prod_univ_castSucc (n := n + 1)]
    have sn : ∀ (j : ℕ) (hj : j < n + 1), (Fin.snocEquiv (fun _ : Fin (n + 2) => S)) (τ, s) ⟨j, by omega⟩ = s ⟨j, hj⟩ := by
      intro j hj
      have : (⟨j, by omega⟩ : Fin (n + 2)) = (⟨j, hj⟩ : Fin (n + 1)).castSucc := rfl
      rw [this]
      exact Fin.snoc_castSucc (α := fun _ => S) τ s ⟨j, hj⟩
    have sl : (Fin.snocEquiv (fun _ : Fin (n + 2) => S)) (τ, s) (Fin.last (n + 1)) = τ := Fin.snoc_last (α := fun _ => S) τ s
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      have hb : q i.val < n + 1 := by
        rcases Nat.eq_zero_or_pos i.val with h | h
        · rw [h, hq0]; omega
        · have := hq _ h; omega
      have e2 : (Fin.snocEquiv (fun _ : Fin (n + 2) => S)) (τ, s) i.castSucc = s i := sn i.val i.isLt
      rw [e2]
      congr 2
      exact (sn (q i.val) hb).symm
    · rw [sl]
      congr 2
      exact (sn (q (n + 1)) hqn).symm

end Tree
end PEqualNP.Outside.L_lib_2717

namespace PEqualNP.Outside.L_lib_2717
open Finset

section Circ
variable {S : Type} [Fintype S] [DecidableEq S] {k m r : ℕ} (inp : In k → List ℕ) (hinp : ∀ W, (inp W).length = m)
  (q : ℕ → ℕ) (hq : ∀ n, 0 < n → q n < n) (E : ℕ → S → S → Polynomial ℕ)
  (hE : ∀ gs n s' s, Has inp r m gs (fun _ => E n s' s)) (h0 : ∀ gs, Wr inp m gs (fun _ => 0))
  (hW : ∀ gs j b, Wr inp m gs (fun W => W j b))

include hinp hq hE h0 in
theorem build (hS : 0 < Fintype.card S) (n : ℕ) : ∀ (gs : List Gt), Ok m gs → ∀ A : In k → ℕ → S → Polynomial ℕ,
    (∀ i ≤ n, ∀ s, Has inp r m gs (fun W => A W i s)) →
    Bd m gs (n * (12 * (Fintype.card S) ^ 2 * (r + 1) ^ 2) + 3 * Fintype.card S * (r + 1) ^ 2) (fun g =>
      Has inp r m g (fun W => Tt q E n (A W)) ∧ ∀ i ≤ n, ∀ s, Has inp r m g (fun W => adj q E n (A W) i s)) := by
  induction n with
  | zero =>
    intro gs hok A hA
    have d := Has.dot inp hinp r (univ : Finset S) hok (h0 gs) (fun s _ => E 0 s s) (fun s W => A W 0 s) (fun s _ => hE _ _ _ _) (fun s _ => hA 0 le_rfl s)
    refine (d.imp fun g p h => ⟨h, fun i hi s => ?_⟩).le (by rw [card_univ]; apply le_of_eq; ring)
    have : i = 0 := by omega
    subst this
    simp only [adj_zero]
    exact hE _ _ _ _
  | succ n ih =>
    intro gs hok A hA
    have hqn := hq (n + 1) (by omega)
    let t := q (n + 1)
    let N := Fintype.card S
    let L := (r + 1) ^ 2
    have mn : ∀ {g g' : List Gt} {P : In k → Polynomial ℕ}, g <+: g' → Has inp r m g P → Has inp r m g' P := fun p h => Has.mono inp hinp r p h

    have b1 : Bd m gs (N * (N * (3 * L))) (fun g => ∀ s' ∈ (univ : Finset S), Has inp r m g (fun W => msg E (n + 1) (A W (n + 1)) s')) := by
      refine Bd.all univ (N * (3 * L)) (fun s' g => Has inp r m g (fun W => msg E (n + 1) (A W (n + 1)) s')) (fun x g g' p h => mn p h) hok fun s' _ g1 p1 ok1 => ?_
      exact Has.dot inp hinp r (univ : Finset S) ok1 (h0 g1) (fun s _ => E (n + 1) s' s) (fun s W => A W (n + 1) s) (fun s _ => hE _ _ _ _) (fun s _ => mn p1 (hA (n + 1) le_rfl s))

    have b2 : ∀ g1, gs <+: g1 → Ok m g1 → (∀ s' ∈ (univ : Finset S), Has inp r m g1 (fun W => msg E (n + 1) (A W (n + 1)) s')) →
        Bd m g1 (N * (2 * L)) (fun g => ∀ s ∈ (univ : Finset S), Has inp r m g (fun W => A W t s * msg E (n + 1) (A W (n + 1)) s)) := fun g1 p1 ok1 h1 =>
      Bd.all univ (2 * L) (fun s g => Has inp r m g (fun W => A W t s * msg E (n + 1) (A W (n + 1)) s)) (fun x g g' p h => mn p h) ok1 fun s hs g2 p2 ok2 =>
        Has.mul inp hinp r ok2 (h0 g2) (mn (p1.trans p2) (hA t (by omega) s)) (mn p2 (h1 s hs))
    have b3 : Bd m gs (N * (N * (3 * L)) + (N * (2 * L) + ((n * (12 * N ^ 2 * L) + 3 * N * L) + (N * (2 * L) + (N * (2 * L) + N * (N * (3 * L))))))) (fun g =>
        Has inp r m g (fun W => Tt q E (n + 1) (A W)) ∧ ∀ i ≤ n + 1, ∀ s, Has inp r m g (fun W => adj q E (n + 1) (A W) i s)) := by
      refine b1.bind fun g1 p1 ok1 h1 => ?_
      refine (b2 g1 p1 ok1 h1).bind fun g2 p2 ok2 h2 => ?_
      refine (ih g2 ok2 (fun W => stp q E (n + 1) (A W)) (fun i hi s => ?_)).bind fun g3 p3 ok3 h3 => ?_
      · unfold stp
        by_cases hi' : i = q (n + 1)
        · subst hi'
          simp only [Function.update_self]
          exact h2 s (mem_univ s)
        · simp only [Function.update_of_ne hi']
          exact mn (p1.trans p2) (hA i (by omega) s)
      obtain ⟨hT, hadj⟩ := h3
      have b4 : Bd m g3 (N * (2 * L)) (fun g => ∀ s' ∈ (univ : Finset S), Has inp r m g (fun W => A W t s' * adj q E n (stp q E (n + 1) (A W)) t s')) :=
        Bd.all univ (2 * L) (fun s' g => Has inp r m g (fun W => A W t s' * adj q E n (stp q E (n + 1) (A W)) t s')) (fun x g g' p h => mn p h) ok3 fun s hs g4 p4 ok4 =>
          Has.mul inp hinp r ok4 (h0 g4) (mn (((p1.trans p2).trans p3).trans p4) (hA t (by omega) s)) (mn p4 (hadj t (by omega) s))
      refine b4.bind fun g4 p4 ok4 h4 => ?_
      have b5 : Bd m g4 (N * (2 * L)) (fun g => ∀ s ∈ (univ : Finset S), Has inp r m g (fun W => msg E (n + 1) (A W (n + 1)) s * adj q E n (stp q E (n + 1) (A W)) t s)) :=
        Bd.all univ (2 * L) (fun s g => Has inp r m g (fun W => msg E (n + 1) (A W (n + 1)) s * adj q E n (stp q E (n + 1) (A W)) t s)) (fun x g g' p h => mn p h) ok4 fun s hs g5 p5 ok5 =>
          Has.mul inp hinp r ok5 (h0 g5) (mn (((p2.trans p3).trans p4).trans p5) (h1 s hs)) (mn (p4.trans p5) (hadj t (by omega) s))
      refine b5.bind fun g5 p5 ok5 h5 => ?_
      have b6 : Bd m g5 (N * (N * (3 * L))) (fun g => ∀ s ∈ (univ : Finset S), Has inp r m g (fun W => ∑ s', E (n + 1) s' s * (A W t s' * adj q E n (stp q E (n + 1) (A W)) t s'))) := by
        refine Bd.all univ (N * (3 * L)) (fun s g => Has inp r m g (fun W => ∑ s', E (n + 1) s' s * (A W t s' * adj q E n (stp q E (n + 1) (A W)) t s'))) (fun x g g' p h => mn p h) ok5 fun s _ g6 p6 ok6 => ?_
        exact Has.dot inp hinp r (univ : Finset S) ok6 (h0 g6) (fun s' _ => E (n + 1) s' s) (fun s' W => A W t s' * adj q E n (stp q E (n + 1) (A W)) t s') (fun s' _ => hE _ _ _ _) (fun s' hs' => mn (p5.trans p6) (h4 s' hs'))
      refine b6.imp fun g6 p6 h6 => ⟨mn ((p4.trans p5).trans p6) hT, fun i hi s => ?_⟩
      by_cases h1' : i = n + 1
      · subst h1'
        simp only [adj_last q E hq]
        exact h6 s (mem_univ s)
      · by_cases h2' : i = q (n + 1)
        · subst h2'
          simp only [adj_par q E hq]
          exact mn p6 (h5 s (mem_univ s))
        · have hi' : i ≤ n := by omega
          simp only [adj_other q E hq n _ i hi' h2']
          exact mn ((p4.trans p5).trans p6) (hadj i hi' s)
    refine b3.le ?_
    have hN : N ≤ N ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hS
    have hNL : N * L ≤ N ^ 2 * L := Nat.mul_le_mul_right _ hN
    have e1 : N * (N * (3 * L)) = 3 * (N ^ 2 * L) := by ring
    have e2 : N * (2 * L) = 2 * (N * L) := by ring
    have e3 : (n + 1) * (12 * N ^ 2 * L) = n * (12 * N ^ 2 * L) + 12 * (N ^ 2 * L) := by ring
    change _ ≤ (n + 1) * (12 * N ^ 2 * L) + 3 * N * L
    rw [e1, e2, e3]
    omega

variable (n : ℕ) (lab : Fin k → S → Bool) (pt : Fin k → ℕ) (hpt : ∀ j, pt j ≤ n)

noncomputable def ps (W : In k) (j : Fin k) (A : ℕ → S → Polynomial ℕ) : ℕ → S → Polynomial ℕ :=
  Function.update A (pt j) (fun s => A (pt j) s * Polynomial.C (W j (lab j s)))
noncomputable def TP (W : In k) : List (Fin k) → (ℕ → S → Polynomial ℕ) → Polynomial ℕ
  | [], A => Tt q E n A
  | j :: l, A => TP W l (ps lab pt W j A)
noncomputable def adjP (W : In k) (l : List (Fin k)) (A : ℕ → S → Polynomial ℕ) (i : ℕ) (s : S) : Polynomial ℕ :=
  TP q E n lab pt W l (Function.update A i (del s))

theorem ps_same (W : In k) (j : Fin k) (A : ℕ → S → Polynomial ℕ) (v : S → Polynomial ℕ) :
    ps lab pt W j (Function.update A (pt j) v) = Function.update A (pt j) (fun s => v s * Polynomial.C (W j (lab j s))) := by
  unfold ps; rw [Function.update_self, Function.update_idem]

theorem ps_other (W : In k) (j : Fin k) (A : ℕ → S → Polynomial ℕ) (i : ℕ) (hi : i ≠ pt j) (v : S → Polynomial ℕ) :
    ps lab pt W j (Function.update A i v) = Function.update (ps lab pt W j A) i v := by
  unfold ps; rw [Function.update_of_ne (fun e => hi e.symm)]; exact Function.update_comm hi _ _ _

include hq in
theorem TP_adj (W : In k) (l : List (Fin k)) : ∀ (A : ℕ → S → Polynomial ℕ) (i : ℕ), i ≤ n → ∀ v : S → Polynomial ℕ,
    TP q E n lab pt W l (Function.update A i v) = ∑ s, v s * adjP q E n lab pt W l A i s := by
  induction l with
  | nil => intro A i hi v; exact Tt_adj q E hq n A i hi v
  | cons j l ih =>
    intro A i hi v
    unfold adjP
    simp only [TP]
    by_cases h : i = pt j
    · subst h
      rw [ps_same, ih A _ hi]
      refine sum_congr rfl fun s _ => ?_
      rw [ps_same, ih A _ hi, mul_assoc]
      congr 1
      simp [del]
    · rw [ps_other lab pt W j A i h, ih _ i hi]
      refine sum_congr rfl fun s _ => ?_
      rw [ps_other lab pt W j A i h]; rfl

include hq in
theorem adjP_same (W : In k) (j : Fin k) (l : List (Fin k)) (A : ℕ → S → Polynomial ℕ) (hj : pt j ≤ n) (s : S) :
    adjP q E n lab pt W (j :: l) A (pt j) s = adjP q E n lab pt W l (ps lab pt W j A) (pt j) s * Polynomial.C (W j (lab j s)) := by
  have e : adjP q E n lab pt W l (ps lab pt W j A) (pt j) s = adjP q E n lab pt W l A (pt j) s := by
    unfold adjP ps; rw [Function.update_idem]
  rw [e]
  conv_lhs => unfold adjP
  simp only [TP]
  rw [ps_same, TP_adj q hq E n lab pt W l A _ hj]
  simp [del, mul_comm]

theorem adjP_other (W : In k) (j : Fin k) (l : List (Fin k)) (A : ℕ → S → Polynomial ℕ) (i : ℕ) (hi : i ≠ pt j) (s : S) :
    adjP q E n lab pt W (j :: l) A i s = adjP q E n lab pt W l (ps lab pt W j A) i s := by
  unfold adjP; simp only [TP]; rw [ps_other lab pt W j A i hi]

theorem TP_indep (W W' : In k) (l : List (Fin k)) : (∀ j ∈ l, W j = W' j) → ∀ A, TP q E n lab pt W l A = TP q E n lab pt W' l A := by
  induction l with
  | nil => intro _ A; rfl
  | cons j l ih =>
    intro h A
    simp only [TP]
    have : ps lab pt W j A = ps lab pt W' j A := by unfold ps; rw [h j (by simp)]
    rw [this, ih fun j hj => h j (by simp [hj])]

def ind (b : Bool) : Bool → ℕ := fun b' => if b' = b then 1 else 0

include hq in
theorem tap_eq (W : In k) (j : Fin k) (l : List (Fin k)) (hj : j ∉ l) (hjn : pt j ≤ n) (b : Bool) (A : ℕ → S → Polynomial ℕ) :
    TP q E n lab pt (Function.update W j (ind b)) (j :: l) A =
      ∑ s ∈ univ.filter (fun s => lab j s = b), A (pt j) s * adjP q E n lab pt W l (ps lab pt W j A) (pt j) s := by
  simp only [TP]
  rw [TP_indep q E n lab pt (Function.update W j (ind b)) W l (fun j' h => Function.update_of_ne (fun e => hj (by rw [← e]; exact h)) _ _)]
  have e : ps lab pt (Function.update W j (ind b)) j A = Function.update (ps lab pt W j A) (pt j) (fun s => A (pt j) s * Polynomial.C (ind b (lab j s))) := by
    unfold ps; rw [Function.update_idem, Function.update_self]
  rw [e, TP_adj q hq E n lab pt W l _ _ hjn, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  unfold ind
  split_ifs <;> simp

include hinp hq hE h0 hW hpt in
theorem buildP (hS : 0 < Fintype.card S) (l : List (Fin k)) : l.Nodup → ∀ (gs : List Gt), Ok m gs → ∀ A : In k → ℕ → S → Polynomial ℕ,
    (∀ i ≤ n, ∀ s, Has inp r m gs (fun W => A W i s)) → (∀ j ∈ l, ∀ W x, A (Function.update W j x) = A W) →
    Bd m gs (l.length * (8 * Fintype.card S * (r + 1) ^ 2) + (n * (12 * (Fintype.card S) ^ 2 * (r + 1) ^ 2) + 3 * Fintype.card S * (r + 1) ^ 2)) (fun g =>
      Has inp r m g (fun W => TP q E n lab pt W l (A W)) ∧ (∀ i ≤ n, ∀ s, Has inp r m g (fun W => adjP q E n lab pt W l (A W) i s)) ∧
      ∀ j ∈ l, ∀ b, Has inp r m g (fun W => TP q E n lab pt (Function.update W j (ind b)) l (A (Function.update W j (ind b))))) := by
  induction l with
  | nil =>
    intro _ gs hok A hA _
    refine ((build inp hinp q hq E hE h0 hS n gs hok A hA).imp fun g p h => ⟨h.1, h.2, by simp⟩).le (by simp)
  | cons j l ih =>
    intro hnd gs hok A hA hind
    obtain ⟨hjl, hl⟩ := List.nodup_cons.1 hnd
    let N := Fintype.card S
    let L := (r + 1) ^ 2
    have hrL : r + 1 ≤ L := by dsimp only [L]; nlinarith
    have mn : ∀ {g g' : List Gt} {P : In k → Polynomial ℕ}, g <+: g' → Has inp r m g P → Has inp r m g' P := fun p h => Has.mono inp hinp r p h
    have b1 : Bd m gs (N * L) (fun g => ∀ s ∈ (univ : Finset S), Has inp r m g (fun W => A W (pt j) s * Polynomial.C (W j (lab j s)))) :=
      Bd.all univ L (fun s g => Has inp r m g (fun W => A W (pt j) s * Polynomial.C (W j (lab j s)))) (fun x g g' p h => mn p h) hok fun s _ g1 p1 ok1 =>
        (Has.smul inp hinp r ok1 j (lab j s) (hW g1 j _) (mn p1 (hA _ (hpt j) s))).le hrL
    let A' : In k → ℕ → S → Polynomial ℕ := fun W => ps lab pt W j (A W)
    have tot : Bd m gs (N * L + ((l.length * (8 * N * L) + (n * (12 * N ^ 2 * L) + 3 * N * L)) + (N * L + 2 * (N * (3 * L))))) (fun g =>
        Has inp r m g (fun W => TP q E n lab pt W (j :: l) (A W)) ∧ (∀ i ≤ n, ∀ s, Has inp r m g (fun W => adjP q E n lab pt W (j :: l) (A W) i s)) ∧
        ∀ j' ∈ j :: l, ∀ b, Has inp r m g (fun W => TP q E n lab pt (Function.update W j' (ind b)) (j :: l) (A (Function.update W j' (ind b))))) := by
      refine b1.bind fun g1 p1 ok1 h1 => ?_
      refine (ih hl g1 ok1 A' (fun i hi s => ?_) (fun j' hj' W x => ?_)).bind fun g2 p2 ok2 h2 => ?_
      · dsimp only [A', ps]
        by_cases h : i = pt j
        · subst h; simp only [Function.update_self]; exact h1 s (mem_univ s)
        · simp only [Function.update_of_ne h]; exact mn p1 (hA i hi s)
      · dsimp only [A']
        rw [hind j' (by simp [hj'])]
        unfold ps
        rw [Function.update_of_ne (fun e => hjl (by rw [e]; exact hj'))]
      obtain ⟨hT, hadj, htap⟩ := h2
      have b3 : Bd m g2 (N * L) (fun g => ∀ s ∈ (univ : Finset S), Has inp r m g (fun W => adjP q E n lab pt W l (A' W) (pt j) s * Polynomial.C (W j (lab j s)))) :=
        Bd.all univ L (fun s g => Has inp r m g (fun W => adjP q E n lab pt W l (A' W) (pt j) s * Polynomial.C (W j (lab j s)))) (fun x g g' p h => mn p h) ok2 fun s _ g3 p3 ok3 =>
          (Has.smul inp hinp r ok3 j (lab j s) (hW g3 j _) (mn p3 (hadj _ (hpt j) s))).le hrL
      refine b3.bind fun g3 p3 ok3 h3 => ?_
      have b4 : Bd m g3 ((univ : Finset Bool).card * (N * (3 * L))) (fun g => ∀ b ∈ (univ : Finset Bool), Has inp r m g (fun W => ∑ s ∈ univ.filter (fun s => lab j s = b), A W (pt j) s * adjP q E n lab pt W l (A' W) (pt j) s)) := by
        refine Bd.all univ (N * (3 * L)) (fun b g => Has inp r m g (fun W => ∑ s ∈ univ.filter (fun s => lab j s = b), A W (pt j) s * adjP q E n lab pt W l (A' W) (pt j) s)) (fun x g g' p h => mn p h) ok3 fun b _ g4 p4 ok4 => ?_
        refine (Has.dot inp hinp r (univ.filter (fun s => lab j s = b)) ok4 (h0 g4) (fun s W => A W (pt j) s) (fun s W => adjP q E n lab pt W l (A' W) (pt j) s)
          (fun s _ => mn (((p1.trans p2).trans p3).trans p4) (hA _ (hpt j) s)) (fun s _ => mn (p3.trans p4) (hadj _ (hpt j) s))).le ?_
        exact Nat.mul_le_mul_right _ (card_le_univ _)
      rw [card_univ, Fintype.card_bool] at b4
      refine b4.imp fun g4 p4 h4 => ⟨mn (p3.trans p4) hT, fun i hi s => ?_, fun j' hj' b => ?_⟩
      · by_cases h : i = pt j
        · subst h
          simp only [adjP_same q hq E n lab pt _ j l _ (hpt j)]
          exact mn p4 (h3 s (mem_univ s))
        · simp only [adjP_other q E n lab pt _ j l _ i h]
          exact mn (p3.trans p4) (hadj i hi s)
      · rcases List.mem_cons.1 hj' with e | e
        · subst e
          have : (fun W => TP q E n lab pt (Function.update W j' (ind b)) (j' :: l) (A (Function.update W j' (ind b)))) =
              fun W => ∑ s ∈ univ.filter (fun s => lab j' s = b), A W (pt j') s * adjP q E n lab pt W l (A' W) (pt j') s := by
            funext W
            rw [hind j' (by simp)]
            exact tap_eq q hq E n lab pt W j' l hjl (hpt j') b (A W)
          rw [this]
          exact h4 b (mem_univ b)
        · exact mn (p3.trans p4) (htap j' e b)
    refine tot.le (le_of_eq ?_)
    rw [List.length_cons]
    ring

theorem TP_fold (W : In k) (l : List (Fin k)) : ∀ A, TP q E n lab pt W l A = Tt q E n (fun i s => A i s * ∏ j ∈ l.toFinset, if pt j = i then Polynomial.C (W j (lab j s)) else 1) ∨ ¬ l.Nodup := by
  induction l with
  | nil => intro A; left; simp [TP]
  | cons j l ih =>
    intro A
    by_cases hnd : (j :: l).Nodup
    swap
    · exact Or.inr hnd
    obtain ⟨hjl, hl⟩ := List.nodup_cons.1 hnd
    left
    simp only [TP]
    rw [(ih _).resolve_right (fun h => h hl)]
    congr 1
    funext i s
    rw [List.toFinset_cons, prod_insert (by simpa using hjl)]
    unfold ps
    by_cases h : i = pt j
    · subst h; rw [Function.update_self, if_pos rfl]; ring
    · rw [Function.update_of_ne h, if_neg (fun e => h e.symm), one_mul]

include hq hpt in
theorem TP_sum (hq0 : q 0 = 0) (W : In k) : TP q E n lab pt W (List.finRange k) (fun _ _ => 1) =
    ∑ s : Fin (n + 1) → S, (∏ i : Fin (n + 1), E i.val (s ⟨q i.val, by
      rcases Nat.eq_zero_or_pos i.val with h | h
      · rw [h, hq0]; omega
      · have := hq _ h; omega⟩) (s i)) * Polynomial.C (∏ j, W j (lab j (s ⟨pt j, by have := hpt j; omega⟩))) := by
  rw [(TP_fold q E n lab pt W (List.finRange k) _).resolve_right (fun h => h (List.nodup_finRange k)), Tt_sum q E hq hq0]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib]
  congr 1
  have e : (List.finRange k).toFinset = univ := by ext; simp
  simp only [e, one_mul]
  rw [prod_comm, map_prod]
  refine prod_congr rfl fun j _ => ?_
  let p : Fin (n + 1) := ⟨pt j, by have := hpt j; omega⟩
  rw [prod_eq_single p]
  · rw [if_pos rfl]
  · intro i _ hi; rw [if_neg (fun e => hi (Fin.ext e.symm))]
  · simp

end Circ
end PEqualNP.Outside.L_lib_2717

namespace PEqualNP.Outside.L_lib_2717
open Finset

def IsTree {u : ℕ} (q : Fin u → Fin u) : Prop := ∀ i, (i.val = 0 ∧ q i = i) ∨ q i < i

def PRep {S : Type} [Fintype S] {k : ℕ} (Z : (Fin k → Bool → ℕ) → Polynomial ℕ) {u : ℕ} (q : Fin u → Fin u)
    (atPort : Fin k → Fin u) (label : Fin k → S → Bool) (E : Fin u → S → S → Polynomial ℕ) : Prop :=
  ∀ W, Z W = ∑ s : Fin u → S, (∏ i, E i (s (q i)) (s i)) * Polynomial.C (∏ j, W j (label j (s (atPort j))))

theorem rotate {S : Type} [Fintype S] {k : ℕ} {F : (Fin k → Bool → ℕ) → Polynomial ℕ} {n : ℕ}
    (q : Fin (n+2) → Fin (n+2)) (atPort : Fin k → Fin (n+2)) (label : Fin k → S → Bool)
    (price : Fin (n+2) → S → S → Polynomial ℕ) (hq : IsTree q) (h : PRep F q atPort label price) :
    ∃ (q' : Fin (n+2) → Fin (n+2)) (price' : Fin (n+2) → S → S → Polynomial ℕ),
      IsTree q' ∧ PRep F q' (fun j => Equiv.swap (0 : Fin (n+2)) 1 (atPort j)) label price' ∧
      (∀ i, q' i = 1 → q i = 0 ∧ i ≠ 0 ∧ i ≠ 1) := by
  classical
  have hq0 : q 0 = 0 := by
    rcases hq 0 with ⟨_, h⟩ | h
    · exact h
    · exact absurd h (Fin.not_lt_zero _)
  have hq1 : q 1 = 0 := by
    rcases hq 1 with ⟨h, _⟩ | h
    · simp at h
    · rw [Fin.lt_iff_val_lt_val] at h
      exact Fin.ext (by simp at h; simpa using h)
  have h01 : (0 : Fin (n+2)) ≠ 1 := by simp [Fin.ext_iff]
  have hbig : ∀ i : Fin (n+2), i ≠ 0 → i ≠ 1 → 2 ≤ i.val := by
    intro i h0 h1
    have a0 : i.val ≠ 0 := fun h => h0 (Fin.ext (by simpa using h))
    have a1 : i.val ≠ 1 := fun h => h1 (Fin.ext (by simpa using h))
    omega
  let q' : Fin (n+2) → Fin (n+2) := fun i =>
    if i = 0 ∨ i = 1 then 0 else Equiv.swap (0 : Fin (n+2)) 1 (q i)
  let price' : Fin (n+2) → S → S → Polynomial ℕ := fun i σ τ =>
    if i = 0 then 1 else if i = 1 then price 0 τ τ * price 1 τ σ else price i σ τ
  have hq'0 : q' 0 = 0 := by simp [q']
  have hq'1 : q' 1 = 0 := by simp [q']
  have hq'i : ∀ i, i ≠ 0 → i ≠ 1 → q' i = Equiv.swap (0 : Fin (n+2)) 1 (q i) := by
    intro i h0 h1
    simp [q', h0, h1]
  refine ⟨q', price', ?_, ?_, ?_⟩
  · intro i
    by_cases h0 : i = 0
    · left; subst h0; exact ⟨by simp, hq'0⟩
    by_cases h1 : i = 1
    · right; subst h1; rw [hq'1]; exact lt_of_le_of_ne (Fin.zero_le _) h01
    · right
      have hi2 := hbig i h0 h1
      have hlt : q i < i := by
        rcases hq i with ⟨hv, _⟩ | hlt
        · omega
        · exact hlt
      rw [hq'i i h0 h1]
      by_cases hqi0 : q i = 0
      · rw [hqi0, Equiv.swap_apply_left]
        exact Fin.lt_def.2 (by rw [Fin.val_one]; omega)
      by_cases hqi1 : q i = 1
      · rw [hqi1, Equiv.swap_apply_right]
        exact lt_of_le_of_ne (Fin.zero_le _) (fun h => h0 h.symm)
      · rw [Equiv.swap_apply_of_ne_of_ne hqi0 hqi1]; exact hlt
  · have key : ∀ s : Fin (n+2) → S,
        (∏ i, price' i (s (Equiv.swap (0 : Fin (n+2)) 1 (q' i))) (s (Equiv.swap (0 : Fin (n+2)) 1 i)))
          = ∏ i, price i (s (q i)) (s i) := by
      intro s
      have e1 : ∀ i : Fin n, (i.succ.succ : Fin (n+2)) ≠ 0 := fun i => Fin.succ_ne_zero _
      have e2 : ∀ i : Fin n, (i.succ.succ : Fin (n+2)) ≠ 1 := by
        intro i h
        have := congrArg Fin.val h
        simp at this
      have hT : ∀ i : Fin n,
          price' i.succ.succ (s (Equiv.swap (0 : Fin (n+2)) 1 (q' i.succ.succ)))
            (s (Equiv.swap (0 : Fin (n+2)) 1 i.succ.succ))
          = price i.succ.succ (s (q i.succ.succ)) (s i.succ.succ) := by
        intro i
        rw [hq'i _ (e1 i) (e2 i), Equiv.swap_apply_self,
          Equiv.swap_apply_of_ne_of_ne (e1 i) (e2 i)]
        simp only [price', e1 i, e2 i, if_false]
      have p0 : ∀ σ τ, price' 0 σ τ = 1 := fun σ τ => if_pos rfl
      have p1 : ∀ σ τ, price' 1 σ τ = price 0 τ τ * price 1 τ σ := by
        intro σ τ
        show (if (1 : Fin (n+2)) = 0 then 1 else if (1 : Fin (n+2)) = 1 then
          price 0 τ τ * price 1 τ σ else price 1 σ τ) = _
        rw [if_neg h01.symm, if_pos rfl]
      simp only [Fin.prod_univ_succ, Fin.succ_zero_eq_one, hT]
      rw [hq'0, hq'1, hq0, hq1, Equiv.swap_apply_left, Equiv.swap_apply_right, p0, p1,
        one_mul, mul_assoc]

    intro W
    rw [h W]
    let e : (Fin (n+2) → S) ≃ (Fin (n+2) → S) :=
      { toFun := fun s i => s (Equiv.swap 0 1 i)
        invFun := fun s i => s (Equiv.swap 0 1 i)
        left_inv := fun s => by funext i; simp
        right_inv := fun s => by funext i; simp }
    apply Fintype.sum_equiv e
    intro s
    dsimp [e]
    simp only [Equiv.swap_apply_self, key]
  · intro i hi
    by_cases h0 : i = 0
    · subst h0; rw [hq'0] at hi; exact absurd hi h01
    by_cases h1 : i = 1
    · subst h1; rw [hq'1] at hi; exact absurd hi h01
    refine ⟨?_, h0, h1⟩
    rw [hq'i i h0 h1] at hi
    by_cases hqi0 : q i = 0
    · exact hqi0
    by_cases hqi1 : q i = 1
    · rw [hqi1, Equiv.swap_apply_right] at hi; exact absurd hi h01
    · rw [Equiv.swap_apply_of_ne_of_ne hqi0 hqi1] at hi; exact absurd hi hqi1

theorem val_le_succAbove {n : ℕ} (m : Fin (n+1)) (i : Fin n) : i.val ≤ (m.succAbove i).val := by
  unfold Fin.succAbove
  split <;> simp

private theorem split_state {S : Type} [Fintype S] {n : ℕ} (m : Fin (n+1))
    (f : (Fin (n+1) → S) → Polynomial ℕ) :
    ∑ s, f s = ∑ r : Fin n → S, ∑ x : S, f (m.insertNth x r) := by
  classical
  let e := Fin.insertNthEquiv (fun _ => S) m
  rw [← e.sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl
theorem remove {S : Type} [Fintype S] [Nonempty S] {k : ℕ} {F : (Fin k → Bool → ℕ) → Polynomial ℕ}
    {n : ℕ} (q : Fin (n+1) → Fin (n+1)) (atPort : Fin k → Fin (n+1)) (label : Fin k → S → Bool)
    (price : Fin (n+1) → S → S → Polynomial ℕ) (hq : IsTree q) (h : PRep F q atPort label price)
    (m : Fin (n+1)) (hm0 : m ≠ 0) (hmk : ∀ j, atPort j ≠ m) (c : Fin (n+1))
    (hc : ∀ i, q i = m → i = m ∨ i = c) :
    ∃ (q' : Fin n → Fin n) (atPort' : Fin k → Fin n) (price' : Fin n → S → S → Polynomial ℕ),
      IsTree q' ∧ PRep F q' atPort' label price' := by
  classical
  have hmv : m.val ≠ 0 := fun hv => hm0 (Fin.ext (by simpa using hv))
  have hqm : q m < m := by
    rcases hq m with ⟨hv, _⟩ | hlt
    · exact absurd hv hmv
    · exact hlt
  obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq (ne_of_lt hqm)
  choose atPort' hat using fun j => Fin.exists_succAbove_eq (hmk j)
  let q' : Fin n → Fin n := fun i =>
    if hi : q (m.succAbove i) = m then p' else Classical.choose (Fin.exists_succAbove_eq hi)
  have hq'1 : ∀ i, q (m.succAbove i) = m → q' i = p' := fun i hi => by
    simp only [q', dif_pos hi]
  have hq'2 : ∀ i, q (m.succAbove i) ≠ m → m.succAbove (q' i) = q (m.succAbove i) :=
    fun i hi => by
      simp only [q', dif_neg hi]
      exact Classical.choose_spec (Fin.exists_succAbove_eq hi)
  have hlt_child : ∀ i, q (m.succAbove i) = m → m < m.succAbove i := by
    intro i hi
    rcases hq (m.succAbove i) with ⟨_, h2⟩ | hlt
    · exact absurd (h2.symm.trans hi) (Fin.succAbove_ne m i)
    · rwa [hi] at hlt
  have htree : IsTree q' := by
    intro i
    by_cases hi : q (m.succAbove i) = m
    · right
      rw [hq'1 i hi, ← Fin.succAbove_lt_succAbove_iff (p := m), hp']
      exact hqm.trans (hlt_child i hi)
    · rcases hq (m.succAbove i) with ⟨hv, h2⟩ | hlt
      · left
        have := val_le_succAbove m i
        refine ⟨by omega, ?_⟩
        apply Fin.succAbove_right_injective (p := m)
        rw [hq'2 i hi]; exact h2
      · right
        rw [← Fin.succAbove_lt_succAbove_iff (p := m), hq'2 i hi]
        exact hlt
  by_cases hch : q c = m ∧ c ≠ m
  ·
    obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq hch.2
    have hchild : ∀ i, q (m.succAbove i) = m ↔ i = c' := by
      intro i; constructor
      · intro hi
        rcases hc _ hi with h1 | h1
        · exact absurd h1 (Fin.succAbove_ne m i)
        · exact Fin.succAbove_right_injective (h1.trans hc'.symm)
      · rintro rfl; rw [hc']; exact hch.1
    have hqc' : q' c' = p' := hq'1 c' ((hchild c').2 rfl)
    let price' : Fin n → S → S → Polynomial ℕ := fun i σ τ =>
      if i = c' then (∑ ρ, price m σ ρ * price c ρ τ)
      else price (m.succAbove i) σ τ

    refine ⟨q', atPort', price', htree, ?_⟩
    intro W
    rw [h W, split_state m]
    apply Finset.sum_congr rfl
    intro r _
    let rest := ∏ i ∈ univ.erase c', price (m.succAbove i) (r (q' i)) (r i)
    have old (x : S) :
        (∏ i, price i ((m.insertNth x r : Fin (n+1) → S) (q i)) ((m.insertNth x r : Fin (n+1) → S) i)) =
        price m (r p') x * price c x (r c') * rest := by
      rw [Fin.prod_univ_succAbove _ m, ← Finset.mul_prod_erase _ _ (mem_univ c')]
      simp only [← hp', Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
        (hchild c').2 rfl, hc']
      rw [← mul_assoc]
      congr 1
      · rw [hch.1, ← hc', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      apply Finset.prod_congr rfl
      intro i hi
      have hn := (hchild i).not.mpr (mem_erase.mp hi).1
      rw [← hq'2 i hn, Fin.insertNth_apply_succAbove]
    have newprod : (∏ i, price' i (r (q' i)) (r i)) =
        (∑ x, price m (r p') x * price c x (r c')) * rest := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ c')]
      simp only [price', if_pos rfl, hqc']
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp [(mem_erase.mp hi).1]
    simp only [old, newprod, ← hat, Fin.insertNth_apply_succAbove, Finset.sum_mul]
  ·
    have hnochild : ∀ i, q (m.succAbove i) ≠ m := by
      intro i hi
      rcases hc _ hi with h1 | h1
      · exact Fin.succAbove_ne m i h1
      · exact hch ⟨h1 ▸ hi, h1 ▸ Fin.succAbove_ne m i⟩
    have hq'3 : ∀ i, m.succAbove (q' i) = q (m.succAbove i) := fun i => hq'2 i (hnochild i)
    let price' : Fin n → S → S → Polynomial ℕ := fun i σ τ =>

      price (m.succAbove i) σ τ * if i = p' then ∑ ρ, price m τ ρ else 1
    refine ⟨q', atPort', price', htree, ?_⟩
    intro W
    rw [h W, split_state m]
    apply Finset.sum_congr rfl
    intro r _
    have old (x : S) : (∏ i, price i ((m.insertNth x r : Fin (n+1) → S) (q i)) ((m.insertNth x r : Fin (n+1) → S) i)) =
        price m (r p') x * ∏ i, price (m.succAbove i) (r (q' i)) (r i) := by
      rw [Fin.prod_univ_succAbove _ m]
      simp only [← hp', ← hq'3, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    simp only [old, ← hat, Fin.insertNth_apply_succAbove, price', Finset.prod_mul_distrib,
      Finset.prod_ite_eq', mem_univ, if_true, ← Finset.sum_mul]
    ac_rfl

theorem exists_cover_one {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (h : (univ.filter P).card ≤ 1) (d : α) : ∃ c, ∀ i, P i → i = c := by
  by_cases hne : (univ.filter P).Nonempty
  · obtain ⟨c, hc⟩ := hne
    exact ⟨c, fun i hi => Finset.card_le_one.1 h i (by simpa using hi) c hc⟩
  · exact ⟨d, fun i hi => absurd ⟨i, by simpa using hi⟩ hne⟩

theorem count_bound {u k : ℕ} (q : Fin u → Fin u) (hq : IsTree q) (atPort : Fin k → Fin u)
    (hu : 2 ≤ u)
    (h : ∀ m : Fin u, (∀ j, atPort j ≠ m) →
      3 ≤ (univ.filter (fun i => q i = m ∧ i ≠ m)).card + (if m.val = 0 then 0 else 1)) :
    u ≤ 2 * k - 2 := by
  classical
  have hroot : ∀ i : Fin u, q i = i ↔ i.val = 0 := by
    intro i; rcases hq i with ⟨h0, h1⟩ | hlt
    · exact ⟨fun _ => h0, fun _ => h1⟩
    · constructor
      · intro h; rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · intro h0; rw [Fin.lt_iff_val_lt_val] at hlt; omega
  have hZ : (univ.filter (fun i : Fin u => i.val ≠ 0)).card + 1 = u := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin u)))
      (fun i : Fin u => i.val ≠ 0)
    have h1 : (univ.filter (fun i : Fin u => ¬ i.val ≠ 0)).card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨⟨0, by omega⟩, ?_⟩
      ext i; simp [Fin.ext_iff]
    simp only [card_univ, Fintype.card_fin] at this; omega
  have hsumch : ∑ m, (univ.filter (fun i => q i = m ∧ i ≠ m)).card
      = (univ.filter (fun i : Fin u => i.val ≠ 0)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := univ.filter (fun i : Fin u => i.val ≠ 0)) (f := q)
      (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    apply Finset.sum_congr rfl
    intro m _
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h0 => h2 ?_, h1⟩
      rw [← h1]; exact ((hroot i).2 h0).symm
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h0 => h1 ((hroot i).1 (h2.trans h0.symm))⟩
  have hsumite : ∑ m : Fin u, (if m.val = 0 then 0 else 1)
      = (univ.filter (fun i : Fin u => i.val ≠ 0)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp_all
  set M := univ.image atPort with hM
  have hMk : M.card ≤ k := by
    rw [hM]; exact (Finset.card_image_le).trans (by simp)
  have hlow : ∀ m : Fin u, (if m ∈ M then 1 else 3) ≤
      (univ.filter (fun i => q i = m ∧ i ≠ m)).card + (if m.val = 0 then 0 else 1) := by
    intro m
    by_cases hmM : m ∈ M
    · rw [if_pos hmM]
      by_cases hm0 : m.val = 0
      · rw [if_pos hm0]
        have h1 : (⟨1, by omega⟩ : Fin u) ∈ univ.filter (fun i => q i = m ∧ i ≠ m) := by
          simp only [mem_filter, mem_univ, true_and]
          rcases hq ⟨1, by omega⟩ with ⟨hv, _⟩ | hlt
          · simp at hv
          · rw [Fin.lt_iff_val_lt_val] at hlt
            refine ⟨Fin.ext (by simp at hlt; omega), fun h => ?_⟩
            rw [← h] at hm0; simp at hm0
        have := Finset.card_pos.2 ⟨_, h1⟩
        omega
      · rw [if_neg hm0]; omega
    · rw [if_neg hmM]
      exact h m (fun j hj => hmM (by rw [hM]; exact mem_image.2 ⟨j, mem_univ _, hj⟩))
  have hsum := Finset.sum_le_sum (s := univ) (fun m _ => hlow m)
  rw [Finset.sum_add_distrib, hsumch, hsumite, Finset.sum_ite] at hsum
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  have hA := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin u))) (fun m => m ∈ M)
  have hAM : (univ.filter (fun m => m ∈ M)).card ≤ M.card :=
    Finset.card_le_card (fun x hx => (mem_filter.1 hx).2)
  simp only [card_univ, Fintype.card_fin] at hA
  omega

theorem reduce {S : Type} [Fintype S] [Nonempty S] {k : ℕ} (F : (Fin k → Bool → ℕ) → Polynomial ℕ) :
    ∀ (u : ℕ) (q : Fin u → Fin u) (atPort : Fin k → Fin u) (label : Fin k → S → Bool)
      (price : Fin u → S → S → Polynomial ℕ), 0 < u → IsTree q → PRep F q atPort label price →
    ∃ (u' : ℕ) (q' : Fin u' → Fin u') (atPort' : Fin k → Fin u') (label' : Fin k → S → Bool)
      (price' : Fin u' → S → S → Polynomial ℕ), 0 < u' ∧ u' ≤ max 1 (2*k-2) ∧ IsTree q' ∧
      PRep F q' atPort' label' price' := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro q atPort label price hu hq h
  have hmax1 : 1 ≤ max 1 (2*k-2) := le_max_left _ _
  have hmax2 : 2*k-2 ≤ max 1 (2*k-2) := le_max_right _ _
  by_cases hsmall : u ≤ max 1 (2*k-2)
  · exact ⟨u, q, atPort, label, price, hu, hsmall, hq, h⟩
  obtain ⟨n, rfl⟩ : ∃ n, u = n + 2 := ⟨u - 2, by omega⟩
  have hex : ∃ m : Fin (n+2), (∀ j, atPort j ≠ m) ∧
      (univ.filter (fun i => q i = m ∧ i ≠ m)).card + (if m.val = 0 then 0 else 1) < 3 := by
    by_contra hcon
    push_neg at hcon
    have := count_bound q hq atPort (by omega) hcon
    omega
  obtain ⟨m, hmk, hdeg⟩ := hex
  by_cases hm0 : m = 0
  · subst hm0
    have hdeg' : (univ.filter (fun i => q i = 0 ∧ i ≠ 0)).card ≤ 2 := by
      rw [if_pos (by simp)] at hdeg; omega
    have hq1 : q 1 = 0 := by
      rcases hq 1 with ⟨h, _⟩ | h
      · simp at h
      · rw [Fin.lt_iff_val_lt_val] at h
        exact Fin.ext (by simp at h; simpa using h)
    have h01 : (1 : Fin (n+2)) ≠ 0 := by simp [Fin.ext_iff]
    have hsub : univ.filter (fun i => q i = 0 ∧ i ≠ 0 ∧ i ≠ 1) ⊆
        (univ.filter (fun i => q i = 0 ∧ i ≠ 0)).erase 1 := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hi ⊢
      exact ⟨hi.2.2, hi.1, hi.2.1⟩
    have hmem : (1 : Fin (n+2)) ∈ univ.filter (fun i => q i = 0 ∧ i ≠ 0) := by
      simp only [mem_filter, mem_univ, true_and]; exact ⟨hq1, h01⟩
    have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hmem)
    obtain ⟨c, hc⟩ := exists_cover_one (fun i => q i = 0 ∧ i ≠ 0 ∧ i ≠ 1) (by omega) 0
    obtain ⟨q', price', hq', h', hq'ch⟩ := rotate q atPort label price hq h
    obtain ⟨q'', atPort'', price'', hq'', h''⟩ := remove q' _ label price' hq' h' 1 h01
      (fun j hj => hmk j (by
        have := congrArg (Equiv.swap (0 : Fin (n+2)) 1) hj
        simpa using this))
      c (fun i hi => by
        obtain ⟨a, b, d⟩ := hq'ch i hi
        exact Or.inr (hc i ⟨a, b, d⟩))
    exact ih (n+1) (by omega) q'' atPort'' label price'' (by omega) hq'' h''
  · have hmv : m.val ≠ 0 := fun hv => hm0 (Fin.ext (by simpa using hv))
    have hdeg' : (univ.filter (fun i => q i = m ∧ i ≠ m)).card ≤ 1 := by
      simp only [hmv, if_false] at hdeg; omega
    obtain ⟨c, hc⟩ := exists_cover_one (fun i => q i = m ∧ i ≠ m) hdeg' 0
    obtain ⟨q'', atPort'', price'', hq'', h''⟩ := remove q atPort label price hq h m hm0 hmk c
      (fun i hi => by
        by_cases him : i = m
        · exact Or.inl him
        · exact Or.inr (hc i ⟨hi, him⟩))
    exact ih (n+1) (by omega) q'' atPort'' label price'' (by omega) hq'' h''

theorem code_exists {α : Type} [DecidableEq α] (B : Finset α) (w : ℕ) (hB : B.card ≤ w) :
    ∃ f : Fin (2^w) → Finset α, (∀ τ, f τ ⊆ B) ∧ ∀ A, A ⊆ B → ∃ τ, f τ = A := by
  classical
  have hP : B.powerset.card ≤ 2^w := by
    rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hB
  refine ⟨fun τ => if h : τ.val < B.powerset.card then (B.powerset.equivFin.symm ⟨τ.val, h⟩).val
    else ∅, ?_, ?_⟩
  · intro τ
    dsimp only
    split_ifs with h
    · exact Finset.mem_powerset.1 (B.powerset.equivFin.symm ⟨τ.val, h⟩).2
    · exact Finset.empty_subset _
  · intro A hA
    have hAP : A ∈ B.powerset := Finset.mem_powerset.2 hA
    refine ⟨⟨(B.powerset.equivFin ⟨A, hAP⟩).val,
      lt_of_lt_of_le (B.powerset.equivFin ⟨A, hAP⟩).2 hP⟩, ?_⟩
    dsimp only
    split_ifs with h
    · simp
    · exact absurd (B.powerset.equivFin ⟨A, hAP⟩).2 h

theorem stepA (N k w t : ℕ) (G : Finset (Fin N × Fin N)) (weight : Fin N → ℕ)
    (port : Fin k → Fin N) (on off : Finset (Fin N)) (par : Fin t → Fin t) (bag : Fin t → Finset (Fin N)) (ht : 0 < t)
    (hpar : IsTree par) (hcard : ∀ i, (bag i).card ≤ w)
    (hhome : ∀ v, ∃ h, v ∈ bag h ∧ ∀ i, v ∈ bag i → h ≤ i ∧ (i ≠ h → v ∈ bag (par i)))
    (hedge : ∀ e ∈ G, ∃ i, e.1 ∈ bag i ∧ e.2 ∈ bag i)
    (VS : Finset (Finset (Fin N))) (hVS : ∀ C, C ∈ VS ↔ ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ on ⊆ C ∧ Disjoint C off)) :
    ∃ (atPort : Fin k → Fin t) (label : Fin k → Fin (2^w) → Bool)
      (E : Fin t → Fin (2^w) → Fin (2^w) → Polynomial ℕ),
      PRep (fun W => ∑ C ∈ VS, Polynomial.X ^ (C.sum weight) * Polynomial.C (∏ j, W j (decide (port j ∈ C)))) par atPort label E := by
  classical
  choose home hh1 hh2 using hhome
  choose dec hdec1 hdec2 using fun i => code_exists (bag i) w (hcard i)

  let enc (i : Fin t) (A : Finset (Fin N)) := if h : A ⊆ bag i then (hdec2 i A h).choose else 0
  have hd i A (hA : A ⊆ bag i) : dec i (enc i A) = A := by
    simp only [enc, dif_pos hA]
    exact (hdec2 i A hA).choose_spec
  let st (C : Finset (Fin N)) (i : Fin t) := enc i (C ∩ bag i)
  have hs C i : dec i (st C i) = C ∩ bag i := hd _ _ inter_subset_right
  let valid : Fin t → Fin (2^w) → Fin (2^w) → Prop := fun i σ τ =>
    (∀ e ∈ G, e.1 ∈ bag i → e.2 ∈ bag i → e.1 ∈ dec i τ ∨ e.2 ∈ dec i τ) ∧
    (∀ v ∈ bag i, v ∈ on → v ∈ dec i τ) ∧ (∀ v ∈ dec i τ, v ∉ off) ∧
    (∀ v ∈ bag i, v ∈ bag (par i) → (v ∈ dec i τ ↔ v ∈ dec (par i) σ))

  let good (s : Fin t → Fin (2^w)) := ∀ i, valid i (s (par i)) (s i) ∧ enc i (dec i (s i)) = s i
  let E : Fin t → Fin (2^w) → Fin (2^w) → Polynomial ℕ := fun i σ τ =>
    if valid i σ τ ∧ enc i (dec i τ) = τ then Polynomial.X ^ (((dec i τ).filter (fun v => home v = i)).sum weight) else 0
  have forward C (hC : C ∈ VS) : good (st C) := by
    obtain ⟨hcov, hon, hoff⟩ := (hVS C).1 hC
    intro i
    refine ⟨?_, by simp [hs, st]⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he h1 h2
      rw [hs C i]
      rcases hcov e he with h | h
      · exact Or.inl (Finset.mem_inter.2 ⟨h, h1⟩)
      · exact Or.inr (Finset.mem_inter.2 ⟨h, h2⟩)
    · intro v hv hvon; rw [hs C i]; exact Finset.mem_inter.2 ⟨hon hvon, hv⟩
    · intro v hv; rw [hs C i] at hv; exact Finset.disjoint_left.1 hoff (Finset.mem_inter.1 hv).1
    · intro v hv hvp; rw [hs C i, hs C (par i)]; simp [hv, hvp]

  have back (s : Fin t → Fin (2^w)) (hg : good s) : ∃ C ∈ VS, st C = s := by
    have hval i := (hg i).1
    let C : Finset (Fin N) := univ.filter (fun v => v ∈ dec (home v) (s (home v)))
    have glue : ∀ (n : ℕ) (i : Fin t), i.val = n → ∀ v, v ∈ bag i →
        (v ∈ dec i (s i) ↔ v ∈ C) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro i hin v hv
      by_cases hiv : i = home v
      · subst hiv; simp [C]
      · have hpi : par i < i := by
          rcases hpar i with ⟨h0, _⟩ | hlt
          · exfalso; apply hiv
            have := (hh2 v i hv).1
            apply le_antisymm _ this
            rw [Fin.le_iff_val_le_val]; omega
          · exact hlt
        rw [(hval i).2.2.2 v hv ((hh2 v i hv).2 hiv)]
        exact ih (par i).val (by rw [← hin]; exact hpi) (par i) rfl v ((hh2 v i hv).2 hiv)
    have glue' : ∀ i v, v ∈ bag i → (v ∈ dec i (s i) ↔ v ∈ C) := fun i => glue i.val i rfl
    refine ⟨C, (hVS C).2 ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨i, h1, h2⟩ := hedge e he
      rcases (hval i).1 e he h1 h2 with h | h
      · exact Or.inl ((glue' i _ h1).1 h)
      · exact Or.inr ((glue' i _ h2).1 h)
    · intro v hv
      exact (glue' (home v) v (hh1 v)).1 ((hval (home v)).2.1 v (hh1 v) hv)
    · rw [Finset.disjoint_left]
      intro v hv
      have : v ∈ dec (home v) (s (home v)) := by simpa [C] using hv
      exact (hval (home v)).2.2.1 v this

    · funext i
      have he : C ∩ bag i = dec i (s i) := by
        ext v
        exact ⟨fun hv => (glue' i v (mem_inter.mp hv).2).2 (mem_inter.mp hv).1,
          fun hv => mem_inter.mpr ⟨(glue' i v (hdec1 i _ hv)).1 hv, hdec1 i _ hv⟩⟩
      exact (congrArg (enc i) he).trans (hg i).2
  have hinj : Function.Injective st := by
    intro A B he
    ext v
    have eqv := congrArg (fun s : Fin t → Fin (2^w) => dec (home v) (s (home v))) he
    simp only [hs] at eqv
    simpa [hh1] using (Finset.ext_iff.mp eqv v)
  refine ⟨fun j => home (port j), fun j τ => decide (port j ∈ dec (home (port j)) τ), E, ?_⟩
  intro W
  let term (s : Fin t → Fin (2^w)) := (∏ i, E i (s (par i)) (s i)) *
    Polynomial.C (∏ j, W j (decide (port j ∈ dec (home (port j)) (s (home (port j))))))
  change _ = ∑ s, term s
  calc
    _ = ∑ C ∈ VS, term (st C) := by
      apply Finset.sum_congr rfl
      intro C hC
      have he i : (dec i (st C i)).filter (fun v => home v = i) = C.filter (fun v => home v = i) := by
        rw [hs]; ext v; simp only [mem_filter, mem_inter]; constructor
        · rintro ⟨⟨hv, _⟩, hi⟩; exact ⟨hv, hi⟩
        · rintro ⟨hv, hi⟩; exact ⟨⟨hv, hi ▸ hh1 v⟩, hi⟩
      have factor (i : Fin t) : E i (st C (par i)) (st C i) =
          Polynomial.X ^ ((C.filter (fun v => home v = i)).sum weight) := by
        simp only [E, if_pos (forward C hC i), he]
      simp only [term, factor, Finset.prod_pow_eq_pow_sum, Finset.sum_fiberwise C home weight,
        hs, mem_inter, hh1, and_true]
    _ = ∑ s ∈ VS.image st, term s := (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hn
      have ng : ¬ good s := fun hg => hn (Finset.mem_image.mpr (back s hg))
      change ¬ ∀ i, _ at ng
      obtain ⟨i, hi⟩ := Classical.not_forall.mp ng
      have hz : E i (s (par i)) (s i) = 0 := if_neg hi
      simp [term, Finset.prod_eq_zero (f := fun j => E j (s (par j)) (s j)) (mem_univ i) hz]

theorem tree_form (N k w t : ℕ) (G : Finset (Fin N × Fin N)) (weight : Fin N → ℕ)
    (port : Fin k → Fin N) (on off : Finset (Fin N)) (par : Fin t → Fin t) (bag : Fin t → Finset (Fin N)) (ht : 0 < t)
    (hpar : IsTree par) (hcard : ∀ i, (bag i).card ≤ w)
    (hhome : ∀ v, ∃ h, v ∈ bag h ∧ ∀ i, v ∈ bag i → h ≤ i ∧ (i ≠ h → v ∈ bag (par i)))
    (hedge : ∀ e ∈ G, ∃ i, e.1 ∈ bag i ∧ e.2 ∈ bag i)
    (VS : Finset (Finset (Fin N))) (hVS : ∀ C, C ∈ VS ↔ ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ on ⊆ C ∧ Disjoint C off)) :
    ∃ (u : ℕ) (q : Fin u → Fin u) (atPort : Fin k → Fin u) (label : Fin k → Fin (2^w) → Bool)
      (E : Fin u → Fin (2^w) → Fin (2^w) → Polynomial ℕ), 0 < u ∧ u ≤ max 1 (2*k-2) ∧ IsTree q ∧
      PRep (fun W => ∑ C ∈ VS, Polynomial.X ^ (C.sum weight) * Polynomial.C (∏ j, W j (decide (port j ∈ C)))) q atPort label E := by
  obtain ⟨a, l, E, h⟩ := stepA N k w t G weight port on off par bag ht hpar hcard hhome hedge VS hVS
  haveI : Nonempty (Fin (2^w)) := ⟨⟨0, by positivity⟩⟩
  exact reduce _ t par a l E ht hpar h

end PEqualNP.Outside.L_lib_2717

namespace PEqualNP.Outside.L_lib_2717
open Finset

theorem eval_one_ne {P : Polynomial ℕ} (h : P ≠ 0) : 1 ≤ P.eval 1 := by
  have h1 : P.coeff P.natTrailingDegree ≠ 0 := by
    rw [← Polynomial.trailingCoeff]; exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 h
  have h2 : P.coeff P.natTrailingDegree ≤ P.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one]
    exact single_le_sum (f := fun i => P.coeff i) (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree P)))
  omega

theorem coeff_le_eval (P : Polynomial ℕ) (n : ℕ) : P.coeff n ≤ P.eval 1 := by
  by_cases h : n ≤ P.natDegree
  · rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one]
    exact single_le_sum (f := fun i => P.coeff i) (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_of_le h))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact Nat.zero_le _

theorem prune {S : Type} [Fintype S] {k : ℕ} (Z : (Fin k → Bool → ℕ) → Polynomial ℕ) {u : ℕ} (q : Fin u → Fin u)
    (atPort : Fin k → Fin u) (label : Fin k → S → Bool) (E : Fin u → S → S → Polynomial ℕ) (h : PRep Z q atPort label E) :
    ∃ E', PRep Z q atPort label E' ∧ ∀ i σ τ n, (E' i σ τ).coeff n ≤ (Z fun _ _ => 1).eval 1 := by
  classical
  let E' : Fin u → S → S → Polynomial ℕ := fun i σ τ => if ∃ s : Fin u → S, s (q i) = σ ∧ s i = τ ∧ ∏ l, E l (s (q l)) (s l) ≠ 0 then E i σ τ else 0
  refine ⟨E', fun W => ?_, fun i σ τ n => ?_⟩
  · rw [h W]
    refine sum_congr rfl fun s _ => ?_
    congr 1
    by_cases hz : ∏ l, E l (s (q l)) (s l) = 0
    · rw [hz]
      obtain ⟨l, hl, e⟩ := prod_eq_zero_iff.1 hz
      symm
      refine prod_eq_zero hl ?_
      dsimp only [E']
      split_ifs <;> simp [e]
    · refine prod_congr rfl fun l _ => ?_
      dsimp only [E']
      rw [if_pos ⟨s, rfl, rfl, hz⟩]
  · dsimp only [E']
    split_ifs with hx
    · obtain ⟨s, rfl, rfl, hs⟩ := hx
      refine (coeff_le_eval _ n).trans ?_
      have hne : ∀ l, E l (s (q l)) (s l) ≠ 0 := fun l e => hs (prod_eq_zero (mem_univ l) e)
      have h1 : (E i (s (q i)) (s i)).eval 1 ≤ (∏ l, E l (s (q l)) (s l)).eval 1 := by
        rw [Polynomial.eval_prod]
        exact single_le_prod' (f := fun l => (E l (s (q l)) (s l)).eval 1) (fun l _ => eval_one_ne (hne l)) (mem_univ i)
      refine h1.trans ?_
      rw [h]
      simp only [prod_const_one, Polynomial.C_1, mul_one]
      rw [Polynomial.eval_finsetSum]
      exact single_le_sum (f := fun s : Fin u → S => (∏ l, E l (s (q l)) (s l)).eval 1) (fun _ _ => Nat.zero_le _) (mem_univ s)
    · simp

theorem read {k m r : ℕ} (inp : In k → List ℕ) {gs : List Gt} (h0 : Wr inp m gs (fun _ => 0)) {P : In k → Polynomial ℕ} (hP : Has inp r m gs P) (K : ℕ)
    (hK : ∀ n, (P fun _ _ => 1).coeff n ≠ 0 → K ≤ n) (h : ℕ) (hh : h ≤ r) : Wr inp m gs (fun W => (P W).coeff (K + h)) := by
  rcases hP with hz | ⟨ν, a, b, c⟩
  · have : (fun W => (P W).coeff (K + h)) = fun _ => 0 := funext fun W => by rw [hz]; simp
    rw [this]; exact h0
  · have hKν := hK ν b
    by_cases hlt : K + h < ν
    · have : (fun W => (P W).coeff (K + h)) = fun _ => 0 := funext fun W => a W _ hlt
      rw [this]; exact h0
    · have e : K + h = ν + (K + h - ν) := by omega
      rw [e]; exact c _ (by omega)

set_option maxHeartbeats 1600000 in
theorem core {N k w t r : ℕ} (K : ℕ) (G : Finset (Fin N × Fin N)) (weight : Fin N → ℕ)
    (port : Fin k → Fin N) (on off : Finset (Fin N)) (par : Fin t → Fin t) (bag : Fin t → Finset (Fin N)) (ht : 0 < t)
    (hpar : IsTree par) (hcard : ∀ i, (bag i).card ≤ w)
    (hhome : ∀ v, ∃ h, v ∈ bag h ∧ ∀ i, v ∈ bag i → h ≤ i ∧ (i ≠ h → v ∈ bag (par i)))
    (hedge : ∀ e ∈ G, ∃ i, e.1 ∈ bag i ∧ e.2 ∈ bag i)
    (VS : Finset (Finset (Fin N))) (hVS : ∀ C, C ∈ VS ↔ ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ on ⊆ C ∧ Disjoint C off))
    (hK : ∀ C ∈ VS, K ≤ C.sum weight) :
    ∃ (fixed : List ℕ) (gates : List Gt) (total : Fin (r + 1) → ℕ) (tap : Fin (r + 1) → Fin k → Bool → ℕ),
      fixed.length ≤ 2*(k+1)*(2^w)^2*(r+1)+2 ∧ (∀ c ∈ fixed, c ≤ 2^N) ∧
      gates.length ≤ 128*(k+1)*(2^w)^2*(r+1)^2 ∧ Ok (2 * k + fixed.length) gates ∧
      (∀ h, total h < 2 * k + fixed.length + gates.length) ∧ (∀ h j b, tap h j b < 2 * k + fixed.length + gates.length) ∧
      ∀ (W : Fin k → Bool → ℕ) (h : Fin (r + 1)),
        (wires gates (List.ofFn (fun j => W j false) ++ List.ofFn (fun j => W j true) ++ fixed)).getD (total h) 0 =
          ∑ C ∈ VS with C.sum weight = K + h.val, ∏ j, W j (decide (port j ∈ C)) ∧
        ∀ j b, (wires gates (List.ofFn (fun j => W j false) ++ List.ofFn (fun j => W j true) ++ fixed)).getD (tap h j b) 0 =
          ∑ C ∈ VS with C.sum weight = K + h.val ∧ decide (port j ∈ C) = b, ∏ l ∈ univ.erase j, W l (decide (port l ∈ C)) := by
  classical
  obtain ⟨u, q, pt, lab, E0, hu, hul, hq, hrep0⟩ := tree_form N k w t G weight port on off par bag ht hpar hcard hhome hedge VS hVS
  obtain ⟨E1, hrep, hbd⟩ := prune _ q pt lab E0 hrep0
  obtain ⟨n, rfl⟩ : ∃ n, u = n + 1 := ⟨u - 1, by omega⟩
  have hZ1 : ((∑ C ∈ VS, Polynomial.X ^ (C.sum weight) * Polynomial.C (∏ j : Fin k, (1 : ℕ))) : Polynomial ℕ).eval 1 ≤ 2 ^ N := by
    rw [Polynomial.eval_finsetSum]
    simp only [prod_const_one, Polynomial.C_1, mul_one, Polynomial.eval_pow, Polynomial.eval_X, one_pow, sum_const, smul_eq_mul]
    have := card_le_univ VS
    rwa [Fintype.card_finset, Fintype.card_fin] at this
  let qN : ℕ → ℕ := fun i => if h : i < n + 1 then (q ⟨i, h⟩).val else 0
  have hqN : ∀ i, 0 < i → qN i < i := by
    intro i hi
    dsimp only [qN]
    split_ifs with h
    · rcases hq ⟨i, h⟩ with ⟨a, _⟩ | a
      · simp at a; omega
      · exact a
    · exact hi
  have hq0 : qN 0 = 0 := by
    dsimp only [qN]
    rw [dif_pos (by omega)]
    rcases hq ⟨0, by omega⟩ with ⟨_, a⟩ | a
    · rw [a]
    · exact absurd a (Fin.not_lt_zero _)
  let E : ℕ → Fin (2 ^ w) → Fin (2 ^ w) → Polynomial ℕ := fun i σ τ => if h : i < n + 1 then E1 ⟨i, h⟩ σ τ else 0
  let Ix := (Fin (n + 1) × Fin (2 ^ w)) × (Fin (2 ^ w) × Fin (r + 1))
  let cs : Ix → ℕ := fun x => (E1 x.1.1 x.1.2 x.2.1).coeff ((E1 x.1.1 x.1.2 x.2.1).natTrailingDegree + x.2.2.val)
  let fixed : List ℕ := [0, 1] ++ (univ : Finset Ix).toList.map cs
  have hflen : fixed.length = 2 + (n + 1) * 2 ^ w * (2 ^ w * (r + 1)) := by
    simp only [fixed, List.length_append, List.length_map, length_toList, card_univ, Ix, Fintype.card_prod, Fintype.card_fin]
    rfl
  let inp : In k → List ℕ := fun W => List.ofFn (fun j => W j false) ++ List.ofFn (fun j => W j true) ++ fixed
  let m := 2 * k + fixed.length
  have hinp : ∀ W, (inp W).length = m := fun W => by simp [inp, m]; omega
  have base : ∀ gs i, i < m → ∀ f : In k → ℕ, (∀ W, (inp W).getD i 0 = f W) → Wr inp m gs f := by
    intro gs i hi f hf
    refine ⟨i, by omega, fun W => ?_⟩
    have := getD_pre (wires_pre [] gs (inp W)) (i := i) (by rw [wires_len, hinp]; simpa using hi)
    rw [List.nil_append] at this
    rw [this]; exact hf W
  have cst : ∀ gs c, c ∈ fixed → Wr inp m gs (fun _ => c) := by
    intro gs c hc
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hc
    refine base gs (2 * k + i) (by simp only [m]; omega) _ fun W => ?_
    dsimp only [inp]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    have : 2 * k + i - (List.ofFn (fun j => W j false) ++ List.ofFn (fun j => W j true)).length = i := by simp; omega
    rw [this, List.getElem?_eq_getElem hi, e]; rfl
  have h0 : ∀ gs, Wr inp m gs (fun _ => 0) := fun gs => cst gs 0 (by simp [fixed])
  have h1 : ∀ gs, Wr inp m gs (fun _ => 1) := fun gs => cst gs 1 (by simp [fixed])
  have hW : ∀ gs j b, Wr inp m gs (fun W => W j b) := by
    intro gs j b
    have hj := j.isLt
    cases b
    · refine base gs j.val (by simp only [m]; omega) _ fun W => ?_
      dsimp only [inp]
      rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp), List.getElem?_ofFn, dif_pos hj]; rfl
    · refine base gs (k + j.val) (by simp only [m]; omega) _ fun W => ?_
      dsimp only [inp]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp), List.getElem?_append_right (by simp), List.getElem?_ofFn]
      simp
  have hE : ∀ gs i s' s, Has inp r m gs (fun _ => E i s' s) := by
    intro gs i s' s
    by_cases hi : i < n + 1
    · have eE : E i s' s = E1 ⟨i, hi⟩ s' s := by dsimp only [E]; rw [dif_pos hi]
      rw [eE]
      by_cases hz : E1 ⟨i, hi⟩ s' s = 0
      · exact Or.inl fun _ => hz
      · refine Or.inr ⟨(E1 ⟨i, hi⟩ s' s).natTrailingDegree, fun _ x hx => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hx, ?_, fun j hj => ?_⟩
        · exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hz
        · refine cst gs _ (List.mem_append_right _ (List.mem_map.2 ⟨((⟨i, hi⟩, s'), (s, ⟨j, by omega⟩)), by simp, rfl⟩))
    · exact Or.inl fun _ => by dsimp only [E]; rw [dif_neg hi]
  have hone : ∀ gs, Has inp r m gs (fun _ => (1 : Polynomial ℕ)) := by
    intro gs
    refine Or.inr ⟨0, fun _ x hx => by omega, by simp, fun j hj => ?_⟩
    by_cases hj0 : j = 0
    · subst hj0; simpa using h1 gs
    · have : (fun _ : In k => (1 : Polynomial ℕ).coeff (0 + j)) = fun _ => 0 := funext fun _ => by
        rw [Polynomial.coeff_one, if_neg (by omega)]
      rw [this]; exact h0 gs
  have hptn : ∀ j, (pt j).val ≤ n := fun j => by have := (pt j).isLt; omega
  have hS : 0 < Fintype.card (Fin (2 ^ w)) := by rw [Fintype.card_fin]; positivity
  have B := buildP inp hinp qN hqN E hE h0 hW n lab (fun j => (pt j).val) hptn hS (List.finRange k) (List.nodup_finRange k) []
    (fun j => by have := j.isLt; simp at this) (fun _ _ _ => 1) (fun _ _ _ => hone _) (fun _ _ _ _ => rfl)
  let Z : In k → Polynomial ℕ := fun W => ∑ C ∈ VS, Polynomial.X ^ (C.sum weight) * Polynomial.C (∏ j, W j (decide (port j ∈ C)))
  have hTZ : ∀ W, TP qN E n lab (fun j => (pt j).val) W (List.finRange k) (fun _ _ => 1) = Z W := by
    intro W
    rw [TP_sum qN hqN E n lab (fun j => (pt j).val) hptn hq0]
    refine Eq.trans ?_ (hrep W).symm
    refine sum_congr rfl fun s _ => ?_
    congr 1
    refine prod_congr rfl fun i _ => ?_
    have e1 : E i.val = E1 i := by
      funext σ τ; dsimp only [E]; rw [dif_pos i.isLt]
    have e2 : qN i.val = (q i).val := by dsimp only [qN]; rw [dif_pos i.isLt]
    rw [e1]
    congr 2
    exact Fin.ext e2
  obtain ⟨gs, _, hlen, hok, hT, _, htap⟩ := B
  have coefZ : ∀ W x, (Z W).coeff x = ∑ C ∈ VS with C.sum weight = x, ∏ j, W j (decide (port j ∈ C)) := by
    intro W x
    dsimp only [Z]
    rw [Polynomial.finsetSum_coeff, sum_filter]
    refine sum_congr rfl fun C _ => ?_
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases hx : C.sum weight = x
    · rw [if_pos hx, if_pos hx.symm, one_mul]
    · rw [if_neg hx, if_neg (fun e => hx e.symm), zero_mul]
  have Kle : ∀ W x, (Z W).coeff x ≠ 0 → K ≤ x := by
    intro W x hx
    rw [coefZ] at hx
    obtain ⟨C, hC, _⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨a, b⟩ := mem_filter.1 hC
    rw [← b]; exact hK C a
  have hT' : Has inp r m gs Z := by
    have e : (fun W => TP qN E n lab (fun j => (pt j).val) W (List.finRange k) (fun _ _ => 1)) = Z := funext hTZ
    rw [← e]; exact hT
  have hP' : ∀ (j : Fin k) (b : Bool), Has inp r m gs (fun W => Z (Function.update W j (ind b))) := fun j b => by
    have e : (fun W : In k => TP qN E n lab (fun j => (pt j).val) (Function.update W j (ind b)) (List.finRange k) (fun _ _ => 1)) = fun W => Z (Function.update W j (ind b)) :=
      funext fun W => hTZ _
    rw [← e]; exact htap j (List.mem_finRange j) b
  clear hT htap hTZ
  clear_value Z
  have rT : ∀ h : Fin (r + 1), Wr inp m gs (fun W => (Z W).coeff (K + h.val)) := fun h =>
    read inp (h0 gs) hT' K (Kle (fun _ _ => 1)) h.val (Nat.lt_succ_iff.1 h.isLt)
  have rP : ∀ (h : Fin (r + 1)) (j : Fin k) (b : Bool), Wr inp m gs (fun W => (Z (Function.update W j (ind b))).coeff (K + h.val)) := fun h j b =>
    read inp (h0 gs) (hP' j b) K (Kle (Function.update (fun _ _ => 1) j (ind b))) h.val (Nat.lt_succ_iff.1 h.isLt)
  choose total ht1 ht2 using rT
  choose tap hp1 hp2 using rP
  refine ⟨fixed, gs, total, tap, ?_, ?_, ?_, hok, ht1, hp1, fun W h => ⟨?_, fun j b => ?_⟩⟩
  · rw [hflen]
    have : n + 1 ≤ 2 * (k + 1) := by omega
    have e := Nat.mul_le_mul_right (2 ^ w * (2 ^ w * (r + 1))) this
    have e1 : (n + 1) * 2 ^ w * (2 ^ w * (r + 1)) = (n + 1) * (2 ^ w * (2 ^ w * (r + 1))) := by ring
    have e2 : 2 * (k + 1) * (2 ^ w) ^ 2 * (r + 1) = 2 * (k + 1) * (2 ^ w * (2 ^ w * (r + 1))) := by ring
    omega
  · intro c hc
    have hpos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    rcases List.mem_append.1 hc with h | h
    · simp at h; omega
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
      exact (hbd _ _ _ _).trans hZ1
  · rw [List.length_nil, Nat.zero_add, List.length_finRange, Fintype.card_fin] at hlen
    refine hlen.trans ?_
    have hn : n ≤ 2 * k := by omega
    have ha : 2 ^ w ≤ (2 ^ w) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by positivity)
    generalize (2 ^ w) ^ 2 = a2 at ha ⊢
    generalize 2 ^ w = a at ha ⊢
    generalize (r + 1) ^ 2 = L
    clear hlen
    have x1 : k * (8 * a * L) ≤ k * (8 * a2 * L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))
    have x2 : n * (12 * a2 * L) ≤ 2 * k * (12 * a2 * L) := Nat.mul_le_mul_right _ hn
    have x3 : 3 * a * L ≤ 3 * a2 * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
    have x4 : 128 * (k + 1) * a2 * L = 128 * (k * (a2 * L)) + 128 * (a2 * L) := by ring
    have x5 : k * (8 * a2 * L) = 8 * (k * (a2 * L)) := by ring
    have x6 : 2 * k * (12 * a2 * L) = 24 * (k * (a2 * L)) := by ring
    have x7 : 3 * a2 * L = 3 * (a2 * L) := by ring
    omega
  · rw [← coefZ]; exact ht2 h W
  · refine (hp2 h j b W).trans ?_
    dsimp only
    rw [coefZ, ← filter_filter, sum_filter (s := VS.filter _)]
    refine sum_congr rfl fun C _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ j), Function.update_self]
    have : ∏ x ∈ univ.erase j, Function.update W j (ind b) x (decide (port x ∈ C)) = ∏ l ∈ univ.erase j, W l (decide (port l ∈ C)) :=
      prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]
    rw [this]
    unfold ind
    by_cases hb : decide (port j ∈ C) = b
    · rw [if_pos hb, if_pos hb, one_mul]
    · rw [if_neg hb, if_neg hb, zero_mul]

end PEqualNP.Outside.L_lib_2717

theorem PEqualNP.Outside.L_lib_2717 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let tree := fun {d : Nat} (p : Fin d → Fin d) =>
    ∀ i, (i.val = 0 ∧ p i = i) ∨ p i < i
  ∀ (N k w t K r : Nat) (G : Finset (Fin N × Fin N)) (weight : Fin N → Nat)
      (port : Fin k → Fin N) (on off : Finset (Fin N))
      (par : Fin t → Fin t) (bag : Fin t → Finset (Fin N)),
    0 < t → tree par → (∀ i, (bag i).card ≤ w) →
    (∀ v, ∃ j, v ∈ bag j ∧ ∀ i, v ∈ bag i → j ≤ i ∧ (i ≠ j → v ∈ bag (par i))) →
    (∀ e ∈ G, ∃ i, e.1 ∈ bag i ∧ e.2 ∈ bag i) →
    let valid := fun (C : Finset (Fin N)) =>
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ on ⊆ C ∧ Disjoint C off
    (∀ C, valid C → K ≤ C.sum weight) →
    let H := Fin (r+1)
    let Gate := Bool × Nat × Nat
    let wires := fun (gates : List Gate) (inputs : List Nat) =>
      gates.foldl (fun (ws : List Nat) (g : Gate) =>
        let x := ws.getD g.2.1 0
        let y := ws.getD g.2.2 0
        ws ++ [if g.1 then x*y else x+y]) inputs
    ∃ (fixed : List Nat) (gates : List Gate) (total : H → Nat)
        (tap : H → Fin k → Bool → Nat),
      let m := 2*k+fixed.length
      fixed.length ≤ 2*(k+1)*(2^w)^2*(r+1)+2 ∧
      (∀ c ∈ fixed, c ≤ 2^N) ∧
      gates.length ≤ 128*(k+1)*(2^w)^2*(r+1)^2 ∧
      (∀ j : Fin gates.length, (gates.get j).2.1 < m+j.val ∧
        (gates.get j).2.2 < m+j.val) ∧
      (∀ h, total h < m+gates.length) ∧ (∀ h j b, tap h j b < m+gates.length) ∧
      ∀ (W : Fin k → Bool → Nat) (h : H),
        let ws := wires gates (List.ofFn (fun j => W j false) ++
          List.ofFn (fun j => W j true) ++ fixed)
        let rows := (Finset.univ : Finset (Finset (Fin N))).filter
          (fun C => valid C ∧ C.sum weight = K+h.val)
        ws.getD (total h) 0 =
          rows.sum (fun C => ∏ j, W j (decide (port j ∈ C))) ∧
        ∀ j b, ws.getD (tap h j b) 0 =
          (rows.filter (fun C => decide (port j ∈ C) = b)).sum (fun C =>
            ((Finset.univ : Finset (Fin k)).erase j).prod (fun l => W l (decide (port l ∈ C))))) := by
  intro tree N k w t K r G weight port on off par bag ht hpar hcard hhome hedge valid hK H Gate wires
  have hVS : ∀ C, C ∈ (@Finset.filter _ (fun C : Finset (Fin N) => valid C) (fun _ => Classical.propDecidable _) Finset.univ) ↔
      ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ on ⊆ C ∧ Disjoint C off) := fun C => by
    rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨fixed, gates, total, tap, a1, a2, a3, a4, a5, a6, a7⟩ := PEqualNP.Outside.L_lib_2717.core (r := r) K G weight port on off par bag ht hpar hcard hhome hedge _ hVS
    (fun C hC => hK C ((hVS C).1 hC))
  have hw : wires = PEqualNP.Outside.L_lib_2717.wires := by
    funext gs i
    have : (fun (ws : List ℕ) (g : Gate) => ws ++ [@ite ℕ (g.1 = true) (Classical.propDecidable _) (ws.getD g.2.1 0 * ws.getD g.2.2 0) (ws.getD g.2.1 0 + ws.getD g.2.2 0)]) =
        (fun (ws : List ℕ) (g : Bool × ℕ × ℕ) => ws ++ [if g.1 then ws.getD g.2.1 0 * ws.getD g.2.2 0 else ws.getD g.2.1 0 + ws.getD g.2.2 0]) := by
      funext ws g; congr!
    exact congrArg (fun f => gs.foldl f i) this
  refine ⟨fixed, gates, total, tap, a1, a2, a3, a4, a5, a6, fun W h => ?_⟩
  obtain ⟨b1, b2⟩ := a7 W h
  rw [hw]
  refine ⟨b1.trans ?_, fun j b => (b2 j b).trans ?_⟩
  · refine Finset.sum_congr ?_ fun C _ => ?_
    · ext C
      rw [Finset.mem_filter, hVS, @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
      exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
    · refine Finset.prod_congr rfl fun l _ => ?_
      congr!
  · refine Finset.sum_congr ?_ fun C _ => ?_
    · ext C
      rw [Finset.mem_filter, hVS, @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _), @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨Finset.mem_univ _, h1, h2⟩, ?_⟩
        rw [← h3]; congr!
      · rintro ⟨⟨_, h1, h2⟩, h3⟩
        refine ⟨h1, h2, ?_⟩
        rw [← h3]; congr!
    · refine Finset.prod_congr ?_ fun l _ => ?_
      · congr!
      · congr!
