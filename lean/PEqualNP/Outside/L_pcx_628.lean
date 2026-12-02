import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

namespace PEqualNP.Outside.L_pcx_628

namespace PositiveHeight

def proper {V : Type} (E : V → V → Prop) (A : V → Int) : Prop :=
  ∀ v w, E v w → |A v - A w| = 1

def count {V : Type} [Fintype V] (A B : V → Int) : Nat :=
  ∑ v, ((B v - A v) / 2).toNat

theorem reach {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop)
    (esymm : ∀ v w, E v w → E w v) (B : V → Int) (pB : proper E B)
    (A : V → Int) (pA : proper E A) (hab : ∀ v, A v ≤ B v)
    (hp : ∀ v, A v % 2 = B v % 2) :
    ∃ f : Nat → V → Int, f 0 = A ∧ f (count A B) = B ∧
      (∀ j, proper E (f j) ∧ ∀ v, A v ≤ f j v ∧ f j v ≤ B v) ∧
      ∀ j < count A B, ∃ v, f (j + 1) v = f j v + 2 ∧ ∀ w, w ≠ v → f (j + 1) w = f j w := by
  classical
  generalize hn : count A B = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases eq : A = B
    · subst A
      have hn0 : n = 0 := by simpa [count] using hn.symm
      subst n
      exact ⟨fun _ => B, rfl, rfl, fun _ => ⟨pB, fun _ => ⟨le_rfl, le_rfl⟩⟩, by omega⟩
    · let S := Finset.univ.filter fun v => A v < B v
      have hS : S.Nonempty := by
        by_contra hnS
        apply eq
        funext v
        have h := fun (hh : A v < B v) =>
          hnS ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hh⟩⟩
        exact le_antisymm (hab v) (le_of_not_gt h)
      obtain ⟨v, hv, hmin⟩ := S.exists_min_image A hS
      have hstrict := (Finset.mem_filter.mp hv).2
      have hgap : A v + 2 ≤ B v := by have := hp v; omega
      have hnbr (z : V) (hz : E v z) : A z = A v + 1 := by
        have h₁ := pA v z hz
        have h₂ := pB v z hz
        by_contra bad
        have az : A z = A v - 1 := by rw [abs_eq (by decide : (0 : Int) ≤ 1)] at h₁; omega
        have bz : A z < B z := by rw [abs_eq (by decide : (0 : Int) ≤ 1)] at h₂; omega
        have hminz := hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, bz⟩)
        omega
      let A' := Function.update A v (A v + 2)
      have ne' (z : V) (hz : z ≠ v) : A' z = A z := Function.update_of_ne hz ..
      have ev : A' v = A v + 2 := Function.update_self ..
      have proper' : proper E A' := by
        intro x y e
        by_cases xv : x = v
        · subst x
          have h := hnbr y e
          by_cases yv : y = v
          · subst y; omega
          rw [ev, ne' y yv, h, abs_of_nonneg (by omega)]; omega
        · by_cases yv : y = v
          · subst y
            have h := hnbr x (esymm x v e)
            rw [ev, ne' x xv, h, abs_of_nonpos (by omega)]; omega
          · rw [ne' x xv, ne' y yv]; exact pA x y e
      have between : ∀ z, A z ≤ A' z ∧ A' z ≤ B z := by
        intro z; by_cases zv : z = v
        · subst z; rw [ev]; omega
        · rw [ne' z zv]; exact ⟨le_rfl, hab z⟩
      have hp' : ∀ z, A' z % 2 = B z % 2 := by
        intro z; by_cases zv : z = v
        · subst z; rw [ev]; have := hp v; omega
        · rw [ne' z zv]; exact hp z
      have hcnt : count A' B + 1 = count A B := by
        unfold count
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
            ← Finset.sum_erase_add _ (fun z => ((B z - A z) / 2).toNat) (Finset.mem_univ v)]
        have heq : ∀ z ∈ Finset.univ.erase v, ((B z - A' z) / 2).toNat = ((B z - A z) / 2).toNat := by
          intro z hz; rw [ne' z (Finset.mem_erase.mp hz).1]
        rw [Finset.sum_congr rfl heq, ev]; omega
      obtain ⟨g, hg0, hgB, hgood, hstep⟩ := ih (count A' B) (by omega) A'
        proper' (fun z => (between z).2) hp' rfl
      refine ⟨fun j => Nat.casesOn j A g, rfl, ?_, ?_, ?_⟩
      · have he : n = count A' B + 1 := by omega
        rw [he]; exact hgB
      · intro j; cases j with
        | zero => exact ⟨pA, fun z => ⟨le_rfl, hab z⟩⟩
        | succ j => exact ⟨(hgood j).1, fun z => ⟨(between z).1.trans ((hgood j).2 z).1, ((hgood j).2 z).2⟩⟩
      · intro j hj; cases j with
        | zero => exact ⟨v, by change g 0 v = A v + 2; rw [hg0]; exact ev,
                           fun z hz => by change g 0 z = A z; rw [hg0]; exact ne' z hz⟩
        | succ j => exact hstep j (by omega)

end PositiveHeight

namespace PhysicalTest

def tone (z : Int) : Fin 3 := Fin.ofNat 3 ((z % 3).toNat)

theorem tone_iff {a b : Int} : tone a = tone b ↔ a % 3 = b % 3 := by
  rw [Fin.ext_iff]
  simp only [tone, Fin.val_ofNat]
  omega

theorem tone_add (a : Int) (j : Nat) :
    tone (a + j) = Fin.ofNat 3 ((tone a).val + j) := by
  apply Fin.ext
  simp only [tone, Fin.val_ofNat]
  omega

theorem tone_adj {a b : Int} (h : |a - b| = 1) : tone a ≠ tone b := by
  rw [abs_eq (by decide : (0 : Int) ≤ 1)] at h
  intro he
  have he' := tone_iff.mp he
  omega

theorem tone_pick (a : Int) (c : Fin 3) (hne : tone a ≠ c) :
    ∃ d : Int, (d = 2 ∨ d = -2) ∧ tone (a + d) = c ∧
      ∀ b : Int, |a - b| = 1 → tone b ≠ c → |a + d - b| = 1 := by
  have c3 : c.val < 3 := c.isLt
  have hc : a % 3 ≠ (c.val : Int) := by
    intro h
    apply hne
    apply Fin.ext
    simp only [tone, Fin.val_ofNat]; omega
  have prop (d : Int) (hd : d = 2 ∨ d = -2) (h : (a + d) % 3 = (c.val : Int)) :
      tone (a + d) = c ∧ ∀ b : Int, |a - b| = 1 → tone b ≠ c → |a + d - b| = 1 := by
    have eq : tone (a + d) = c := by apply Fin.ext; simp only [tone, Fin.val_ofNat]; omega
    refine ⟨eq, fun b hb hh => ?_⟩
    rw [← eq, ne_eq, tone_iff] at hh
    rw [abs_eq (by decide : (0 : Int) ≤ 1)] at hb ⊢
    omega
  by_cases h : (a + 2) % 3 = (c.val : Int)
  · exact ⟨2, Or.inl rfl, prop _ (Or.inl rfl) h⟩
  · exact ⟨-2, Or.inr rfl, prop _ (Or.inr rfl) (by omega)⟩

theorem lipstep {a b c : Int} (h : b = a + 2 ∨ b = a - 2) :
    ((b - c) / 2).natAbs ≤ ((a - c) / 2).natAbs + 1 := by
  omega

noncomputable def distCount {V : Type} [Fintype V] (A C : V → Int) : Nat :=
  ∑ v, ((C v - A v) / 2).natAbs

theorem liftMoves {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (sym : ∀ v w, E v w → E w v)
    (K : V → Prop) (A : V → Int) (f : Nat → V → Fin 3) (t : Nat)
    (pA : ∀ v w, E v w → |A v - A w| = 1)
    (ini : ∀ v, f 0 v = tone (A v))
    (ok : ∀ j ≤ t, ∀ v w, E v w → f j v ≠ f j w)
    (fixcol : ∀ j ≤ t, ∀ v, K v → f j v = f 0 v)
    (move : ∀ j < t, ∃ v, f j v ≠ f (j + 1) v ∧ ∀ w, w ≠ v → f j w = f (j + 1) w) :
    ∃ C : V → Int, (∀ v, tone (C v) = f t v) ∧
      (∀ v w, E v w → |C v - C w| = 1) ∧ (∀ v, K v → C v = A v) ∧
      (∀ v, C v % 2 = A v % 2) ∧ distCount A C ≤ t := by
  classical
  induction t with
  | zero => exact ⟨A, fun v => (ini v).symm, pA, fun _ _ => rfl, fun _ => rfl, by simp [distCount]⟩
  | succ t ih =>
    obtain ⟨C, colC, pC, fixC, parC, costC⟩ := ih
      (fun j hj => ok j (by omega)) (fun j hj => fixcol j (by omega)) (fun j hj => move j (by omega))
    obtain ⟨v, hv, rest⟩ := move t (by omega)
    obtain ⟨d, hd, hc, he⟩ := tone_pick (C v) (f (t + 1) v) (by simpa [colC] using hv)
    let C' := Function.update C v (C v + d)
    have same (w) (hw : w ≠ v) : C' w = C w := Function.update_of_ne hw ..
    have diff : C' v = C v + d := Function.update_self ..
    have adj (w) (hw : E v w) : |C' v - C' w| = 1 := by
      have hwv : w ≠ v := by intro h; subst w; have := pC v v hw; simp at this
      rw [diff, same _ hwv]
      exact he _ (pC _ _ hw) (by rw [colC, rest _ hwv]; exact (ok _ (by omega) _ _ hw).symm)
    refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
    · intro w
      by_cases h : w = v
      · subst w; simpa [diff] using hc
      · rw [same _ h, colC, rest _ h]
    · intro x y h
      by_cases hx : x = v
      · subst x; exact adj _ h
      by_cases hy : y = v
      · subst y; rw [abs_sub_comm]; exact adj _ (sym _ _ h)
      · rw [same _ hx, same _ hy]; exact pC _ _ h
    · intro w hw
      have h : w ≠ v := by
        intro h; subst w; exact hv ((fixcol _ (by omega) v hw).trans (fixcol _ (by omega) v hw).symm)
      rw [same _ h, fixC _ hw]
    · intro w
      by_cases h : w = v
      · subst w; rw [diff, ← parC]; omega
      · rw [same _ h, parC]
    · have hsum : distCount A C' ≤ distCount A C + 1 := by
        unfold distCount
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
        have hh : ∑ w ∈ Finset.univ.erase v, ((C' w - A w) / 2).natAbs =
            ∑ w ∈ Finset.univ.erase v, ((C w - A w) / 2).natAbs := by
          apply Finset.sum_congr rfl
          intro w hw
          rw [same _ (Finset.mem_erase.mp hw).1]
        rw [hh, diff]
        have ha := lipstep (a := C v) (b := C v + d) (c := A v) (by omega)
        omega
      omega

abbrev T (V : Type) (k M : Nat) := Sum V (Sum (Fin (k + 1) × Fin M) (Fin 3))

def site {V : Type} (p : Fin (k + 1) → V) (i : Fin (k + 1)) (j : Fin (M + 1)) : T V k M :=
  Fin.cases (motive := fun _ => T V k M) (.inl (p i)) (fun z => .inr (.inl (i, z))) j

def pal {V : Type} (c : Fin 3) : T V k M := .inr (.inr c)

def tint (c : Fin 3) (j : Nat) := Fin.ofNat 3 (c.val + j)

noncomputable def edge {V : Type} (G : SimpleGraph V) (p : Fin (k + 1) → V) (x y : T V k M) : Prop :=
  (∃ v w, G.Adj v w ∧ x = .inl v ∧ y = .inl w) ∨
  ∃ i, ∃ j : Fin M, (x = site p i j.castSucc ∧ y = site p i j.succ) ∨ (y = site p i j.castSucc ∧ x = site p i j.succ)

theorem edge_symm {V : Type} (G : SimpleGraph V) (p : Fin (k + 1) → V) (x y : T V k M)
    (h : edge G p x y) : edge G p y x := by
  rcases h with ⟨v, w, g, rfl, rfl⟩ | ⟨i, j, h⟩
  · exact Or.inl ⟨w, v, g.symm, rfl, rfl⟩
  · exact Or.inr ⟨i, j, h.symm⟩

noncomputable def Good {V : Type} (G : SimpleGraph V) (p : Fin (k + 1) → V) (F : V → Fin 3) (f : T V k M → Fin 3) :=
  (∀ v w, G.Adj v w → f (.inl v) ≠ f (.inl w)) ∧
  (∀ i (j : Fin M), f (site p i j.castSucc) ≠ f (site p i j.succ)) ∧
  (∀ a b : Fin 3, a ≠ b → f (pal a) ≠ f (pal b)) ∧
  ∀ i a, a ≠ tint (F (p i)) M → f (site p i (Fin.last M)) ≠ f (pal a)

noncomputable def Test {V : Type} (M : Nat) (G : SimpleGraph V) (p : Fin (k + 1) → V)
    (F : V → Fin 3) (s : Fin (k + 1) → Nat) (B : Nat) :=
  ∃ t ≤ B, ∃ f : Nat → T V k M → Fin 3,
    (∀ v, f 0 (.inl v) = F v) ∧ (∀ a, f 0 (pal a) = a ∧ f t (pal a) = a) ∧
    (∀ i j, f 0 (site p i j) = tint (F (p i)) j.val ∧
      f t (site p i j) = tint (F (p i)) (j.val + 2 * (s i - j.val))) ∧
    (∀ l ≤ t, Good G p F (f l)) ∧
    ∀ l < t, ∃ v, f l v ≠ f (l + 1) v ∧ ∀ z, z ≠ v → f l z = f (l + 1) z

theorem palette_fixed {V : Type} {k M t : Nat} {f : Nat → T V k M → Fin 3} {G : SimpleGraph V}
    {p : Fin (k + 1) → V} {F : V → Fin 3}
    (p0 : ∀ a, f 0 (pal a) = a) (good : ∀ l ≤ t, Good G p F (f l))
    (mv : ∀ l < t, ∃ v, f l v ≠ f (l + 1) v ∧ ∀ z, z ≠ v → f l z = f (l + 1) z) :
    ∀ l ≤ t, (∀ a, f l (pal a) = a) ∧ ∀ i, f l (site p i (Fin.last M)) = tint (F (p i)) M := by
  have pin (l : Nat) (hl : l ≤ t) (h : ∀ a, f l (pal a) = a) (i) :
      f l (site p i (Fin.last M)) = tint (F (p i)) M := by
    let c := f l (site p i (Fin.last M))
    by_contra hne
    exact (good _ hl).2.2.2 i c hne (h c).symm
  intro l hl
  induction l with
  | zero => exact ⟨p0, pin _ hl p0⟩
  | succ l ih =>
    obtain ⟨pr, _⟩ := ih (by omega)
    obtain ⟨v, _, rest⟩ := mv l (by omega)
    have pr' (a) : f (l + 1) (pal a) = a := by
      by_cases eq : pal a = v
      · let b := f (l + 1) (pal a)
        by_contra bad
        have ne : (pal b : T V k M) ≠ v := by rw [← eq]; simpa [pal, b] using bad
        have h := (good (l + 1) hl).2.2.1 b a bad
        apply h
        rw [← rest _ ne, pr]
      · rw [← rest _ eq, pr]
    exact ⟨pr', pin _ hl pr'⟩

def glue {V : Type} {k M : Nat} (C : V → Int) (g : Fin (k + 1) → Nat → Int) : T V k M → Int
  | .inl x => C x
  | .inr (.inl (i, j)) => g i (j.val + 1)
  | .inr (.inr c) => c.val

theorem glue_site {V : Type} {k M : Nat} (p : Fin (k + 1) → V) (C : V → Int)
    (g : Fin (k + 1) → Nat → Int) (hg : ∀ i, C (p i) = g i 0) (i) (j : Fin (M + 1)) :
    glue C g (site p i j) = g i j.val := by
  refine Fin.cases ?_ (fun z => ?_) j
  · exact hg i
  · rfl

theorem glue_proper {V : Type} {k M : Nat} (G : SimpleGraph V) (p : Fin (k + 1) → V) (C : V → Int)
    (g : Fin (k + 1) → Nat → Int) (hg : ∀ i, C (p i) = g i 0)
    (pg : ∀ v z, G.Adj v z → |C v - C z| = 1)
    (pc : ∀ i (j : Fin M), |g i j.val - g i (j.val + 1)| = 1) :
    ∀ x y : T V k M, edge G p x y → |glue C g x - glue C g y| = 1 := by
  rintro x y (⟨a, b, h, rfl, rfl⟩ | ⟨i, j, h⟩)
  · exact pg _ _ h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [glue_site p C g hg, Fin.val_castSucc, Fin.val_succ] using pc i j
    · rw [abs_sub_comm]; simpa only [glue_site p C g hg, Fin.val_castSucc, Fin.val_succ] using pc i j

def initPath (h : Int) (j : Nat) := h + j
def endPath (h : Int) (s j : Nat) : Int := h + j + 2 * (↑(s - j) : Int)

theorem end_unit (h : Int) (s j : Nat) : |endPath h s j - endPath h s (j + 1)| = 1 := by
  unfold endPath; rw [abs_eq (by decide : (0 : Int) ≤ 1)]; omega

theorem end_tint (h : Int) (s j : Nat) : tone (endPath h s j) = tint (tone h) (j + 2 * (s - j)) := by
  unfold endPath tint; rw [← tone_add]; congr 1; omega

theorem along_from_tip {m : Nat} (A B : Fin (m + 1) → Int)
    (hA : ∀ j : Fin m, |A j.castSucc - A j.succ| = 1)
    (hB : ∀ j : Fin m, |B j.castSucc - B j.succ| = 1)
    (hc : ∀ j, tone (A j) = tone (B j))
    (he : A (Fin.last m) = B (Fin.last m)) : ∀ j, A j = B j := by
  intro j
  induction j using Fin.reverseInduction with
  | last => exact he
  | cast i ih =>
    have ha := hA i
    have hb := hB i
    have hh := tone_iff.mp (hc i.castSucc)
    rw [abs_eq (by decide : (0 : Int) ≤ 1)] at ha hb
    omega

theorem triSum (M s : Nat) (hs : s ≤ M) :
    (∑ j : Fin M, (s - (j.val + 1))) = s * (s - 1) / 2 := by
  induction M generalizing s with
  | zero =>
    have h : s = 0 := by omega
    subst s
    simp
  | succ M ih =>
    rw [Fin.sum_univ_succ]
    cases s with
    | zero => simp
    | succ s =>
      have h := ih s (by omega)
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_add, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [h]
      cases s with
      | zero => rfl
      | succ s => simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; ring_nf; omega

def tailCost {k : Nat} (s : Fin (k + 1) → Nat) : Nat := ∑ i, s i * (s i - 1) / 2

theorem cost_decomp {V : Type} [Fintype V] {k M : Nat} (C : T V k M → Int) (H : V → Int)
    (p : Fin (k + 1) → V) (s : Fin (k + 1) → Nat) (hs : ∀ i, s i ≤ M)
    (hp : ∀ c, C (pal c) = ↑c.val)
    (ht : ∀ i (j : Fin M), C (.inr (.inl (i, j))) = endPath (H (p i)) (s i) (j.val + 1)) :
    distCount (glue H (fun i => initPath (H (p i)))) C =
      (∑ v, ((C (.inl v) - H v) / 2).natAbs) + tailCost s := by
  unfold distCount
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have HP : (∑ c : Fin 3, ((C (.inr (.inr c)) - glue (V := V) (M := M) H (fun i => initPath (H (p i))) (.inr (.inr c))) / 2).natAbs) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    change ((C (pal c) - c.val) / 2).natAbs = 0
    rw [hp]; simp
  simp only [HP, add_zero]
  congr 1
  unfold tailCost
  apply Finset.sum_congr rfl
  intro i _
  rw [← triSum M (s i) (hs i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [ht]
  change ((endPath (H (p i)) (s i) (j.val + 1) - initPath (H (p i)) (j.val + 1)) / 2).natAbs = _
  simp only [endPath, initPath]
  omega

theorem testNec {V : Type} [Fintype V] [DecidableEq V] {k M : Nat}
    {G : SimpleGraph V} (p : Fin (k + 1) → V) {H : V → Int}
    (pH : ∀ v z, G.Adj v z → |H v - H z| = 1)
    (s : Fin (k + 1) → Nat) (hs : ∀ i, s i ≤ M) (B : Nat)
    (hex : Test M G p (fun v => tone (H v)) s B) :
    ∃ C : V → Int, (∀ v z, G.Adj v z → |C v - C z| = 1) ∧
      (∀ i, C (p i) = H (p i) + 2 * (s i : Int)) ∧ (∀ v, C v % 2 = H v % 2) ∧
      (∑ v, ((C v - H v) / 2).natAbs) + tailCost s ≤ B := by
  classical
  obtain ⟨t, ht, f, init, p0, ps, good, mv⟩ := hex
  let A : T V k M → Int := glue H (fun i => initPath (H (p i)))
  have atSite (i) (j : Fin (M + 1)) : A (site p i j) = initPath (H (p i)) j.val :=
    glue_site _ _ _ (by simp [initPath]) _ _
  have pA : ∀ v z, edge G p v z → |A v - A z| = 1 := by
    apply glue_proper G p _ _ (by simp [initPath]) pH
    intro i j; simp [initPath]
  have ini : ∀ v, f 0 v = tone (A v) := by
    rintro (v | (⟨i, j⟩ | c))
    · exact init v
    · have h := (ps i j.succ).1
      change f 0 (site p i j.succ) = _
      rw [h]; exact (tone_add _ _).symm
    · change f 0 (pal c) = tone (c.val : Int)
      rw [(p0 c).1]; apply Fin.ext; simp only [tone, Fin.val_ofNat]; omega
  have pfix := palette_fixed (fun a => (p0 a).1) good mv
  let K : T V k M → Prop := fun x => (∃ c, x = pal c) ∨ (∃ i, x = site p i (Fin.last M))
  obtain ⟨C, hcol, hp, hfix, hpar, hcost⟩ := liftMoves (edge G p) (edge_symm G p) K A f t pA ini
    (by
      intro l hl v z h; rcases h with ⟨_, _, h, rfl, rfl⟩ | ⟨i, j, h⟩
      · exact (good _ hl).1 _ _ h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (good _ hl).2.1 _ _
        · exact ((good _ hl).2.1 _ _).symm)
    (by
      intro l hl x hx; rcases hx with ⟨c, rfl⟩ | ⟨i, rfl⟩
      · rw [(pfix _ hl).1, (p0 c).1]
      · rw [(pfix _ hl).2, (pfix 0 (by omega)).2]) mv
  have endEq (i) (j : Fin (M + 1)) :
      C (site p i j) = endPath (H (p i)) (s i) j.val := by
    apply along_from_tip (fun j => C (site p i j)) (fun j => endPath (H (p i)) (s i) j.val)
    · intro l; exact hp _ _ (Or.inr ⟨i, l, Or.inl ⟨rfl, rfl⟩⟩)
    · intro l; exact end_unit ..
    · intro l; rw [hcol, (ps i l).2, end_tint]
    · rw [hfix _ (Or.inr ⟨_, rfl⟩), atSite]
      simp [initPath, endPath, Nat.sub_eq_zero_of_le (hs i)]
  refine ⟨fun x => C (.inl x), fun x y h => hp _ _ (Or.inl ⟨x, y, h, rfl, rfl⟩), ?_,
    fun x => hpar (.inl x), ?_⟩
  · intro i; simpa only [site, Fin.cases_zero, endPath, Fin.val_zero, Nat.cast_zero, Int.add_zero, Nat.sub_zero] using endEq i 0
  · have eq := cost_decomp C H p s hs (fun c => hfix _ (Or.inl ⟨_, rfl⟩))
      (fun i j => endEq i j.succ)
    exact (eq ▸ hcost).trans ht

theorem testSuff {V : Type} [Fintype V] [DecidableEq V] {k M : Nat}
    {G : SimpleGraph V} (p : Fin (k + 1) → V) {H C : V → Int}
    (pH : ∀ v z, G.Adj v z → |H v - H z| = 1)
    (s : Fin (k + 1) → Nat) (hs : ∀ i, s i ≤ M) (B : Nat)
    (pC : ∀ v z, G.Adj v z → |C v - C z| = 1) (he : ∀ i, C (p i) = H (p i) + 2 * (s i : Int))
    (hpar : ∀ v, C v % 2 = H v % 2) (hup : ∀ v, H v ≤ C v)
    (hB : (∑ v, ((C v - H v) / 2).natAbs) + tailCost s ≤ B) :
    Test M G p (fun v => tone (H v)) s B := by
  classical
  let A : T V k M → Int := glue H (fun i => initPath (H (p i)))
  let D : T V k M → Int := glue C (fun i => endPath (H (p i)) (s i))
  have a0 : ∀ i, H (p i) = initPath (H (p i)) 0 := by simp [initPath]
  have d0 : ∀ i, C (p i) = endPath (H (p i)) (s i) 0 := by simpa [endPath] using he
  have aSite (i) (j : Fin (M + 1)) : A (site p i j) = initPath (H (p i)) j.val := glue_site _ _ _ a0 _ _
  have dSite (i) (j : Fin (M + 1)) : D (site p i j) = endPath (H (p i)) (s i) j.val := glue_site _ _ _ d0 _ _
  have pa : PositiveHeight.proper (edge G p) A :=
    glue_proper _ _ _ _ a0 pH (by intro i j; simp [initPath])
  have pd : PositiveHeight.proper (edge G p) D :=
    glue_proper _ _ _ _ d0 pC (fun _ _ => end_unit ..)
  have ad (v) : A v ≤ D v := by
    rcases v with (v | (⟨i, j⟩ | c))
    · exact hup v
    · change initPath _ _ ≤ endPath _ _ _
      simp [initPath, endPath]
    · exact le_rfl
  obtain ⟨g, g0, gt, gp, mv⟩ := PositiveHeight.reach (edge G p) (edge_symm G p) D pd A pa ad
    (by rintro (v | (⟨i, j⟩ | c)); exact (hpar _).symm
        · change (initPath _ _) % 2 = (endPath _ _ _) % 2; simp [initPath, endPath]
        · rfl)
  let t := PositiveHeight.count A D
  have tEq : t = distCount A D := by
    apply Finset.sum_congr rfl
    intro z _
    have := ad z
    change ((D z - A z) / 2).toNat = ((D z - A z) / 2).natAbs
    omega
  have tB : t ≤ B := by
    rw [tEq, cost_decomp D H p s hs (fun _ => rfl) (fun _ _ => rfl)]
    exact hB
  have pin (l) (v) (h : A v = D v) : g l v = A v :=
    le_antisymm (by rw [h]; exact ((gp l).2 v).2) ((gp l).2 v).1
  have palTint (c : Fin 3) : tone (c.val : Int) = c := by
    apply Fin.ext; simp only [tone, Fin.val_ofNat]; omega
  have colPal (l) (c : Fin 3) : tone (g l (pal c)) = c := by rw [pin _ _ rfl]; exact palTint c
  refine ⟨t, tB, fun l z => tone (g l z), ?_, ?_, ?_, ?_, ?_⟩
  · intro v; change tone (g 0 (.inl v)) = tone (H v); rw [g0]; rfl
  · intro c; exact ⟨colPal _ _, colPal _ _⟩
  · intro i j
    change tone (g 0 _) = _ ∧ tone (g (PositiveHeight.count A D) _) = _
    rw [g0, gt, aSite, dSite]
    exact ⟨tone_add _ _, end_tint ..⟩
  · intro l hl
    refine ⟨fun v z e => tone_adj ((gp l).1 _ _ (Or.inl ⟨_, _, e, rfl, rfl⟩)),
      fun i j => tone_adj ((gp l).1 _ _ (Or.inr ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩)), ?_, ?_⟩
    · intro c d h; simpa only [colPal] using h
    · intro i a ha
      have tip : A (site p i (Fin.last M)) = D (site p i (Fin.last M)) := by
        rw [aSite, dSite]; simp [initPath, endPath, Nat.sub_eq_zero_of_le (hs i)]
      change tone (g l (site p i (Fin.last M))) ≠ tone (g l (pal a))
      rw [colPal, pin _ _ tip, aSite]
      exact fun e => ha ((tone_add _ _).symm.trans e).symm
  · intro l hl
    obtain ⟨v, hv, rest⟩ := mv l hl
    refine ⟨v, ?_, fun z hz => congrArg tone (rest _ hz).symm⟩
    change tone (g l v) ≠ tone (g (l + 1) v)
    rw [hv, ne_eq, tone_iff]; omega

end PhysicalTest

namespace Clamp
open Finset
variable {V P : Type} [Fintype P] [Nonempty P]

noncomputable def lo (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) :=
  univ.sup' univ_nonempty (fun i => h i - (G.dist (p i) v : ℤ))
noncomputable def hi (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) :=
  univ.inf' univ_nonempty (fun i => h i + (G.dist (p i) v : ℤ))
noncomputable def clip (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (Y : V → ℤ) (v : V) :=
  min (hi G p h v) (max (lo G p h v) (Y v))
def fits (G : SimpleGraph V) (p : P → V) (h : P → ℤ) :=
  ∀ i j, |h i - h j| ≤ (G.dist (p i) (p j) : ℤ)
def unit (G : SimpleGraph V) (Y : V → ℤ) :=
  ∀ v z, G.Adj v z → |Y v - Y z| = 1

lemma low_le (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) (i : P) :
    h i - (G.dist (p i) v : ℤ) ≤ lo G p h v :=
  le_sup' (fun j => h j - (G.dist (p j) v : ℤ)) (mem_univ i)

lemma le_high (G : SimpleGraph V) (p : P → V) (h : P → ℤ) (v : V) (i : P) :
    hi G p h v ≤ h i + (G.dist (p i) v : ℤ) :=
  inf'_le _ (mem_univ i)

lemma intervals (G : SimpleGraph V) (conn : G.Connected) (p : P → V) (h : P → ℤ)
    (ok : fits G p h) (v : V) : lo G p h v ≤ hi G p h v := by
  apply sup'_le
  intro i _
  apply le_inf'
  intro j _
  have tri : G.dist (p i) (p j) ≤ G.dist (p i) v + G.dist v (p j) := conn.dist_triangle
  rw [show G.dist v (p j) = G.dist (p j) v from G.dist_comm] at tri
  have le := (abs_le.mp (ok i j)).2
  omega

lemma at_port (G : SimpleGraph V) (conn : G.Connected) (p : P → V) (h : P → ℤ)
    (ok : fits G p h) (Y : V → ℤ) (i : P) : clip G p h Y (p i) = h i := by
  have a := low_le G p h (p i) i
  have b := le_high G p h (p i) i
  have c := intervals G conn p h ok (p i)
  simp only [SimpleGraph.dist_self, Nat.cast_zero, sub_zero, add_zero] at a b
  unfold clip
  omega

lemma walk_info {G : SimpleGraph V} {Y : V → ℤ} (good : unit G Y) {v z : V}
    (w : G.Walk v z) : |Y v - Y z| ≤ (w.length : ℤ) ∧ (Y v - Y z - w.length) % 2 = 0 := by
  induction w with
  | nil => simp
  | cons e w ih =>
    have d := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (good _ _ e)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rcases ih with ⟨a, b⟩
    rw [abs_le] at a ⊢ <;> omega

lemma dist_info {G : SimpleGraph V} (conn : G.Connected) {Y : V → ℤ} (good : unit G Y)
    (v z : V) : |Y v - Y z| ≤ (G.dist v z : ℤ) ∧ (Y v - Y z - G.dist v z) % 2 = 0 := by
  obtain ⟨w, len⟩ := conn.exists_walk_length_eq_dist v z
  simpa only [len] using walk_info good w

lemma inside {G : SimpleGraph V} (conn : G.Connected) {Y : V → ℤ} (good : unit G Y)
    (p : P → V) (v : V) : lo G p (Y ∘ p) v ≤ Y v ∧ Y v ≤ hi G p (Y ∘ p) v := by
  constructor
  · apply sup'_le
    intro i _
    have a := (abs_le.mp (dist_info conn good (p i) v).1).2
    change Y (p i) - _ ≤ _
    omega
  · apply le_inf'
    intro i _
    have a := (abs_le.mp (dist_info conn good (p i) v).1).1
    change _ ≤ Y (p i) + _
    omega

lemma local_dist {G : SimpleGraph V} (conn : G.Connected) {v z : V} (e : G.Adj v z)
    (s : V) : (G.dist s v : ℤ) ≤ G.dist s z + 1 := by
  have tri : G.dist s v ≤ G.dist s z + G.dist z v := conn.dist_triangle
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr e.symm] at tri
  omega

lemma envelopes_le {G : SimpleGraph V} (conn : G.Connected) (p : P → V) (h : P → ℤ)
    {v z : V} (e : G.Adj v z) :
    lo G p h v ≤ lo G p h z + 1 ∧ hi G p h v ≤ hi G p h z + 1 := by
  constructor
  · apply sup'_le
    intro i _
    have a := local_dist conn e.symm (p i)
    have b := low_le G p h z i
    omega
  · obtain ⟨i, _, eq⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty
      (fun i => h i + (G.dist (p i) z : ℤ))
    change hi G p h v ≤ univ.inf' _ _ + 1
    rw [eq]
    have a := local_dist conn e (p i)
    have b := le_high G p h v i
    omega

lemma clip_unit {G : SimpleGraph V} (conn : G.Connected) (p : P → V) {H Y : V → ℤ}
    (initial : unit G H) (good : unit G Y) (h : P → ℤ)
    (hp : ∀ i, h i % 2 = H (p i) % 2) (yp : ∀ v, Y v % 2 = H v % 2) :
    unit G (clip G p h Y) ∧ ∀ v, clip G p h Y v % 2 = H v % 2 := by
  have par (v : V) : clip G p h Y v % 2 = H v % 2 := by
    obtain ⟨i, _, a⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
      (fun i => h i - (G.dist (p i) v : ℤ))
    obtain ⟨j, _, b⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty
      (fun i => h i + (G.dist (p i) v : ℤ))
    have pa := (dist_info conn initial (p i) v).2
    have pb := (dist_info conn initial (p j) v).2
    have pi := hp i
    have pj := hp j
    have pv := yp v
    unfold clip lo hi
    rw [a, b]
    simp only [min_def, max_def]
    split_ifs <;> omega
  refine ⟨?_, par⟩
  intro v z e
  obtain ⟨l, u⟩ := envelopes_le conn p h e
  obtain ⟨l', u'⟩ := envelopes_le conn p h e.symm
  have y := abs_le.mp (le_of_eq (good v z e))
  have d := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (initial v z e)
  have pv := par v
  have pz := par z
  have bound : |clip G p h Y v - clip G p h Y z| ≤ 1 := by
    unfold clip
    rw [abs_le]
    omega
  rw [abs_le] at bound
  apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
  omega

end Clamp

namespace Terminal
open Clamp PhysicalTest Finset
abbrev P (k : Nat) := Fin (k + 1)

noncomputable def slack {V : Type} (G : SimpleGraph V) (p : P k → V) (H : V → ℤ)
    (i : P k) (v : V) := (((G.dist (p i) v : ℤ) + H v - H (p i)) / 2).toNat

noncomputable def loadAt {V : Type} (G : SimpleGraph V) (p : P k → V) (H : V → ℤ)
    (s : P k → Nat) (v : V) := univ.sup (fun i => s i - slack G p H i v)

lemma twice_slack {V : Type} (G : SimpleGraph V) (p : P k → V) (H : V → ℤ)
    (conn : G.Connected) (initial : unit G H) (i : P k) (v : V) :
    2 * (slack G p H i v : ℤ) = G.dist (p i) v + H v - H (p i) := by
  have ⟨a, b⟩ := dist_info conn initial (p i) v
  rw [abs_le] at a
  unfold slack
  omega

theorem optimized {V : Type} [Fintype V] [DecidableEq V] {k M : Nat}
    (G : SimpleGraph V) (p : P k → V) (H : V → ℤ)
    (conn : G.Connected) (initial : unit G H) (s : P k → Nat) (hs : ∀ i, s i ≤ M) (B : Nat) :
    Test M G p (tone ∘ H) s B ↔
    fits G p (fun i => H (p i) + 2 * (s i : ℤ)) ∧ (∑ v, loadAt G p H s v) + tailCost s ≤ B := by
  let Z := fun i => H (p i) + 2 * (s i : ℤ)
  constructor
  · intro hx
    obtain ⟨C, good, port, _, cost⟩ := testNec p initial s hs B hx
    constructor
    · intro i j
      change |Z i - Z j| ≤ _
      have dist := (dist_info conn good (p i) (p j)).1
      simpa only [port, Z] using dist
    · apply le_trans (b := (∑ v, ((C v - H v) / 2).natAbs) + tailCost s) _ cost
      apply Nat.add_le_add_right
      apply sum_le_sum
      intro v _
      apply Finset.sup_le
      intro i _
      have q := (abs_le.mp (dist_info conn good (p i) v).1).2
      rw [port] at q
      have a := twice_slack G p H conn initial i v
      omega
  · rintro ⟨fit, cost⟩
    let C := clip G p Z H
    obtain ⟨good, par⟩ := clip_unit conn p initial initial Z (by intro i; unfold Z; omega) (fun _ => rfl)
    have bound (v : V) : H v ≤ hi G p Z v := by
      apply le_inf'
      intro i _
      have a := (abs_le.mp (dist_info conn initial (p i) v).1).1
      unfold Z
      omega
    have up (v : V) : H v ≤ C v := by
      have h := bound v
      unfold C clip
      omega
    apply testSuff p initial s hs B good (at_port G conn p Z fit H) par up
    apply le_trans _ cost
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro v _
    have above : lo G p Z v ≤ H v + 2 * (loadAt G p H s v : ℤ) := by
      apply sup'_le
      intro i _
      have a := twice_slack G p H conn initial i v
      have z : s i - slack G p H i v ≤ loadAt G p H s v :=
        Finset.le_sup (f := fun j => s j - slack G p H j v) (mem_univ i)
      unfold Z
      omega
    have cu := up v
    have small : C v ≤ H v + 2 * (loadAt G p H s v : ℤ) := by
      unfold C clip
      omega
    change ((C v - H v) / 2).natAbs ≤ loadAt G p H s v
    omega

end Terminal

namespace Raise
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def height (H x : V → ℤ) (i : V) := H i + 2 * x i
def tight (G : SimpleGraph V) (H x : V → ℤ) :=
  ∀ i j, G.Adj i j → |height H x i - height H x j| = 1
def bump (x : V → ℤ) (v i : V) := x i + if i = v then 1 else 0
def remaining (x y : V → ℤ) := ∑ i, (y i - x i).toNat

lemma amount (x y : V → ℤ) (v : V) (less : x v < y v) :
    remaining (bump x v) y + 1 = remaining x y := by
  have counts (i : V) : (y i - bump x v i).toNat + (if i = v then 1 else 0) = (y i - x i).toNat := by
    by_cases eq : i = v
    · subst i; simp [bump]; omega
    · simp [bump, eq]
  calc
    remaining (bump x v) y + 1 =
        ∑ i, ((y i - bump x v i).toNat + (if i = v then 1 else 0)) := by
          simp [remaining, Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl (fun i _ => counts i)

theorem choose_raise (G : SimpleGraph V) (H x y : V → ℤ) (a : tight G H x) (b : tight G H y)
    (le : ∀ i, x i ≤ y i) (ne : x ≠ y) :
    ∃ v, x v < y v ∧ (∀ i, bump x v i ≤ y i) ∧ tight G H (bump x v) := by
  classical
  let S : Set V := {i | x i < y i}
  have nonempty : S.Nonempty := by
    apply Classical.byContradiction
    intro no
    apply ne
    funext i
    have hi := le i
    have hn : ¬ x i < y i := fun h => no ⟨i, h⟩
    omega
  obtain ⟨v, hv, small⟩ := Set.exists_min_image S (height H x) (Set.toFinite _) nonempty
  change x v < y v at hv
  have low (j : V) (edge : G.Adj v j) : height H x j = height H x v + 1 := by
    have e := a v j edge
    have f := b v j edge
    have ex := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp e
    have fy := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp f
    have dv : height H x v + 2 ≤ height H y v := by unfold height; omega
    have dj := le j
    by_contra h
    have smaller : height H x j < height H x v := by omega
    have deficient : x j < y j := by unfold height at *; omega
    have hm := small j deficient
    omega
  refine ⟨v, hv, ?_, ?_⟩
  · intro j
    by_cases eq : j = v
    · subst j; simp [bump]; omega
    · simpa [bump, eq] using le j
  · intro i j edge
    have diff : i ≠ j := G.ne_of_adj edge
    by_cases ei : i = v
    · subst i
      have eq := low j edge
      apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
      left
      simp [height, bump, Ne.symm diff] at eq ⊢
      omega
    by_cases ej : j = v
    · subst j
      have eq := low i edge.symm
      apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
      right
      simp [height, bump, ei] at eq ⊢
      omega
    simpa [height, bump, ei, ej] using a i j edge

end Raise

namespace Lattice
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def distance (a b : V → ℤ) := ∑ v, (a v - b v).natAbs
def step (a b : V → ℤ) := ∃ v, (a v - b v).natAbs = 1 ∧ ∀ w, w ≠ v → a w = b w

def ValidChain (S : (V → ℤ) → Prop) (a b : V → ℤ) (t : Nat) : Prop :=
  ∃ f : Nat → V → ℤ, f 0 = a ∧ f t = b ∧ (∀ j ≤ t, S (f j)) ∧ ∀ j < t, step (f j) (f (j + 1))

lemma chain_nil {S : (V → ℤ) → Prop} {a : V → ℤ} (h : S a) : ValidChain S a a 0 :=
  ⟨fun _ => a, rfl, rfl, fun _ _ => h, by omega⟩

lemma chain_cons {S : (V → ℤ) → Prop} {a b c : V → ℤ} {t : Nat}
    (ha : S a) (hst : step a b) (rest : ValidChain S b c t) : ValidChain S a c (t + 1) := by
  obtain ⟨f, f0, ft, hS, hstf⟩ := rest
  refine ⟨fun j => Nat.casesOn j a f, rfl, ft, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => exact ha
    | succ j => exact hS j (by omega)
  · intro j hj
    cases j with
    | zero => simpa [f0] using hst
    | succ j => exact hstf j (by omega)

lemma chain_first {S : (V → ℤ) → Prop} {a b : V → ℤ} {n : Nat} (r : ValidChain S a b n) : S a := by
  obtain ⟨f, f0, _, hS, _⟩ := r
  exact f0 ▸ hS 0 (Nat.zero_le n)

lemma chain_last {S : (V → ℤ) → Prop} {a b : V → ℤ} {n : Nat} (r : ValidChain S a b n) : S b := by
  obtain ⟨f, _, ft, hS, _⟩ := r
  exact ft ▸ hS n le_rfl

lemma chain_join {S : (V → ℤ) → Prop} {a b c : V → ℤ} {n m : Nat}
    (r : ValidChain S a b n) (q : ValidChain S b c m) : ValidChain S a c (n + m) := by
  obtain ⟨f, f0, fn, hSf, hstf⟩ := r
  obtain ⟨g, g0, gm, hSg, hstg⟩ := q
  refine ⟨fun j => if j ≤ n then f j else g (j - n), ?_, ?_, ?_, ?_⟩
  · simp [f0]
  · by_cases hm : m = 0
    · subst hm; simp [fn, g0.symm, gm]
    · have hlt : ¬ n + m ≤ n := by omega
      simp [hlt, gm]
  · intro j hj
    dsimp only
    split_ifs with hjn
    · exact hSf j hjn
    · exact hSg (j - n) (by omega)
  · intro j hj
    dsimp only
    by_cases hjn : j < n
    · have h1 : j ≤ n := by omega
      have h2 : j + 1 ≤ n := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hstf j hjn
    · have hjn' : n ≤ j := by omega
      have h2 : ¬ j + 1 ≤ n := by omega
      by_cases hjeq : j = n
      · subst hjeq
        have h1 : j ≤ j := le_rfl
        simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
        simpa [fn, g0] using hstg 0 (by omega)
      · have h1 : ¬ j ≤ n := by omega
        simp only [h1, h2, ↓reduceIte]
        have heq : j + 1 - n = (j - n) + 1 := by omega
        rw [heq]
        exact hstg (j - n) (by omega)

lemma chain_reverse {S : (V → ℤ) → Prop} {a b : V → ℤ} {t : Nat}
    (r : ValidChain S a b t) : ValidChain S b a t := by
  obtain ⟨f, f0, ft, hS, hst⟩ := r
  refine ⟨fun j => f (t - j), by simp [ft], by simp [f0], ?_, ?_⟩
  · intro j hj; exact hS (t - j) (by omega)
  · intro j hj
    dsimp only
    have hs : t - j = (t - (j + 1)) + 1 := by omega
    rw [hs]
    obtain ⟨v, one, other⟩ := hst (t - (j + 1)) (by omega)
    exact ⟨v, by omega, fun w hw => (other w hw).symm⟩

lemma step_price {x y : V → ℤ} (s : step x y) (z : V → ℤ) :
    distance x z ≤ distance y z + 1 := by
  obtain ⟨i, one, other⟩ := s
  unfold distance
  rw [← Finset.sum_erase_add _ _ (mem_univ i),
      ← Finset.sum_erase_add _ (fun v => (y v - z v).natAbs) (mem_univ i)]
  have e := Finset.sum_congr (s₁ := univ.erase i) rfl (fun v hv =>
    congrArg (fun j : ℤ => (j - z v).natAbs) (other v (ne_of_mem_erase hv)))
  rw [e]
  omega

lemma lower {S : (V → ℤ) → Prop} {a b : V → ℤ} {n : Nat} (r : ValidChain S a b n) :
    distance a b ≤ n := by
  induction n generalizing a with
  | zero =>
    obtain ⟨f, f0, fn, _, _⟩ := r
    have hab : a = b := f0.symm.trans fn
    subst hab
    simp [distance]
  | succ n ih =>
    obtain ⟨f, f0, fn, hS, hst⟩ := r
    have h1 : step a (f 1) := by simpa [f0] using hst 0 (Nat.zero_lt_succ n)
    have r' : ValidChain S (f 1) b n :=
      ⟨fun j => f (j + 1), rfl, fn, fun j hj => hS (j + 1) (by omega), fun j hj => hst (j + 1) (by omega)⟩
    exact (step_price h1 b).trans (Nat.succ_le_succ (ih r'))

def clamp (a b u : V → ℤ) (i : V) := min (max (a i) (b i)) (max (min (a i) (b i)) (u i))
def inside (a b u : V → ℤ) := ∀ i, min (a i) (b i) ≤ u i ∧ u i ≤ max (a i) (b i)

lemma cap_mem (a b u : V → ℤ) : inside a b (clamp a b u) := by
  intro i; unfold clamp; omega

lemma cap_left (a b : V → ℤ) : clamp a b a = a := by funext i; unfold clamp; omega
lemma cap_right (a b : V → ℤ) : clamp a b b = b := by funext i; unfold clamp; omega

lemma cap_step (a b : V → ℤ) {x y : V → ℤ} (s : step x y) :
    clamp a b x = clamp a b y ∨ step (clamp a b x) (clamp a b y) := by
  obtain ⟨i, one, other⟩ := s
  have rest (j) (hj : j ≠ i) : clamp a b x j = clamp a b y j := by simp [clamp, other j hj]
  by_cases e : clamp a b x i = clamp a b y i
  · left; funext j; by_cases h : j = i <;> simp_all
  · right
    refine ⟨i, ?_, rest⟩
    unfold clamp at e ⊢
    omega

lemma cap_chain {S : (V → ℤ) → Prop} (a b : V → ℤ) (closed : ∀ u, S u → S (clamp a b u))
    {x y : V → ℤ} {n : Nat} (r : ValidChain S x y n) :
    ∃ m, ValidChain (fun v => S v ∧ inside a b v) (clamp a b x) (clamp a b y) m := by
  induction n generalizing x with
  | zero =>
    obtain ⟨f, f0, fn, hS, _⟩ := r
    have hxy : x = y := f0.symm.trans fn
    subst hxy
    exact ⟨0, chain_nil ⟨closed x (f0 ▸ hS 0 le_rfl), cap_mem a b x⟩⟩
  | succ n ih =>
    obtain ⟨f, f0, fn, hS, hst⟩ := r
    have hx : S x := f0 ▸ hS 0 (Nat.zero_le _)
    have r' : ValidChain S (f 1) y n :=
      ⟨fun j => f (j + 1), rfl, fn, fun j hj => hS (j + 1) (by omega), fun j hj => hst (j + 1) (by omega)⟩
    obtain ⟨m, tail⟩ := ih r'
    have st1 : step x (f 1) := by simpa [f0] using hst 0 (Nat.zero_lt_succ n)
    rcases cap_step a b st1 with e | s
    · rw [e]; exact ⟨m, tail⟩
    · exact ⟨m + 1, chain_cons ⟨closed x hx, cap_mem a b x⟩ s tail⟩

lemma towards {a b c : V → ℤ} (s : step a c) (box : inside a b c) :
    distance c b + 1 = distance a b := by
  obtain ⟨i, jump, rest⟩ := s
  unfold distance
  rw [← Finset.sum_erase_add _ _ (mem_univ i),
      ← Finset.sum_erase_add _ (fun v => (a v - b v).natAbs) (mem_univ i)]
  have e := Finset.sum_congr (s₁ := univ.erase i) rfl (fun v hv =>
    congrArg (fun j : ℤ => (j - b v).natAbs) (rest v (ne_of_mem_erase hv)))
  rw [e]
  have z := box i
  omega

theorem shorten {S : (V → ℤ) → Prop}
    (closed : ∀ a b u, S a → S b → S u → S (clamp a b u)) {a b : V → ℤ} {n : Nat}
    (r : ValidChain S a b n) : ValidChain S a b (distance a b) := by
  generalize eq : distance a b = d
  induction d using Nat.strong_induction_on generalizing a n with
  | ind d ih =>
    obtain ⟨m, f, hf0, hfm, hS, hst⟩ := cap_chain a b (fun u hu => closed a b u (chain_first r) (chain_last r) hu) r
    rw [cap_left] at hf0
    rw [cap_right] at hfm
    cases m with
    | zero =>
      have hab : a = b := hf0.symm.trans hfm
      subst hab
      have hbS : S a := hf0 ▸ (hS 0 le_rfl).1
      simpa [← eq, distance] using chain_nil hbS
    | succ m =>
      have haS : S a := hf0 ▸ (hS 0 (Nat.zero_le _)).1
      have st1 : step a (f 1) := by simpa [hf0] using hst 0 (Nat.zero_lt_succ m)
      have len := towards st1 (hS 1 (by omega)).2
      have tail : ValidChain S (f 1) b m :=
        ⟨fun j => f (j + 1), rfl, hfm, fun j hj => (hS (j + 1) (by omega)).1, fun j hj => hst (j + 1) (by omega)⟩
      have body := ih _ (by omega) tail rfl
      rw [← eq, ← len]
      exact chain_cons haS st1 body

end Lattice

namespace Colors
open Lattice
variable {V : Type} [Fintype V] [DecidableEq V]

def tone (a : ℤ) := Fin.ofNat 3 ((a % 3).toNat)
def paint (c : Fin 3) (x : ℤ) := tone ((c.val : ℤ) + 2 * x)
def toll (c d : Fin 3) : ℤ := if ((c.val : ℤ) + 1) % 3 = d.val then 0 else 1
def allowed (E : V → V → Prop) (F : V → Fin 3) (x : V → ℤ) :=
  ∀ v w, E v w → x w ≤ x v + toll (F v) (F w)
def proper (E : V → V → Prop) (F : V → Fin 3) := ∀ v w, E v w → F v ≠ F w

lemma tone_eq {x y : ℤ} : tone x = tone y ↔ x % 3 = y % 3 := by
  rw [Fin.ext_iff]; simp only [tone, Fin.val_ofNat]; omega

lemma raw (c : Fin 3) (x : ℤ) : (paint c x).val = (((c.val : ℤ) + 2 * x) % 3).toNat := by
  have z : (((c.val : ℤ) + 2 * x) % 3).toNat < 3 := by omega
  exact Nat.mod_eq_of_lt z

lemma paint_zero (c : Fin 3) : paint c 0 = c := by
  apply Fin.ext; rw [raw]; have h := c.isLt; omega

lemma paint_tone (H x : ℤ) : paint (tone H) x = tone (H + 2 * x) := by
  apply tone_eq.mpr
  have h : ((tone H).val : ℤ) = H % 3 := by simp only [tone, Fin.val_ofNat]; omega
  omega

lemma different (c : Fin 3) {a b : ℤ} (s : (a - b).natAbs = 1) : paint c a ≠ paint c b := by
  intro h
  have eq := tone_eq.mp h
  change ((c.val : ℤ) + 2 * a) % 3 = ((c.val : ℤ) + 2 * b) % 3 at eq
  omega

lemma new_value (c d : Fin 3) (a : ℤ) (h : paint c a ≠ d) :
    ∃ b, (a - b).natAbs = 1 ∧ paint c b = d := by
  have dr := d.isLt
  have ne : (paint c a).val ≠ d.val := fun e => h (Fin.ext e)
  rw [raw] at ne
  by_cases e : paint c (a + 1) = d
  · exact ⟨a + 1, by omega, e⟩
  · have neg : (paint c (a + 1)).val ≠ d.val := fun v => e (Fin.ext v)
    rw [raw] at neg
    refine ⟨a - 1, by omega, Fin.ext ?_⟩
    rw [raw]
    omega

lemma pair_bounds {c d : Fin 3} (ne : c ≠ d) {x y : ℤ}
    (a : y ≤ x + toll c d) (b : x ≤ y + toll d c) :
    paint c x ≠ paint d y := by
  have hc := c.isLt
  have hd := d.isLt
  have neq : c.val ≠ d.val := fun h => ne (Fin.ext h)
  intro eq
  have z := tone_eq.mp eq
  change ((c.val : ℤ) + 2 * x) % 3 = ((d.val : ℤ) + 2 * y) % 3 at z
  have cc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
  have dd : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by omega
  rcases cc with e | e | e <;> rcases dd with f | f | f <;>
    first | exact (neq (e.trans f.symm)).elim | (norm_num [toll, e, f] at a b z; omega)

lemma maintain {c d : Fin 3} (ne : c ≠ d) {a b x y : ℤ}
    (ab : b ≤ a + toll c d) (ba : a ≤ b + toll d c)
    (jump : (a = x ∧ (b - y).natAbs ≤ 1) ∨ (b = y ∧ (a - x).natAbs ≤ 1))
    (legal : paint c x ≠ paint d y) : y ≤ x + toll c d := by
  have hc := c.isLt
  have hd := d.isLt
  have neq : c.val ≠ d.val := fun h => ne (Fin.ext h)
  have z : ((c.val : ℤ) + 2 * x) % 3 ≠ ((d.val : ℤ) + 2 * y) % 3 := fun e => legal (tone_eq.mpr e)
  rw [ne_eq, Int.emod_eq_emod_iff_emod_sub_eq_zero] at z
  by_contra no
  have off : y = x + toll c d + 1 := by omega
  have calcDiff : ((c.val : ℤ) + 2 * x) - ((d.val : ℤ) + 2 * y) =
      (c.val : ℤ) - d.val - 2 * (toll c d + 1) := by omega
  rw [calcDiff] at z
  have cc : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
  have dd : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 := by omega
  rcases cc with e | e | e <;> rcases dd with f | f | f <;>
    first | exact (neq (e.trans f.symm)).elim | norm_num [toll, e, f] at z

lemma zero_allowed (E : V → V → Prop) (F : V → Fin 3) : allowed E F (fun _ => 0) := by
  intro v w _
  change (0 : ℤ) ≤ 0 + toll (F v) (F w)
  unfold toll
  split <;> omega

lemma allowed_clamp (E : V → V → Prop) (F : V → Fin 3) (a b x : V → ℤ)
    (ha : allowed E F a) (hb : allowed E F b) (hx : allowed E F x) :
    allowed E F (clamp a b x) := by
  intro v w vw
  have a' := ha v w vw
  have b' := hb v w vw
  have x' := hx v w vw
  unfold clamp
  omega

lemma colors_ok {E : V → V → Prop} (sym : ∀ v w, E v w → E w v) {F : V → Fin 3}
    (init : proper E F) {x : V → ℤ} (hx : allowed E F x) :
    proper E (fun v => paint (F v) (x v)) := by
  intro v w vw
  exact pair_bounds (init v w vw) (hx v w vw) (hx w v (sym v w vw))

theorem lift {E : V → V → Prop} (sym : ∀ v w, E v w → E w v) (F : V → Fin 3)
    (f : Nat → V → Fin 3) (t : Nat) (start : f 0 = F)
    (good : ∀ j ≤ t, proper E (f j))
    (move : ∀ j < t, ∃ i, f j i ≠ f (j + 1) i ∧ ∀ w, w ≠ i → f j w = f (j + 1) w) :
    ∃ x, ValidChain (allowed E F) (fun _ => 0) x t ∧ ∀ v, paint (F v) (x v) = f t v := by
  induction t with
  | zero =>
    exact ⟨_, chain_nil (zero_allowed _ _), fun v => (paint_zero _).trans (congrFun start v).symm⟩
  | succ t ih =>
    obtain ⟨x, path, col⟩ := ih (fun j hj => good j (by omega)) (fun j hj => move j (by omega))
    obtain ⟨i, nei, other⟩ := move t (by omega)
    obtain ⟨b, jump, c⟩ := new_value (F i) (f (t + 1) i) (x i) (by rwa [col])
    let y := Function.update x i b
    have yi : y i = b := Function.update_self ..
    have same (v) (h : v ≠ i) : y v = x v := Function.update_of_ne h ..
    have endcol (v) : paint (F v) (y v) = f (t + 1) v := by
      by_cases zv : v = i
      · subst v; rwa [yi]
      · rw [same _ zv, col, other _ zv]
    have old := chain_last path
    have init : proper E F := start ▸ good 0 (by omega)
    have legal : allowed E F y := by
      intro v w vw
      apply maintain (init _ _ vw) (old _ _ vw) (old _ _ (sym _ _ vw)) _ (by
        rw [endcol, endcol]; exact good _ (by omega) _ _ vw)
      by_cases vi : v = i
      · subst v
        have wi : w ≠ i := fun eq => init _ _ vw (by rw [eq])
        exact Or.inr ⟨(same _ wi).symm, by rw [yi]; omega⟩
      · refine Or.inl ⟨(same _ vi).symm, ?_⟩
        by_cases wi : w = i
        · subst w; rw [yi]; omega
        · simp [same _ wi]
    have st : step x y := ⟨i, by rwa [yi], fun w hw => (same w hw).symm⟩
    exact ⟨y, chain_join path (chain_cons old st (chain_nil legal)), endcol⟩

end Colors

namespace Host
open Clamp Terminal Finset

abbrev P (k : Nat) := Fin (k + 1)
def heights {V : Type} {k : Nat} (H : V → ℤ) (p : P k → V) (d : P k → ℤ) (i : P k) := H (p i) + 2 * d i
noncomputable def extend {V : Type} {k : Nat} (G : SimpleGraph V) (H : V → ℤ) (p : P k → V)
    (d : P k → ℤ) (v : V) := (clip G p (heights H p d) H v - H v) / 2
noncomputable def bank {V : Type} {k : Nat} (G : SimpleGraph V) (p : P k → V) (H : V → ℤ)
    (up : Bool) (i : P k) (v : V) :=
  slack G p (if up then H else (fun v => -H v)) i v
noncomputable def price {V : Type} {k : Nat} (G : SimpleGraph V) (H : V → ℤ) (p : P k → V)
    (d : P k → ℤ) (up : Bool) (v : V) := univ.sup (fun i =>
      ((if up then d i else -d i) - (bank G p H up i v : ℤ)).toNat)

lemma neg_unit {V : Type} {G : SimpleGraph V} {H : V → ℤ} (h : unit G H) :
    unit G (fun v => -H v) := by
  intro v w e
  simpa only [neg_sub_neg, abs_sub_comm] using h w v e.symm

lemma value {V : Type} {k : Nat} (G : SimpleGraph V) (conn : G.Connected) (H : V → ℤ) (h : unit G H)
    (p : P k → V) (d : P k → ℤ) :
    (fun v => H v + 2 * extend G H p d v) = clip G p (heights H p d) H := by
  have par := (clip_unit conn p h h (heights H p d) (by intro i; unfold heights; omega) (fun _ => rfl)).2
  funext v
  have q := par v
  unfold extend
  omega

lemma ext_unit {V : Type} {k : Nat} (G : SimpleGraph V) (conn : G.Connected) (H : V → ℤ) (h : unit G H)
    (p : P k → V) (d : P k → ℤ) : unit G (fun v => H v + 2 * extend G H p d v) := by
  rw [value G conn H h]
  exact (clip_unit conn p h h _ (by intro i; unfold heights; omega) (fun _ => rfl)).1

lemma ext_at_port {V : Type} {k : Nat} (G : SimpleGraph V) (conn : G.Connected) (H : V → ℤ)
    (p : P k → V) (d : P k → ℤ) (fit : fits G p (heights H p d)) (i : P k) :
    extend G H p d (p i) = d i := by
  unfold extend
  rw [at_port G conn p _ fit]
  unfold heights; omega

lemma start {V : Type} {k : Nat} (G : SimpleGraph V) (conn : G.Connected) (H : V → ℤ) (h : unit G H)
    (p : P k → V) (v : V) : extend G H p (fun _ => 0) v = 0 := by
  have a := inside conn h p v
  have eq : heights H p (fun _ => 0) = H ∘ p := by funext i; simp [heights]
  unfold extend clip
  rw [eq]
  omega

lemma mono {V : Type} {k : Nat} (G : SimpleGraph V) (H : V → ℤ) (p : P k → V)
    (d e : P k → ℤ) (le : d ≤ e) : extend G H p d ≤ extend G H p e := by
  intro v
  have z (i : P k) : heights H p d i ≤ heights H p e i := by
    have h : d i ≤ e i := le i
    unfold heights
    omega
  have l : lo G p (heights H p d) v ≤ lo G p (heights H p e) v := by
    apply sup'_le
    intro i _
    exact (sub_le_sub_right (z i) _).trans (low_le ..)
  have u : hi G p (heights H p d) v ≤ hi G p (heights H p e) v := by
    apply le_inf'
    intro i _
    exact (le_high G p _ v i).trans (add_le_add_left (z i) _)
  change (min (hi G p (heights H p d) v) (max (lo G p (heights H p d) v) (H v)) - H v) / 2 ≤
    (min (hi G p (heights H p e) v) (max (lo G p (heights H p e) v) (H v)) - H v) / 2
  omega

lemma triangles {V : Type} {k : Nat} (G : SimpleGraph V) (conn : G.Connected) (H : V → ℤ) (h : unit G H)
    (p : P k → V) (i j : P k) (v : V) :
    slack G p H i v ≤ slack G p H i (p j) + slack G p H j v := by
  have a := twice_slack G p H conn h i v
  have b := twice_slack G p H conn h i (p j)
  have c := twice_slack G p H conn h j v
  have t : G.dist (p i) v ≤ G.dist (p i) (p j) + G.dist (p j) v := conn.dist_triangle
  omega

lemma fit_iff {V : Type} {k : Nat} (G : SimpleGraph V) (conn : G.Connected) (H : V → ℤ) (h : unit G H)
    (p : P k → V) (d : P k → ℤ) :
    fits G p (heights H p d) ↔ ∀ i j, d i - d j ≤ (slack G p H i (p j) : ℤ) := by
  constructor
  · intro fit i j
    have z := (abs_le.mp (fit i j)).2
    have a := twice_slack G p H conn h i (p j)
    unfold heights at z
    omega
  · intro fit i j
    have a := twice_slack G p H conn h i (p j)
    have b := twice_slack G p H conn h j (p i)
    rw [show G.dist (p j) (p i) = G.dist (p i) (p j) from G.dist_comm] at b
    have l := fit i j
    have r := fit j i
    unfold heights
    rw [abs_le]
    omega

lemma ext_cost {V : Type} {k : Nat} (G : SimpleGraph V) (conn : G.Connected) (H : V → ℤ)
    (h : unit G H) (p : P k → V) (d : P k → ℤ) (fit : fits G p (heights H p d)) (v : V) :
    (extend G H p d v).natAbs = price G H p d true v + price G H p d false v := by
  let Z := heights H p d
  let l := lo G p Z v
  let u := hi G p Z v
  have ordered : l ≤ u := intervals G conn p Z fit v
  have e : extend G H p d v = (min u (max l (H v)) - H v) / 2 := rfl
  have up (i : P k) := twice_slack G p H conn h i v
  have dn (i : P k) := twice_slack G p (fun v => -H v) conn (neg_unit h) i v
  have qp : price G H p d true v = ((l - H v) / 2).toNat := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      have a := up i
      have b : H (p i) + 2 * d i - G.dist (p i) v ≤ l := low_le G p Z v i
      change (d i - (slack G p H i v : ℤ)).toNat ≤ _
      omega
    · obtain ⟨i, _, eq⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty (fun i => Z i - (G.dist (p i) v : ℤ))
      have b : l = H (p i) + 2 * d i - G.dist (p i) v := eq
      have a := up i
      apply le_trans _ (Finset.le_sup (f := fun i => (d i - (slack G p H i v : ℤ)).toNat) (mem_univ i))
      omega
  have qn : price G H p d false v = ((H v - u) / 2).toNat := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      have a := dn i
      have b : u ≤ H (p i) + 2 * d i + G.dist (p i) v := le_high G p Z v i
      change (-d i - (slack G p (fun v => -H v) i v : ℤ)).toNat ≤ _
      omega
    · obtain ⟨i, _, eq⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty (fun i => Z i + (G.dist (p i) v : ℤ))
      have b : u = H (p i) + 2 * d i + G.dist (p i) v := eq
      have a := dn i
      apply le_trans _ (Finset.le_sup (f := fun i => (-d i - (slack G p (fun v => -H v) i v : ℤ)).toNat) (mem_univ i))
      omega
  rw [qp, qn, e]
  have even : (u - H v) % 2 = 0 := by
    obtain ⟨i, _, eq⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty (fun i => Z i + (G.dist (p i) v : ℤ))
    have b : u = H (p i) + 2 * d i + G.dist (p i) v := eq
    have a := dn i
    omega
  omega

lemma least {V : Type} {k : Nat} (G : SimpleGraph V) (conn : G.Connected) (H : V → ℤ) (p : P k → V)
    (x : V → ℤ) (good : unit G (fun v => H v + 2 * x v)) (v : V) :
    (extend G H p (x ∘ p) v).natAbs ≤ (x v).natAbs := by
  have eq : heights H p (x ∘ p) = (fun v => H v + 2 * x v) ∘ p := rfl
  have ib := inside conn good p v
  rw [← eq] at ib
  unfold extend clip
  omega

end Host

namespace Compare
open Host Terminal Clamp Finset

def matched {V W : Type} {k : Nat} (A : Host.P k → V → Nat) (D : Host.P k → W → Nat) :=
  ∃ e : V ≃ W, ∀ v i, A i v = D i (e v)

lemma match_symm {V W : Type} {k : Nat} {A : Host.P k → V → Nat} {D : Host.P k → W → Nat}
    (h : matched A D) : matched D A := by
  obtain ⟨e, eq⟩ := h
  exact ⟨e.symm, fun v i => by simpa using (eq (e.symm v) i).symm⟩

lemma slack_self {V : Type} {k : Nat} (G : SimpleGraph V) (H : V → ℤ) (p : Host.P k → V) (i : Host.P k) :
    slack G p H i (p i) = 0 := by simp [slack]

lemma port_le {V W : Type} {k : Nat} {A : Host.P k → V → Nat} {D : Host.P k → W → Nat}
    (p : Host.P k → V) (q : Host.P k → W) (mch : matched A D)
    (self : ∀ j, A j (p j) = 0) (tri : ∀ i j v, D i v ≤ D i (q j) + D j v) (i j : Host.P k) :
    A i (p j) ≤ D i (q j) := by
  obtain ⟨e, he⟩ := mch
  have a := tri i j (e (p j))
  rw [← he, ← he, self, Nat.add_zero] at a
  exact a

lemma port_eq {V W : Type} {k : Nat} (G : SimpleGraph V) (J : SimpleGraph W) (H : V → ℤ) (K : W → ℤ)
    (p : Host.P k → V) (q : Host.P k → W)
    (cg : G.Connected) (cj : J.Connected) (hu : unit G H) (ku : unit J K)
    (eq : matched (slack G p H) (slack J q K)) (i j : Host.P k) :
    slack G p H i (p j) = slack J q K i (q j) :=
  Nat.le_antisymm (port_le p q eq (slack_self G H p) (triangles J cj K ku q) i j)
    (port_le q p (match_symm eq) (slack_self J K q) (triangles G cg H hu p) i j)

lemma transport_fit {V W : Type} {k : Nat} (G : SimpleGraph V) (J : SimpleGraph W) (H : V → ℤ) (K : W → ℤ)
    (p : Host.P k → V) (q : Host.P k → W)
    (cg : G.Connected) (cj : J.Connected) (hu : unit G H) (ku : unit J K)
    (eq : matched (slack G p H) (slack J q K)) (d : Host.P k → ℤ) :
    fits G p (heights H p d) ↔ fits J q (heights K q d) := by
  rw [fit_iff G cg H hu, fit_iff J cj K ku]
  simp only [port_eq G J H K p q cg cj hu ku eq]

lemma equal_price {V W : Type} [Fintype V] [Fintype W] {k : Nat}
    (G : SimpleGraph V) (J : SimpleGraph W) (H : V → ℤ) (K : W → ℤ)
    (p : Host.P k → V) (q : Host.P k → W) (d : Host.P k → ℤ) (up : Bool)
    (eq : matched (bank G p H up) (bank J q K up)) :
    (∑ v, price G H p d up v) = ∑ v, price J K q d up v := by
  obtain ⟨e, he⟩ := eq
  apply Fintype.sum_equiv e
  intro v
  simp only [price, ← he]

lemma equal_cost {V W : Type} [Fintype V] [Fintype W] {k : Nat}
    (G : SimpleGraph V) (J : SimpleGraph W) (H : V → ℤ) (K : W → ℤ)
    (p : Host.P k → V) (q : Host.P k → W)
    (cg : G.Connected) (cj : J.Connected) (hu : unit G H) (ku : unit J K)
    (eq : ∀ up, matched (bank G p H up) (bank J q K up)) (d : Host.P k → ℤ)
    (fit : fits G p (heights H p d)) :
    (∑ v, (extend G H p d v).natAbs) = ∑ v, (extend J K q d v).natAbs := by
  have f := (transport_fit G J H K p q cg cj hu ku (eq true) d).mp fit
  simp only [ext_cost G cg H hu p d fit, ext_cost J cj K ku q d f, Finset.sum_add_distrib,
    equal_price G J H K p q d true (eq true), equal_price G J H K p q d false (eq false)]

end Compare

namespace Glue
open Lattice Colors Clamp Host Finset

abbrev V (U : Type) (m : Nat) := Sum U (Fin m)
abbrev T (k m : Nat) := Sum (Host.P k) (Fin m)
def plug {U : Type} {k m : Nat} (p : Host.P k → U) : T k m → V U m := Sum.elim (fun i => .inl (p i)) Sum.inr
def base {U : Type} {k m : Nat} (H : U → ℤ) (start : T k m → Fin 3) : V U m → Fin 3 :=
  Sum.elim (fun v => Colors.tone (H v)) (fun v => start (.inr v))
def edge {U : Type} {k m : Nat} (G : SimpleGraph U) (p : Host.P k → U) (E : SimpleGraph (T k m)) (a b : V U m) :=
  (∃ v z, G.Adj v z ∧ a = .inl v ∧ b = .inl z) ∨ ∃ i j, E.Adj i j ∧ a = plug p i ∧ b = plug p j
def Test {U : Type} {k m : Nat} (G : SimpleGraph U) (H : U → ℤ) (p : Host.P k → U)
    (E : SimpleGraph (T k m)) (start goal : T k m → Fin 3) (B : Nat) :=
  ∃ t ≤ B, ∃ f : Nat → V U m → Fin 3,
    (∀ v, f 0 (.inl v) = Colors.tone (H v)) ∧
    (∀ i, f 0 (plug p i) = start i ∧ f t (plug p i) = goal i) ∧
    (∀ j ≤ t, (∀ v z, G.Adj v z → f j (.inl v) ≠ f j (.inl z)) ∧
      ∀ i l, E.Adj i l → f j (plug p i) ≠ f j (plug p l)) ∧
    ∀ j < t, ∃ v, f j v ≠ f (j + 1) v ∧ ∀ z, z ≠ v → f j z = f (j + 1) z

lemma symmetric {U : Type} {k m : Nat} (G : SimpleGraph U) (p : Host.P k → U) (E : SimpleGraph (T k m)) :
    ∀ a b, edge G p E a b → edge G p E b a := by
  rintro _ _ (⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
  · exact Or.inl ⟨_, _, h.symm, rfl, rfl⟩
  · exact Or.inr ⟨_, _, h.symm, rfl, rfl⟩

lemma visible_base {U : Type} {k m : Nat} {p : Host.P k → U} {H : U → ℤ} {s : T k m → Fin 3}
    (hs : ∀ i, Colors.tone (H (p i)) = s (.inl i)) (i : T k m) : base H s (plug p i) = s i := by
  cases i with
  | inl i => exact hs i
  | inr => rfl

lemma toll_height {a b : ℤ} (edge : |a - b| = 1) :
    2 * toll (Colors.tone a) (Colors.tone b) = 1 + a - b := by
  have va : ((Colors.tone a).val : ℤ) = a % 3 := by simp only [Colors.tone, Fin.val_ofNat]; omega
  have vb : ((Colors.tone b).val : ℤ) = b % 3 := by simp only [Colors.tone, Fin.val_ofNat]; omega
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at edge
  unfold toll
  rw [va, vb]
  split <;> omega

lemma allowed_iff {U : Type} {k m : Nat} (G : SimpleGraph U) (H : U → ℤ) (p : Host.P k → U)
    (E : SimpleGraph (T k m)) (s : T k m → Fin 3) (hu : unit G H)
    (hs : ∀ i, Colors.tone (H (p i)) = s (.inl i)) (x : V U m → ℤ) :
    allowed (edge G p E) (base H s) x ↔
      unit G (fun v => H v + 2 * x (.inl v)) ∧ allowed E.Adj s (x ∘ plug p) := by
  constructor
  · intro hx
    constructor
    · intro v w e
      have a := hx _ _ (Or.inl ⟨v, w, e, rfl, rfl⟩)
      have b := hx _ _ (Or.inl ⟨w, v, e.symm, rfl, rfl⟩)
      change x (.inl w) ≤ x (.inl v) + toll (Colors.tone (H v)) (Colors.tone (H w)) at a
      change x (.inl v) ≤ x (.inl w) + toll (Colors.tone (H w)) (Colors.tone (H v)) at b
      have ta := toll_height (hu v w e)
      have tb := toll_height (hu w v e.symm)
      have diff := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (hu v w e)
      dsimp only
      apply (abs_eq (by decide : (0 : ℤ) ≤ 1)).mpr
      omega
    · intro i j e
      simpa only [Function.comp_apply, visible_base hs] using hx _ _ (Or.inr ⟨i, j, e, rfl, rfl⟩)
  · rintro ⟨host, ex⟩ _ _ (⟨v, w, e, rfl, rfl⟩ | ⟨i, j, e, rfl, rfl⟩)
    · change x (.inl w) ≤ x (.inl v) + toll (Colors.tone (H v)) (Colors.tone (H w))
      have a := toll_height (hu v w e)
      have b := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (host v w e)
      dsimp only at b
      omega
    · simpa only [visible_base hs, Function.comp_apply] using ex i j e

theorem host_up {U : Type} [Fintype U] [DecidableEq U] {m : Nat}
    (G : SimpleGraph U) (H a b : U → ℤ) (ext : Fin m → ℤ)
    (S : (V U m → ℤ) → Prop) (ha : Raise.tight G H a) (hb : Raise.tight G H b)
    (ab : a ≤ b) (safe : ∀ z, a ≤ z → z ≤ b → Raise.tight G H z → S (Sum.elim z ext)) :
    ∃ t, ValidChain S (Sum.elim a ext) (Sum.elim b ext) t := by
  generalize eq : Raise.remaining a b = N
  induction N using Nat.strong_induction_on generalizing a with
  | ind N ih =>
    by_cases same : a = b
    · subst a
      exact ⟨0, chain_nil (safe _ le_rfl le_rfl hb)⟩
    obtain ⟨i, less, upper, next⟩ := Raise.choose_raise G H a b ha hb ab same
    have cnt := Raise.amount a b i less
    have inc : a ≤ Raise.bump a i := by
      intro j
      change a j ≤ a j + (if j = i then 1 else 0)
      split <;> omega
    obtain ⟨t, tail⟩ := ih _ (by omega) _ next upper (fun z l u ok => safe z (inc.trans l) u ok) rfl
    refine ⟨t + 1, chain_cons (safe _ le_rfl ab ha) ⟨.inl i, ?_, ?_⟩ tail⟩
    · change (a i - Raise.bump a i i).natAbs = 1
      simp [Raise.bump]
    · intro j ne
      cases j with
      | inl v =>
        have neq : v ≠ i := fun e => ne (congrArg Sum.inl e)
        simp [Raise.bump, neq]
      | inr => rfl

theorem bridge {U : Type} [Fintype U] [DecidableEq U] {k m : Nat}
    (G : SimpleGraph U) (H : U → ℤ) (p : Host.P k → U)
    (E : SimpleGraph (T k m)) (s : T k m → Fin 3) (hu : unit G H)
    (hs : ∀ i, Colors.tone (H (p i)) = s (.inl i)) (a b : U → ℤ) (ext : Fin m → ℤ)
    (ga : allowed (edge G p E) (base H s) (Sum.elim a ext))
    (gb : allowed (edge G p E) (base H s) (Sum.elim b ext))
    (inc : a ≤ b) (i : Host.P k) (same : ∀ j, j ≠ i → a (p j) = b (p j))
    (small : b (p i) ≤ a (p i) + 1) :
    ∃ t, ValidChain (allowed (edge G p E) (base H s)) (Sum.elim a ext) (Sum.elim b ext) t := by
  obtain ⟨ta, ea⟩ := (allowed_iff G H p E s hu hs _).mp ga
  obtain ⟨tb, eb⟩ := (allowed_iff G H p E s hu hs _).mp gb
  apply host_up G H a b ext _ ta tb inc
  intro z lo hi ok
  apply (allowed_iff G H p E s hu hs _).mpr
  refine ⟨ok, ?_⟩
  have mid : z (p i) = a (p i) ∨ z (p i) = b (p i) := by
    have l : a (p i) ≤ z (p i) := lo (p i)
    have u : z (p i) ≤ b (p i) := hi (p i)
    omega
  have rest (j : Host.P k) (ne : j ≠ i) : z (p j) = a (p j) := by
    have l := lo (p j); have u := hi (p j); rw [← same j ne] at u; exact le_antisymm u l
  rcases mid with left | right
  · have eq : (Sum.elim z ext) ∘ plug p = (Sum.elim a ext) ∘ plug p := by
      funext j; cases j with
      | inl j => by_cases e : j = i; exact e ▸ left; exact rest j e
      | inr => rfl
    rwa [eq]
  · have eq : (Sum.elim z ext) ∘ plug p = (Sum.elim b ext) ∘ plug p := by
      funext j; cases j with
      | inl j => by_cases e : j = i; exact e ▸ right; exact (rest j e).trans (same j e)
      | inr => rfl
    rwa [eq]

end Glue

namespace Transfer
open Lattice Colors Host Clamp Glue Compare

def ports {U : Type} {k r : Nat} (p : Host.P k → U) (x : Glue.V U r → ℤ) (i : Host.P k) := x (.inl (p i))
noncomputable def liftTo {U W : Type} {k r : Nat} (J : SimpleGraph W) (K : W → ℤ) (p : Host.P k → U)
    (q : Host.P k → W) (x : Glue.V U r → ℤ) : Glue.V W r → ℤ :=
  Sum.elim (extend J K q (ports p x)) (fun v => x (.inr v))

lemma fit_at {U : Type} {k r : Nat} (G : SimpleGraph U) (H : U → ℤ) (p : Host.P k → U)
    (cg : G.Connected) (x : Glue.V U r → ℤ) (ok : unit G (fun v => H v + 2 * x (.inl v))) :
    fits G p (heights H p (ports p x)) :=
  fun i j => (dist_info cg ok (p i) (p j)).1

lemma visible {U W : Type} {k r : Nat} (J : SimpleGraph W) (K : W → ℤ) (p : Host.P k → U) (q : Host.P k → W)
    (cj : J.Connected) (x : Glue.V U r → ℤ) (fit : fits J q (heights K q (ports p x))) :
    liftTo J K p q x ∘ plug q = x ∘ plug p := by
  funext i
  cases i with
  | inl i => exact ext_at_port J cj K q _ fit i
  | inr => rfl

lemma step_map {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] {k r : Nat}
    (J : SimpleGraph W) (K : W → ℤ) (p : Host.P k → U) (q : Host.P k → W)
    (cj : J.Connected) (ku : unit J K) (inj : Function.Injective p) (E : SimpleGraph (Glue.T k r))
    (s : Glue.T k r → Fin 3) (hs : ∀ i, Colors.tone (K (q i)) = s (.inl i))
    (x y : Glue.V U r → ℤ) (st : step x y)
    (fx : fits J q (heights K q (ports p x))) (fy : fits J q (heights K q (ports p y)))
    (ax : allowed (edge J q E) (base K s) (liftTo J K p q x))
    (ay : allowed (edge J q E) (base K s) (liftTo J K p q y)) :
    ∃ t, ValidChain (allowed (edge J q E) (base K s)) (liftTo J K p q x) (liftTo J K p q y) t := by
  obtain ⟨v, one, rest⟩ := st
  cases v with
  | inr v =>
    have eq : ports p x = ports p y := by funext i; exact rest (.inl (p i)) (by simp)
    refine ⟨1, chain_cons ax ⟨.inr v, one, ?_⟩ (chain_nil ay)⟩
    intro j ne
    cases j with
    | inl w => simp [liftTo, eq]
    | inr w => exact rest _ fun e => ne (congrArg Sum.inr (Sum.inr.inj e))
  | inl v =>
    have ext : (fun j : Fin r => y (.inr j)) = (fun j => x (.inr j)) := by
      funext j; exact (rest _ (by simp)).symm
    by_cases recorded : ∃ i, p i = v
    · obtain ⟨i, rfl⟩ := recorded
      have others (j : Host.P k) (ne : j ≠ i) : ports p x j = ports p y j :=
        rest _ (fun eq => ne (inj (Sum.inl.inj eq)))
      let a := extend J K q (ports p x)
      let b := extend J K q (ports p y)
      let z := fun j : Fin r => x (.inr j)
      have va (j) : a (q j) = ports p x j := ext_at_port J cj K q _ fx j
      have vb (j) : b (q j) = ports p y j := ext_at_port J cj K q _ fy j
      have same (j) (ne : j ≠ i) : a (q j) = b (q j) := (va j).trans ((others j ne).trans (vb j).symm)
      change (ports p x i - ports p y i).natAbs = 1 at one
      have ey : liftTo J K p q y = Sum.elim b z := by unfold liftTo; rw [ext]
      rw [ey] at ay ⊢
      change ∃ t, ValidChain _ (Sum.elim a z) (Sum.elim b z) t
      rcases le_total (ports p x i) (ports p y i) with up | down
      · have inc : ports p x ≤ ports p y := by
          intro j; by_cases e : j = i; exact e ▸ up; exact (others j e).le
        apply bridge J K q E s ku hs a b z ax ay (Host.mono J K q _ _ inc) i same
        rw [va, vb]; omega
      · have dec : ports p y ≤ ports p x := by
          intro j; by_cases e : j = i; exact e ▸ down; exact (others j e).ge
        obtain ⟨t, path⟩ := bridge J K q E s ku hs b a z ay ax (Host.mono J K q _ _ dec) i
          (fun j ne => (same j ne).symm) (by rw [va, vb]; omega)
        exact ⟨t, chain_reverse path⟩
    · have eq : ports p x = ports p y := by
        funext i; exact rest _ (fun e => recorded ⟨i, Sum.inl.inj e⟩)
      have e : liftTo J K p q x = liftTo J K p q y := by simp [liftTo, eq, ext]
      rw [← e]
      exact ⟨0, chain_nil ax⟩

theorem simulate {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] {k r : Nat}
    (G : SimpleGraph U) (J : SimpleGraph W) (H : U → ℤ) (K : W → ℤ)
    (p : Host.P k → U) (q : Host.P k → W)
    (cg : G.Connected) (cj : J.Connected) (hu : unit G H) (ku : unit J K) (inj : Function.Injective p)
    (equal : ∀ up, matched (bank G p H up) (bank J q K up))
    (colors : ∀ i, Colors.tone (H (p i)) = Colors.tone (K (q i)))
    (E : SimpleGraph (Glue.T k r)) (s g : Glue.T k r → Fin 3) (B : Nat) :
    Test G H p E s g B → Test J K q E s g B := by
  rintro ⟨t, budget, f, init, sites, good, moves⟩
  have hs (i : Host.P k) : Colors.tone (H (p i)) = s (.inl i) := (init (p i)).symm.trans (sites (.inl i)).1
  have ks (i : Host.P k) : Colors.tone (K (q i)) = s (.inl i) := (colors i).symm.trans (hs i)
  let S := allowed (edge G p E) (base H s)
  let T := allowed (edge J q E) (base K s)
  let L : (Glue.V U r → ℤ) → (Glue.V W r → ℤ) := liftTo J K p q
  have f0 : f 0 = base H s := by
    funext a; cases a with
    | inl v => exact init v
    | inr v => exact (sites (.inr v)).1
  have orig (l : Nat) (hl : l ≤ t) : proper (edge G p E) (f l) := by
    rintro _ _ (⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
    · exact (good l hl).1 _ _ h
    · exact (good l hl).2 _ _ h
  obtain ⟨x, path, col⟩ := Colors.lift (symmetric G p E) (base H s) f t f0 orig moves
  have xfit (z : Glue.V U r → ℤ) (hz : S z) : fits G p (heights H p (ports p z)) :=
    fit_at G H p cg z ((allowed_iff G H p E s hu hs z).mp hz).1
  have yfit (z : Glue.V U r → ℤ) (hz : S z) : fits J q (heights K q (ports p z)) :=
    (transport_fit G J H K p q cg cj hu ku (equal true) _).mp (xfit z hz)
  have mapgood (z : Glue.V U r → ℤ) (hz : S z) : T (L z) := by
    apply (allowed_iff J K q E s ku ks _).mpr
    refine ⟨ext_unit J cj K ku q _, ?_⟩
    rw [visible J K p q cj z (yfit z hz)]
    exact ((allowed_iff G H p E s hu hs z).mp hz).2
  have run {a b : Glue.V U r → ℤ} {j : Nat} (u : ValidChain S a b j) : ∃ l, ValidChain T (L a) (L b) l := by
    induction j generalizing a with
    | zero =>
      obtain ⟨ch, c0, cn, hS, _⟩ := u
      have hab : a = b := c0.symm.trans cn
      subst hab
      exact ⟨0, chain_nil (mapgood a (c0 ▸ hS 0 le_rfl))⟩
    | succ j ih =>
      obtain ⟨ch, c0, cn, hS, hst⟩ := u
      have ha : S a := c0 ▸ hS 0 (Nat.zero_le _)
      have u' : ValidChain S (ch 1) b j :=
        ⟨fun m => ch (m + 1), rfl, cn, fun m hm => hS (m + 1) (by omega), fun m hm => hst (m + 1) (by omega)⟩
      obtain ⟨l, v⟩ := ih u'
      have st1 : step a (ch 1) := by simpa [c0] using hst 0 (Nat.zero_lt_succ j)
      obtain ⟨l', w⟩ := step_map J K p q cj ku inj E s ks _ _ st1 (yfit _ ha)
        (yfit _ (chain_first u')) (mapgood _ ha) (mapgood _ (chain_first u'))
      exact ⟨_, chain_join w v⟩
  have z0 : L (fun _ => 0) = fun _ => 0 := by
    funext a; cases a with
    | inl v => exact Host.start J cj K ku q v
    | inr => rfl
  obtain ⟨l, trans⟩ := run path
  rw [z0] at trans
  have short := shorten (S := T) (allowed_clamp _ _) trans
  have cost : distance (fun _ => 0) (L x) ≤ distance (fun _ => 0) x := by
    simp only [distance, zero_sub, Int.natAbs_neg, Fintype.sum_sum_type]
    apply Nat.add_le_add_right
    have eq := equal_cost G J H K p q cg cj hu ku equal (ports p x) (xfit _ (chain_last path))
    change (∑ v, (extend J K q (ports p x) v).natAbs) ≤ _
    rw [← eq]
    apply Finset.sum_le_sum
    intro v _
    exact least G cg H p (fun v => x (.inl v)) ((allowed_iff G H p E s hu hs _).mp (chain_last path)).1 v
  have target0 : proper (edge J q E) (base K s) := by
    rintro _ _ (⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
    · intro eq
      have mod := Colors.tone_eq.mp eq
      have diff := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp (ku i j h)
      omega
    · rw [visible_base ks, visible_base ks, ← (sites i).1, ← (sites j).1]
      exact (good 0 (by omega)).2 _ _ h
  obtain ⟨y, y0, yend, valid, one⟩ := short
  refine ⟨_, cost.trans ((lower path).trans budget), fun j v => paint (base K s v) (y j v), ?_, ?_, ?_, ?_⟩
  · intro v; dsimp only; rw [y0, paint_zero]; rfl
  · intro i
    constructor
    · dsimp only; rw [y0, paint_zero, visible_base ks]
    · dsimp only; rw [yend, visible_base ks]
      have ep := congrFun (visible J K p q cj x (yfit _ (chain_last path))) i
      change L x (plug q i) = x (plug p i) at ep
      rw [ep, ← visible_base hs i, col, (sites i).2]
  · intro j hj
    have ok := colors_ok (symmetric J q E) target0 (valid j hj)
    exact ⟨fun v w vw => ok _ _ (Or.inl ⟨v, w, vw, rfl, rfl⟩),
      fun i l il => ok _ _ (Or.inr ⟨i, l, il, rfl, rfl⟩)⟩
  · intro j hj
    obtain ⟨i, vi, rest⟩ := one j hj
    exact ⟨i, different _ vi, fun w hw => congrArg _ (rest _ hw)⟩

end Transfer

namespace Probe
open Glue Clamp Compare Host Finset

def link {V W : Type} {k : Nat} (p : Host.P k → V) : Host.P k ⊕ W → V ⊕ W :=
  Sum.elim (fun i => .inl (p i)) Sum.inr

def query {V W : Type} {k : Nat} (G : SimpleGraph V) (H : V → ℤ) (p : Host.P k → V)
    (E : SimpleGraph (Host.P k ⊕ W)) (s g : Host.P k ⊕ W → Fin 3) (B : Nat) :=
  ∃ t ≤ B, ∃ f : Nat → V ⊕ W → Fin 3, (∀ v, f 0 (.inl v) = Colors.tone (H v)) ∧
    (∀ i, f 0 (link p i) = s i ∧ f t (link p i) = g i) ∧
    (∀ j ≤ t, (∀ v z, G.Adj v z → f j (.inl v) ≠ f j (.inl z)) ∧
      ∀ i l, E.Adj i l → f j (link p i) ≠ f j (link p l)) ∧
    ∀ j < t, ∃ v, f j v ≠ f (j + 1) v ∧ ∀ z, z ≠ v → f j z = f (j + 1) z

def rename {A W W' : Type} (e : W ≃ W') : A ⊕ W ≃ A ⊕ W' := Equiv.sumCongr (Equiv.refl _) e

lemma link_name {V W W' : Type} {k : Nat} (e : W ≃ W') (p : Host.P k → V) (i : Host.P k ⊕ W) :
    rename e (link p i) = link p (rename e i) := by cases i <;> rfl

lemma change_names {V W U : Type} {k : Nat} (e : W ≃ U) (G : SimpleGraph V) (H : V → ℤ)
    (p : Host.P k → V) (E : SimpleGraph (Host.P k ⊕ W)) (D : SimpleGraph (Host.P k ⊕ U))
    (s g : Host.P k ⊕ W → Fin 3) (s' g' : Host.P k ⊕ U → Fin 3) (B : Nat)
    (edges : ∀ i j, D.Adj (rename e i) (rename e j) → E.Adj i j)
    (init : ∀ i, s' (rename e i) = s i) (fin : ∀ i, g' (rename e i) = g i) :
    query G H p E s g B → query G H p D s' g' B := by
  rintro ⟨t, lim, f, host, sites, ok, mv⟩
  let a : V ⊕ W ≃ V ⊕ U := rename e
  let d : Host.P k ⊕ W ≃ Host.P k ⊕ U := rename e
  have atSite (i : Host.P k ⊕ W) : a.symm (link p (d i)) = link p i := by
    rw [← link_name]; exact a.symm_apply_apply _
  refine ⟨t, lim, fun j v => f j (a.symm v), host, ?_, ?_, ?_⟩
  · intro i; obtain ⟨v, rfl⟩ := d.surjective i
    dsimp only
    rw [atSite, init, fin]; exact sites v
  · intro j hj
    refine ⟨(ok j hj).1, ?_⟩
    intro v w ed; obtain ⟨i, rfl⟩ := d.surjective v; obtain ⟨l, rfl⟩ := d.surjective w
    dsimp only
    rw [atSite, atSite]; exact (ok j hj).2 i l (edges i l ed)
  · intro j hj; obtain ⟨i, diff, same⟩ := mv j hj
    refine ⟨a i, by simpa using diff, ?_⟩
    intro w ne; apply same; exact fun h => ne (a.symm_apply_eq.mp h)

abbrev extra (k M : Nat) := (Host.P k × Fin M) ⊕ Fin 3
abbrev labels (k M : Nat) := Host.P k ⊕ extra k M

def marker {k M : Nat} (i : Host.P k) (j : Fin (M + 1)) : labels k M := PhysicalTest.site id i j
def palette {k M : Nat} (c : Fin 3) : labels k M := PhysicalTest.pal c
def level {k M : Nat} : labels k M → Nat :=
  Sum.elim (fun _ => 0) (Sum.elim (fun ij => ij.2.val + 1) (fun _ => 0))

lemma level_marker {k M : Nat} (i : Host.P k) (j : Fin (M + 1)) : level (marker i j) = j.val := by
  cases j using Fin.cases <;> rfl

lemma disjoint {k M : Nat} (i : Host.P k) (j : Fin (M + 1)) (c : Fin 3) : marker i j ≠ palette c := by
  cases j using Fin.cases <;> simp [marker, palette, PhysicalTest.site, PhysicalTest.pal]

lemma in_host {V : Type} {k M : Nat} (p : Host.P k → V) (i : Host.P k) (j : Fin (M + 1)) :
    link p (marker i j) = PhysicalTest.site p i j := by cases j using Fin.cases <;> rfl

def relation {k : Nat} (F : Host.P k → Fin 3) (M : Nat) (v w : labels k M) :=
  (∃ i, ∃ j : Fin M, v = marker i j.castSucc ∧ w = marker i j.succ) ∨
  (∃ c d, c ≠ d ∧ v = palette c ∧ w = palette d) ∨
  ∃ i c, c ≠ PhysicalTest.tint (F i) M ∧ v = marker i (Fin.last M) ∧ w = palette c

lemma loopless {k M : Nat} (F : Host.P k → Fin 3) (v w : labels k M) (h : relation F M v w) : v ≠ w := by
  rcases h with ⟨i, j, rfl, rfl⟩ | ⟨c, d, ne, rfl, rfl⟩ | ⟨i, c, _, rfl, rfl⟩
  · intro eq; have e := congrArg level eq; rw [level_marker, level_marker] at e; simp at e
  · simpa [palette, PhysicalTest.pal] using ne
  · exact disjoint i (Fin.last M) c

def coloring {k M : Nat} (F : Host.P k → Fin 3) (s : Host.P k → Nat) : labels k M → Fin 3 :=
  let c := fun i (j : Nat) => PhysicalTest.tint (F i) (j + 2 * (s i - j))
  Sum.elim (fun i => c i 0) (Sum.elim (fun ij => c ij.1 (ij.2.val + 1)) id)

lemma at_marker {k M : Nat} (F : Host.P k → Fin 3) (s : Host.P k → Nat) (i : Host.P k) (j : Fin (M + 1)) :
    coloring F s (marker i j) = PhysicalTest.tint (F i) (j.val + 2 * (s i - j.val)) := by
  cases j using Fin.cases <;> rfl

lemma prescribing {V : Type} {k M : Nat} (p : Host.P k → V) (F : Host.P k → Fin 3) (s : Host.P k → Nat)
    (f : PhysicalTest.T V k M → Fin 3) :
    (∀ i, f (link p i) = coloring F s i) ↔ (∀ c, f (PhysicalTest.pal c) = c) ∧
    ∀ i j, f (PhysicalTest.site p i j) = PhysicalTest.tint (F i) (j.val + 2 * (s i - j.val)) := by
  constructor
  · intro h
    refine ⟨fun c => h (palette c), ?_⟩
    intro i j; rw [← in_host p i j, h, at_marker]
  · rintro ⟨palEq, sites⟩ (i | (⟨i, j⟩ | c))
    · exact sites i 0
    · exact sites i j.succ
    · exact palEq c

lemma legal {V : Type} {k M : Nat} (G : SimpleGraph V) (p : Host.P k → V) (F : V → Fin 3)
    (f : PhysicalTest.T V k M → Fin 3) :
    ((∀ v w, G.Adj v w → f (.inl v) ≠ f (.inl w)) ∧
      ∀ i j, (SimpleGraph.fromRel (relation (F ∘ p) M)).Adj i j → f (link p i) ≠ f (link p j)) ↔
      PhysicalTest.Good G p F f := by
  constructor
  · rintro ⟨host, ext⟩
    have directed (i j) (h : relation (F ∘ p) M i j) := ext i j ⟨loopless _ _ _ h, Or.inl h⟩
    refine ⟨host, ?_, ?_, ?_⟩
    · intro i j
      simpa only [in_host] using directed (marker i j.castSucc) (marker i j.succ) (Or.inl ⟨i, j, rfl, rfl⟩)
    · intro c d ne
      exact directed (palette c) (palette d) (Or.inr (Or.inl ⟨c, d, ne, rfl, rfl⟩))
    · intro i c ne
      change f (PhysicalTest.site p i (Fin.last M)) ≠ f (link p (palette c))
      simpa only [in_host] using directed (marker i (Fin.last M)) (palette c)
        (Or.inr (Or.inr ⟨i, c, ne, rfl, rfl⟩))
  · rintro ⟨host, path, palEq, tip⟩
    refine ⟨host, ?_⟩
    have directed (i j) (h : relation (F ∘ p) M i j) : f (link p i) ≠ f (link p j) := by
      rcases h with ⟨i, j, rfl, rfl⟩ | ⟨c, d, ne, rfl, rfl⟩ | ⟨i, c, ne, rfl, rfl⟩
      · rw [in_host, in_host]; exact path i j
      · exact palEq c d ne
      · rw [in_host]; exact tip i c ne
    rintro i j ⟨_, e | e⟩
    · exact directed _ _ e
    · exact (directed _ _ e).symm

lemma experiment {V : Type} {k : Nat} (G : SimpleGraph V) (H : V → ℤ) (p : Host.P k → V)
    (s : Host.P k → Nat) (M B : Nat) :
    let F := fun i => PhysicalTest.tone (H (p i))
    query G H p (SimpleGraph.fromRel (relation F M)) (coloring F (fun _ => 0)) (coloring F s) B ↔
      PhysicalTest.Test M G p (fun v => PhysicalTest.tone (H v)) s B := by
  intro F
  constructor
  · rintro ⟨t, lim, f, init, ends, good, mv⟩
    obtain ⟨pal0, beg⟩ := (prescribing p F (fun _ => 0) (f 0)).mp (fun i => (ends i).1)
    obtain ⟨pal1, fin⟩ := (prescribing p F s (f t)).mp (fun i => (ends i).2)
    exact ⟨t, lim, f, init, fun c => ⟨pal0 c, pal1 c⟩, fun i j => ⟨by simpa using beg i j, fin i j⟩,
      fun j hj => (legal G p _ _).mp (good j hj), mv⟩
  · rintro ⟨t, lim, f, init, palEq, sites, good, mv⟩
    have a := (prescribing p F (fun _ => 0) (f 0)).mpr
      ⟨fun c => (palEq c).1, fun i j => by simpa using (sites i j).1⟩
    have b := (prescribing p F s (f t)).mpr ⟨fun c => (palEq c).2, fun i j => (sites i j).2⟩
    exact ⟨t, lim, f, init, fun i => ⟨a i, b i⟩, fun j hj => (legal G p _ _).mpr (good j hj), mv⟩

end Probe

section GridAndGadget

def gridGraph (side : Nat) : SimpleGraph (Fin side × Fin side) where
  Adj v w := Nat.dist v.1.val w.1.val + Nat.dist v.2.val w.2.val = 1
  symm := ⟨fun v w h => by unfold Nat.dist at h ⊢; omega⟩
  loopless := ⟨fun v h => by unfold Nat.dist at h; omega⟩

lemma walk_dist_le (side : Nat) {u v : Fin side × Fin side} (w : (gridGraph side).Walk u v) :
    Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val ≤ w.length := by
  induction w with
  | nil => simp [Nat.dist]
  | @cons a b c hadj _ ih =>
    have h1 : Nat.dist a.1.val b.1.val + Nat.dist a.2.val b.2.val = 1 := hadj
    unfold Nat.dist at h1 ih ⊢
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma xWalk (side : Nat) (x1 x2 y : Fin side) :
    ∃ w : (gridGraph side).Walk (x1, y) (x2, y), w.length = Nat.dist x1.val x2.val := by
  generalize hd : Nat.dist x1.val x2.val = d
  induction d using Nat.strong_induction_on generalizing x1 with
  | ind d ih =>
    by_cases heq : x1 = x2
    · subst heq; exact ⟨.nil, by simp [← hd, Nat.dist]⟩
    · have hne : x1.val ≠ x2.val := fun h => heq (Fin.ext h)
      by_cases hlt : x1.val < x2.val
      · let x1' : Fin side := ⟨x1.val + 1, by omega⟩
        have hadj : (gridGraph side).Adj (x1, y) (x1', y) := by
          change Nat.dist x1.val (x1.val + 1) + Nat.dist y.val y.val = 1
          unfold Nat.dist; omega
        have hd' : Nat.dist x1'.val x2.val = d - 1 := by
          change Nat.dist (x1.val + 1) x2.val = d - 1
          unfold Nat.dist at hd ⊢; omega
        obtain ⟨w', hw'⟩ := ih (d - 1) (by unfold Nat.dist at hd; omega) x1' hd'
        exact ⟨.cons hadj w', by simp [hw']; unfold Nat.dist at hd; omega⟩
      · let x1' : Fin side := ⟨x1.val - 1, by omega⟩
        have hadj : (gridGraph side).Adj (x1, y) (x1', y) := by
          change Nat.dist x1.val (x1.val - 1) + Nat.dist y.val y.val = 1
          unfold Nat.dist; omega
        have hd' : Nat.dist x1'.val x2.val = d - 1 := by
          change Nat.dist (x1.val - 1) x2.val = d - 1
          unfold Nat.dist at hd ⊢; omega
        obtain ⟨w', hw'⟩ := ih (d - 1) (by unfold Nat.dist at hd; omega) x1' hd'
        exact ⟨.cons hadj w', by simp [hw']; unfold Nat.dist at hd; omega⟩

lemma yWalk (side : Nat) (x y1 y2 : Fin side) :
    ∃ w : (gridGraph side).Walk (x, y1) (x, y2), w.length = Nat.dist y1.val y2.val := by
  generalize hd : Nat.dist y1.val y2.val = d
  induction d using Nat.strong_induction_on generalizing y1 with
  | ind d ih =>
    by_cases heq : y1 = y2
    · subst heq; exact ⟨.nil, by simp [← hd, Nat.dist]⟩
    · have hne : y1.val ≠ y2.val := fun h => heq (Fin.ext h)
      by_cases hlt : y1.val < y2.val
      · let y1' : Fin side := ⟨y1.val + 1, by omega⟩
        have hadj : (gridGraph side).Adj (x, y1) (x, y1') := by
          change Nat.dist x.val x.val + Nat.dist y1.val (y1.val + 1) = 1
          unfold Nat.dist; omega
        have hd' : Nat.dist y1'.val y2.val = d - 1 := by
          change Nat.dist (y1.val + 1) y2.val = d - 1
          unfold Nat.dist at hd ⊢; omega
        obtain ⟨w', hw'⟩ := ih (d - 1) (by unfold Nat.dist at hd; omega) y1' hd'
        exact ⟨.cons hadj w', by simp [hw']; unfold Nat.dist at hd; omega⟩
      · let y1' : Fin side := ⟨y1.val - 1, by omega⟩
        have hadj : (gridGraph side).Adj (x, y1) (x, y1') := by
          change Nat.dist x.val x.val + Nat.dist y1.val (y1.val - 1) = 1
          unfold Nat.dist; omega
        have hd' : Nat.dist y1'.val y2.val = d - 1 := by
          change Nat.dist (y1.val - 1) y2.val = d - 1
          unfold Nat.dist at hd ⊢; omega
        obtain ⟨w', hw'⟩ := ih (d - 1) (by unfold Nat.dist at hd; omega) y1' hd'
        exact ⟨.cons hadj w', by simp [hw']; unfold Nat.dist at hd; omega⟩

lemma exists_walk_dist (side : Nat) (u v : Fin side × Fin side) :
    ∃ w : (gridGraph side).Walk u v, w.length = Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val := by
  obtain ⟨wx, hx⟩ := xWalk side u.1 v.1 u.2
  obtain ⟨wy, hy⟩ := yWalk side v.1 u.2 v.2
  exact ⟨wx.append wy, by simp [hx, hy]⟩

lemma gridGraph_connected (side : Nat) (hs : 0 < side) : (gridGraph side).Connected := by
  haveI : Nonempty (Fin side × Fin side) := ⟨(⟨0, hs⟩, ⟨0, hs⟩)⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨w, _⟩ := exists_walk_dist side u v
  exact ⟨w⟩

lemma gridGraph_dist (side : Nat) (hs : 0 < side) (u v : Fin side × Fin side) :
    (gridGraph side).dist u v = Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_dist side u v
    exact (SimpleGraph.dist_le w).trans_eq hw
  · obtain ⟨w, hw⟩ := (gridGraph_connected side hs).exists_walk_length_eq_dist u v
    simpa only [hw] using walk_dist_le side w

def gridH (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2)) : ℤ :=
  if (v.1.val + v.2.val) % 2 = 1 then 1
  else if 4 ≤ v.1.val ∧ 3 ≤ v.2.val then
    let i := (v.1.val - 4) / 30
    let dx := (v.1.val - 4) % 30
    let j := (v.2.val - 3) / 30
    let dy := (v.2.val - 3) % 30
    if hi : i < r then
      if hj : j < r then
        let bit := A ⟨i, hi⟩ ⟨j, hj⟩
        if dx = 0 ∧ dy = 1 then (if bit then 2 else 0)
        else if dx = 1 ∧ dy = 0 then (if bit then 0 else 2)
        else if dx = 1 ∧ dy = 2 then (if bit then 0 else 2)
        else if dx = 2 ∧ dy = 1 then (if bit then 2 else 0)
        else 0
      else 0
    else 0
  else 0

lemma gridH_parity (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2)) :
    ((v.1.val + v.2.val) % 2 = 1 → gridH r A v = 1) ∧
    ((v.1.val + v.2.val) % 2 = 0 → gridH r A v = 0 ∨ gridH r A v = 2) := by
  unfold gridH
  constructor
  · intro h; simp [h]
  · intro h
    have h1 : ¬ (v.1.val + v.2.val) % 2 = 1 := by omega
    simp only [h1, ↓reduceIte]
    split_ifs <;> simp

lemma gridH_unit (r : Nat) (A : Fin r → Fin r → Bool) :
    Clamp.unit (gridGraph (30 * r + 2)) (gridH r A) := by
  intro v w hvw
  have h1 : Nat.dist v.1.val w.1.val + Nat.dist v.2.val w.2.val = 1 := hvw
  unfold Nat.dist at h1
  have hpar : ((v.1.val + v.2.val) % 2 = 1 ∧ (w.1.val + w.2.val) % 2 = 0) ∨
      ((v.1.val + v.2.val) % 2 = 0 ∧ (w.1.val + w.2.val) % 2 = 1) := by omega
  rcases hpar with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · have ev := (gridH_parity r A v).1 hv
    rcases (gridH_parity r A w).2 hw with ew | ew <;> rw [ev, ew] <;> decide
  · have ew := (gridH_parity r A w).1 hw
    rcases (gridH_parity r A v).2 hv with ev | ev <;> rw [ev, ew] <;> decide

lemma gridH_boundary (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2))
    (hb : v.1.val = 0 ∨ v.2.val = 0 ∨ v.1.val + 1 = 30 * r + 2 ∨ v.2.val + 1 = 30 * r + 2) :
    gridH r A v = gridH r (fun _ _ => false) v := by
  unfold gridH
  by_cases hp : (v.1.val + v.2.val) % 2 = 1
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases h43 : 4 ≤ v.1.val ∧ 3 ≤ v.2.val
    · simp only [h43, ↓reduceIte]
      by_cases hi : (v.1.val - 4) / 30 < r
      · simp only [hi, ↓reduceDIte]
        by_cases hj : (v.2.val - 3) / 30 < r
        · simp only [hj, ↓reduceDIte]
          have h01 : ¬ ((v.1.val - 4) % 30 = 0 ∧ (v.2.val - 3) % 30 = 1) := by omega
          have h10 : ¬ ((v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 0) := by omega
          have h12 : ¬ ((v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 2) := by omega
          have h21 : ¬ ((v.1.val - 4) % 30 = 2 ∧ (v.2.val - 3) % 30 = 1) := by omega
          simp [h01, h10, h12, h21]
        · simp [hj]
      · simp [hi]
    · simp [h43]

def swap0 (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2)) :
    Fin (30 * r + 2) × Fin (30 * r + 2) :=
  if h43 : 4 ≤ v.1.val ∧ 3 ≤ v.2.val then
    if hi : (v.1.val - 4) / 30 < r then
      if hj : (v.2.val - 3) / 30 < r then
        if A ⟨(v.1.val - 4) / 30, hi⟩ ⟨(v.2.val - 3) / 30, hj⟩ then
          if h01 : (v.1.val - 4) % 30 = 0 ∧ (v.2.val - 3) % 30 = 1 then
            (⟨v.1.val + 1, by omega⟩, ⟨v.2.val - 1, by omega⟩)
          else if h10 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 0 then
            (⟨v.1.val - 1, by omega⟩, ⟨v.2.val + 1, by omega⟩)
          else if h12 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 2 then
            (⟨v.1.val + 1, by omega⟩, ⟨v.2.val - 1, by omega⟩)
          else if h21 : (v.1.val - 4) % 30 = 2 ∧ (v.2.val - 3) % 30 = 1 then
            (⟨v.1.val - 1, by omega⟩, ⟨v.2.val + 1, by omega⟩)
          else v
        else v
      else v
    else v
  else v

def swap1 (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2)) :
    Fin (30 * r + 2) × Fin (30 * r + 2) :=
  if h43 : 4 ≤ v.1.val ∧ 3 ≤ v.2.val then
    if hi : (v.1.val - 4) / 30 < r then
      if hj : (v.2.val - 3) / 30 < r then
        if A ⟨(v.1.val - 4) / 30, hi⟩ ⟨(v.2.val - 3) / 30, hj⟩ then
          if h01 : (v.1.val - 4) % 30 = 0 ∧ (v.2.val - 3) % 30 = 1 then
            (⟨v.1.val + 1, by omega⟩, ⟨v.2.val + 1, by omega⟩)
          else if h12 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 2 then
            (⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩)
          else if h10 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 0 then
            (⟨v.1.val + 1, by omega⟩, ⟨v.2.val + 1, by omega⟩)
          else if h21 : (v.1.val - 4) % 30 = 2 ∧ (v.2.val - 3) % 30 = 1 then
            (⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩)
          else v
        else v
      else v
    else v
  else v

lemma gridH_at (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2))
    (i j : Fin r) (dx dy : Nat) (hdx : dx < 30) (hdy : dy < 30)
    (hx : v.1.val = 30 * i.val + 4 + dx) (hy : v.2.val = 30 * j.val + 3 + dy) :
    gridH r A v =
      if (dx + dy + 1) % 2 = 1 then 1
      else if dx = 0 ∧ dy = 1 then (if A i j then 2 else 0)
      else if dx = 1 ∧ dy = 0 then (if A i j then 0 else 2)
      else if dx = 1 ∧ dy = 2 then (if A i j then 0 else 2)
      else if dx = 2 ∧ dy = 1 then (if A i j then 2 else 0)
      else 0 := by
  unfold gridH
  have hp : (v.1.val + v.2.val) % 2 = (dx + dy + 1) % 2 := by omega
  have h43 : 4 ≤ v.1.val ∧ 3 ≤ v.2.val := by omega
  have hi' : (v.1.val - 4) / 30 = i.val := by omega
  have hj' : (v.2.val - 3) / 30 = j.val := by omega
  have hdx' : (v.1.val - 4) % 30 = dx := by omega
  have hdy' : (v.2.val - 3) % 30 = dy := by omega
  have hi : (v.1.val - 4) / 30 < r := by omega
  have hj : (v.2.val - 3) / 30 < r := by omega
  have hie : (⟨(v.1.val - 4) / 30, hi⟩ : Fin r) = i := Fin.ext hi'
  have hje : (⟨(v.2.val - 3) / 30, hj⟩ : Fin r) = j := Fin.ext hj'
  rw [hp]
  by_cases hpar : (dx + dy + 1) % 2 = 1
  · simp only [hpar, ↓reduceIte]
  · simp only [hpar, ↓reduceIte, h43, and_self, hi, hj, ↓reduceDIte, hie, hje, hdx', hdy']

lemma swap0_at (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2))
    (i j : Fin r) (dx dy : Nat) (hdx : dx < 30) (hdy : dy < 30) (hbit : A i j = true)
    (hx : v.1.val = 30 * i.val + 4 + dx) (hy : v.2.val = 30 * j.val + 3 + dy) :
    ((swap0 r A v).1.val =
      if dx = 0 ∧ dy = 1 then v.1.val + 1
      else if dx = 1 ∧ dy = 0 then v.1.val - 1
      else if dx = 1 ∧ dy = 2 then v.1.val + 1
      else if dx = 2 ∧ dy = 1 then v.1.val - 1
      else v.1.val) ∧
    ((swap0 r A v).2.val =
      if dx = 0 ∧ dy = 1 then v.2.val - 1
      else if dx = 1 ∧ dy = 0 then v.2.val + 1
      else if dx = 1 ∧ dy = 2 then v.2.val - 1
      else if dx = 2 ∧ dy = 1 then v.2.val + 1
      else v.2.val) := by
  unfold swap0
  have h43 : 4 ≤ v.1.val ∧ 3 ≤ v.2.val := by omega
  have hi' : (v.1.val - 4) / 30 = i.val := by omega
  have hj' : (v.2.val - 3) / 30 = j.val := by omega
  have hdx' : (v.1.val - 4) % 30 = dx := by omega
  have hdy' : (v.2.val - 3) % 30 = dy := by omega
  have hi : (v.1.val - 4) / 30 < r := by omega
  have hj : (v.2.val - 3) / 30 < r := by omega
  have hie : (⟨(v.1.val - 4) / 30, hi⟩ : Fin r) = i := Fin.ext hi'
  have hje : (⟨(v.2.val - 3) / 30, hj⟩ : Fin r) = j := Fin.ext hj'
  simp only [h43, hi, hj, ↓reduceDIte, hie, hje, hbit, ↓reduceIte, hdx', hdy']
  by_cases h01 : dx = 0 ∧ dy = 1
  · simp only [h01, ↓reduceDIte, ↓reduceIte]; exact ⟨rfl, rfl⟩
  · simp only [h01, ↓reduceDIte, ↓reduceIte]
    by_cases h10 : dx = 1 ∧ dy = 0
    · simp only [h10, ↓reduceDIte, ↓reduceIte]; exact ⟨rfl, rfl⟩
    · simp only [h10, ↓reduceDIte, ↓reduceIte]
      by_cases h12 : dx = 1 ∧ dy = 2
      · simp only [h12, ↓reduceDIte, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · simp only [h12, ↓reduceDIte, ↓reduceIte]
        by_cases h21 : dx = 2 ∧ dy = 1
        · simp only [h21, ↓reduceDIte, ↓reduceIte]; exact ⟨rfl, rfl⟩
        · simp only [h21, ↓reduceDIte, ↓reduceIte]; exact ⟨rfl, rfl⟩

lemma swap1_at (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2))
    (i j : Fin r) (dx dy : Nat) (hdx : dx < 30) (hdy : dy < 30) (hbit : A i j = true)
    (hx : v.1.val = 30 * i.val + 4 + dx) (hy : v.2.val = 30 * j.val + 3 + dy) :
    ((swap1 r A v).1.val =
      if dx = 0 ∧ dy = 1 then v.1.val + 1
      else if dx = 1 ∧ dy = 2 then v.1.val - 1
      else if dx = 1 ∧ dy = 0 then v.1.val + 1
      else if dx = 2 ∧ dy = 1 then v.1.val - 1
      else v.1.val) ∧
    ((swap1 r A v).2.val =
      if dx = 0 ∧ dy = 1 then v.2.val + 1
      else if dx = 1 ∧ dy = 2 then v.2.val - 1
      else if dx = 1 ∧ dy = 0 then v.2.val + 1
      else if dx = 2 ∧ dy = 1 then v.2.val - 1
      else v.2.val) := by
  unfold swap1
  have h43 : 4 ≤ v.1.val ∧ 3 ≤ v.2.val := by omega
  have hi' : (v.1.val - 4) / 30 = i.val := by omega
  have hj' : (v.2.val - 3) / 30 = j.val := by omega
  have hdx' : (v.1.val - 4) % 30 = dx := by omega
  have hdy' : (v.2.val - 3) % 30 = dy := by omega
  have hi : (v.1.val - 4) / 30 < r := by omega
  have hj : (v.2.val - 3) / 30 < r := by omega
  have hie : (⟨(v.1.val - 4) / 30, hi⟩ : Fin r) = i := Fin.ext hi'
  have hje : (⟨(v.2.val - 3) / 30, hj⟩ : Fin r) = j := Fin.ext hj'
  simp only [h43, hi, hj, ↓reduceDIte, hie, hje, hbit, ↓reduceIte, hdx', hdy']
  by_cases h01 : dx = 0 ∧ dy = 1
  · simp only [h01, ↓reduceDIte, ↓reduceIte]; exact ⟨rfl, rfl⟩
  · simp only [h01, ↓reduceDIte, ↓reduceIte]
    by_cases h12 : dx = 1 ∧ dy = 2
    · simp only [h12, ↓reduceDIte, ↓reduceIte]; exact ⟨rfl, rfl⟩
    · simp only [h12, ↓reduceDIte, ↓reduceIte]
      by_cases h10 : dx = 1 ∧ dy = 0
      · simp only [h10, ↓reduceDIte, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · simp only [h10, ↓reduceDIte, ↓reduceIte]
        by_cases h21 : dx = 2 ∧ dy = 1
        · simp only [h21, ↓reduceDIte, ↓reduceIte]; exact ⟨rfl, rfl⟩
        · simp only [h21, ↓reduceDIte, ↓reduceIte]; exact ⟨rfl, rfl⟩

lemma swap0_invol (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2)) :
    swap0 r A (swap0 r A v) = v := by
  by_cases h43 : 4 ≤ v.1.val ∧ 3 ≤ v.2.val
  · by_cases hi : (v.1.val - 4) / 30 < r
    · by_cases hj : (v.2.val - 3) / 30 < r
      · set i : Fin r := ⟨(v.1.val - 4) / 30, hi⟩
        set j : Fin r := ⟨(v.2.val - 3) / 30, hj⟩
        have hx : v.1.val = 30 * i.val + 4 + (v.1.val - 4) % 30 := by dsimp [i]; omega
        have hy : v.2.val = 30 * j.val + 3 + (v.2.val - 3) % 30 := by dsimp [j]; omega
        by_cases hbit : A i j = true
        · by_cases h01 : (v.1.val - 4) % 30 = 0 ∧ (v.2.val - 3) % 30 = 1
          · have h1 := swap0_at r A v i j 0 1 (by decide) (by decide) hbit (by omega) (by omega)
            norm_num at h1
            have h2 := swap0_at r A (swap0 r A v) i j 1 0 (by decide) (by decide) hbit
              (by omega) (by omega)
            norm_num at h2
            ext <;> omega
          · by_cases h10 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 0
            · have h1 := swap0_at r A v i j 1 0 (by decide) (by decide) hbit (by omega) (by omega)
              norm_num at h1
              have h2 := swap0_at r A (swap0 r A v) i j 0 1 (by decide) (by decide) hbit
                (by omega) (by omega)
              norm_num at h2
              ext <;> omega
            · by_cases h12 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 2
              · have h1 := swap0_at r A v i j 1 2 (by decide) (by decide) hbit (by omega) (by omega)
                norm_num at h1
                have h2 := swap0_at r A (swap0 r A v) i j 2 1 (by decide) (by decide) hbit
                  (by omega) (by omega)
                norm_num at h2
                ext <;> omega
              · by_cases h21 : (v.1.val - 4) % 30 = 2 ∧ (v.2.val - 3) % 30 = 1
                · have h1 := swap0_at r A v i j 2 1 (by decide) (by decide) hbit (by omega) (by omega)
                  norm_num at h1
                  have h2 := swap0_at r A (swap0 r A v) i j 1 2 (by decide) (by decide) hbit
                    (by omega) (by omega)
                  norm_num at h2
                  ext <;> omega
                · have hfix : swap0 r A v = v := by
                    dsimp only [i, j] at hbit
                    unfold swap0
                    simp only [h43, and_self, hi, hj, ↓reduceDIte, hbit, ↓reduceIte, h01, h10, h12, h21]
                  rw [hfix, hfix]
        · have hbf : A ⟨(v.1.val - 4) / 30, hi⟩ ⟨(v.2.val - 3) / 30, hj⟩ = false := by
            cases hA : A i j
            · rfl
            · exact absurd hA hbit
          have hfix : swap0 r A v = v := by
            unfold swap0
            simp only [h43, and_self, hi, hj, ↓reduceDIte, hbf, Bool.false_eq_true, ↓reduceIte]
          rw [hfix, hfix]
      · have hfix : swap0 r A v = v := by unfold swap0; simp only [h43, and_self, hi, hj, ↓reduceDIte]
        rw [hfix, hfix]
    · have hfix : swap0 r A v = v := by unfold swap0; simp only [h43, and_self, hi, ↓reduceDIte]
      rw [hfix, hfix]
  · have hfix : swap0 r A v = v := by unfold swap0; simp only [h43, ↓reduceDIte]
    rw [hfix, hfix]

lemma swap1_invol (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2)) :
    swap1 r A (swap1 r A v) = v := by
  by_cases h43 : 4 ≤ v.1.val ∧ 3 ≤ v.2.val
  · by_cases hi : (v.1.val - 4) / 30 < r
    · by_cases hj : (v.2.val - 3) / 30 < r
      · set i : Fin r := ⟨(v.1.val - 4) / 30, hi⟩
        set j : Fin r := ⟨(v.2.val - 3) / 30, hj⟩
        have hx : v.1.val = 30 * i.val + 4 + (v.1.val - 4) % 30 := by dsimp [i]; omega
        have hy : v.2.val = 30 * j.val + 3 + (v.2.val - 3) % 30 := by dsimp [j]; omega
        by_cases hbit : A i j = true
        · by_cases h01 : (v.1.val - 4) % 30 = 0 ∧ (v.2.val - 3) % 30 = 1
          · have h1 := swap1_at r A v i j 0 1 (by decide) (by decide) hbit (by omega) (by omega)
            norm_num at h1
            have h2 := swap1_at r A (swap1 r A v) i j 1 2 (by decide) (by decide) hbit
              (by omega) (by omega)
            norm_num at h2
            ext <;> omega
          · by_cases h12 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 2
            · have h1 := swap1_at r A v i j 1 2 (by decide) (by decide) hbit (by omega) (by omega)
              norm_num at h1
              have h2 := swap1_at r A (swap1 r A v) i j 0 1 (by decide) (by decide) hbit
                (by omega) (by omega)
              norm_num at h2
              ext <;> omega
            · by_cases h10 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 0
              · have h1 := swap1_at r A v i j 1 0 (by decide) (by decide) hbit (by omega) (by omega)
                norm_num at h1
                have h2 := swap1_at r A (swap1 r A v) i j 2 1 (by decide) (by decide) hbit
                  (by omega) (by omega)
                norm_num at h2
                ext <;> omega
              · by_cases h21 : (v.1.val - 4) % 30 = 2 ∧ (v.2.val - 3) % 30 = 1
                · have h1 := swap1_at r A v i j 2 1 (by decide) (by decide) hbit (by omega) (by omega)
                  norm_num at h1
                  have h2 := swap1_at r A (swap1 r A v) i j 1 0 (by decide) (by decide) hbit
                    (by omega) (by omega)
                  norm_num at h2
                  ext <;> omega
                · have hfix : swap1 r A v = v := by
                    dsimp only [i, j] at hbit
                    unfold swap1
                    simp only [h43, and_self, hi, hj, ↓reduceDIte, hbit, ↓reduceIte, h01, h12, h10, h21]
                  rw [hfix, hfix]
        · have hbf : A ⟨(v.1.val - 4) / 30, hi⟩ ⟨(v.2.val - 3) / 30, hj⟩ = false := by
            cases hA : A i j
            · rfl
            · exact absurd hA hbit
          have hfix : swap1 r A v = v := by
            unfold swap1
            simp only [h43, and_self, hi, hj, ↓reduceDIte, hbf, Bool.false_eq_true, ↓reduceIte]
          rw [hfix, hfix]
      · have hfix : swap1 r A v = v := by unfold swap1; simp only [h43, and_self, hi, hj, ↓reduceDIte]
        rw [hfix, hfix]
    · have hfix : swap1 r A v = v := by unfold swap1; simp only [h43, and_self, hi, ↓reduceDIte]
      rw [hfix, hfix]
  · have hfix : swap1 r A v = v := by unfold swap1; simp only [h43, ↓reduceDIte]
    rw [hfix, hfix]

lemma swap0_props (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2)) :
    (swap0 r A v).1.val + (swap0 r A v).2.val = v.1.val + v.2.val ∧
    gridH r A (swap0 r A v) = gridH r (fun _ _ => false) v := by
  by_cases h43 : 4 ≤ v.1.val ∧ 3 ≤ v.2.val
  · by_cases hi : (v.1.val - 4) / 30 < r
    · by_cases hj : (v.2.val - 3) / 30 < r
      · set i : Fin r := ⟨(v.1.val - 4) / 30, hi⟩
        set j : Fin r := ⟨(v.2.val - 3) / 30, hj⟩
        have hx : v.1.val = 30 * i.val + 4 + (v.1.val - 4) % 30 := by dsimp [i]; omega
        have hy : v.2.val = 30 * j.val + 3 + (v.2.val - 3) % 30 := by dsimp [j]; omega
        by_cases hbit : A i j = true
        · by_cases h01 : (v.1.val - 4) % 30 = 0 ∧ (v.2.val - 3) % 30 = 1
          · have h1 := swap0_at r A v i j 0 1 (by decide) (by decide) hbit (by omega) (by omega)
            norm_num at h1
            refine ⟨by omega, ?_⟩
            rw [gridH_at r A (swap0 r A v) i j 1 0 (by decide) (by decide) (by omega) (by omega)]
            rw [gridH_at r (fun _ _ => false) v i j 0 1 (by decide) (by decide) (by omega) (by omega)]
            simp [hbit]
          · by_cases h10 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 0
            · have h1 := swap0_at r A v i j 1 0 (by decide) (by decide) hbit (by omega) (by omega)
              norm_num at h1
              refine ⟨by omega, ?_⟩
              rw [gridH_at r A (swap0 r A v) i j 0 1 (by decide) (by decide) (by omega) (by omega)]
              rw [gridH_at r (fun _ _ => false) v i j 1 0 (by decide) (by decide) (by omega) (by omega)]
              simp [hbit]
            · by_cases h12 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 2
              · have h1 := swap0_at r A v i j 1 2 (by decide) (by decide) hbit (by omega) (by omega)
                norm_num at h1
                refine ⟨by omega, ?_⟩
                rw [gridH_at r A (swap0 r A v) i j 2 1 (by decide) (by decide) (by omega) (by omega)]
                rw [gridH_at r (fun _ _ => false) v i j 1 2 (by decide) (by decide) (by omega) (by omega)]
                simp [hbit]
              · by_cases h21 : (v.1.val - 4) % 30 = 2 ∧ (v.2.val - 3) % 30 = 1
                · have h1 := swap0_at r A v i j 2 1 (by decide) (by decide) hbit (by omega) (by omega)
                  norm_num at h1
                  refine ⟨by omega, ?_⟩
                  rw [gridH_at r A (swap0 r A v) i j 1 2 (by decide) (by decide) (by omega) (by omega)]
                  rw [gridH_at r (fun _ _ => false) v i j 2 1 (by decide) (by decide) (by omega) (by omega)]
                  simp [hbit]
                · have hfix : swap0 r A v = v := by
                    dsimp only [i, j] at hbit
                    unfold swap0
                    simp only [h43, and_self, hi, hj, ↓reduceDIte, hbit, ↓reduceIte, h01, h10, h12, h21]
                  rw [hfix]
                  refine ⟨rfl, ?_⟩
                  unfold gridH
                  simp only [h43, and_self, hi, hj, ↓reduceDIte, h01, h10, h12, h21, ↓reduceIte]
        · have hbf : A ⟨(v.1.val - 4) / 30, hi⟩ ⟨(v.2.val - 3) / 30, hj⟩ = false := by
            cases hA : A i j
            · rfl
            · exact absurd hA hbit
          have hfix : swap0 r A v = v := by
            unfold swap0
            simp only [h43, and_self, hi, hj, ↓reduceDIte, hbf, Bool.false_eq_true, ↓reduceIte]
          rw [hfix]
          refine ⟨rfl, ?_⟩
          unfold gridH
          simp only [h43, and_self, hi, hj, ↓reduceDIte, hbf, Bool.false_eq_true, ↓reduceIte]
      · have hfix : swap0 r A v = v := by unfold swap0; simp only [h43, and_self, hi, hj, ↓reduceDIte]
        rw [hfix]
        refine ⟨rfl, ?_⟩
        unfold gridH; simp only [h43, and_self, hi, hj, ↓reduceDIte]
    · have hfix : swap0 r A v = v := by unfold swap0; simp only [h43, and_self, hi, ↓reduceDIte]
      rw [hfix]
      refine ⟨rfl, ?_⟩
      unfold gridH; simp only [h43, and_self, hi, ↓reduceDIte]
  · have hfix : swap0 r A v = v := by unfold swap0; simp only [h43, ↓reduceDIte]
    rw [hfix]
    refine ⟨rfl, ?_⟩
    unfold gridH; simp only [h43, ↓reduceIte]

lemma swap1_props (r : Nat) (A : Fin r → Fin r → Bool) (v : Fin (30 * r + 2) × Fin (30 * r + 2)) :
    (30 * r + 1 - (swap1 r A v).1.val) + (swap1 r A v).2.val = (30 * r + 1 - v.1.val) + v.2.val ∧
    gridH r A (swap1 r A v) = gridH r (fun _ _ => false) v := by
  by_cases h43 : 4 ≤ v.1.val ∧ 3 ≤ v.2.val
  · by_cases hi : (v.1.val - 4) / 30 < r
    · by_cases hj : (v.2.val - 3) / 30 < r
      · set i : Fin r := ⟨(v.1.val - 4) / 30, hi⟩
        set j : Fin r := ⟨(v.2.val - 3) / 30, hj⟩
        have hx : v.1.val = 30 * i.val + 4 + (v.1.val - 4) % 30 := by dsimp [i]; omega
        have hy : v.2.val = 30 * j.val + 3 + (v.2.val - 3) % 30 := by dsimp [j]; omega
        by_cases hbit : A i j = true
        · by_cases h01 : (v.1.val - 4) % 30 = 0 ∧ (v.2.val - 3) % 30 = 1
          · have h1 := swap1_at r A v i j 0 1 (by decide) (by decide) hbit (by omega) (by omega)
            norm_num at h1
            refine ⟨by omega, ?_⟩
            rw [gridH_at r A (swap1 r A v) i j 1 2 (by decide) (by decide) (by omega) (by omega)]
            rw [gridH_at r (fun _ _ => false) v i j 0 1 (by decide) (by decide) (by omega) (by omega)]
            simp [hbit]
          · by_cases h12 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 2
            · have h1 := swap1_at r A v i j 1 2 (by decide) (by decide) hbit (by omega) (by omega)
              norm_num at h1
              refine ⟨by omega, ?_⟩
              rw [gridH_at r A (swap1 r A v) i j 0 1 (by decide) (by decide) (by omega) (by omega)]
              rw [gridH_at r (fun _ _ => false) v i j 1 2 (by decide) (by decide) (by omega) (by omega)]
              simp [hbit]
            · by_cases h10 : (v.1.val - 4) % 30 = 1 ∧ (v.2.val - 3) % 30 = 0
              · have h1 := swap1_at r A v i j 1 0 (by decide) (by decide) hbit (by omega) (by omega)
                norm_num at h1
                refine ⟨by omega, ?_⟩
                rw [gridH_at r A (swap1 r A v) i j 2 1 (by decide) (by decide) (by omega) (by omega)]
                rw [gridH_at r (fun _ _ => false) v i j 1 0 (by decide) (by decide) (by omega) (by omega)]
                simp [hbit]
              · by_cases h21 : (v.1.val - 4) % 30 = 2 ∧ (v.2.val - 3) % 30 = 1
                · have h1 := swap1_at r A v i j 2 1 (by decide) (by decide) hbit (by omega) (by omega)
                  norm_num at h1
                  refine ⟨by omega, ?_⟩
                  rw [gridH_at r A (swap1 r A v) i j 1 0 (by decide) (by decide) (by omega) (by omega)]
                  rw [gridH_at r (fun _ _ => false) v i j 2 1 (by decide) (by decide) (by omega) (by omega)]
                  simp [hbit]
                · have hfix : swap1 r A v = v := by
                    dsimp only [i, j] at hbit
                    unfold swap1
                    simp only [h43, and_self, hi, hj, ↓reduceDIte, hbit, ↓reduceIte, h01, h12, h10, h21]
                  rw [hfix]
                  refine ⟨rfl, ?_⟩
                  unfold gridH
                  simp only [h43, and_self, hi, hj, ↓reduceDIte, h01, h12, h10, h21, ↓reduceIte]
        · have hbf : A ⟨(v.1.val - 4) / 30, hi⟩ ⟨(v.2.val - 3) / 30, hj⟩ = false := by
            cases hA : A i j
            · rfl
            · exact absurd hA hbit
          have hfix : swap1 r A v = v := by
            unfold swap1
            simp only [h43, and_self, hi, hj, ↓reduceDIte, hbf, Bool.false_eq_true, ↓reduceIte]
          rw [hfix]
          refine ⟨rfl, ?_⟩
          unfold gridH
          simp only [h43, and_self, hi, hj, ↓reduceDIte, hbf, Bool.false_eq_true, ↓reduceIte]
      · have hfix : swap1 r A v = v := by unfold swap1; simp only [h43, and_self, hi, hj, ↓reduceDIte]
        rw [hfix]
        refine ⟨rfl, ?_⟩
        unfold gridH; simp only [h43, and_self, hi, hj, ↓reduceDIte]
    · have hfix : swap1 r A v = v := by unfold swap1; simp only [h43, and_self, hi, ↓reduceDIte]
      rw [hfix]
      refine ⟨rfl, ?_⟩
      unfold gridH; simp only [h43, and_self, hi, ↓reduceDIte]
  · have hfix : swap1 r A v = v := by unfold swap1; simp only [h43, ↓reduceDIte]
    rw [hfix]
    refine ⟨rfl, ?_⟩
    unfold gridH; simp only [h43, ↓reduceIte]

def extEquiv (M : Nat) : (Fin 2 × Fin M) ⊕ Fin 3 ≃ Fin (2 * M + 3) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 3))).trans finSumFinEquiv

lemma raw_connected {k : Nat} (F : Host.P k → Fin 3) (M : Nat) :
    (SimpleGraph.fromRel (Probe.relation F M)).Connected := by
  let E := SimpleGraph.fromRel (Probe.relation F M)
  have hpal (c : Fin 3) : E.Reachable (Probe.palette 0) (Probe.palette c) := by
    by_cases hc : c = 0
    · subst hc; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨Probe.loopless F _ _ (Or.inr (Or.inl ⟨0, c, Ne.symm hc, rfl, rfl⟩)),
        Or.inl (Or.inr (Or.inl ⟨0, c, Ne.symm hc, rfl, rfl⟩))⟩
  have hmk (i : Host.P k) (j : Fin (M + 1)) : E.Reachable (Probe.palette 0) (Probe.marker i j) := by
    induction j using Fin.reverseInduction with
    | last =>
      let c : Fin 3 := Fin.ofNat 3 ((PhysicalTest.tint (F i) M).val + 1)
      have hne : c ≠ PhysicalTest.tint (F i) M := by
        intro h; have := congrArg Fin.val h; simp only [c, Fin.val_ofNat] at this; omega
      have hadj : E.Adj (Probe.marker i (Fin.last M)) (Probe.palette c) :=
        ⟨Probe.loopless F _ _ (Or.inr (Or.inr ⟨i, c, hne, rfl, rfl⟩)),
          Or.inl (Or.inr (Or.inr ⟨i, c, hne, rfl, rfl⟩))⟩
      exact (hpal c).trans hadj.symm.reachable
    | cast j ih =>
      have hadj : E.Adj (Probe.marker i j.castSucc) (Probe.marker i j.succ) :=
        ⟨Probe.loopless F _ _ (Or.inl ⟨i, j, rfl, rfl⟩),
          Or.inl (Or.inl ⟨i, j, rfl, rfl⟩)⟩
      exact ih.trans hadj.symm.reachable
  refine ⟨fun u v => ?_⟩
  have hu : E.Reachable (Probe.palette 0) u := by
    rcases u with i | (⟨i, j⟩ | c)
    · exact hmk i 0
    · exact hmk i j.succ
    · exact hpal c
  have hv : E.Reachable (Probe.palette 0) v := by
    rcases v with i | (⟨i, j⟩ | c)
    · exact hmk i 0
    · exact hmk i j.succ
    · exact hpal c
  exact hu.symm.trans hv

def goals6 (r : Nat) (i j : Fin r) (l : Fin 6) : Fin 2 → Nat :=
  let s0 := 15 * i.val + 15 * j.val + 3
  let s1 := 15 * r + 15 * j.val - 15 * i.val - 1
  let d0 : Nat := if l.val = 1 ∨ l.val = 4 then 1 else if l.val = 3 ∨ l.val = 5 then 2 else 0
  let d1 : Nat := if l.val = 2 ∨ l.val = 3 then 1 else if l.val = 4 ∨ l.val = 5 then 2 else 0
  fun p => if p = 0 then s0 + d0 else s1 + d1

lemma diff_cell_identity (s0 s1 a0 a1 : Nat) :
    ((max (s0 + 2 - a0) (s1 + 1 - a1) + max (s0 + 1 - a0) (s1 + 2 - a1) : ℤ) -
      max (s0 + 2 - a0) (s1 + 2 - a1)) -
    ((max (s0 + 1 - a0) (s1 - a1) + max (s0 - a0) (s1 + 1 - a1) : ℤ) -
      max (s0 - a0) (s1 - a1)) =
    if a0 = s0 + 1 ∧ a1 = s1 + 1 then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; omega
  · omega

lemma loadAt_two (r : Nat) (A : Fin r → Fin r → Bool) (s : Fin 2 → Nat)
    (v : Fin (30 * r + 2) × Fin (30 * r + 2)) :
    let corner : Fin 2 → Fin (30 * r + 2) × Fin (30 * r + 2) := fun i =>
      (if i = 0 then 0 else Fin.last (30 * r + 1), 0)
    Terminal.loadAt (gridGraph (30 * r + 2)) corner (gridH r A) s v =
      max (s 0 - Terminal.slack (gridGraph (30 * r + 2)) corner (gridH r A) 0 v)
          (s 1 - Terminal.slack (gridGraph (30 * r + 2)) corner (gridH r A) 1 v) := by
  intro corner
  unfold Terminal.loadAt
  have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h2, Finset.sup_insert, Finset.sup_singleton]

lemma count_eq_bit (r : Nat) (hr : 0 < r) (A : Fin r → Fin r → Bool) (i j : Fin r) :
    let side := 30 * r + 2
    let corner : Fin 2 → Fin side × Fin side := fun a =>
      (if a = 0 then 0 else Fin.last (30 * r + 1), 0)
    let s0 := 15 * i.val + 15 * j.val + 3
    let s1 := 15 * r + 15 * j.val - 15 * i.val - 1
    (Finset.univ.filter fun v : Fin side × Fin side =>
      Terminal.slack (gridGraph side) corner (gridH r A) 0 v = s0 + 1 ∧
      Terminal.slack (gridGraph side) corner (gridH r A) 1 v = s1 + 1).card =
      if A i j then 1 else 2 := by
  intro side corner s0 s1
  have hs : 0 < side := by omega
  have hc0 : gridH r A (corner 0) = 0 := by
    have hb : (corner 0).1.val = 0 := rfl
    rw [gridH_boundary r A (corner 0) (Or.inl hb)]
    unfold gridH
    simp [corner]
  have hc1 : gridH r A (corner 1) = 1 := by
    have hb : (corner 1).1.val + 1 = side := by simp [corner, side]
    rw [gridH_boundary r A (corner 1) (Or.inr (Or.inr (Or.inl hb)))]
    unfold gridH
    have hsum : ((corner 1).1.val + (corner 1).2.val) % 2 = 1 := by simp [corner]; omega
    simp [hsum]
  have hmem (v : Fin side × Fin side) :
      (Terminal.slack (gridGraph side) corner (gridH r A) 0 v = s0 + 1 ∧
       Terminal.slack (gridGraph side) corner (gridH r A) 1 v = s1 + 1) ↔
      (v.1.val = 30 * i.val + 4 ∧
        (v.2.val = 30 * j.val + 3 ∨ (v.2.val = 30 * j.val + 4 ∧ A i j = false))) := by
    have h20 := Terminal.twice_slack (gridGraph side) corner (gridH r A) (gridGraph_connected side hs) (gridH_unit r A) 0 v
    have h21 := Terminal.twice_slack (gridGraph side) corner (gridH r A) (gridGraph_connected side hs) (gridH_unit r A) 1 v
    have hgd0 : (gridGraph side).dist (corner 0) v = v.1.val + v.2.val := by
      rw [gridGraph_dist side hs]; simp [corner, Nat.dist]
    have hgd1 : (gridGraph side).dist (corner 1) v = (30 * r + 1 - v.1.val) + v.2.val := by
      rw [gridGraph_dist side hs]; simp [corner, Nat.dist]; omega
    rw [hgd0, hc0] at h20
    rw [hgd1, hc1] at h21
    have hp := gridH_parity r A v
    constructor
    · rintro ⟨e0, e1⟩
      have hx : v.1.val = 30 * i.val + 4 := by omega
      have hyH : v.2.val + gridH r A v = 30 * j.val + 4 := by omega
      refine ⟨hx, ?_⟩
      by_cases hodd : (v.1.val + v.2.val) % 2 = 1
      · have hv1 := hp.1 hodd
        left; omega
      · have hev : (v.1.val + v.2.val) % 2 = 0 := by omega
        rcases hp.2 hev with h0 | h2
        · right
          have hy : v.2.val = 30 * j.val + 4 := by omega
          have hbat := gridH_at r A v i j 0 1 (by decide) (by decide) (by omega) (by omega)
          rw [h0] at hbat
          simp only [Nat.zero_add, ↓reduceIte, and_self] at hbat
          have hbit : A i j = false := by
            cases hA : A i j
            · rfl
            · rw [hA] at hbat; norm_num at hbat
          exact ⟨hy, hbit⟩
        · have hy2 : v.2.val = 30 * j.val + 2 := by omega
          have hzero : gridH r A v = 0 := by
            by_cases hj0 : j.val = 0
            · unfold gridH
              have h43 : ¬ (4 ≤ v.1.val ∧ 3 ≤ v.2.val) := by omega
              have hev' : ¬ (v.1.val + v.2.val) % 2 = 1 := by omega
              simp [hev', h43]
            · set j' : Fin r := ⟨j.val - 1, by omega⟩
              have hbat := gridH_at r A v i j' 0 29 (by decide) (by decide) (by omega) (by dsimp [j']; omega)
              simpa using hbat
          omega
    · rintro ⟨hx, hy | ⟨hy, hbit⟩⟩
      · have hodd : (v.1.val + v.2.val) % 2 = 1 := by omega
        have hv1 := hp.1 hodd
        omega
      · have hbat := gridH_at r A v i j 0 1 (by decide) (by decide) (by omega) (by omega)
        simp only [Nat.zero_add, ↓reduceIte, and_self, hbit, Bool.false_eq_true] at hbat
        omega
  let pA : Fin side × Fin side := (⟨30 * i.val + 4, by omega⟩, ⟨30 * j.val + 3, by omega⟩)
  let pB : Fin side × Fin side := (⟨30 * i.val + 4, by omega⟩, ⟨30 * j.val + 4, by omega⟩)
  have hne : pA ≠ pB := by intro h; have := congrArg (fun p : Fin side × Fin side => p.2.val) h; simp [pA, pB] at this
  cases hbit : A i j
  · have hset : (Finset.univ.filter fun v : Fin side × Fin side =>
        Terminal.slack (gridGraph side) corner (gridH r A) 0 v = s0 + 1 ∧
        Terminal.slack (gridGraph side) corner (gridH r A) 1 v = s1 + 1) = {pA, pB} := by
      ext v
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmem v]
      simp only [Finset.mem_univ, true_and, hbit, and_true]
      constructor
      · rintro ⟨hx, hy | hy⟩
        · left; ext <;> simp [pA, hx, hy]
        · right; ext <;> simp [pB, hx, hy]
      · rintro (rfl | rfl)
        · exact ⟨rfl, Or.inl rfl⟩
        · exact ⟨rfl, Or.inr rfl⟩
    rw [hset, Finset.card_pair hne]
    rfl
  · have hset : (Finset.univ.filter fun v : Fin side × Fin side =>
        Terminal.slack (gridGraph side) corner (gridH r A) 0 v = s0 + 1 ∧
        Terminal.slack (gridGraph side) corner (gridH r A) 1 v = s1 + 1) = {pA} := by
      ext v
      rw [Finset.mem_filter, Finset.mem_singleton, hmem v]
      simp only [Finset.mem_univ, true_and, hbit, Bool.true_eq_false, and_false, or_false]
      constructor
      · rintro ⟨hx, hy⟩; ext <;> simp [pA, hx, hy]
      · rintro rfl; exact ⟨rfl, rfl⟩
    rw [hset, Finset.card_singleton]
    rfl

end GridAndGadget

end PEqualNP.Outside.L_pcx_628

theorem PEqualNP.Outside.L_pcx_628 : (∀ r : ℕ, 0 < r →
  let side := 30*r+2
  let V := Fin side × Fin side
  let corner : Fin 2 → V := fun i =>
    (if i = 0 then 0 else Fin.last (30*r+1), 0)
  let edge := fun v w : V => Nat.dist v.1.val w.1.val + Nat.dist v.2.val w.2.val = 1
  let proper := fun f : V → Fin 3 => ∀ v w, edge v w → f v ≠ f w
  let test := fun (k m : ℕ) (p : Fin k → V) (E : SimpleGraph (Sum (Fin k) (Fin m)))
    (start : V → Fin 3) (c goal : Sum (Fin k) (Fin m) → Fin 3) (B : ℕ) =>
    let port : Sum (Fin k) (Fin m) → Sum V (Fin m) :=
      Sum.elim (fun i => Sum.inl (p i)) Sum.inr
    ∃ t ≤ B, ∃ f : ℕ → Sum V (Fin m) → Fin 3,
      (∀ v, f 0 (.inl v) = start v) ∧
      (∀ i, f 0 (port i) = c i ∧ f t (port i) = goal i) ∧
      (∀ h ≤ t, proper (fun v => f h (.inl v)) ∧
        ∀ i j, E.Adj i j → f h (port i) ≠ f h (port j)) ∧
      ∀ h < t, ∃ v, f h v ≠ f (h+1) v ∧ ∀ w, w ≠ v → f h w = f (h+1) w
  let Mat := Fin r → Fin r → Bool
  let zero : Mat := fun _ _ => false
  ∃ F : Mat → V → Fin 3,
    (∀ A, proper (F A) ∧
      ∀ v : V, v.1.val = 0 ∨ v.2.val = 0 ∨ v.1.val+1 = side ∨ v.2.val+1 = side →
        F A v = F zero v) ∧
    (∀ (a : Fin 2) A m (E : SimpleGraph (Sum (Fin 1) (Fin m))) c goal B,
      test 1 m (fun _ => corner a) E (F A) c goal B ↔
      test 1 m (fun _ => corner a) E (F zero) c goal B) ∧
    ∃ m, m+2 ≤ 60*r+7 ∧
      ∃ (E : SimpleGraph (Sum (Fin 2) (Fin m))) (c : Sum (Fin 2) (Fin m) → Fin 3)
        (goal : Fin r → Fin r → Fin 6 → Sum (Fin 2) (Fin m) → Fin 3)
        (price : Mat → Fin r → Fin r → Fin 6 → ℕ)
        (readBit : Fin r → Fin r → (Fin 6 → ℕ) → Bool),
        E.Connected ∧
        (∀ A i j l B, test 2 m corner E (F A) c (goal i j l) B ↔ price A i j l ≤ B) ∧
        ∀ A i j, readBit i j (price A i j) = A i j) := by
  intro r hr side V corner edge proper test Mat zero
  let G := PEqualNP.Outside.L_pcx_628.gridGraph side
  have hside : 0 < side := by omega
  have hconn : G.Connected := PEqualNP.Outside.L_pcx_628.gridGraph_connected side hside
  let H := PEqualNP.Outside.L_pcx_628.gridH r
  let F : Mat → V → Fin 3 := fun A v => PEqualNP.Outside.L_pcx_628.PhysicalTest.tone (H A v)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro A
    refine ⟨fun v w hvw => PEqualNP.Outside.L_pcx_628.PhysicalTest.tone_adj (PEqualNP.Outside.L_pcx_628.gridH_unit r A v w hvw),
      fun v hv => congrArg PEqualNP.Outside.L_pcx_628.PhysicalTest.tone (PEqualNP.Outside.L_pcx_628.gridH_boundary r A v hv)⟩
  · intro a A m E c goal B
    let p : PEqualNP.Outside.L_pcx_628.Terminal.P 0 → V := fun _ => corner a
    have hunitA : PEqualNP.Outside.L_pcx_628.Clamp.unit G (H A) := PEqualNP.Outside.L_pcx_628.gridH_unit r A
    have hunitZ : PEqualNP.Outside.L_pcx_628.Clamp.unit G (H zero) := PEqualNP.Outside.L_pcx_628.gridH_unit r zero
    have hinj : Function.Injective p := fun x y _ =>
      Fin.ext (by have := x.isLt; have := y.isLt; omega)
    have hcols : ∀ i, PEqualNP.Outside.L_pcx_628.Colors.tone (H A (p i)) =
        PEqualNP.Outside.L_pcx_628.Colors.tone (H zero (p i)) := by
      intro i
      have hb : (corner a).1.val = 0 ∨ (corner a).2.val = 0 ∨
          (corner a).1.val + 1 = side ∨ (corner a).2.val + 1 = side := Or.inr (Or.inl rfl)
      exact congrArg PEqualNP.Outside.L_pcx_628.Colors.tone (PEqualNP.Outside.L_pcx_628.gridH_boundary r A (corner a) hb)
    have hmatch : ∀ up, PEqualNP.Outside.L_pcx_628.Compare.matched
        (PEqualNP.Outside.L_pcx_628.Host.bank G p (H A) up)
        (PEqualNP.Outside.L_pcx_628.Host.bank G p (H zero) up) := by
      intro up
      have ha : a = 0 ∨ a = 1 := by
        cases a with | mk k hk => interval_cases k <;> simp
      rcases ha with rfl | rfl
      · let e : V ≃ V :=
          ⟨PEqualNP.Outside.L_pcx_628.swap0 r A, PEqualNP.Outside.L_pcx_628.swap0 r A,
           PEqualNP.Outside.L_pcx_628.swap0_invol r A, PEqualNP.Outside.L_pcx_628.swap0_invol r A⟩
        refine ⟨e, fun v i => ?_⟩
        have hsp := PEqualNP.Outside.L_pcx_628.swap0_props r A (PEqualNP.Outside.L_pcx_628.swap0 r A v)
        rw [PEqualNP.Outside.L_pcx_628.swap0_invol r A v] at hsp
        have hH : H A v = H zero (PEqualNP.Outside.L_pcx_628.swap0 r A v) := hsp.2
        have hcorner : H A (corner 0) = H zero (corner 0) :=
          PEqualNP.Outside.L_pcx_628.gridH_boundary r A (corner 0) (Or.inl rfl)
        have hd1 : G.dist (corner 0) (PEqualNP.Outside.L_pcx_628.swap0 r A v) = G.dist (corner 0) v := by
          rw [PEqualNP.Outside.L_pcx_628.gridGraph_dist side hside, PEqualNP.Outside.L_pcx_628.gridGraph_dist side hside]
          simp only [corner, ↓reduceIte, Fin.val_zero, Nat.dist]
          omega
        cases up <;> simp only [PEqualNP.Outside.L_pcx_628.Host.bank, PEqualNP.Outside.L_pcx_628.Terminal.slack,
          Bool.false_eq_true, ↓reduceIte, p, e, Equiv.coe_fn_mk] <;> rw [hd1, hH, hcorner]
      · let e : V ≃ V :=
          ⟨PEqualNP.Outside.L_pcx_628.swap1 r A, PEqualNP.Outside.L_pcx_628.swap1 r A,
           PEqualNP.Outside.L_pcx_628.swap1_invol r A, PEqualNP.Outside.L_pcx_628.swap1_invol r A⟩
        refine ⟨e, fun v i => ?_⟩
        have hsp := PEqualNP.Outside.L_pcx_628.swap1_props r A (PEqualNP.Outside.L_pcx_628.swap1 r A v)
        rw [PEqualNP.Outside.L_pcx_628.swap1_invol r A v] at hsp
        have hH : H A v = H zero (PEqualNP.Outside.L_pcx_628.swap1 r A v) := hsp.2
        have hcorner : H A (corner 1) = H zero (corner 1) :=
          PEqualNP.Outside.L_pcx_628.gridH_boundary r A (corner 1) (Or.inr (Or.inl rfl))
        have hd1 : G.dist (corner 1) (PEqualNP.Outside.L_pcx_628.swap1 r A v) = G.dist (corner 1) v := by
          rw [PEqualNP.Outside.L_pcx_628.gridGraph_dist side hside, PEqualNP.Outside.L_pcx_628.gridGraph_dist side hside]
          simp only [corner, Fin.reduceEq, ↓reduceIte, Fin.val_last, Fin.val_zero]
          unfold Nat.dist
          omega
        cases up <;> simp only [PEqualNP.Outside.L_pcx_628.Host.bank, PEqualNP.Outside.L_pcx_628.Terminal.slack,
          Bool.false_eq_true, ↓reduceIte, p, e, Equiv.coe_fn_mk] <;> rw [hd1, hH, hcorner]
    constructor
    · exact PEqualNP.Outside.L_pcx_628.Transfer.simulate G G (H A) (H zero) p p hconn hconn hunitA hunitZ hinj
        hmatch hcols E c goal B
    · exact PEqualNP.Outside.L_pcx_628.Transfer.simulate G G (H zero) (H A) p p hconn hconn hunitZ hunitA hinj
        (fun up => PEqualNP.Outside.L_pcx_628.Compare.match_symm (hmatch up))
        (fun i => (hcols i).symm) E c goal B
  · let M := 30 * r + 1
    let m := 2 * M + 3
    have hm : m + 2 ≤ 60 * r + 7 := by omega
    let ew := PEqualNP.Outside.L_pcx_628.extEquiv M
    let d : PEqualNP.Outside.L_pcx_628.Terminal.P 1 ⊕ PEqualNP.Outside.L_pcx_628.Probe.extra 1 M ≃ Fin 2 ⊕ Fin m :=
      PEqualNP.Outside.L_pcx_628.Probe.rename ew
    let F0 : PEqualNP.Outside.L_pcx_628.Terminal.P 1 → Fin 3 := fun i => F zero (corner i)
    let E_raw : SimpleGraph (PEqualNP.Outside.L_pcx_628.Probe.labels 1 M) :=
      SimpleGraph.fromRel (PEqualNP.Outside.L_pcx_628.Probe.relation F0 M)
    let E : SimpleGraph (Fin 2 ⊕ Fin m) := E_raw.comap d.symm
    let c : Fin 2 ⊕ Fin m → Fin 3 :=
      fun x => PEqualNP.Outside.L_pcx_628.Probe.coloring F0 (fun _ => 0) (d.symm x)
    let goal : Fin r → Fin r → Fin 6 → Fin 2 ⊕ Fin m → Fin 3 :=
      fun i j l x => PEqualNP.Outside.L_pcx_628.Probe.coloring F0 (PEqualNP.Outside.L_pcx_628.goals6 r i j l) (d.symm x)
    let price : Mat → Fin r → Fin r → Fin 6 → ℕ :=
      fun A i j l => (∑ v, PEqualNP.Outside.L_pcx_628.Terminal.loadAt G corner (H A)
        (PEqualNP.Outside.L_pcx_628.goals6 r i j l) v) +
        PEqualNP.Outside.L_pcx_628.PhysicalTest.tailCost (PEqualNP.Outside.L_pcx_628.goals6 r i j l)
    let readBit : Fin r → Fin r → (Fin 6 → ℕ) → Bool := fun i j p =>
      let phi : Fin 6 → ℤ := fun l =>
        (p l : ℤ) - (PEqualNP.Outside.L_pcx_628.PhysicalTest.tailCost (PEqualNP.Outside.L_pcx_628.goals6 r i j l) : ℤ)
      decide (((phi 3 + phi 4 - phi 5) - (phi 1 + phi 2 - phi 0)) = 1)
    refine ⟨m, hm, E, c, goal, price, readBit, ?_, ?_, ?_⟩
    · have hraw := PEqualNP.Outside.L_pcx_628.raw_connected F0 M
      refine ⟨fun u v => ?_⟩
      obtain ⟨w⟩ := hraw (d.symm u) (d.symm v)
      let hom : SimpleGraph.Hom E_raw E :=
        ⟨d, fun hab => by
          change E_raw.Adj (d.symm (d _)) (d.symm (d _))
          simpa using hab⟩
      have hw := w.map hom
      change E.Walk (d (d.symm u)) (d (d.symm v)) at hw
      rw [d.apply_symm_apply, d.apply_symm_apply] at hw
      exact ⟨hw⟩
    · intro A i j l B
      have hchange :
          test 2 m corner E (F A) c (goal i j l) B ↔
          PEqualNP.Outside.L_pcx_628.Probe.query G (H A) corner E_raw
            (PEqualNP.Outside.L_pcx_628.Probe.coloring F0 (fun _ => 0))
            (PEqualNP.Outside.L_pcx_628.Probe.coloring F0 (PEqualNP.Outside.L_pcx_628.goals6 r i j l)) B := by
        constructor
        · intro hq
          apply PEqualNP.Outside.L_pcx_628.Probe.change_names ew.symm G (H A) corner E E_raw
            c (goal i j l)
            (PEqualNP.Outside.L_pcx_628.Probe.coloring F0 (fun _ => 0))
            (PEqualNP.Outside.L_pcx_628.Probe.coloring F0 (PEqualNP.Outside.L_pcx_628.goals6 r i j l)) B
            (fun _ _ hxy => hxy)
            (fun x => by simp [c, d, PEqualNP.Outside.L_pcx_628.Probe.rename])
            (fun x => by simp [goal, d, PEqualNP.Outside.L_pcx_628.Probe.rename])
            hq
        · intro hq
          apply PEqualNP.Outside.L_pcx_628.Probe.change_names ew G (H A) corner E_raw E
            (PEqualNP.Outside.L_pcx_628.Probe.coloring F0 (fun _ => 0))
            (PEqualNP.Outside.L_pcx_628.Probe.coloring F0 (PEqualNP.Outside.L_pcx_628.goals6 r i j l))
            c (goal i j l) B
            (by
              intro x y hxy
              change E_raw.Adj (d.symm (d x)) (d.symm (d y)) at hxy
              simpa [d] using hxy)
            (fun x => by simp [c, d])
            (fun x => by simp [goal, d])
            hq
      have hFA : (fun a => PEqualNP.Outside.L_pcx_628.PhysicalTest.tone (H A (corner a))) = F0 := by
        funext a
        have hb : (corner a).1.val = 0 ∨ (corner a).2.val = 0 ∨
            (corner a).1.val + 1 = side ∨ (corner a).2.val + 1 = side := Or.inr (Or.inl rfl)
        exact congrArg PEqualNP.Outside.L_pcx_628.PhysicalTest.tone (PEqualNP.Outside.L_pcx_628.gridH_boundary r A (corner a) hb)
      have hexp := PEqualNP.Outside.L_pcx_628.Probe.experiment G (H A) corner
        (PEqualNP.Outside.L_pcx_628.goals6 r i j l) M B
      change PEqualNP.Outside.L_pcx_628.Probe.query G (H A) corner
        (SimpleGraph.fromRel (PEqualNP.Outside.L_pcx_628.Probe.relation
          (fun a => PEqualNP.Outside.L_pcx_628.PhysicalTest.tone (H A (corner a))) M)) _ _ B ↔ _ at hexp
      rw [hFA] at hexp
      have hhs : ∀ a, PEqualNP.Outside.L_pcx_628.goals6 r i j l a ≤ M := by
        intro a
        fin_cases a <;>
        · dsimp [PEqualNP.Outside.L_pcx_628.goals6, M]
          have hi := i.isLt
          have hj := j.isLt
          split_ifs <;> omega
      have hopt := PEqualNP.Outside.L_pcx_628.Terminal.optimized G corner (H A) hconn
        (PEqualNP.Outside.L_pcx_628.gridH_unit r A) (PEqualNP.Outside.L_pcx_628.goals6 r i j l) hhs B
      have hfit : PEqualNP.Outside.L_pcx_628.Clamp.fits G corner
          (fun a => H A (corner a) + 2 * (PEqualNP.Outside.L_pcx_628.goals6 r i j l a : ℤ)) := by
        intro a b
        have hc0 : H A (corner 0) = 0 := by
          change PEqualNP.Outside.L_pcx_628.gridH r A (corner 0) = 0
          rw [PEqualNP.Outside.L_pcx_628.gridH_boundary r A (corner 0) (Or.inl rfl)]
          unfold PEqualNP.Outside.L_pcx_628.gridH
          simp [corner]
        have hc1 : H A (corner 1) = 1 := by
          change PEqualNP.Outside.L_pcx_628.gridH r A (corner 1) = 1
          rw [PEqualNP.Outside.L_pcx_628.gridH_boundary r A (corner 1) (Or.inr (Or.inl rfl))]
          unfold PEqualNP.Outside.L_pcx_628.gridH
          have hsum : ((corner 1).1.val + (corner 1).2.val) % 2 = 1 := by simp [corner]; omega
          simp [hsum]
        have hd01 : (G.dist (corner 0) (corner 1) : ℤ) = 30 * r + 1 := by
          rw [PEqualNP.Outside.L_pcx_628.gridGraph_dist side hside]
          simp [corner, Nat.dist]
        have hd10 : (G.dist (corner 1) (corner 0) : ℤ) = 30 * r + 1 := by
          rw [G.dist_comm]; exact hd01
        have hi := i.isLt
        have hj := j.isLt
        have ha : a = 0 ∨ a = 1 := by cases a with | mk k hk => interval_cases k <;> simp
        have hb : b = 0 ∨ b = 1 := by cases b with | mk k hk => interval_cases k <;> simp
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp
        · dsimp only
          rw [hc0, hc1, hd01]
          dsimp [PEqualNP.Outside.L_pcx_628.goals6]
          split_ifs <;> rw [abs_le] <;> omega
        · dsimp only
          rw [hc0, hc1, hd10]
          dsimp [PEqualNP.Outside.L_pcx_628.goals6]
          split_ifs <;> rw [abs_le] <;> omega
        · simp
      have htones : (PEqualNP.Outside.L_pcx_628.PhysicalTest.tone ∘ H A) = F A := rfl
      rw [htones] at hopt
      refine hchange.trans (hexp.trans (hopt.trans ?_))
      simp [hfit, price]
    · intro A i j
      dsimp only [readBit]
      let s0 := 15 * i.val + 15 * j.val + 3
      let s1 := 15 * r + 15 * j.val - 15 * i.val - 1
      let a0 := fun v : V => PEqualNP.Outside.L_pcx_628.Terminal.slack G corner (H A) 0 v
      let a1 := fun v : V => PEqualNP.Outside.L_pcx_628.Terminal.slack G corner (H A) 1 v
      have hterm (v : V) :
          ((max (s0 + 2 - a0 v) (s1 + 1 - a1 v) + max (s0 + 1 - a0 v) (s1 + 2 - a1 v) : ℤ) -
            max (s0 + 2 - a0 v) (s1 + 2 - a1 v)) -
          ((max (s0 + 1 - a0 v) (s1 - a1 v) + max (s0 - a0 v) (s1 + 1 - a1 v) : ℤ) -
            max (s0 - a0 v) (s1 - a1 v)) =
          if a0 v = s0 + 1 ∧ a1 v = s1 + 1 then 1 else 0 :=
        PEqualNP.Outside.L_pcx_628.diff_cell_identity s0 s1 (a0 v) (a1 v)
      have hsum_eq :
          (((∑ v, PEqualNP.Outside.L_pcx_628.Terminal.loadAt G corner (H A) (PEqualNP.Outside.L_pcx_628.goals6 r i j 3) v : ℤ) +
            (∑ v, PEqualNP.Outside.L_pcx_628.Terminal.loadAt G corner (H A) (PEqualNP.Outside.L_pcx_628.goals6 r i j 4) v : ℤ) -
            (∑ v, PEqualNP.Outside.L_pcx_628.Terminal.loadAt G corner (H A) (PEqualNP.Outside.L_pcx_628.goals6 r i j 5) v : ℤ)) -
           ((∑ v, PEqualNP.Outside.L_pcx_628.Terminal.loadAt G corner (H A) (PEqualNP.Outside.L_pcx_628.goals6 r i j 1) v : ℤ) +
            (∑ v, PEqualNP.Outside.L_pcx_628.Terminal.loadAt G corner (H A) (PEqualNP.Outside.L_pcx_628.goals6 r i j 2) v : ℤ) -
            (∑ v, PEqualNP.Outside.L_pcx_628.Terminal.loadAt G corner (H A) (PEqualNP.Outside.L_pcx_628.goals6 r i j 0) v : ℤ))) =
          ((Finset.univ.filter fun v : V => a0 v = s0 + 1 ∧ a1 v = s1 + 1).card : ℤ) := by
        have hsum_l (l : Fin 6) :
            (∑ v : V, (PEqualNP.Outside.L_pcx_628.Terminal.loadAt G corner (H A) (PEqualNP.Outside.L_pcx_628.goals6 r i j l) v : ℤ)) =
              ∑ v : V, ((max (PEqualNP.Outside.L_pcx_628.goals6 r i j l 0 - a0 v)
                  (PEqualNP.Outside.L_pcx_628.goals6 r i j l 1 - a1 v) : Nat) : ℤ) :=
          Finset.sum_congr rfl (fun v _ =>
            congrArg (Nat.cast : Nat → ℤ) (PEqualNP.Outside.L_pcx_628.loadAt_two r A (PEqualNP.Outside.L_pcx_628.goals6 r i j l) v))
        rw [hsum_l 3, hsum_l 4, hsum_l 5, hsum_l 1, hsum_l 2, hsum_l 0]
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        have heach : ∀ v ∈ (Finset.univ : Finset V),
            ((((max (PEqualNP.Outside.L_pcx_628.goals6 r i j 3 0 - a0 v) (PEqualNP.Outside.L_pcx_628.goals6 r i j 3 1 - a1 v) : Nat) : ℤ) +
              ((max (PEqualNP.Outside.L_pcx_628.goals6 r i j 4 0 - a0 v) (PEqualNP.Outside.L_pcx_628.goals6 r i j 4 1 - a1 v) : Nat) : ℤ) -
              ((max (PEqualNP.Outside.L_pcx_628.goals6 r i j 5 0 - a0 v) (PEqualNP.Outside.L_pcx_628.goals6 r i j 5 1 - a1 v) : Nat) : ℤ)) -
             (((max (PEqualNP.Outside.L_pcx_628.goals6 r i j 1 0 - a0 v) (PEqualNP.Outside.L_pcx_628.goals6 r i j 1 1 - a1 v) : Nat) : ℤ) +
              ((max (PEqualNP.Outside.L_pcx_628.goals6 r i j 2 0 - a0 v) (PEqualNP.Outside.L_pcx_628.goals6 r i j 2 1 - a1 v) : Nat) : ℤ) -
              ((max (PEqualNP.Outside.L_pcx_628.goals6 r i j 0 0 - a0 v) (PEqualNP.Outside.L_pcx_628.goals6 r i j 0 1 - a1 v) : Nat) : ℤ))) =
            if a0 v = s0 + 1 ∧ a1 v = s1 + 1 then (1 : ℤ) else 0 := by
          intro v _
          simpa [PEqualNP.Outside.L_pcx_628.goals6, s0, s1] using hterm v
        rw [Finset.sum_congr rfl heach]
        simp [Finset.sum_boole]
      have hcnt := PEqualNP.Outside.L_pcx_628.count_eq_bit r hr A i j
      have hphi (l : Fin 6) :
          (price A i j l : ℤ) - (PEqualNP.Outside.L_pcx_628.PhysicalTest.tailCost (PEqualNP.Outside.L_pcx_628.goals6 r i j l) : ℤ) =
          (∑ v, PEqualNP.Outside.L_pcx_628.Terminal.loadAt G corner (H A) (PEqualNP.Outside.L_pcx_628.goals6 r i j l) v : ℤ) := by
        simp only [price]
        push_cast
        omega
      simp only [hphi, hsum_eq]
      have hcnt' : ((Finset.univ.filter fun v : V => a0 v = s0 + 1 ∧ a1 v = s1 + 1).card : ℤ) =
          if A i j then (1 : ℤ) else 2 := by
        exact_mod_cast hcnt
      rw [hcnt']
      cases A i j <;> decide
