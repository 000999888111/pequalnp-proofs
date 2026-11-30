import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_94317

/-! Copied from the merged file `PEqualNP.Outside.L_meta_18508` (only its namespace is renamed), up to `namespace T2`. -/

namespace L_meta_18508

abbrev Gates := ℕ → Bool × ℕ × ℕ

def bin (op a b : Bool) := if op then a && b else a || b

def val (S : Finset ℕ) (g : Gates) (x : ℕ → Bool) (w : ℕ) : Bool :=
  if w ∈ S then bin (g w).1
    (if (g w).2.1 < w then val S g x (g w).2.1 else false)
    (if (g w).2.2 < w then val S g x (g w).2.2 else false)
  else x w
termination_by w

def Good (H : ℕ) (S : Finset ℕ) (g : Gates) : Prop :=
  ∀ w ∈ S, H ≤ w ∧ (g w).2.1 < w ∧ (g w).2.2 < w

theorem vin {S : Finset ℕ} {g : Gates} {x : ℕ → Bool} {w H : ℕ} (h : Good H S g) (hw : w ∈ S) :
    val S g x w = bin (g w).1 (val S g x (g w).2.1) (val S g x (g w).2.2) := by
  rw [val, ite_eq_left hw, ite_eq_left (h w hw).2.1, ite_eq_left (h w hw).2.2]

theorem vout {S : Finset ℕ} {g : Gates} {x : ℕ → Bool} {w : ℕ} (hw : w ∉ S) : val S g x w = x w := by
  rw [val, ite_eq_right hw]

def lport (i : ℕ) := 2 * i + 2

def rport (i : ℕ) := 2 * i + 3

def point (M : Finset ℕ) (u v w : ℕ) : Bool :=
  decide (w = 0 ∨ w = lport u ∨ w = rport v ∨ (u ∉ M ∧ w = rport u) ∨ (v ∉ M ∧ w = lport v))

def Solves (K M S : Finset ℕ) (g : Gates) (o : ℕ) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, val S g (point M u v) o = decide (u ≠ v)

def Dark (K S : Finset ℕ) (g : Gates) (w : ℕ) : Prop :=
  ∀ i ∈ K, val S g (point ∅ i i) w = false

def Normal (K S : Finset ℕ) (g : Gates) : Prop :=
  ∀ w ∈ S, Dark K S g (g w).2.1 ∨ Dark K S g (g w).2.2 → Dark K S g w

def Alias (K M S : Finset ℕ) (g : Gates) (w : ℕ) : Prop :=
  ∃ t < w, ∀ u ∈ K, ∀ v ∈ K, val S g (point M u v) w = val S g (point M u v) t


theorem nrDiag (M : Finset ℕ) (i : ℕ) : point M i i = point ∅ i i := by
  funext w
  unfold point
  congr 1
  apply propext
  tauto

def nrAlias (t b w : ℕ) := if w = t then b else w

theorem nrAliasLe {b t : ℕ} (hb : b < t) (w : ℕ) : nrAlias t b w ≤ w := by
  by_cases hw : w = t <;> simp [nrAlias, hw, hb.le]

def nrSet (S : Finset ℕ) (t f : ℕ) := insert f (S.erase t)

def nrGate (g : Gates) (t b d o f : ℕ) : Gates := fun w =>
  if w = f then (false, d, nrAlias t b o)
  else ((g w).1, nrAlias t b (g w).2.1, nrAlias t b (g w).2.2)

theorem nrEval {H t b d o f : ℕ} {S : Finset ℕ} {g : Gates}
    (hg : Good H S g) (hT : Good H (nrSet S t f) (nrGate g t b d o f)) (hb : b < t)
    (hv : ∀ x, val S g x t = (val S g x d || val S g x b)) (x : ℕ → Bool) (w : ℕ) :
    w < f → (w < t ∨ val S g x d = false) →
      val (nrSet S t f) (nrGate g t b d o f) x (nrAlias t b w) = val S g x w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hwf hx
    by_cases hwt : w = t
    · subst w
      have hd : val S g x d = false := hx.resolve_left (Nat.lt_irrefl _)
      have hB := ih b hb (hb.trans hwf) (Or.inl hb)
      simpa [nrAlias, hb.ne, hv x, hd] using hB
    · rw [show nrAlias t b w = w by simp [nrAlias, hwt]]
      by_cases hw : w ∈ S
      · have hnew : w ∈ nrSet S t f := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwt, hw⟩)
        rw [vin hT hnew, vin hg hw]
        simp only [nrGate, ite_eq_right hwf.ne]
        have hrec (c : ℕ) (hc : c < w) := ih c hc (hc.trans hwf) (hx.imp_left (fun h => hc.trans h))
        rw [hrec _ (hg w hw).2.1, hrec _ (hg w hw).2.2]
      · have hnew : w ∉ nrSet S t f := by simp [nrSet, hwf.ne, hw]
        rw [vout hnew, vout hw]

theorem nrChoice {K S : Finset ℕ} {g : Gates} {H t : ℕ} (hg : Good H S g) (ht : t ∈ S)
    (hc : Dark K S g (g t).2.1 ∨ Dark K S g (g t).2.2) (hn : ¬Dark K S g t) :
    ∃ d b : ℕ, d < t ∧ b < t ∧ Dark K S g d ∧
      ∀ x, val S g x t = (val S g x d || val S g x b) := by
  have hop : (g t).1 = false := by
    cases hh : (g t).1 with
    | false => rfl
    | true =>
      exfalso
      apply hn
      intro i hi
      rw [vin hg ht, hh]
      rcases hc with hd | hd <;> simp [bin, hd i hi]
  rcases hc with hd | hd
  · refine ⟨(g t).2.1, (g t).2.2, (hg t ht).2.1, (hg t ht).2.2, hd, ?_⟩
    intro x
    rw [vin hg ht, hop]
    rfl
  · refine ⟨(g t).2.2, (g t).2.1, (hg t ht).2.2, (hg t ht).2.1, hd, ?_⟩
    intro x
    rw [vin hg ht, hop]
    exact Bool.or_comm _ _

noncomputable def nrLit (K S : Finset ℕ) (g : Gates) : Finset ℕ := by
  classical
  exact S.filter (fun w => ¬Dark K S g w)

theorem nrStep {K M S : Finset ℕ} {g : Gates} {H o : ℕ}
    (hg : Good H S g) (hs : Solves K M S g o) (hn : ¬Normal K S g) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ, Good H T h ∧ Solves K M T h p ∧
      T.card ≤ S.card ∧ (nrLit K T h).card < (nrLit K S g).card := by
  classical
  unfold Normal at hn
  push Not at hn
  obtain ⟨t, ht, hc, hnt⟩ := hn
  obtain ⟨d, b, hdt, hbt, hdark, hv⟩ := nrChoice hg ht hc hnt
  let f := S.sup id + o + H + 1
  have hf (w : ℕ) (hw : w ∈ S) : w < f := by
    have hh : id w ≤ S.sup id := Finset.le_sup hw
    change w ≤ S.sup id at hh
    dsimp [f]
    omega
  have hof : o < f := by dsimp [f]; omega
  have hHf : H ≤ f := by dsimp [f]; omega
  have hdf : d < f := hdt.trans (hf t ht)
  let T := nrSet S t f
  let h := nrGate g t b d o f
  have hT : Good H T h := by
    intro w hw
    change w ∈ insert f (S.erase t) at hw
    rcases Finset.mem_insert.mp hw with he | he
    · subst w
      simpa [h, nrGate] using And.intro hHf (And.intro hdf ((nrAliasLe hbt o).trans_lt hof))
    · have hws := (Finset.mem_erase.mp he).2
      have hwf := (hf w hws).ne
      obtain ⟨hH, ha, hb⟩ := hg w hws
      simpa [h, nrGate, hwf] using And.intro hH (And.intro ((nrAliasLe hbt _).trans_lt ha) ((nrAliasLe hbt _).trans_lt hb))
  have heq (x : ℕ → Bool) (w : ℕ) (hwf : w < f) (hx : w < t ∨ val S g x d = false) :
      val T h x (nrAlias t b w) = val S g x w :=
    nrEval hg hT hbt hv x w hwf hx
  have hdeq (x : ℕ → Bool) : val T h x d = val S g x d := by
    simpa only [nrAlias, ite_eq_right hdt.ne] using heq x d hdf (Or.inl hdt)
  have hfT : f ∈ T := Finset.mem_insert_self _ _
  have hfeq (x : ℕ → Bool) : val T h x f = (val S g x d || val T h x (nrAlias t b o)) := by
    rw [vin hT hfT]
    simp [h, nrGate, bin, hdeq]
  have hsol : Solves K M T h f := by
    intro u hu v hw
    let x := point M u v
    change val T h x f = _
    rw [hfeq]
    cases hdx : val S g x d with
    | false =>
      rw [Bool.false_or, heq x o hof (Or.inr hdx)]
      exact hs u hu v hw
    | true =>
      have huv : u ≠ v := by
        intro he
        have hx : x = point ∅ u u := by change point M u v = _; rw [← he, nrDiag]
        rw [hx, hdark u hu] at hdx
        contradiction
      simp [huv]
  have hfdark : Dark K T h f := by
    intro i hi
    simpa only [nrDiag M i, ne_self_iff_false, decide_false] using hsol i hi i hi
  have hsub : nrLit K T h ⊆ (nrLit K S g).erase t := by
    intro w hw
    obtain ⟨hwT, hnw⟩ := Finset.mem_filter.mp hw
    rcases Finset.mem_insert.mp hwT with he | he
    · exact (hnw (he ▸ hfdark)).elim
    · obtain ⟨hwt, hws⟩ := Finset.mem_erase.mp he
      apply Finset.mem_erase.mpr
      refine ⟨hwt, Finset.mem_filter.mpr ⟨hws, ?_⟩⟩
      intro hd
      apply hnw
      intro i hi
      have hval := heq (point ∅ i i) w (hf w hws) (Or.inr (hdark i hi))
      simpa only [nrAlias, ite_eq_right hwt, hd i hi] using hval
  have hcs : T.card ≤ S.card := by
    exact (Finset.card_insert_le f (S.erase t)).trans (Finset.card_erase_add_one ht).le
  have htLit : t ∈ nrLit K S g := Finset.mem_filter.mpr ⟨ht, hnt⟩
  exact ⟨T, h, f, hT, hsol, hcs, (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem htLit)⟩

theorem nrNormalize {n : ℕ} {K M S : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ,
      Good (2*n+2) T h ∧ Solves K M T h p ∧ Normal K T h ∧ T.card ≤ S.card := by
  classical
  generalize hq : (nrLit K S g).card = q
  induction q using Nat.strong_induction_on generalizing S g o with
  | ind q ih =>
    by_cases hn : Normal K S g
    · exact ⟨S, g, o, hg, hs, hn, le_rfl⟩
    · obtain ⟨T, h, p, hT, hsol, hle, hlt⟩ := nrStep hg hs hn
      obtain ⟨U, k, a, hU, hsol', hnorm, hle'⟩ := ih _ (hlt.trans_le hq.le) hT hsol rfl
      exact ⟨U, k, a, hU, hsol', hnorm, hle'.trans hle⟩

def crPort (b : Bool) (i : ℕ) := if b then rport i else lport i

def crOriented (M : Finset ℕ) (b : Bool) (u v : ℕ) := if b then point M v u else point M u v

def crSide (M : Finset ℕ) (b : Bool) (u w : ℕ) := w = crPort b u ∨ (u ∉ M ∧ w = crPort (!b) u)

theorem crHit {M : Finset ℕ} {b : Bool} {u v w : ℕ} : crOriented M b u v w = true ↔ w = 0 ∨ crSide M b u w ∨ crSide M (!b) v w := by
  cases b <;> simp [crOriented, point, crSide, crPort] <;> tauto

theorem crEq {b c : Bool} {i j : ℕ} : crPort b i = crPort c j ↔ b = c ∧ i = j := by
  cases b <;> cases c <;> simp [crPort, lport, rport] <;> omega

theorem crNeZero (b : Bool) (i : ℕ) : crPort b i ≠ 0 := by cases b <;> simp [crPort, lport, rport]

theorem crDiag {i w : ℕ} {b : Bool} : point ∅ i i w = true ↔ w = 0 ∨ w = crPort b i ∨ w = crPort (!b) i := by
  cases b <;> simp [point, crPort] <;> tauto

theorem crDiagM {M : Finset ℕ} {i : ℕ} : point M i i = point ∅ i i := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp [point]; tauto

theorem crSolve {K M S : Finset ℕ} {g : Gates} {o : ℕ} (hs : Solves K M S g o) {b : Bool} {i j : ℕ} (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) : val S g (crOriented M b i j) o = true := by
  cases b <;> simp [crOriented, hs i hi j hj, hs j hj i hi, hij, Ne.symm hij]

theorem crDout {K M S : Finset ℕ} {g : Gates} {o : ℕ} (hs : Solves K M S g o) {i : ℕ} (hi : i ∈ K) : val S g (point ∅ i i) o = false := by simpa [crDiagM] using hs i hi i hi

theorem crAgainst {M : Finset ℕ} {b : Bool} {i j w : ℕ} (hi : i ∈ M) (hw : w ≠ crPort b i) (hx : crOriented M b i j w = true) : point ∅ j j w = true := by
  apply (crDiag (b := b)).2
  rw [crHit] at hx
  simp [crSide, hi, hw] at hx
  tauto

theorem crOff {M : Finset ℕ} {b : Bool} {i j : ℕ} (hi : i ∈ M) (hij : i ≠ j) : crOriented M b i j (crPort (!b) i) = false := by
  apply Bool.eq_false_iff.mpr
  simp [crHit, crSide, crEq, crNeZero, hi, hij]

theorem crGone {M : Finset ℕ} {b : Bool} {i u v : ℕ} (hu : u ≠ i) (hv : v ≠ i) : point M u v (crPort b i) = false := by
  cases b <;> simp [crPort, point, lport, rport] <;> omega

theorem crDiagPort (b : Bool) (i : ℕ) : point ∅ i i (crPort b i) = true := (crDiag (b := b)).2 (Or.inr (Or.inl rfl))

theorem crMerge {M : Finset ℕ} {b : Bool} {i u v : ℕ} (hp : point (M.erase i) u v (crPort b i) = true) {w : ℕ} (hw : point ∅ i i w = true) : point (M.erase i) u v w = true := by
  have h : u = i ∨ v = i := by by_contra! h; simp [crGone h.1 h.2] at hp
  rcases h with rfl | rfl <;> rcases (crDiag (b := false)).1 hw with rfl | rfl | rfl <;> simp [point, crPort]

def crReads (g : Gates) (t p : ℕ) := (g t).2.1 = p ∨ (g t).2.2 = p

theorem crView {g : Gates} {t p : ℕ} (h : crReads g t p) : ∃ W, ((g t).2.1 = p ∧ (g t).2.2 = W) ∨ ((g t).2.1 = W ∧ (g t).2.2 = p) := by
  rcases h with h | h
  · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨rfl, h⟩⟩

theorem crEval {H S g t p W} (hg : Good H S g) (ht : t ∈ S) (hf : ((g t).2.1 = p ∧ (g t).2.2 = W) ∨ ((g t).2.1 = W ∧ (g t).2.2 = p)) (x : ℕ → Bool) : val S g x t = bin (g t).1 (val S g x p) (val S g x W) := by
  rw [vin hg ht]; rcases hf with h | h <;> rw [h.1, h.2]
  cases (g t).1 <;> simp [bin, Bool.and_comm, Bool.or_comm]

theorem crLess {H S g t p W} (hg : Good H S g) (ht : t ∈ S) (hf : ((g t).2.1 = p ∧ (g t).2.2 = W) ∨ ((g t).2.1 = W ∧ (g t).2.2 = p)) : p < t ∧ W < t := by
  obtain ⟨_, ha, hb⟩ := hg t ht
  rcases hf with h | h <;> grind

theorem crCut {H S g} (hg : Good H S g) {x y : ℕ → Bool} {B : ℕ → Prop} {d : ℕ}
    (hraw : ∀ w, ¬B w → w ∉ S → x w = true → y w = true)
    (hgate : ∀ w ∈ S, w ≤ d → ¬B w → (B (g w).2.1 ∨ B (g w).2.2) → val S g x w = true → val S g y w = true)
    {w : ℕ} (hd : w ≤ d) (hw : ¬B w) (hx : val S g x w = true) : val S g y w = true := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hS : w ∈ S
    · by_cases ha : B (g w).2.1 ∨ B (g w).2.2
      · exact hgate w hS hd hw ha hx
      · push Not at ha
        obtain ⟨_, hl, hr⟩ := hg w hS
        have l := ih _ hl (by omega) ha.1
        have r := ih _ hr (by omega) ha.2
        rw [vin hg hS] at hx ⊢
        cases ho : (g w).1 <;> simp [bin, ho] at hx ⊢ <;> tauto
    · rw [vout hS] at hx ⊢; exact hraw _ hw hS hx

theorem crMono {H S g} (hg : Good H S g) {x y : ℕ → Bool} (h : ∀ w, x w = true → y w = true) {w : ℕ} (hx : val S g x w = true) : val S g y w = true :=
  crCut (B := fun _ => False) hg (fun w _ _ => h w) (by simp) (Nat.le_refl _) (by simp) hx

theorem crRaw {n S g i} (hg : Good (2*n+2) S g) (hi : i ∈ Finset.range n) (b : Bool) : crPort b i ∉ S := by
  intro h; have hz := (hg _ h).1; have := Finset.mem_range.mp hi
  cases b <;> simp [crPort, lport, rport] at hz <;> omega

theorem crZero {n S g} (hg : Good (2*n+2) S g) : 0 ∉ S := by intro h; have := (hg _ h).1; omega

theorem crTwo {K : Finset ℕ} {i : ℕ} (hi : i ∈ K) (h3 : 3 ≤ K.card) : ∃ j ∈ K, ∃ k ∈ K, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  have hc : 1 < (K.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hc
  exact ⟨j, (Finset.mem_erase.mp hj).2, k, (Finset.mem_erase.mp hk).2, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp hk).1, hjk⟩

theorem crOutput {K M S g o i j} (hs : Solves K M S g o) (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) : o ∈ S := by
  by_contra ho
  have hx := crSolve (b := false) hs hi hj hij
  rw [vout ho, crHit] at hx
  have a := crDout hs hi; have b := crDout hs hj
  rw [vout ho] at a b
  have aux (u : ℕ) (hu : point ∅ u u o = false) : ¬ (o = 0 ∨ o = crPort false u ∨ o = crPort true u) := fun h => by have := (crDiag (b := false)).2 h; simp_all
  have := aux i a; have := aux j b
  simp [crSide] at hx; tauto

theorem crSeen {n K M S g o i j} (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hi : i ∈ M) (him : i ∈ K) (hin : i ∈ Finset.range n) (hj : j ∈ K) (hij : i ≠ j) (b : Bool) : ∃ t ∈ S, crReads g t (crPort b i) := by
  by_contra! h
  have hout := crOutput hs him hj hij
  have ho : o ≠ crPort b i := fun e => crRaw hg hin b (e ▸ hout)
  have hz := crCut (B := fun w => w = crPort b i) hg (fun _ hw _ => crAgainst hi hw) (fun w hw _ _ hr => False.elim (h w hw hr)) (Nat.le_refl o) ho (crSolve (b := b) hs him hj hij)
  simp [crDout hs hj] at hz

theorem crKilled {n K M S g w p} (hg : Good (2*n+2) S g) (hw : w ∈ S) (hr : crReads g w p) (hz : ∀ u ∈ K, ∀ v ∈ K, val S g (point M u v) p = false) : Alias K M S g w := by
  obtain ⟨W, hf⟩ := crView hr
  obtain ⟨hp, hW⟩ := crLess hg hw hf
  cases he : (g w).1
  · refine ⟨W, hW, fun u hu v hv => ?_⟩; simp [crEval hg hw hf, hz u hu v hv, he, bin]
  · refine ⟨p, hp, fun u hu v hv => ?_⟩; simp [crEval hg hw hf, hz u hu v hv, he, bin]

theorem crDeadPort {n S g i w} {K M : Finset ℕ} (hg : Good (2*n+2) S g) (hin : i ∈ Finset.range n) (hw : w ∈ S) {b : Bool} (hr : crReads g w (crPort b i)) : Alias (K.erase i) (M.erase i) S g w := by
  apply crKilled hg hw hr
  intro u hu v hv; exact (vout (crRaw hg hin b)).trans (crGone (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1)

theorem crFour {S : Finset ℕ} {A : ℕ → Prop} {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (aa : A a) (ab : A b) (ac : A c) (ad : A d) : ∃ F : Finset ℕ, F ⊆ S ∧ 4 ≤ F.card ∧ ∀ w ∈ F, A w := by
  refine ⟨{a,b,c,d}, ?_, ?_, ?_⟩
  · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · simp [hab, hac, had, hbc, hbd, hcd]
  · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption

theorem crSame {H K M S g t p W} (hg : Good H S g) (ht : t ∈ S) (hf : ((g t).2.1 = p ∧ (g t).2.2 = W) ∨ ((g t).2.1 = W ∧ (g t).2.2 = p)) (heq : ∀ u ∈ K, ∀ v ∈ K, val S g (point M u v) p = val S g (point M u v) W) : Alias K M S g t := by
  refine ⟨W, (crLess hg ht hf).2, fun u hu v hv => ?_⟩
  rw [crEval hg ht hf, heq u hu v hv]; cases (g t).1 <;> simp [bin]

theorem crPair {n K S g t i} {M : Finset ℕ} (hg : Good (2*n+2) S g) (hin : i ∈ Finset.range n) (ht : t ∈ S) (hL : crReads g t (crPort false i)) (hR : crReads g t (crPort true i)) : Alias K (M.erase i) S g t := by
  obtain ⟨W, hf⟩ := crView hL
  have he : W = crPort true i := by unfold crReads at hR; rcases hf with h | h <;> simp [h.1, h.2, crEq] at hR <;> exact hR
  subst W
  apply crSame hg ht hf
  intro u hu v hv; rw [vout (crRaw hg hin false), vout (crRaw hg hin true)]
  apply Bool.eq_iff_iff.mpr; constructor <;> intro h <;> exact crMerge h (crDiagPort _ i)

theorem crForce {n K M S g o i b t} (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hi : i ∈ M) (him : i ∈ K) (hin : i ∈ Finset.range n) (honly : ∀ w ∈ S, crReads g w (crPort b i) → w = t) {j} (hj : j ∈ K) (hij : i ≠ j) : val S g (crOriented M b i j) t = true ∧ val S g (point ∅ j j) t = false := by
  have ho : o ≠ crPort b i := fun e => crRaw hg hin b (e ▸ crOutput hs him hj hij)
  have hh : ¬(val S g (crOriented M b i j) t = true → val S g (point ∅ j j) t = true) := by
    intro h
    have hz := crCut (B := fun w => w = crPort b i) hg (fun _ hw _ => crAgainst hi hw) (fun w hw _ _ hr => honly w hw hr ▸ h) (Nat.le_refl o) ho (crSolve (b := b) hs him hj hij)
    simp [crDout hs hj] at hz
  simpa using hh

theorem crRest {n M S g t W i b j} (hg : Good (2*n+2) S g) (hi : i ∈ M) (honly : ∀ w ∈ S, crReads g w (crPort b i) → w = t) (hlt : W < t) (hne : W ≠ crPort b i) (hx : val S g (crOriented M b i j) W = true) (k : ℕ) : val S g (crOriented (M.erase i) b k j) W = true := by
  apply crCut (B := fun w => w = crPort b i) hg _ _ (Nat.le_refl W) hne hx
  · intro w hw _ hp
    rw [crHit] at hp ⊢
    simp [crSide, hi, hw] at hp
    simp [crSide]
    grind
  · intro w hw hle _ hr
    have := honly w hw hr; omega

theorem crNotBoth {g : Gates} {S : Finset ℕ} {i w : ℕ} (h : ¬∃ w ∈ S, crReads g w (crPort false i) ∧ crReads g w (crPort true i)) (hw : w ∈ S) {b : Bool} (hp : crReads g w (crPort b i)) : ¬crReads g w (crPort (!b) i) := by
  intro hq; apply h; refine ⟨w, hw, ?_⟩; cases b <;> simp_all

theorem crAndHard {n K M S g o i b t W} (hK : K ⊆ Finset.range n) (hi : i ∈ M) (him : i ∈ K) (h3 : 3 ≤ K.card)
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hn : Normal K S g)
    (ht : t ∈ S) (hp : crReads g t (crPort b i)) (honly : ∀ w ∈ S, crReads g w (crPort b i) → w = t)
    (hnq : ¬crReads g t (crPort (!b) i))
    (hf : ((g t).2.1 = crPort b i ∧ (g t).2.2 = W) ∨ ((g t).2.1 = W ∧ (g t).2.2 = crPort b i))
    (hop : (g t).1 = true) (hW : W ≠ crPort b i) (hd : val S g (point ∅ i i) W = false) :
    ∃ F : Finset ℕ, F ⊆ S ∧ 4 ≤ F.card ∧ ∀ w ∈ F, Alias (K.erase i) (M.erase i) S g w := by
  have hin := hK him
  have hlt := (crLess hg ht hf).2
  have raw := crRaw hg hin b
  have qraw := crRaw hg hin (!b)
  obtain ⟨j, hj, k, hk, hji, hki, hjk⟩ := crTwo him h3
  have hpos (a : ℕ) (ha : a ∈ K) (hia : i ≠ a) : val S g (crOriented M b i a) W = true := by
    have h := (crForce hg hs hi him hin honly ha hia).1
    rw [crEval hg ht hf, hop] at h; exact (Bool.and_eq_true_iff.mp h).2
  have hgate : W ∈ S := by
    by_contra h
    have a := hpos j hj hji.symm; have c := hpos k hk hki.symm
    rw [vout h] at a c hd
    have hjd := (crDiag (b := b)).1 (crAgainst hi hW a)
    have hkd := (crDiag (b := b)).1 (crAgainst hi hW c)
    have h0 : W ≠ 0 := fun e => by simp [e, point] at hd
    rcases hjd with z | z | z <;> rcases hkd with y | y | y <;> first | exact h0 z | exact h0 y | exact hjk (crEq.mp (z.symm.trans y)).2
  have hOne (u : ℕ) (hu : u ∈ K.erase i) (v : ℕ) (hv : v ∈ K.erase i) : val S g (point (M.erase i) u v) W = true := by
    obtain ⟨hu', huK⟩ := Finset.mem_erase.mp hu
    obtain ⟨hv', hvK⟩ := Finset.mem_erase.mp hv
    cases b
    · exact crRest hg hi honly hlt hW (hpos v hvK hv'.symm) u
    · exact crRest hg hi honly hlt hW (hpos u huK hu'.symm) v
  have hAW : Alias (K.erase i) (M.erase i) S g W := by
    refine ⟨0, ?_, fun u hu v hv => ?_⟩
    · have := (hg W hgate).1; omega
    · simp [vout (crZero hg), point, hOne u hu v hv]
  have hDark : Dark K S g t := by
    intro a ha; rw [crEval hg ht hf, hop, vout raw]
    by_cases he : a = i
    · subst a; simp [hd, bin]
    · simp [crGone he he, bin]
  have hDead (u : ℕ) (hu : u ∈ K.erase i) (v : ℕ) (hv : v ∈ K.erase i) : val S g (point (M.erase i) u v) t = false := by
    simp [crEval hg ht hf, hop, bin, vout raw, crGone (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1]
  have hWq : ¬crReads g W (crPort (!b) i) := by
    intro h; obtain ⟨V, hv⟩ := crView h
    cases he : (g W).1
    · simp [crEval hg hgate hv, he, bin, vout qraw, crDiagPort] at hd
    · have hz := hpos j hj hji.symm
      simp [crEval hg hgate hv, he, bin, vout qraw, crOff hi hji.symm] at hz
  have ho : o ≠ t := by
    intro e; have hz := hs j hj k hk
    simp [e, hjk, crEval hg ht hf, hop, bin, vout raw, crGone hji hki] at hz
  have hor : o ≠ crPort b i := fun e => raw (e ▸ crOutput hs hj hk hjk)
  have hr : ∃ a ∈ S, crReads g a t ∧ ¬crReads g a (crPort (!b) i) := by
    by_contra! h
    have hnDark (a : ℕ) (ha : a ∈ S) (hat : crReads g a t) : Dark K S g a := by
      apply hn a ha; rcases hat with e | e
      · exact Or.inl (e ▸ hDark)
      · exact Or.inr (e ▸ hDark)
    have hz := crCut (B := fun w => w = crPort b i ∨ w = t) hg
      (fun _ hw _ => crAgainst hi (fun e => hw (Or.inl e)))
      (d := o) (x := crOriented M b i j) (y := point ∅ j j) (by
        intro a ha _ hao hr hx
        have hat : crReads g a t := by
          by_contra H
          have har : crReads g a (crPort b i) := by unfold crReads at H ⊢; tauto
          exact hao (Or.inr (honly a ha har))
        have haq := h a ha hat
        obtain ⟨V, hv⟩ := crView haq
        cases he : (g a).1
        · have hdi := hnDark a ha hat i him
          simp [crEval hg ha hv, he, bin, vout qraw, crDiagPort] at hdi
        · simp [crEval hg ha hv, he, bin, vout qraw, crOff hi hji.symm] at hx)
      (Nat.le_refl _) (not_or_intro hor ho) (crSolve (b := b) hs him hj hji.symm)
    simp [crDout hs hj] at hz
  obtain ⟨a, ha, hat, haq⟩ := hr
  obtain ⟨d, hdS, hdq⟩ := crSeen hg hs hi him hin hj hji.symm (!b)
  have hta : t < a := by obtain ⟨V, hv⟩ := crView hat; exact (crLess hg ha hv).1
  exact crFour hgate ht ha hdS (by omega) (by omega) (fun e => hWq (e ▸ hdq)) (by omega) (fun e => hnq (e ▸ hdq)) (fun e => haq (e ▸ hdq)) hAW (crDeadPort hg hin ht hp) (crKilled hg ha hat hDead) (crDeadPort hg hin hdS hdq)

theorem crUnique {n K M S g o i b t} (hK : K ⊆ Finset.range n) (hi : i ∈ M) (him : i ∈ K) (h3 : 3 ≤ K.card)
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hn : Normal K S g)
    (ht : t ∈ S) (hp : crReads g t (crPort b i)) (honly : ∀ w ∈ S, crReads g w (crPort b i) → w = t)
    (hnq : ¬crReads g t (crPort (!b) i)) :
    (∃ w ∈ S, Alias K (M.erase i) S g w) ∨ ∃ F : Finset ℕ, F ⊆ S ∧ 4 ≤ F.card ∧ ∀ w ∈ F, Alias (K.erase i) (M.erase i) S g w := by
  obtain ⟨W, hf⟩ := crView hp
  have hin := hK him
  have raw := crRaw hg hin b
  by_cases he : W = crPort b i
  · exact Or.inl ⟨t, ht, crSame hg ht hf (fun _ _ _ _ => congrArg _ he.symm)⟩
  have hsoft (hd : val S g (point ∅ i i) W = true) (u v : ℕ) (h : val S g (point (M.erase i) u v) (crPort b i) = true) : val S g (point (M.erase i) u v) W = true := by
    rw [vout raw] at h; exact crMono hg (fun _ => crMerge h) hd
  cases hop : (g t).1
  · have hnd : ¬Dark K S g W := by
      intro hd
      have hh : Dark K S g t := by
        apply hn t ht; rcases hf with h | h
        · exact Or.inr (h.2 ▸ hd)
        · exact Or.inl (h.1 ▸ hd)
      have h := hh i him
      simp [crEval hg ht hf, hop, bin, vout raw, crDiagPort] at h
    unfold Dark at hnd; push Not at hnd
    obtain ⟨a, ha, hwa⟩ := hnd
    have e : a = i := by
      by_contra h
      have hz := (crForce hg hs hi him hin honly ha (Ne.symm h)).2
      simp [crEval hg ht hf, hop, bin, hwa] at hz
    subst a
    refine Or.inl ⟨t, ht, W, (crLess hg ht hf).2, fun u hu v hv => ?_⟩
    rw [crEval hg ht hf, hop]
    have h := hsoft (by simpa using hwa) u v
    cases e : val S g (point (M.erase i) u v) (crPort b i) <;> simp_all [bin]
  · cases hd : val S g (point ∅ i i) W
    · exact Or.inr (crAndHard hK hi him h3 hg hs hn ht hp honly hnq hf hop he hd)
    · refine Or.inl ⟨t, ht, crPort b i, (crLess hg ht hf).1, fun u hu v hv => ?_⟩
      rw [crEval hg ht hf, hop]
      have h := hsoft hd u v
      cases e : val S g (point (M.erase i) u v) (crPort b i) <;> simp_all [bin]

theorem crStep {n : ℕ} {K M S : Finset ℕ} {g : Gates} {o i : ℕ} (hK : K ⊆ Finset.range n) (hM : M ⊆ K) (hi : i ∈ M) (h3 : 3 ≤ K.card) (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hn : Normal K S g) : (∃ w ∈ S, Alias K (M.erase i) S g w) ∨ ∃ F : Finset ℕ, F ⊆ S ∧ 4 ≤ F.card ∧ ∀ w ∈ F, Alias (K.erase i) (M.erase i) S g w := by
  have him := hM hi
  have hin := hK him
  by_cases hp : ∃ w ∈ S, crReads g w (crPort false i) ∧ crReads g w (crPort true i)
  · obtain ⟨w, hw, hl, hr⟩ := hp
    exact Or.inl ⟨w, hw, crPair hg hin hw hl hr⟩
  obtain ⟨j, hj, _, _, hji, _, _⟩ := crTwo him h3
  obtain ⟨a, ha, al⟩ := crSeen hg hs hi him hin hj hji.symm false
  obtain ⟨c, hc, cr⟩ := crSeen hg hs hi him hin hj hji.symm true
  by_cases au : ∀ w ∈ S, crReads g w (crPort false i) → w = a
  · exact crUnique hK hi him h3 hg hs hn ha al au (crNotBoth hp ha al)
  by_cases cu : ∀ w ∈ S, crReads g w (crPort true i) → w = c
  · exact crUnique hK hi him h3 hg hs hn hc cr cu (crNotBoth hp hc cr)
  push Not at au cu
  obtain ⟨b, hb, bl, hba⟩ := au
  obtain ⟨d, hd, dr, hdc⟩ := cu
  have dis : ∀ x ∈ S, crReads g x (crPort false i) → ∀ y, crReads g y (crPort true i) → x ≠ y := by
    intro x hx hl y hr e; subst y; exact hp ⟨_, hx, hl, hr⟩
  exact Or.inr (crFour ha hb hc hd hba.symm (dis a ha al c cr) (dis a ha al d dr) (dis b hb bl c cr) (dis b hb bl d dr) hdc.symm (crDeadPort hg hin ha al) (crDeadPort hg hin hb bl) (crDeadPort hg hin hc cr) (crDeadPort hg hin hd dr))

def bypass (F : Finset ℕ) (r : ℕ → ℕ) (w : ℕ) : ℕ :=
  if w ∈ F ∧ r w < w then bypass F r (r w) else w
termination_by w

theorem bypass_le (F : Finset ℕ) (r : ℕ → ℕ) (w : ℕ) : bypass F r w ≤ w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rw [bypass]
    split_ifs with hw
    · exact (ih _ hw.2).trans hw.2.le
    · rfl

theorem prune {H : ℕ} {K M S F : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good H S g) (hs : Solves K M S g o) (_hF : F ⊆ S) (ha : ∀ w ∈ F, Alias K M S g w) :
    ∃ h : Gates, ∃ p : ℕ, Good H (S \ F) h ∧ Solves K M (S \ F) h p := by
  classical
  let r (w : ℕ) := if hw : w ∈ F then (ha w hw).choose else w
  have hr w (hw : w ∈ F) : r w < w ∧ ∀ u ∈ K, ∀ v ∈ K,
      val S g (point M u v) w = val S g (point M u v) (r w) := by
    simpa only [r, dite_eq_left hw] using (ha w hw).choose_spec
  let d := bypass F r
  let h (w : ℕ) := ((g w).1, d (g w).2.1, d (g w).2.2)
  have hh : Good H (S \ F) h := by
    intro w hw
    have hw' := hg w (Finset.mem_sdiff.mp hw).1
    exact ⟨hw'.1, (bypass_le ..).trans_lt hw'.2.1, (bypass_le ..).trans_lt hw'.2.2⟩
  refine ⟨h, d o, hh, ?_⟩
  intro u hu v hv
  suffices ∀ w, val (S \ F) h (point M u v) (d w) = val S g (point M u v) w by
    rw [this, hs u hu v hv]
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hf : w ∈ F
    · have he : d w = d (r w) := by rw [show d w = bypass F r w from rfl, bypass, ite_eq_left ⟨hf, (hr w hf).1⟩]
      rw [he, ih _ (hr w hf).1, (hr w hf).2 u hu v hv]
    · have he : d w = w := by rw [show d w = bypass F r w from rfl, bypass, ite_eq_right (fun h => hf h.1)]
      rw [he]
      by_cases hw : w ∈ S
      · rw [vin hh (Finset.mem_sdiff.mpr ⟨hw, hf⟩), vin hg hw]
        change bin _ (val _ _ _ (d _)) (val _ _ _ (d _)) = _
        rw [ih _ (hg w hw).2.1, ih _ (hg w hw).2.2]
      · rw [vout hw, vout (fun (e : w ∈ S \ F) => hw (Finset.mem_sdiff.mp e).1)]

theorem bin_mono {op a b c d : Bool} (ha : a = true → c = true) (hb : b = true → d = true) :
    bin op a b = true → bin op c d = true := by
  cases op <;> simp [bin] <;> tauto

theorem val_mono {H S g} (hg : Good H S g) {x y : ℕ → Bool} (hxy : ∀ w, x w = true → y w = true) :
    ∀ w, val S g x w = true → val S g y w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w ∈ S
    · rw [vin hg hw, vin hg hw]
      exact bin_mono (ih _ (hg w hw).2.1) (ih _ (hg w hw).2.2)
    · simpa only [vout hw] using hxy w

theorem point_grow {M : Finset ℕ} {i u v w : ℕ} (ht : point M u v w = true) :
    point (M.erase i) u v w = true := by
  simp [point] at ht ⊢
  tauto

theorem point_diag (M : Finset ℕ) (i w : ℕ) : point M i i w = point ∅ i i w := by
  unfold point
  rw [decide_eq_decide]
  simp only [Finset.notMem_empty]
  tauto

theorem merge_solves {H K M S g o} (hg : Good H S g) (hs : Solves K M S g o) (i : ℕ) :
    Solves K (M.erase i) S g o := by
  intro u hu v hv
  have h0 := hs u hu v hv
  by_cases huv : u = v
  · subst v
    simpa only [funext (point_diag M u), funext (point_diag (M.erase i) u)] using h0
  · simpa only [decide_eq_true huv] using val_mono hg (fun _ => point_grow) o (by simpa [huv] using h0)

theorem delete_solves {H K M S g o} (hg : Good H S g) (hs : Solves K M S g o) (i : ℕ) :
    Solves (K.erase i) (M.erase i) S g o := by
  intro u hu v hv
  exact merge_solves hg hs i u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)

def plug (g : Gates) (z : ℕ) (t : Bool × ℕ × ℕ) : Gates := fun w => if w = z then t else g w

theorem plug_good {S H g} (hg : Good H S g) {z a b : ℕ} (hz : z ∉ S)
    (hzH : H ≤ z) (ha : a < z) (hb : b < z) (op : Bool) :
    Good H (insert z S) (plug g z (op, a, b)) := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · simpa [plug] using And.intro hzH (And.intro ha hb)
  · have hne : w ≠ z := fun e => hz (e ▸ hw)
    simpa [plug, hne] using hg w hw

theorem plug_old {S H g} (hg : Good H S g) {z a b : ℕ} {op : Bool}
    (hg' : Good H (insert z S) (plug g z (op,a,b))) (x : ℕ → Bool) (w : ℕ) (hw : w < z) :
    val (insert z S) (plug g z (op,a,b)) x w = val S g x w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    have hn := Nat.ne_of_lt hw
    by_cases h : w ∈ S
    · rw [vin hg' (Finset.mem_insert_of_mem h), vin hg h]
      simp only [plug, ite_eq_right hn]
      rw [ih _ (hg w h).2.1 ((hg w h).2.1.trans hw), ih _ (hg w h).2.2 ((hg w h).2.2.trans hw)]
    · rw [vout h, vout (by simp [hn,h] : w ∉ insert z S)]

theorem plug_new {S H g} (hg : Good H S g) {z a b : ℕ} {op : Bool} (ha : a < z) (hb : b < z)
    (hg' : Good H (insert z S) (plug g z (op,a,b))) (x : ℕ → Bool) :
    val (insert z S) (plug g z (op,a,b)) x z = bin op (val S g x a) (val S g x b) := by
  rw [vin hg' (Finset.mem_insert_self ..)]
  simp only [plug, ite_true]
  rw [plug_old hg hg' x a ha, plug_old hg hg' x b hb]

theorem point_full (u v w : ℕ) : point ∅ u v w = true ↔
    w = 0 ∨ w = lport u ∨ w = rport u ∨ w = lport v ∨ w = rport v := by
  simp only [point, decide_eq_true_eq, Finset.notMem_empty]
  tauto

theorem left_full (u v i : ℕ) : point ∅ u v (lport i) = true ↔ i = u ∨ i = v := by
  rw [point_full]
  unfold lport rport
  omega

def moved (H i j w : ℕ) := if w < H then
    if w = lport i ∨ w = rport i then 1 else if w = lport j ∨ w = rport j then H else w
  else w+1

theorem move_lt {H i j w k : ℕ} (_hH : 2 ≤ H) (hk : H ≤ k) (hw : w < k) : moved H i j w < k+1 := by
  unfold moved
  split_ifs <;> omega

theorem extend {n : ℕ} {K S : Finset ℕ} {i j o : ℕ} {g : Gates} (hK : K ⊆ Finset.range n)
    (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) (hg : Good (2*n+2) S g) (hs : Solves (K.erase i) ∅ S g o) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ, Good (2*n+2) T h ∧ Solves K ∅ T h p ∧ T.card ≤ S.card + 3 := by
  classical
  let H := 2*n+2
  have li : lport i < H := by have := Finset.mem_range.mp (hK hi); dsimp [lport,H]; omega
  have lj : lport j < H := by have := Finset.mem_range.mp (hK hj); dsimp [lport,H]; omega
  let m := moved H i j
  let T := insert H (S.image Nat.succ)
  let h : Gates := fun w => if w = H then (false,lport i,lport j) else
    ((g (w-1)).1,m (g (w-1)).2.1,m (g (w-1)).2.2)
  have hp (w : ℕ) (hw : w < H) : w ∉ T := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with e | hh
    · omega
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hh
    have : H ≤ k := (hg k hk).1
    omega
  have hT : Good H T h := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simpa [h] using And.intro (le_refl H) (And.intro li lj)
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hkg,ha,hb⟩ := hg k hk
    change H ≤ k at hkg
    have hne : k.succ ≠ H := by omega
    simp only [h, ite_eq_right hne, Nat.succ_sub_one]
    exact ⟨by omega, move_lt (by dsimp [H]; omega) hkg ha, move_lt (by dsimp [H]; omega) hkg hb⟩
  let f (k : ℕ) := if k = i then j else k
  have fm {k : ℕ} (hk : k ∈ K) : f k ∈ K.erase i := by
    by_cases e : k = i <;> simp [f,e,Finset.mem_erase,hij.symm,hj,hk]
  have sim (u v : ℕ) (hu : u ∈ K) (hv : v ∈ K) (w : ℕ) :
      val T h (point ∅ u v) (m w) = val S g (point ∅ (f u) (f v)) w := by
    have un := Finset.mem_range.mp (hK hu)
    have vn := Finset.mem_range.mp (hK hv)
    have fun' := Finset.mem_range.mp (hK (Finset.mem_of_mem_erase (fm hu)))
    have fvn := Finset.mem_range.mp (hK (Finset.mem_of_mem_erase (fm hv)))
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases hw : w ∈ S
      · obtain ⟨hkg,ha,hb⟩ := hg w hw
        change H ≤ w at hkg
        have hm : m w = w+1 := by simp [m,moved, Nat.not_lt.mpr hkg]
        have hws : w+1 ∈ T := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w,hw,rfl⟩)
        have hne : w+1 ≠ H := by omega
        rw [hm,vin hT hws,vin hg hw]
        simp only [h,ite_eq_right hne,Nat.add_sub_cancel]
        rw [ih _ ha, ih _ hb]
      · rw [vout hw]
        by_cases hx : w < H
        · by_cases h1 : w = lport i ∨ w = rport i
          · have hm : m w = 1 := by simp [m,moved,hx,h1]
            rw [hm,vout (hp _ (by dsimp [H]; omega)),Bool.eq_iff_iff,point_full,point_full]
            have hfi := (Finset.mem_erase.mp (fm hu)).1
            have hfj := (Finset.mem_erase.mp (fm hv)).1
            unfold lport rport at *
            omega
          · by_cases h2 : w = lport j ∨ w = rport j
            · have hm : m w = H := by simp [m,moved,hx,h1,h2]
              rw [hm,vin hT (Finset.mem_insert_self ..)]
              simp only [h,ite_eq_left rfl,bin,Bool.false_eq_true,ite_false]
              rw [vout (hp _ li),vout (hp _ lj),Bool.eq_iff_iff,Bool.or_eq_true,left_full,left_full,point_full]
              dsimp [f,lport,rport] at *
              split_ifs <;> omega
            · have hm : m w = w := by simp [m,moved,hx,h1,h2]
              rw [hm,vout (hp _ hx),Bool.eq_iff_iff,point_full,point_full]
              unfold f
              split_ifs <;> grind
        · have hm : m w = w+1 := by simp [m,moved,hx]
          have ht : w+1 ∉ T := by
            intro he
            rcases Finset.mem_insert.mp he with he | he
            · omega
            obtain ⟨k,hk,hke⟩ := Finset.mem_image.mp he
            exact hw (Nat.succ.inj hke ▸ hk)
          rw [hm,vout ht,Bool.eq_iff_iff,point_full,point_full]
          dsimp [H,lport,rport] at *
          omega
  let z := max (max (T.sup id) H) (m o) + 1
  have zS : z ∉ T := fun hz => by have hle : z ≤ T.sup id := Finset.le_sup (f := id) hz; dsimp [z] at hle; omega
  have zH : H < z := by dsimp [z]; omega
  have zo : m o < z := by dsimp [z]; omega
  let h1 := plug h z (true,lport i,lport j)
  have hg1 : Good H (insert z T) h1 := plug_good hT zS zH.le (li.trans zH) (lj.trans zH) true
  have z1S : z+1 ∉ insert z T := by
    simp only [Finset.mem_insert,not_or]
    refine ⟨by omega, fun hz => ?_⟩
    have hle : z+1 ≤ T.sup id := Finset.le_sup (f := id) hz
    dsimp [z] at hle
    omega
  let h2 := plug h1 (z+1) (false,z,m o)
  have hg2 : Good H (insert (z+1) (insert z T)) h2 := plug_good hg1 z1S (by omega) (by omega) (by omega) false
  refine ⟨_,h2,z+1,hg2,?_,?_⟩
  · intro u hu v hv
    rw [plug_new hg1 (by omega) (by omega) hg2, plug_new hT (li.trans zH) (lj.trans zH) hg1,
      vout (hp _ li),vout (hp _ lj),plug_old hT hg1 _ _ zo,sim u v hu hv,hs _ (fm hu) _ (fm hv)]
    rw [Bool.eq_iff_iff]
    simp only [bin,ite_true,Bool.false_eq_true,ite_false,Bool.or_eq_true,Bool.and_eq_true,left_full,decide_eq_true_eq]
    dsimp [f]
    split_ifs <;> omega
  · have ht := Finset.card_insert_le H (S.image Nat.succ)
    have ht' := Finset.card_image_le (s := S) (f := Nat.succ)
    rw [Finset.card_insert_of_notMem z1S, Finset.card_insert_of_notMem zS]
    change (insert H (S.image Nat.succ)).card + 1 + 1 ≤ _
    omega

theorem frontier {H S g} (hg : Good H S g) (k : ℕ) (T : Finset ℕ) (hT : ∀ w ∈ T, w ∈ S → w < k) :
    ∃ U : Finset ℕ, U.card ≤ T.card + ((Finset.range k).filter (· ∈ S)).card ∧
      ∀ x y : ℕ → Bool, (∀ w ∈ U, x w = true → y w = true) →
        ∀ w ∈ T, val S g x w = true → val S g y w = true := by
  classical
  induction k generalizing T with
  | zero =>
    refine ⟨T,by simp,?_⟩
    intro x y hxy w hw
    have hn : w ∉ S := fun e => Nat.not_lt_zero _ (hT w hw e)
    simpa only [vout hn] using hxy w hw
  | succ k ih =>
    have step : ((Finset.range k).filter (· ∈ S)).card ≤ ((Finset.range (k+1)).filter (· ∈ S)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
    by_cases h : k ∈ T ∧ k ∈ S
    · obtain ⟨hkt,hks⟩ := h
      let a := (g k).2.1
      let b := (g k).2.2
      let T' := insert a (insert b (T.erase k))
      have ha : a < k := (hg k hks).2.1
      have hb : b < k := (hg k hks).2.2
      obtain ⟨U,hU,hs⟩ := ih T' (by
        intro w hw hwS
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ha
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hb
        have h' := Finset.mem_erase.mp hw
        have := hT w h'.2 hwS
        omega)
      refine ⟨U,?_,?_⟩
      · have c1 := Finset.card_insert_le a (insert b (T.erase k))
        have c2 := Finset.card_insert_le b (T.erase k)
        have c3 := Finset.card_erase_add_one hkt
        change U.card ≤ (insert a (insert b (T.erase k))).card + _ at hU
        rw [Finset.range_add_one,Finset.filter_insert]
        have eh : k ∉ (Finset.range k).filter (· ∈ S) := by simp
        rw [ite_eq_left hks,Finset.card_insert_of_notMem eh]
        omega
      · intro x y hxy w hw
        by_cases he : w = k
        · subst w
          rw [vin hg hks,vin hg hks]
          exact bin_mono (hs x y hxy a (Finset.mem_insert_self ..))
            (hs x y hxy b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
        · exact hs x y hxy w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hw⟩)))
    · obtain ⟨U,hU,hs⟩ := ih T (by
        intro w hw hws
        have := hT w hw hws
        have hne : w ≠ k := fun e => h ⟨e ▸ hw, e ▸ hws⟩
        omega)
      exact ⟨U,by omega,hs⟩

theorem input_bound {H : ℕ} {K M S : Finset ℕ} {g : Gates} {o : ℕ} (hk : 2 ≤ K.card)
    (hm : M ⊆ K) (hg : Good H S g) (hs : Solves K M S g o) :
    K.card + M.card ≤ S.card + 1 := by
  classical
  obtain ⟨U,hu,hsup⟩ := frontier hg (o+1) {o} (by simp)
  have cc : U.card ≤ S.card+1 := by
    have : ((Finset.range (o+1)).filter (· ∈ S)).card ≤ S.card :=
      Finset.card_le_card fun k h => (Finset.mem_filter.mp h).2
    simp only [Finset.card_singleton] at hu
    omega
  have wit (i j : ℕ) (hi : i ∈ K) (hj : j ∈ K) (hne : i ≠ j) :
      (∃ w ∈ U, w = lport i ∨ (i ∉ M ∧ w = rport i)) ∧
      (∃ w ∈ U, w = rport i ∨ (i ∉ M ∧ w = lport i)) := by
    have left_bad (a b : ℕ) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
        ∃ w ∈ U, point M a b w = true ∧ point M j j w = false := by
      by_contra! hn
      have ff := hsup (point M a b) (point M j j) (by
        intro w hw ht
        simpa using hn w hw ht) o (Finset.mem_singleton_self o) (by rw [hs a ha b hb]; simp [hab])
      simp [hs j hj j hj] at ff
    constructor
    · obtain ⟨w,hw,h1,h2⟩ := left_bad i j hi hj hne
      refine ⟨w,hw,?_⟩
      simp [point] at h1 h2
      tauto
    · obtain ⟨w,hw,h1,h2⟩ := left_bad j i hj hi hne.symm
      refine ⟨w,hw,?_⟩
      simp [point] at h1 h2
      tauto
  let f (i : ℕ) := if lport i ∈ U then lport i else rport i
  have grab (i : ℕ) (hi : i ∈ K) : f i ∈ U ∧ (i ∈ M → lport i ∈ U ∧ rport i ∈ U) := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (K.erase i).card by have := Finset.card_erase_add_one hi; omega)
    obtain ⟨h1,h2⟩ := wit i j hi (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm
    obtain ⟨a,ha,ha'⟩ := h1
    obtain ⟨b,hb,hb'⟩ := h2
    dsimp only [f]
    split_ifs <;> grind
  have fits : K.image f ∪ M.image rport ⊆ U := by
    intro w hw
    rcases Finset.mem_union.mp hw with hl | hr
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      exact (grab i hi).1
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
      exact ((grab i (hm hi)).2 hi).2
  have dis : Disjoint (K.image f) (M.image rport) := by
    rw [Finset.disjoint_left]
    rintro _ hw hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hl
    have hj' := ((grab j (hm hj)).2 hj).1
    dsimp only [f] at he
    split_ifs at he with h
    · unfold lport rport at he
      omega
    · have : j = i := by unfold rport at he; omega
      subst j
      exact h hj'
  have inj : Function.Injective f := by
    intro i j he
    dsimp only [f] at he
    split_ifs at he <;> unfold lport rport at * <;> omega
  have inj' : Function.Injective rport := by intro i j he; unfold rport at he; omega
  have ct := Finset.card_le_card fits
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj'] at ct
  omega

theorem base_two {n : ℕ} {K M S : Finset ℕ} {g : Gates} {o : ℕ}
    (hK : K ⊆ Finset.range n) (hm : M ⊆ K) (hk : K.card = 2)
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ, Good (2*n+2) T h ∧ Solves K ∅ T h p ∧ T.card + M.card ≤ S.card := by
  have cb := input_bound (by omega : 2 ≤ K.card) hm hg hs
  obtain ⟨i,j,hij,hpair⟩ := Finset.card_eq_two.mp hk
  have hi : i < n := Finset.mem_range.mp (hK (by simp [hpair]))
  have hj : j < n := Finset.mem_range.mp (hK (by simp [hpair]))
  let H := 2*n+2
  let h : Gates := fun _ => (true,lport i,lport j)
  have li : lport i < H := by dsimp [lport,H]; omega
  have lj : lport j < H := by dsimp [lport,H]; omega
  have hgood : Good H {H} h := by
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    exact ⟨le_rfl,li,lj⟩
  refine ⟨{H},h,H,hgood,?_,by simp only [Finset.card_singleton]; omega⟩
  intro u hu v hv
  rw [vin hgood (Finset.mem_singleton_self H)]
  change bin true (val {H} h _ (lport i)) (val {H} h _ (lport j)) = _
  rw [vout (by simpa using li.ne : lport i ∉ ({H} : Finset ℕ)), vout (by simpa using lj.ne : lport j ∉ ({H} : Finset ℕ)),Bool.eq_iff_iff]
  simp only [bin,ite_true,Bool.and_eq_true,left_full,decide_eq_true_eq]
  simp only [hpair,Finset.mem_insert,Finset.mem_singleton] at hu hv
  omega

theorem discount {n : ℕ} {K M S : Finset ℕ} {g : Gates} {o : ℕ}
    (hK : K ⊆ Finset.range n) (hm : M ⊆ K) (hk : 2 ≤ K.card)
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ, Good (2*n+2) T h ∧ Solves K ∅ T h p ∧ T.card + M.card ≤ S.card := by
  classical
  generalize hc : M.card = c
  induction c using Nat.strong_induction_on generalizing K M S g o with
  | ind c ih =>
    by_cases h0 : M = ∅
    · subst M
      exact ⟨S,g,o,hg,hs,by simp [← hc]⟩
    by_cases hk2 : K.card = 2
    · simpa only [← hc] using base_two hK hm hk2 hg hs
    have hk3 : 3 ≤ K.card := by omega
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have cm := Finset.card_erase_add_one hi
    have ck := Finset.card_erase_add_one (hm hi)
    have clt : (M.erase i).card < c := by omega
    obtain ⟨N,d,q,hd,hq,hn,cs⟩ := nrNormalize hg hs
    rcases crStep hK hm hi hk3 hd hq hn with ⟨w,hw,ha⟩ | ⟨F,hF,cf,ha⟩
    · have hf : {w} ⊆ N := Finset.singleton_subset_iff.mpr hw
      obtain ⟨d',q',hd',hq'⟩ := prune hd (merge_solves hd hq i) hf (by simpa using ha)
      obtain ⟨T,h,p,ht,hp,ct⟩ := ih _ clt hK ((Finset.erase_subset i M).trans hm) hk hd' hq' rfl
      have ce := Finset.card_sdiff_add_card_eq_card hf
      simp only [Finset.card_singleton] at ce
      exact ⟨T,h,p,ht,hp,by omega⟩
    · obtain ⟨d',q',hd',hq'⟩ := prune hd (delete_solves hd hq i) hF ha
      have hkm : K.erase i ⊆ Finset.range n := (Finset.erase_subset i K).trans hK
      have hmm : M.erase i ⊆ K.erase i := Finset.erase_subset_erase i hm
      obtain ⟨T,h,p,ht,hp,ct⟩ := ih _ clt hkm hmm (by omega) hd' hq' rfl
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (K.erase i).card by omega)
      obtain ⟨T',h',p',ht',hp',ct'⟩ := extend hK (hm hi) (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm ht hp
      have ce := Finset.card_sdiff_add_card_eq_card hF
      exact ⟨T',h',p',ht',hp',by omega⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ioRun (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem ioSnoc (gs : List Gate) (g : Gate) (x : List Bool) :
    ioRun (gs ++ [g]) x = ioRun gs x ++ [g.op.eval (g.inputs.map fun i => (ioRun gs x).getD i false)] := by
  simp [ioRun, List.foldl_append]

theorem ioLen (gs : List Gate) (x : List Bool) : (ioRun gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [ioRun]
  | append_singleton gs g ih => rw [ioSnoc]; simp [ih]; omega

theorem ioGet (l : List Bool) (b : Bool) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t false = l.getD t false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem ioLast (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem ioPrefix (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
    (ioRun (gs ++ hs) x).getD i false = (ioRun gs x).getD i false := by
  induction hs using List.reverseRecOn with
  | nil => simp
  | append_singleton hs g ih =>
    rw [← List.append_assoc, ioSnoc, ioGet _ _ _ (by rw [ioLen, List.length_append]; omega), ih]

theorem ioInput (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (ioRun gs x).getD i false = x.getD i false := by
  simpa [ioRun] using ioPrefix [] gs x i (by simpa using hi)

theorem ioGate (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
    (ioRun gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
      if i < x.length + j then (ioRun gs x).getD i false else false) := by
  induction gs using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton gs g ih =>
    intro j hj
    have hlen := ioLen gs x
    have same (k : ℕ) (hk : k ≤ gs.length) (l : List ℕ) :
        (l.map fun i => if i < x.length + k then (ioRun (gs ++ [g]) x).getD i false else false) =
        l.map fun i => if i < x.length + k then (ioRun gs x).getD i false else false := by
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · exact ioPrefix gs [g] x i (by omega)
      · rfl
    rcases Nat.lt_or_ge j gs.length with h | h
    · rw [List.getElem_append_left h, same j (by omega), ioPrefix gs [g] x _ (by omega)]
      exact ih j h
    · have hjj : j = gs.length := by simp at hj; omega
      subst hjj
      have hg : (gs ++ [g])[gs.length] = g := by simp
      rw [hg, same _ le_rfl, ioSnoc, ← hlen, ioLast]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      split_ifs with h
      · rfl
      · exact List.getD_eq_default _ _ (by omega)

def ioWire (n j i : ℕ) := if i < n then lport i else if i < 2*n then rport (i-n)
  else if i < 2*n+j then i+2 else 1

theorem ioWireLt (n j i : ℕ) : ioWire n j i < 2*n+2+j := by
  unfold ioWire lport rport; split_ifs <;> omega

def ioArg (n j k : ℕ) (b : Bool) (l : List ℕ) :=
  (l[k]?.map (ioWire n j)).getD (if b then 0 else 1)

theorem ioArgLt (n j k : ℕ) (b : Bool) (l : List ℕ) : ioArg n j k b l < 2*n+2+j := by
  unfold ioArg
  cases l[k]? with
  | none => cases b <;> simp; omega
  | some i => exact ioWireLt n j i

def ioPairGate (n j : ℕ) (q : Gate) : Bool × ℕ × ℕ :=
  let b := match q.op with | .and => true | _ => false
  (b, ioArg n j 0 b q.inputs, ioArg n j 1 b q.inputs)

theorem ioPairEval (n j : ℕ) (q : Gate) (V R : ℕ → Bool) (h0 : V 0 = true) (h1 : V 1 = false)
    (hv : ∀ i, V (ioWire n j i) = R i) (hop : q.op = GateOp.and ∨ q.op = GateOp.or)
    (hq : q.inputs.length ≤ 2) :
    bin (ioPairGate n j q).1 (V (ioPairGate n j q).2.1) (V (ioPairGate n j q).2.2) = q.op.eval (q.inputs.map R) := by
  rcases q with ⟨op,l⟩
  change op = _ ∨ op = _ at hop
  change l.length ≤ 2 at hq
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,l⟩⟩⟩ <;> rcases hop with rfl | rfl <;>
    simp_all [ioPairGate, ioArg, bin, GateOp.eval]

theorem ioFrom {n s : ℕ} (hn : 2 ≤ n)
    (hr : RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s) :
    ∃ S : Finset ℕ, ∃ g : Gates, ∃ o : ℕ, Good (2*n+2) S g ∧
      Solves (Finset.range n) (Finset.range n) S g o ∧ S.card ≤ s := by
  obtain ⟨C, hC, hc, hrep⟩ := hr
  let H := 2*n+2
  let S := Finset.Ico H (H + C.gates.length)
  let g : Gates := fun w => if h : w-H < C.gates.length then ioPairGate n (w-H) C.gates[w-H] else (false,0,0)
  have good : Good H S g := by
    intro w hw
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hw
    have hj : w-H < C.gates.length := by omega
    simp only [g, dite_eq_left hj, ioPairGate]
    have h : 2*n+2+(w-H) = w := by dsimp [H] at ha ⊢; omega
    exact ⟨ha, (ioArgLt _ _ _ _ _).trans_le h.le, (ioArgLt _ _ _ _ _).trans_le h.le⟩
  refine ⟨S, g, ioWire n C.gates.length C.output, good, ?_, by simpa [S, Circuit.size] using hc⟩
  intro u hu v hv
  have hu' := Finset.mem_range.mp hu
  have hv' := Finset.mem_range.mp hv
  let U : Fin n := ⟨u,hu'⟩
  let V : Fin n := ⟨v,hv'⟩
  let x := oneEach U V
  let p := point (Finset.range n) u v
  have px (w : ℕ) : p w = decide (w = 0 ∨ w = lport u ∨ w = rport v) := by simp [p,point,hu,hv]
  have xl : x.length = 2*n := by simp [x,oneEach]; omega
  have lower (w : ℕ) (hw : w < H) : val S g p w = p w := vout (by simp [S, not_le.mpr hw])
  have h0 : val S g p 0 = true := by rw [lower 0 (by dsimp [H]; omega),px]; simp
  have h1 : val S g p 1 = false := by rw [lower 1 (by dsimp [H]; omega),px]; simp [lport,rport]
  have simw : ∀ w, val S g p (ioWire n C.gates.length w) = (ioRun C.gates x).getD w false := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases hin : w < 2*n
      · have hwin : w < x.length := by omega
        rw [ioInput C.gates x w hwin]
        simp only [x,oneEach] at hwin ⊢
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwin]
        simp only [Option.getD_some]
        by_cases hl : w < n
        · rw [ioWire, ite_eq_left hl, lower _ (by dsimp [H,lport]; omega), px]
          have hw' : w < (List.ofFn fun i : Fin n => decide (i=U)).length := by simpa using hl
          rw [List.getElem_append_left hw']
          simp only [List.getElem_ofFn]
          rw [decide_eq_decide]
          simp only [lport,rport,Fin.ext_iff,U]
          omega
        · rw [ioWire, ite_eq_right hl, ite_eq_left hin, lower _ (by dsimp [H,rport]; omega), px]
          have hw' : ¬ w < (List.ofFn fun i : Fin n => decide (i=U)).length := by simpa using hl
          rw [List.getElem_append_right (Nat.le_of_not_gt hw')]
          simp only [List.getElem_ofFn]
          rw [decide_eq_decide]
          simp only [List.length_ofFn,lport,rport,Fin.ext_iff,V]
          omega
      · by_cases hw : w < 2*n+C.gates.length
        · let j := w-2*n
          have hj : j < C.gates.length := by dsimp [j]; omega
          have hwj : 2*n+j = w := by dsimp [j]; omega
          have hsub : w+2-H = j := by dsimp [H,j]; omega
          have hgp : g (w+2) = ioPairGate n j C.gates[j] := by simp [g,hsub,hj]
          have hwm : w+2 ∈ S := by simp [S,H]; omega
          rw [ioWire, ite_eq_right (by omega), ite_eq_right hin, ite_eq_left hw, vin good hwm, hgp]
          have hg := ioGate C.gates x j hj
          rw [xl, hwj] at hg
          rw [hg]
          apply ioPairEval _ _ _ _ _ h0 h1 _ (by simpa using (hC _ (List.getElem_mem hj)).1) (hC _ (List.getElem_mem hj)).2
          intro i
          split_ifs with h
          · rw [← ih i h]; congr 1; unfold ioWire; split_ifs <;> omega
          · have e : ioWire n j i = 1 := by unfold ioWire; split_ifs <;> omega
            rw [e,h1]
        · rw [ioWire, ite_eq_right (by omega), ite_eq_right hin, ite_eq_right hw, h1,
            List.getD_eq_default _ _ (by rw [ioLen,xl]; omega)]
  rw [simw]
  change C.eval (oneEach U V) = _
  simpa [U,V,Fin.ext_iff] using hrep U V

def ioRv (x : List Bool) : Bool ⊕ ℕ → Bool
  | .inl b => b
  | .inr i => x.getD i false

def ioSeed (n w : ℕ) : Bool ⊕ ℕ :=
  if w = 0 then .inl true else if 2 ≤ w ∧ (w-2)/2 < n then .inr ((w-2)/2) else .inl false

def ioBits {n : ℕ} (x : Fin n → Bool) (w : ℕ) := ioRv (List.ofFn x) (ioSeed n w)

def ioOK (q : Gate) := (q.op = GateOp.and ∨ q.op = GateOp.or) ∧ q.inputs.length ≤ 2

theorem ioEmit (n : ℕ) (hs : List Gate) (op : Bool) (a b : Bool ⊕ ℕ) :
    ∃ (e : List Gate) (r : Bool ⊕ ℕ), (∀ q ∈ e, ioOK q) ∧ e.length ≤ 1 ∧
      ((∀ t, a = .inr t → t < n+hs.length) → (∀ t, b = .inr t → t < n+hs.length) →
        ∀ t, r = .inr t → t < n+hs.length+e.length) ∧
      ∀ x : Fin n → Bool, ioRv (ioRun (hs++e) (List.ofFn x)) r =
        bin op (ioRv (ioRun hs (List.ofFn x)) a) (ioRv (ioRun hs (List.ofFn x)) b) := by
  rcases a with c | i
  · refine ⟨[], if c = op then b else .inl c, by simp, by simp, ?_, ?_⟩
    · cases op <;> cases c <;> simp
    · cases op <;> cases c <;> simp [ioRv,bin]
  · rcases b with d | j
    · refine ⟨[], if d = op then .inr i else .inl d, by simp, by simp, ?_, ?_⟩
      · cases op <;> cases d <;> simp
      · cases op <;> cases d <;> simp [ioRv,bin]
    · let q : Gate := ⟨if op then GateOp.and else GateOp.or, [i,j]⟩
      refine ⟨[q], .inr (n+hs.length), by cases op <;> simp [q,ioOK], by simp, by simp, ?_⟩
      intro x
      have hl : (ioRun hs (List.ofFn x)).length = n+hs.length := by simp [ioLen]
      simp only [ioRv]
      rw [ioSnoc, ← hl, ioLast]
      cases op <;> simp [q,bin,GateOp.eval]

theorem ioCompile {n H : ℕ} {S : Finset ℕ} {g : Gates} (hg : Good H S g) (k : ℕ) :
    ∃ (hs : List Gate) (m : ℕ → Bool ⊕ ℕ), (∀ q ∈ hs, ioOK q) ∧
      hs.length ≤ (S.filter (· < k)).card ∧
      (∀ w < k, ∀ t, m w = .inr t → t < n+hs.length) ∧
      ∀ w < k, ∀ x : Fin n → Bool, ioRv (ioRun hs (List.ofFn x)) (m w) = val S g (ioBits x) w := by
  induction k with
  | zero => exact ⟨[], fun _ => .inl false, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨hs,m,hok,hlen,hb,he⟩ := ih
    have step : ∃ (e : List Gate) (r : Bool ⊕ ℕ), (∀ q ∈ e, ioOK q) ∧
        hs.length+e.length ≤ (S.filter (· < k+1)).card ∧
        (∀ t, r = .inr t → t < n+hs.length+e.length) ∧
        ∀ x : Fin n → Bool, ioRv (ioRun (hs++e) (List.ofFn x)) r = val S g (ioBits x) k := by
      by_cases hk : k ∈ S
      · have ha := (hg k hk).2
        obtain ⟨e,r,h1,h2,h3,h4⟩ := ioEmit n hs (g k).1 (m (g k).2.1) (m (g k).2.2)
        have hf : S.filter (· < k+1) = insert k (S.filter (· < k)) := by
          ext i
          by_cases heq : i = k
          · subst i; simp [hk]
          · simp only [Finset.mem_filter, Finset.mem_insert, heq, false_or]
            rw [show i < k+1 ↔ i < k by omega]
        refine ⟨e,r,h1,?_, h3 (hb _ ha.1) (hb _ ha.2), ?_⟩
        · rw [hf,Finset.card_insert_of_notMem (by simp)]; omega
        · intro x; rw [h4,he _ ha.1,he _ ha.2,vin hg hk]
      · refine ⟨[], ioSeed n k, by simp, ?_, ?_, ?_⟩
        · simp only [List.length_nil,Nat.add_zero]
          apply hlen.trans (Finset.card_le_card ?_)
          intro i hi
          obtain ⟨him,hik⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨him, by omega⟩
        · intro t ht
          unfold ioSeed at ht
          split_ifs at ht with h z
          cases ht; simp; omega
        · intro x
          rw [List.append_nil,vout hk]
          unfold ioBits ioSeed
          split_ifs with h z
          · rfl
          · exact ioInput _ _ _ (by simpa using z.2)
          · rfl
    obtain ⟨e,r,hq,hl,hr,hev⟩ := step
    refine ⟨hs++e,Function.update m k r,fun q h => (List.mem_append.mp h).elim (hok q) (hq q),
      by simpa using hl, ?_, ?_⟩
    · intro w hw t ht
      by_cases h : w = k
      · subst w; simpa [Function.update_self,List.length_append,Nat.add_assoc] using hr t (by simpa using ht)
      · rw [Function.update_of_ne h] at ht
        have := hb w (by omega) t ht
        rw [List.length_append]; omega
    · intro w hw x
      by_cases h : w = k
      · subst w; simpa using hev x
      · rw [Function.update_of_ne h, ← he w (by omega) x]
        cases hmw : m w with
        | inl b => rfl
        | inr t => exact ioPrefix _ _ _ _ (by simpa using hb w (by omega) t hmw)

theorem ioMonobin {a b c d : Bool} (op : Bool) (h1 : a ≤ c) (h2 : b ≤ d) :
    bin op a b ≤ bin op c d := by
  cases op <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [bin]

theorem ioMono {H : ℕ} {S : Finset ℕ} {g : Gates} (hg : Good H S g) {a b : ℕ → Bool}
    (h : ∀ i, a i ≤ b i) (w : ℕ) : val S g a w ≤ val S g b w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hw : w ∈ S
    · rw [vin hg hw,vin hg hw]
      exact ioMonobin _ (ih _ (hg _ hw).2.1) (ih _ (hg _ hw).2.2)
    · simpa [vout hw] using h w

def ioPt {n : ℕ} (a b i : Fin n) := decide (i=a ∨ i=b)

theorem ioPairBits {n : ℕ} (a b : Fin n) : ioBits (ioPt a b) = point ∅ a b := by
  funext w
  unfold ioBits ioSeed
  split_ifs with h h
  · simp [ioRv,point,h]
  · have hi : (w-2)/2 < (List.ofFn (ioPt a b)).length := by simpa using h.2
    simp only [ioRv,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
      List.getElem_ofFn,ioPt,Fin.ext_iff,point,Finset.notMem_empty,not_false_eq_true,true_and,decide_eq_decide,lport,rport]
    omega
  · simp only [ioRv,point,lport,rport,Finset.notMem_empty,not_false_eq_true,true_and]
    symm
    apply decide_eq_false
    have := a.isLt; have := b.isLt; omega

theorem ioBitsMono {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i ≤ y i) (w : ℕ) : ioBits x w ≤ ioBits y w := by
  unfold ioBits ioSeed
  split_ifs with h0 hi
  · exact le_rfl
  · have h₁ : (w-2)/2 < (List.ofFn x).length := by simpa using hi.2
    have h₂ : (w-2)/2 < (List.ofFn y).length := by simpa using hi.2
    simpa only [ioRv,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,
      Option.getD_some,List.getElem_ofFn] using h ⟨(w-2)/2,hi.2⟩
  · exact le_rfl

theorem ioTo {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good (2*n+2) S g) (hs : Solves (Finset.range n) ∅ S g o) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ S.card ∧
      (∀ x : Fin n → Bool, (List.ofFn x).count true = 2 → C.eval (List.ofFn x) = true) ∧
      (∀ x : Fin n → Bool, (List.ofFn x).count true ≤ 1 → C.eval (List.ofFn x) = false) := by
  classical
  have pair (a b : Fin n) : val S g (ioBits (ioPt a b)) o = decide (a ≠ b) := by
    rw [ioPairBits]
    simpa [Fin.ext_iff] using hs a (Finset.mem_range.mpr a.isLt) b (Finset.mem_range.mpr b.isLt)
  obtain ⟨qs,m,hok,hlen,_,he⟩ := ioCompile (n:=n) hg (o+1)
  have ev := he o (by omega)
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  cases hm : m o with
  | inl c =>
    have v0 := ev (ioPt a a)
    have v1 := ev (ioPt a b)
    simp [hm,ioRv,pair,ab] at v0 v1
    simp_all
  | inr t =>
    let C : Circuit := ⟨qs,t⟩
    have hval (x : Fin n → Bool) : C.eval (List.ofFn x) = val S g (ioBits x) o := by
      simpa [hm,ioRv,C,Circuit.eval,Circuit.wires,ioRun] using ev x
    refine ⟨C,fun q hq => ⟨by simpa using (hok q hq).1,(hok q hq).2⟩,
      hlen.trans (Finset.card_le_card (Finset.filter_subset _ _)), ?_, ?_⟩
    · intro x hx
      rw [List.count_ofFn] at hx
      obtain ⟨i,j,hij,heq⟩ := Finset.card_eq_two.mp hx
      have ex : x = ioPt i j := by
        funext k
        have hk := Finset.ext_iff.mp heq k
        simp at hk
        cases hb : x k <;> simp_all [ioPt]
      rw [ex,hval,pair]; simp [hij]
    · intro x hx
      rw [List.count_ofFn] at hx
      let _ : Nonempty (Fin n) := ⟨a⟩
      obtain ⟨i,hi⟩ := Finset.card_le_one_iff_subset_singleton.mp hx
      have bound (j : Fin n) : x j ≤ ioPt i i j := by
        cases hj : x j
        · simp
        · have eq : j = i := by simpa using hi (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)
          simp [ioPt,eq]
      have h := ioMono hg (ioBitsMono bound) o
      rw [pair] at h
      rw [hval]
      exact le_antisymm (by simpa using h) (Bool.false_le _)

end L_meta_18508

theorem L_meta_18508 : ∀ n s : ℕ, 2 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size + n ≤ s ∧ (∀ x : Fin n → Bool, (List.ofFn x).count true = 2 → C.eval (List.ofFn x) = true) ∧ (∀ x : Fin n → Bool, (List.ofFn x).count true ≤ 1 → C.eval (List.ofFn x) = false) := by
  intro n s hn hr
  obtain ⟨S,g,o,hg,hs,cs⟩ := L_meta_18508.ioFrom hn hr
  obtain ⟨T,h,p,ht,hp,ct⟩ := L_meta_18508.discount (n := n)
    (K := Finset.range n) (M := Finset.range n) (fun _ h => h) (fun _ h => h) (by simpa using hn) hg hs
  obtain ⟨C,hC,hsize,hpos,hneg⟩ := L_meta_18508.ioTo hn ht hp
  simp only [Finset.card_range] at ct
  exact ⟨C,hC,by omega,hpos,hneg⟩

namespace T2

noncomputable section

open scoped Classical

abbrev Tab (ι : Type) := ι → ι → Bool

variable {ι κ : Type}

def inp (k : ι) : Tab ι := fun i j => decide (i = k) || decide (j = k)

def goal : Tab ι := fun i j => decide (i ≠ j)

structure Ent (ι : Type) where
  op : Bool
  a : Tab ι
  b : Tab ι

def Ent.v (e : Ent ι) : Tab ι :=
  fun i j => if e.op = true then e.a i j && e.b i j else e.a i j || e.b i j

theorem inp_iff {k i j : ι} : inp k i j = true ↔ i = k ∨ j = k := by simp [inp]

theorem goal_iff {i j : ι} : (goal : Tab ι) i j = true ↔ i ≠ j := by simp [goal]

theorem Ent.v_and {e : Ent ι} (h : e.op = true) {i j : ι} :
    e.v i j = true ↔ e.a i j = true ∧ e.b i j = true := by simp [Ent.v, h]

theorem Ent.v_or {e : Ent ι} (h : e.op = false) {i j : ι} :
    e.v i j = true ↔ e.a i j = true ∨ e.b i j = true := by simp [Ent.v, h]

theorem tab_ext {v w : Tab ι} (h : ∀ i j, v i j = true ↔ w i j = true) : v = w := by
  funext i j
  exact Bool.eq_iff_iff.mpr (h i j)

def IsW (E : Finset (Ent ι)) (w : Tab ι) : Prop := (∃ k, w = inp k) ∨ ∃ e ∈ E, w = e.v

def Cst (w : Tab ι) : Prop := ∃ c : Bool, w = fun _ _ => c

def Good (E : Finset (Ent ι)) (w : Tab ι) : Prop := IsW E w ∨ Cst w

inductive Prog : Finset (Ent ι) → Prop
  | nil : Prog ∅
  | cons {E : Finset (Ent ι)} {e : Ent ι} : Prog E → IsW E e.a → IsW E e.b → ¬ Good E e.v →
      Prog (insert e E)

theorem IsW.mono {E F : Finset (Ent ι)} (h : E ⊆ F) {w : Tab ι} (hw : IsW E w) : IsW F w := by
  rcases hw with hw | ⟨e, he, rfl⟩
  · exact Or.inl hw
  · exact Or.inr ⟨e, h he, rfl⟩

theorem Good.mono {E F : Finset (Ent ι)} (h : E ⊆ F) {w : Tab ι} (hw : Good E w) : Good F w :=
  hw.imp (fun h' => h'.mono h) id

structure OK (E : Finset (Ent ι)) : Prop where
  wa : ∀ e ∈ E, IsW E e.a
  wb : ∀ e ∈ E, IsW E e.b
  inj : ∀ e ∈ E, ∀ f ∈ E, e.v = f.v → e = f
  ni : ∀ e ∈ E, ∀ k, e.v ≠ inp k
  nc : ∀ e ∈ E, ¬ Cst e.v
  rk : ∃ r : Tab ι → ℕ, ∀ e ∈ E, r e.a < r e.v ∧ r e.b < r e.v
  ind : ∀ P : Tab ι → Prop, (∀ k, P (inp k)) → (∀ e ∈ E, P e.a → P e.b → P e.v) →
    ∀ w, IsW E w → P w

theorem Prog.nin {E : Finset (Ent ι)} {e : Ent ι} (h : ¬ Good E e.v) : e ∉ E :=
  fun he => h (Or.inl (Or.inr ⟨e, he, rfl⟩))

theorem Prog.rk' {E : Finset (Ent ι)} (h : Prog E) :
    ∃ r : Tab ι → ℕ, (∀ w, r w ≤ E.card) ∧ ∀ e ∈ E, r e.a < r e.v ∧ r e.b < r e.v := by
  induction h with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | @cons E e hE ha hb hn ih =>
    obtain ⟨r, hr, hlt⟩ := ih
    have hin : ∀ w, IsW E w → w ≠ e.v := fun w hw he => hn (Or.inl (he ▸ hw))
    refine ⟨fun w => if w = e.v then E.card + 1 else r w, ?_, ?_⟩
    · intro w
      rw [Finset.card_insert_of_notMem (Prog.nin hn)]
      by_cases hw : w = e.v
      · simp [hw]
      · have := hr w
        simp only [hw, ite_false]
        omega
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · have h1 := hr f.a
        have h2 := hr f.b
        simp only [hin _ ha, hin _ hb, ite_false, ite_true]
        omega
      · obtain ⟨h1, h2⟩ := hlt f hf
        have hv : f.v ≠ e.v := hin _ (Or.inr ⟨f, hf, rfl⟩)
        have hfa : f.a ≠ e.v ∧ f.b ≠ e.v := by
          have : ∀ {E : Finset (Ent ι)}, Prog E → ∀ f ∈ E, IsW E f.a ∧ IsW E f.b := by
            intro E h
            induction h with
            | nil => simp
            | @cons E e hE ha hb hn ih =>
              intro f hf
              rcases Finset.mem_insert.mp hf with rfl | hf
              · exact ⟨ha.mono (Finset.subset_insert _ _), hb.mono (Finset.subset_insert _ _)⟩
              · exact ⟨(ih f hf).1.mono (Finset.subset_insert _ _),
                  (ih f hf).2.mono (Finset.subset_insert _ _)⟩
          exact ⟨hin _ (this hE f hf).1, hin _ (this hE f hf).2⟩
        simp only [hv, hfa.1, hfa.2, ite_false]
        exact ⟨h1, h2⟩

theorem Prog.ok {E : Finset (Ent ι)} (h : Prog E) : OK E := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · induction h with
    | nil => simp
    | @cons E e hE ha hb hn ih =>
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact ha.mono (Finset.subset_insert _ _)
      · exact (ih f hf).mono (Finset.subset_insert _ _)
  · induction h with
    | nil => simp
    | @cons E e hE ha hb hn ih =>
      intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hb.mono (Finset.subset_insert _ _)
      · exact (ih f hf).mono (Finset.subset_insert _ _)
  · induction h with
    | nil => simp
    | @cons E e hE ha hb hn ih =>
      intro f hf g hg hfg
      rcases Finset.mem_insert.mp hf with hf1 | hf1
      · rcases Finset.mem_insert.mp hg with hg1 | hg1
        · rw [hf1, hg1]
        · exact absurd (Or.inl (Or.inr ⟨g, hg1, by rw [← hf1, hfg]⟩)) hn
      · rcases Finset.mem_insert.mp hg with hg1 | hg1
        · exact absurd (Or.inl (Or.inr ⟨f, hf1, by rw [← hg1, hfg]⟩)) hn
        · exact ih f hf1 g hg1 hfg
  · induction h with
    | nil => simp
    | @cons E e hE ha hb hn ih =>
      intro f hf k hk
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hn (Or.inl (Or.inl ⟨k, hk⟩))
      · exact ih f hf k hk
  · induction h with
    | nil => simp
    | @cons E e hE ha hb hn ih =>
      intro f hf hc
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact hn (Or.inr hc)
      · exact ih f hf hc
  · obtain ⟨r, _, hr⟩ := h.rk'
    exact ⟨r, hr⟩
  · intro P hP
    induction h with
    | nil =>
      rintro _ w (⟨k, rfl⟩ | ⟨e, he, _⟩)
      · exact hP k
      · simp at he
    | @cons E e hE ha hb hn ih =>
      intro hs w hw
      have ih' := ih (fun f hf => hs f (Finset.mem_insert_of_mem hf))
      rcases hw with ⟨k, rfl⟩ | ⟨f, hf, rfl⟩
      · exact hP k
      · rcases Finset.mem_insert.mp hf with rfl | hf
        · exact hs f (Finset.mem_insert_self _ _) (ih' _ ha) (ih' _ hb)
        · exact ih' _ (Or.inr ⟨f, hf, rfl⟩)

theorem cst_left (op c : Bool) (b : Tab ι) :
    Ent.v ⟨op, fun _ _ => c, b⟩ = b ∨ Cst (Ent.v ⟨op, fun _ _ => c, b⟩) := by
  cases op <;> cases c
  · left; funext i j; simp [Ent.v]
  · right; exact ⟨true, by funext i j; simp [Ent.v]⟩
  · right; exact ⟨false, by funext i j; simp [Ent.v]⟩
  · left; funext i j; simp [Ent.v]

theorem v_comm (op : Bool) (a b : Tab ι) : Ent.v ⟨op, a, b⟩ = Ent.v ⟨op, b, a⟩ := by
  funext i j
  cases op <;> simp [Ent.v, Bool.and_comm, Bool.or_comm]

theorem cst_right (op c : Bool) (a : Tab ι) :
    Ent.v ⟨op, a, fun _ _ => c⟩ = a ∨ Cst (Ent.v ⟨op, a, fun _ _ => c⟩) := by
  rw [v_comm]
  exact cst_left op c a

theorem ext {E : Finset (Ent ι)} (hE : Prog E) (op : Bool) {a b : Tab ι} (ha : Good E a)
    (hb : Good E b) :
    ∃ F : Finset (Ent ι), Prog F ∧ E ⊆ F ∧ F.card ≤ E.card + 1 ∧ Good F (Ent.v ⟨op, a, b⟩) := by
  by_cases hg : Good E (Ent.v ⟨op, a, b⟩)
  · exact ⟨E, hE, Finset.Subset.refl _, Nat.le_succ _, hg⟩
  · have ha' : IsW E a := by
      rcases ha with ha | ⟨c, rfl⟩
      · exact ha
      · exfalso
        rcases cst_left op c b with h | h
        · exact hg (h.symm ▸ hb)
        · exact hg (Or.inr h)
    have hb' : IsW E b := by
      rcases hb with hb | ⟨c, rfl⟩
      · exact hb
      · exfalso
        rcases cst_right op c a with h | h
        · exact hg (h.symm ▸ ha)
        · exact hg (Or.inr h)
    refine ⟨insert ⟨op, a, b⟩ E, Prog.cons hE ha' hb' hg, Finset.subset_insert _ _, ?_, ?_⟩
    · exact Finset.card_insert_le _ _
    · exact Or.inl (Or.inr ⟨_, Finset.mem_insert_self _ _, rfl⟩)

def rs (f : κ → ι) (w : Tab ι) : Tab κ := fun i j => w (f i) (f j)

def Bad (f : κ → ι) (u : Tab ι) (e : Ent ι) : Prop :=
  e.v = u ∨ Cst (rs f e.v) ∨ rs f e.v = rs f e.a ∨ rs f e.v = rs f e.b

theorem good_inp {f : κ → ι} (hf : Function.Injective f) (F : Finset (Ent κ)) (k : ι) :
    Good F (rs f (inp k)) := by
  by_cases h : ∃ m, f m = k
  · obtain ⟨m, rfl⟩ := h
    exact Or.inl (Or.inl ⟨m, tab_ext fun i j => by
      rw [rs, inp_iff, inp_iff, hf.eq_iff, hf.eq_iff]⟩)
  · refine Or.inr ⟨false, tab_ext fun i j => ?_⟩
    rw [rs, inp_iff]
    constructor
    · rintro (h' | h')
      · exact absurd ⟨i, h'⟩ h
      · exact absurd ⟨j, h'⟩ h
    · intro h'
      exact absurd h' (by simp)

/-- Restriction along `f`, leaving out the wire `u` that nobody reads: every bad entry is saved. -/
theorem res {f : κ → ι} (hf : Function.Injective f) (u : Tab ι) {E : Finset (Ent ι)} (hE : Prog E)
    (hu : ∀ e ∈ E, e.a ≠ u ∧ e.b ≠ u) :
    ∃ F : Finset (Ent κ), Prog F ∧ (∀ w, IsW E w → w ≠ u → Good F (rs f w)) ∧
      F.card + (E.filter (Bad f u)).card ≤ E.card := by
  induction hE with
  | nil =>
    refine ⟨∅, Prog.nil, ?_, by simp⟩
    rintro w (⟨k, rfl⟩ | ⟨e, he, _⟩) _
    · exact good_inp hf _ k
    · simp at he
  | @cons E e hE ha hb hn ih =>
    obtain ⟨F, hF, hw, hc⟩ := ih (fun e' he' => hu e' (Finset.mem_insert_of_mem he'))
    have he := hu e (Finset.mem_insert_self _ _)
    have hne : e ∉ E := Prog.nin hn
    have gA := hw _ ha he.1
    have gB := hw _ hb he.2
    by_cases hbad : Bad f u e
    · refine ⟨F, hF, ?_, ?_⟩
      · rintro w (⟨k, rfl⟩ | ⟨e', he', rfl⟩) hwu
        · exact hw _ (Or.inl ⟨k, rfl⟩) hwu
        · rcases Finset.mem_insert.mp he' with rfl | he'
          · rcases hbad with h | h | h | h
            · exact absurd h hwu
            · exact Or.inr h
            · rw [h]; exact gA
            · rw [h]; exact gB
          · exact hw _ (Or.inr ⟨e', he', rfl⟩) hwu
      · rw [Finset.filter_insert, ite_eq_left hbad, Finset.card_insert_of_notMem hne,
          Finset.card_insert_of_notMem (fun h => hne (Finset.mem_filter.mp h).1)]
        omega
    · obtain ⟨F', hF', hsub, hcard, hg⟩ := ext hF e.op gA gB
      refine ⟨F', hF', ?_, ?_⟩
      · rintro w (⟨k, rfl⟩ | ⟨e', he', rfl⟩) hwu
        · exact good_inp hf _ k
        · rcases Finset.mem_insert.mp he' with rfl | he'
          · exact hg
          · exact (hw _ (Or.inr ⟨e', he', rfl⟩) hwu).mono hsub
      · rw [Finset.filter_insert, ite_eq_right hbad, Finset.card_insert_of_notMem hne]
        omega

/-- How many operand places of `E` read the wire `w`. -/
def fan (E : Finset (Ent ι)) (w : Tab ι) : ℕ :=
  ∑ e ∈ E, ((if e.a = w then 1 else 0) + (if e.b = w then 1 else 0))

/-- `w` is on at the single `i` and at no other single. -/
def Pv (i : ι) (w : Tab ι) : Prop := ∀ j, w j j = true ↔ j = i

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- The points: exactly the inputs `i` and `j` are on. -/
def pt {n : ℕ} (i j : Fin n) : Fin n → Bool := fun k => decide (k = i) || decide (k = j)

theorem gate_good {E : Finset (Ent ι)} (hE : Prog E) (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (hl : g.inputs.length ≤ 2) (T : ℕ → Tab ι)
    (hT : ∀ t, Good E (T t)) :
    ∃ F, Prog F ∧ E ⊆ F ∧ F.card ≤ E.card + 1 ∧
      Good F (fun i j => g.op.eval (g.inputs.map fun t => T t i j)) := by
  obtain ⟨op, inputs⟩ := g
  match inputs, hl with
  | [], _ =>
    refine ⟨E, hE, Finset.Subset.refl _, Nat.le_succ _, Or.inr ?_⟩
    rcases hg with h | h
    · exact ⟨true, by simp only at h; subst h; funext i j; simp [GateOp.eval]⟩
    · exact ⟨false, by simp only at h; subst h; funext i j; simp [GateOp.eval]⟩
  | [x], _ =>
    refine ⟨E, hE, Finset.Subset.refl _, Nat.le_succ _, ?_⟩
    have hx : (fun i j => op.eval ([x].map fun t => T t i j)) = T x := by
      funext i j
      rcases hg with h | h <;> · simp only at h; subst h; simp [GateOp.eval]
    show Good E (fun i j => op.eval ([x].map fun t => T t i j))
    rw [hx]
    exact hT x
  | [x, y], _ =>
    rcases hg with h | h
    · simp only at h
      subst h
      obtain ⟨F, hF, hs, hc, hgd⟩ := ext hE true (hT x) (hT y)
      refine ⟨F, hF, hs, hc, ?_⟩
      have : (fun i j => GateOp.and.eval ([x, y].map fun t => T t i j)) = Ent.v ⟨true, T x, T y⟩ := by
        funext i j
        simp [GateOp.eval, Ent.v]
      show Good F (fun i j => GateOp.and.eval ([x, y].map fun t => T t i j))
      rw [this]
      exact hgd
    · simp only at h
      subst h
      obtain ⟨F, hF, hs, hc, hgd⟩ := ext hE false (hT x) (hT y)
      refine ⟨F, hF, hs, hc, ?_⟩
      have : (fun i j => GateOp.or.eval ([x, y].map fun t => T t i j)) = Ent.v ⟨false, T x, T y⟩ := by
        funext i j
        simp [GateOp.eval, Ent.v]
      show Good F (fun i j => GateOp.or.eval ([x, y].map fun t => T t i j))
      rw [this]
      exact hgd
  | _ :: _ :: _ :: _, hl => simp at hl

theorem fold_good : ∀ (gs : List Gate),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    ∀ (E : Finset (Ent ι)) (W : ι → ι → List Bool) (m : ℕ), Prog E → (∀ i j, (W i j).length = m) →
    (∀ t, Good E (fun i j => (W i j).getD t false)) →
    ∃ F, Prog F ∧ F.card ≤ E.card + gs.length ∧
      ∀ t, Good F (fun i j => (gs.foldl (fun w g =>
        w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (W i j)).getD t false) := by
  intro gs
  induction gs with
  | nil =>
    intro _ E W m hE _ hT
    exact ⟨E, hE, by simp, hT⟩
  | cons g gs ih =>
    intro hg E W m hE hm hT
    have hg0 := hg g (by simp)
    obtain ⟨F, hF, hs, hc, hgd⟩ := gate_good hE g hg0.1 hg0.2 _ hT
    obtain ⟨F', hF', hc', hT'⟩ := ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) F
      (fun i j => W i j ++ [g.op.eval (g.inputs.map fun t => (W i j).getD t false)]) (m + 1) hF
      (by intro i j; simp [hm]) (by
        intro t
        rcases Nat.lt_trichotomy t m with h | h | h
        · have : (fun i j => (W i j ++ [g.op.eval (g.inputs.map fun t => (W i j).getD t false)]).getD
              t false) = fun i j => (W i j).getD t false := by
            funext i j
            exact List.getD_append _ _ _ _ (by rw [hm]; exact h)
          rw [this]
          exact (hT t).mono hs
        · have : (fun i j => (W i j ++ [g.op.eval (g.inputs.map fun t => (W i j).getD t false)]).getD
              t false) = fun i j => g.op.eval (g.inputs.map fun t => (W i j).getD t false) := by
            funext i j
            rw [List.getD_append_right _ _ _ _ (by rw [hm]; omega), hm, h, Nat.sub_self]
            rfl
          rw [this]
          exact hgd
        · refine Or.inr ⟨false, ?_⟩
          funext i j
          exact List.getD_eq_default _ _ (by simp [hm]; omega))
    exact ⟨F', hF', by simp only [List.length_cons]; omega, hT'⟩

theorem circ {n : ℕ} (hn : 2 ≤ n) (C : Circuit) (hC : Monotone2 C)
    (h2 : ∀ x : Fin n → Bool, (List.ofFn x).count true = 2 → C.eval (List.ofFn x) = true)
    (h1 : ∀ x : Fin n → Bool, (List.ofFn x).count true ≤ 1 → C.eval (List.ofFn x) = false) :
    ∃ E : Finset (Ent (Fin n)), Prog E ∧ IsW E goal ∧ E.card ≤ C.size := by
  obtain ⟨F, hF, hc, hT⟩ := fold_good C.gates (fun g hg => ⟨by simpa using (hC g hg).1, (hC g hg).2⟩)
    ∅ (fun i j : Fin n => List.ofFn (pt i j)) n Prog.nil (by simp) (by
      intro t
      by_cases ht : t < n
      · refine Or.inl (Or.inl ⟨⟨t, ht⟩, tab_ext fun i j => ?_⟩)
        rw [inp_iff]
        have hp : (List.ofFn (pt i j)).getD t false = pt i j ⟨t, ht⟩ := by
          simp [List.getD_eq_getElem?_getD, ht]
        rw [hp]
        simp only [pt, Bool.or_eq_true, decide_eq_true_eq]
        exact or_congr eq_comm eq_comm
      · refine Or.inr ⟨false, ?_⟩
        funext i j
        exact List.getD_eq_default _ _ (by simp; omega))
  refine ⟨F, hF, ?_, by simpa [Circuit.size] using hc⟩
  have hgoal : (fun i j : Fin n => (C.wires (List.ofFn (pt i j))).getD C.output false) = goal := by
    refine tab_ext fun i j => ?_
    rw [goal_iff]
    have hcard : (List.ofFn (pt i j)).count true = ({i, j} : Finset (Fin n)).card := by
      rw [List.count_ofFn]
      congr 1
      ext k
      simp [pt]
    by_cases hij : i = j
    · have := h1 (pt i j) (by rw [hcard]; subst hij; simp)
      rw [Circuit.eval] at this
      rw [this]
      simp [hij]
    · have := h2 (pt i j) (by rw [hcard, Finset.card_pair hij])
      rw [Circuit.eval] at this
      rw [this]
      simp [hij]
  have hg := hT C.output
  have hg' : Good F (goal : Tab (Fin n)) := by
    rw [← hgoal]
    exact hg
  rcases hg' with h | ⟨c, hc⟩
  · exact h
  · exfalso
    have h00 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
    have h01 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [goal] at h00 h01
    rw [h00] at h01
    exact absurd h01 (by simp)

/-! ### Conflicts, and counting the operand places -/

theorem inp_inj {k k' : ι} (h : (inp k : Tab ι) = inp k') : k = k' := by
  have h1 : (inp k' : Tab ι) k k = true := by rw [← h, inp_iff]; exact Or.inl rfl
  rw [inp_iff] at h1
  exact h1.elim id id

theorem conflict {E : Finset (Ent ι)} (h : OK E) (hg : IsW E goal) {i j : ι} (hij : i ≠ j) :
    ∃ e ∈ E, e.op = true ∧
      ((e.a i i = true ∧ e.a j j = false ∧ e.b i i = false ∧ e.b j j = true) ∨
        (e.a i i = false ∧ e.a j j = true ∧ e.b i i = true ∧ e.b j j = false)) := by
  by_contra hc
  have key : ∀ w, IsW E w → (w i j = true → w i i = true ∨ w j j = true) := by
    refine h.ind _ ?_ ?_
    · intro k hk
      rw [inp_iff] at hk
      rw [inp_iff, inp_iff]
      tauto
    · intro e he ha hb hv
      cases hop : e.op
      · rw [Ent.v_or hop] at hv
        rw [Ent.v_or hop, Ent.v_or hop]
        tauto
      · rw [Ent.v_and hop] at hv
        rw [Ent.v_and hop, Ent.v_and hop]
        have hn : ¬ ((e.a i i = true ∧ e.a j j = false ∧ e.b i i = false ∧ e.b j j = true) ∨
            (e.a i i = false ∧ e.a j j = true ∧ e.b i i = true ∧ e.b j j = false)) :=
          fun h' => hc ⟨e, he, hop, h'⟩
        have h1 := ha hv.1
        have h2 := hb hv.2
        clear ha hb hv hc
        revert hn h1 h2
        cases e.a i i <;> cases e.a j j <;> cases e.b i i <;> cases e.b j j <;> simp
  rcases key _ hg (goal_iff.mpr hij) with t | t
  · exact goal_iff.mp t rfl
  · exact goal_iff.mp t rfl

/-- One when the statement holds, zero when it does not. -/
def nn (p : Prop) : ℕ := if p then 1 else 0

theorem nn_t {p : Prop} (h : p) : nn p = 1 := by simp [nn, h]

theorem nn_f {p : Prop} (h : ¬ p) : nn p = 0 := by simp [nn, h]

theorem card_nn {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, nn (p x) := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : p x <;> simp [nn, h]

theorem sum_nn {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] (f : α → ℕ) :
    ∑ x ∈ s.filter p, f x = ∑ x ∈ s, nn (p x) * f x := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : p x <;> simp [nn, h]

theorem fan_nn (E : Finset (Ent ι)) (w : Tab ι) :
    fan E w = ∑ e ∈ E, (nn (e.a = w) + nn (e.b = w)) := by
  rw [fan]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : e.a = w <;> by_cases h' : e.b = w <;> simp [nn, h, h']

theorem one_place [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (P : Tab ι → Prop) {a : Tab ι}
    (ha : IsW E a) :
    (∑ k : ι, nn (P (inp k)) * nn (a = inp k)) + (∑ g ∈ E, nn (P g.v) * nn (a = g.v)) =
      nn (P a) := by
  rcases ha with ⟨k, rfl⟩ | ⟨g, hg, rfl⟩
  · rw [Finset.sum_eq_single k, Finset.sum_eq_zero]
    · rw [nn_t rfl]
      omega
    · intro g hg
      rw [nn_f (h.ni g hg k).symm, mul_zero]
    · intro k' _ hk'
      rw [nn_f (fun h' => hk' (inp_inj h').symm), mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ k) h'
  · rw [Finset.sum_eq_zero, Finset.sum_eq_single g]
    · rw [nn_t rfl]
      omega
    · intro f hf hfg
      rw [nn_f (fun h' => hfg (h.inj g hg f hf h').symm), mul_zero]
    · intro h'
      exact absurd hg h'
    · intro k _
      rw [nn_f (h.ni g hg k), mul_zero]

theorem places [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (P : Tab ι → Prop) :
    (∑ k : ι, nn (P (inp k)) * fan E (inp k)) + (∑ g ∈ E, nn (P g.v) * fan E g.v) =
      ∑ e ∈ E, (nn (P e.a) + nn (P e.b)) := by
  simp only [fan_nn, Finset.mul_sum, mul_add]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := E), Finset.sum_comm (s := E) (t := E),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [Finset.sum_add_distrib]
  rw [add_add_add_comm, one_place h P (h.wa e he), one_place h P (h.wb e he)]

/-- The AND gates that tell input `i` apart, not counting those with an operand in `C`. -/
def bd (E : Finset (Ent ι)) (C : Tab ι → Prop) (i : ι) : Finset (Ent ι) :=
  E.filter fun e => e.op = true ∧ ¬ C e.a ∧ ¬ C e.b ∧ e.a i i ≠ e.b i i

/-- The entry is forced on by `C`. -/
def Fc (C : Tab ι → Prop) (e : Ent ι) : Prop :=
  (e.op = true ∧ C e.a ∧ C e.b) ∨ (e.op = false ∧ (C e.a ∨ C e.b))

theorem slots [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (C : Tab ι → Prop) (i : ι)
    (hC : ∀ w, C w → w i i = true) (hcl : ∀ e ∈ E, Fc C e → C e.v) (hin : ∀ k, ¬ C (inp k)) :
    (bd E C i).card + (E.filter fun e => C e.v ∧ ¬ Fc C e).card +
        (E.filter fun e => e.v i i = true ∧ ¬ C e.v).card ≤
      fan E (inp i) + ∑ g ∈ E.filter (fun e => e.v i i = true ∧ ¬ C e.v), fan E g.v := by
  have hp := places h (fun w => w i i = true ∧ ¬ C w)
  beta_reduce at hp
  have h1 : (∑ k : ι, nn (inp k i i = true ∧ ¬ C (inp k)) * fan E (inp k)) =
      fan E (inp i) := by
    rw [Finset.sum_eq_single i]
    · rw [nn_t ⟨inp_iff.mpr (Or.inl rfl), hin i⟩, one_mul]
    · intro k _ hk
      rw [nn_f, zero_mul]
      rintro ⟨h', _⟩
      rw [inp_iff] at h'
      rcases h' with h' | h' <;> exact hk h'.symm
    · intro h'
      exact absurd (Finset.mem_univ i) h'
  rw [h1] at hp
  rw [sum_nn, hp, bd, card_nn, card_nn, card_nn, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hf := hcl e he
  have hCa := hC e.a
  have hCb := hC e.b
  have hCv := hC e.v
  unfold Fc at hf ⊢
  cases hop : e.op
  · have hv : e.v i i = (e.a i i || e.b i i) := by simp [Ent.v, hop]
    rw [hv] at hCv ⊢
    simp only [hop] at hf ⊢
    by_cases ca : C e.a <;> by_cases cb : C e.b <;> by_cases cv : C e.v <;>
      cases ha : e.a i i <;> cases hb : e.b i i <;> simp_all [nn]
  · have hv : e.v i i = (e.a i i && e.b i i) := by simp [Ent.v, hop]
    rw [hv] at hCv ⊢
    simp only [hop] at hf ⊢
    by_cases ca : C e.a <;> by_cases cb : C e.b <;> by_cases cv : C e.v <;>
      cases ha : e.a i i <;> cases hb : e.b i i <;> simp_all [nn]

/-- Some wire of `C` is not forced on by earlier wires of `C`: the earliest one. -/
theorem first_pos {E : Finset (Ent ι)} (h : OK E) (C : Tab ι → Prop) (hin : ∀ k, ¬ C (inp k))
    {w : Tab ι} (hw : IsW E w) (hC : C w) : 1 ≤ (E.filter fun e => C e.v ∧ ¬ Fc C e).card := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Finset.card_eq_zero] at h0
  have key : ∀ w, IsW E w → ¬ C w := by
    refine h.ind _ hin ?_
    intro e he ha hb hv
    have : e ∈ E.filter fun e => C e.v ∧ ¬ Fc C e := by
      refine Finset.mem_filter.mpr ⟨he, hv, ?_⟩
      rintro (⟨_, h1, _⟩ | ⟨_, h1 | h1⟩)
      · exact ha h1
      · exact ha h1
      · exact hb h1
    rw [h0] at this
    simp at this
  exact key w hw hC
/-! ### Section F: removing an input that is read once -/

namespace SecF

theorem isW_insert {E : Finset (Ent ι)} {e : Ent ι} {t : Tab ι} :
    IsW (insert e E) t ↔ (IsW E t ∨ t = e.v) := by
  constructor
  · rintro (h | ⟨f, hf, h⟩)
    · exact Or.inl (Or.inl h)
    · rcases Finset.mem_insert.1 hf with h1 | h1
      · rw [h1] at h
        exact Or.inr h
      · exact Or.inl (Or.inr ⟨f, h1, h⟩)
  · rintro (h | h)
    · exact h.mono (Finset.subset_insert _ _)
    · exact Or.inr ⟨e, Finset.mem_insert_self _ _, h⟩

theorem ite_one {p : Prop} [Decidable p] (h : p) : (if p then 1 else 0 : ℕ) = 1 := by simp [h]

theorem fan_insert {E : Finset (Ent ι)} {e : Ent ι} (h : e ∉ E) (t : Tab ι) :
    fan (insert e E) t = ((if e.a = t then 1 else 0) + (if e.b = t then 1 else 0)) + fan E t := by
  unfold fan
  exact Finset.sum_insert h

theorem reader {E : Finset (Ent ι)} {t : Tab ι} (h : 1 ≤ fan E t) :
    ∃ e ∈ E, e.a = t ∨ e.b = t := by
  by_contra hno
  have h0 : fan E t = 0 := Finset.sum_eq_zero (fun e he => by
    have h1 : e.a ≠ t := fun x => hno ⟨e, he, Or.inl x⟩
    have h2 : e.b ≠ t := fun x => hno ⟨e, he, Or.inr x⟩
    simp [h1, h2])
  omega

theorem mono {E : Finset (Ent ι)} (hE : Prog E) :
    ∀ w, IsW E w → ∀ j k, w j j = true → w j k = true := by
  refine hE.ok.ind (fun w => ∀ j k, w j j = true → w j k = true) ?_ ?_
  · intro m j k hj
    rw [inp_iff, or_self] at hj
    exact inp_iff.2 (Or.inl hj)
  · intro e _ ha hb j k hj
    cases hop : e.op
    · rw [Ent.v_or hop] at hj ⊢
      exact hj.imp (ha j k) (hb j k)
    · rw [Ent.v_and hop] at hj ⊢
      exact ⟨ha j k hj.1, hb j k hj.2⟩

/-- Section A: two inputs disagree on some AND entry. -/
theorem conflict {E : Finset (Ent ι)} (hE : Prog E) (hg : IsW E goal) (i j : ι) (hij : i ≠ j) :
    ∃ e ∈ E, e.op = true ∧
      ((e.a i i = true ∧ e.a j j = false ∧ e.b i i = false ∧ e.b j j = true) ∨
       (e.a i i = false ∧ e.a j j = true ∧ e.b i i = true ∧ e.b j j = false)) := by
  by_contra hno
  have key : ∀ p q r s : Bool, (p = true ∨ q = true) → (r = true ∨ s = true) →
      ¬ ((p = true ∧ r = true) ∨ (q = true ∧ s = true)) →
      ((p = true ∧ q = false ∧ r = false ∧ s = true) ∨
       (p = false ∧ q = true ∧ r = true ∧ s = false)) := by decide
  have hP := hE.ok.ind (fun t => t i j = true → t i i = true ∨ t j j = true) ?_ ?_ goal hg
    (goal_iff.2 hij)
  · rw [goal_iff, goal_iff] at hP
    exact hP.elim (fun h => h rfl) (fun h => h rfl)
  · intro k hk
    rw [inp_iff] at hk
    rw [inp_iff, inp_iff, or_self, or_self]
    exact hk
  · intro e he ha hb hab
    cases hop : e.op
    · rw [Ent.v_or hop] at hab
      rw [Ent.v_or hop, Ent.v_or hop]
      rcases hab with hab | hab
      · exact (ha hab).imp Or.inl Or.inl
      · exact (hb hab).imp Or.inr Or.inr
    · rw [Ent.v_and hop] at hab
      rw [Ent.v_and hop, Ent.v_and hop]
      by_contra hc
      exact hno ⟨e, he, hop, key _ _ _ _ (ha hab.1) (hb hab.2) hc⟩

/-- An entry that reads a wire which is constant after the restriction is saved. -/
theorem bad_of {f : κ → ι} {u t : Tab ι} {e : Ent ι} (hc : Cst (rs f t))
    (ht : e.a = t ∨ e.b = t) : Bad f u e := by
  obtain ⟨c, hc⟩ := hc
  have h0 : rs f e.v = Ent.v ⟨e.op, rs f e.a, rs f e.b⟩ := rfl
  rcases ht with ht | ht
  · rw [ht, hc] at h0
    rcases cst_left e.op c (rs f e.b) with h | h
    · exact Or.inr (Or.inr (Or.inr (h0.trans h)))
    · rw [← h0] at h
      exact Or.inr (Or.inl h)
  · rw [ht, hc] at h0
    rcases cst_right e.op c (rs f e.a) with h | h
    · exact Or.inr (Or.inr (Or.inl (h0.trans h)))
    · rw [← h0] at h
      exact Or.inr (Or.inl h)

/-! The wires on at `(i, i)` form a chain, all private to `i`, with end `w`: -/

/-- nothing but the chain has used the chain yet, -/
def StA (i : ι) (E : Finset (Ent ι)) : Prop :=
  ∃ w, IsW E w ∧ w i i = true ∧
    (∀ t, IsW E t → t i i = true → Pv i t ∧ (t ≠ w → 1 ≤ fan E t)) ∧
    (∀ t, IsW E t → t i i = false → ∀ j, j ≠ i → t i j = t j j) ∧
    (∀ e ∈ E, e.op = true → e.a i i = false ∧ e.b i i = false)

/-- or one AND entry has used its end, -/
def StB (i : ι) (E : Finset (Ent ι)) : Prop :=
  (∀ t, IsW E t → t i i = true → Pv i t ∧ 1 ≤ fan E t) ∧
  ∃ z ∈ E, z.op = true ∧ ∃ w y, w i i = true ∧ y i i = false ∧
    (∀ e ∈ E, e.op = true → (e.a i i = true ∨ e.b i i = true) →
      (e.a = w ∧ e.b = y) ∨ (e.a = y ∧ e.b = w)) ∧
    ((z.a = w ∧ z.b = y) ∨ (z.a = y ∧ z.b = w))

/-- or an OR entry that is not private has used it. -/
def StC (i : ι) (E : Finset (Ent ι)) : Prop :=
  ∃ j, j ≠ i ∧ ∀ t, IsW E t → (Pv i t ∧ 1 ≤ fan E t) ∨ t i j = t j j

theorem chain (i : ι) {E : Finset (Ent ι)} (hE : Prog E) :
    (∀ t, IsW E t → Pv i t → fan E t ≤ 1) → StA i E ∨ StB i E ∨ StC i E := by
  induction hE with
  | nil =>
    intro _
    refine Or.inl ⟨inp i, Or.inl ⟨i, rfl⟩, inp_iff.2 (Or.inl rfl), ?_, ?_, by simp⟩
    · rintro t (⟨k, hk⟩ | ⟨e, he, -⟩) ht
      · rw [hk, inp_iff, or_self] at ht
        rw [hk, ← ht]
        refine ⟨fun j => ?_, fun h => absurd rfl h⟩
        rw [inp_iff, or_self]
      · simp at he
    · rintro t (⟨k, hk⟩ | ⟨e, he, -⟩) ht j hj
      · have hki : i ≠ k := by
          intro h
          rw [hk, ← Bool.not_eq_true, inp_iff, or_self] at ht
          exact ht h
        rw [hk, Bool.eq_iff_iff, inp_iff, inp_iff, or_self]
        exact ⟨fun h => h.resolve_left hki, Or.inr⟩
      · simp at he
  | @cons E e hE ha hb hn ih =>
    intro H
    have hne : e ∉ E := Prog.nin hn
    have up : ∀ t, IsW E t → IsW (insert e E) t := fun t h => h.mono (Finset.subset_insert _ _)
    have ff := fan_insert hne
    have fle : ∀ t, fan E t ≤ fan (insert e E) t := fun t => by
      rw [ff t]
      exact Nat.le_add_left _ _
    have ra : fan E e.a + 1 ≤ fan (insert e E) e.a := by
      rw [ff, ite_one rfl]
      omega
    have rb : fan E e.b + 1 ≤ fan (insert e E) e.b := by
      rw [ff, ite_one (p := e.b = e.b) rfl]
      omega
    have hH : ∀ t, IsW E t → Pv i t → fan (insert e E) t ≤ 1 := fun t h => H t (up t h)
    have huse : ∀ t, IsW E t → Pv i t → 1 ≤ fan E t → (e.a = t ∨ e.b = t) → False := by
      intro t ht hp h1 h2
      have h3 := hH t ht hp
      rcases h2 with h2 | h2
      · rw [← h2] at h1 h3
        omega
      · rw [← h2] at h1 h3
        omega
    rcases ih (fun t ht hp => le_trans (fle t) (hH t ht hp)) with
      ⟨w, hw, hwi, hon, hoff, hand⟩ | ⟨hon, z, hz, hzo, w, y, hwi, hyi, hand, hzz⟩ | ⟨j, hj, hC⟩
    · have opW : ∀ t, IsW E t → (e.a = t ∨ e.b = t) → t i i = true → t = w := by
        intro t ht h1 h2
        by_contra h3
        obtain ⟨h4, h5⟩ := hon t ht h2
        exact huse t ht h4 (h5 h3) h1
      have key : ∀ y, IsW E y → y i i = false →
          ((e.a = w ∧ e.b = y) ∨ (e.a = y ∧ e.b = w)) →
          StA i (insert e E) ∨ StB i (insert e E) ∨ StC i (insert e E) := by
        intro y hy hyi hwy
        have hfw : 1 ≤ fan (insert e E) w := by
          rcases hwy with ⟨h, -⟩ | ⟨-, h⟩
          · rw [← h]; omega
          · rw [← h]; omega
        have hon' : ∀ t, IsW E t → t i i = true → Pv i t ∧ 1 ≤ fan (insert e E) t := by
          intro t ht hti
          obtain ⟨h1, h2⟩ := hon t ht hti
          refine ⟨h1, ?_⟩
          by_cases h : t = w
          · rw [h]; exact hfw
          · exact le_trans (h2 h) (fle t)
        have hpw : Pv i w := (hon w hw hwi).1
        cases hop : e.op
        · have hv : ∀ x x', e.v x x' = (w x x' || y x x') := by
            intro x x'
            rcases hwy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp [Ent.v, hop, h1, h2]
            · simp [Ent.v, hop, h1, h2, Bool.or_comm]
          by_cases hy1 : ∃ j, j ≠ i ∧ y j j = true
          · obtain ⟨j, hj, hyj⟩ := hy1
            have hwij := mono hE w hw i j hwi
            refine Or.inr (Or.inr ⟨j, hj, ?_⟩)
            intro t ht
            rcases isW_insert.1 ht with ht | ht
            · rcases Bool.eq_false_or_eq_true (t i i) with hti | hti
              · exact Or.inl (hon' t ht hti)
              · exact Or.inr (hoff t ht hti j hj)
            · right
              rw [ht, hv i j, hv j j]
              simp [hyj, hwij]
          · refine Or.inl ⟨e.v, isW_insert.2 (Or.inr rfl), by simp [hv, hwi], ?_, ?_, ?_⟩
            · intro t ht hti
              rcases isW_insert.1 ht with ht | ht
              · exact ⟨(hon' t ht hti).1, fun _ => (hon' t ht hti).2⟩
              · refine ⟨?_, fun h => absurd ht h⟩
                rw [ht]
                intro j
                rw [hv, Bool.or_eq_true]
                constructor
                · rintro (h | h)
                  · exact (hpw j).1 h
                  · by_contra hj
                    exact hy1 ⟨j, hj, h⟩
                · exact fun h => Or.inl ((hpw j).2 h)
            · intro t ht hti j hj
              rcases isW_insert.1 ht with ht | ht
              · exact hoff t ht hti j hj
              · rw [ht, hv, hwi] at hti
                simp at hti
            · intro f hf hfo
              rcases Finset.mem_insert.1 hf with h | h
              · rw [h, hop] at hfo
                exact absurd hfo (by simp)
              · exact hand f h hfo
        · refine Or.inr (Or.inl ⟨?_, e, Finset.mem_insert_self _ _, hop, w, y, hwi, hyi, ?_, hwy⟩)
          · intro t ht hti
            rcases isW_insert.1 ht with ht | ht
            · exact hon' t ht hti
            · exfalso
              rw [ht, Ent.v_and hop] at hti
              rcases hwy with ⟨-, h2⟩ | ⟨h1, -⟩
              · rw [h2, hyi] at hti
                exact absurd hti.2 (by simp)
              · rw [h1, hyi] at hti
                exact absurd hti.1 (by simp)
          · intro f hf hfo hfi
            rcases Finset.mem_insert.1 hf with h | h
            · rw [h]; exact hwy
            · obtain ⟨h1, h2⟩ := hand f h hfo
              rw [h1, h2] at hfi
              simp at hfi
      rcases Bool.eq_false_or_eq_true (e.a i i) with hai | hai
      · have h1 := opW _ ha (Or.inl rfl) hai
        rcases Bool.eq_false_or_eq_true (e.b i i) with hbi | hbi
        · exfalso
          have h2 := opW _ hb (Or.inr rfl) hbi
          have h3 := hH w hw (hon w hw hwi).1
          rw [ff, ite_one h1, ite_one h2] at h3
          omega
        · exact key _ hb hbi (Or.inl ⟨h1, rfl⟩)
      · rcases Bool.eq_false_or_eq_true (e.b i i) with hbi | hbi
        · exact key _ ha hai (Or.inr ⟨rfl, opW _ hb (Or.inr rfl) hbi⟩)
        · have hvi : e.v i i = false := by simp [Ent.v, hai, hbi]
          refine Or.inl ⟨w, up w hw, hwi, ?_, ?_, ?_⟩
          · intro t ht hti
            rcases isW_insert.1 ht with ht | ht
            · obtain ⟨h1, h2⟩ := hon t ht hti
              exact ⟨h1, fun h => le_trans (h2 h) (fle t)⟩
            · rw [ht, hvi] at hti
              exact absurd hti (by simp)
          · intro t ht hti j hj
            rcases isW_insert.1 ht with ht | ht
            · exact hoff t ht hti j hj
            · have h1 := hoff _ ha hai j hj
              have h2 := hoff _ hb hbi j hj
              rw [ht]
              simp [Ent.v, h1, h2]
          · intro f hf hfo
            rcases Finset.mem_insert.1 hf with h | h
            · rw [h]; exact ⟨hai, hbi⟩
            · exact hand f h hfo
    · have nu : ∀ t, IsW E t → (e.a = t ∨ e.b = t) → t i i = false := by
        intro t ht h1
        rcases Bool.eq_false_or_eq_true (t i i) with h | h
        · exact absurd h1 (huse t ht (hon t ht h).1 (hon t ht h).2)
        · exact h
      have hai := nu _ ha (Or.inl rfl)
      have hbi := nu _ hb (Or.inr rfl)
      have hvi : e.v i i = false := by simp [Ent.v, hai, hbi]
      refine Or.inr (Or.inl ⟨?_, z, Finset.mem_insert_of_mem hz, hzo, w, y, hwi, hyi, ?_, hzz⟩)
      · intro t ht hti
        rcases isW_insert.1 ht with ht | ht
        · exact ⟨(hon t ht hti).1, le_trans (hon t ht hti).2 (fle t)⟩
        · rw [ht, hvi] at hti
          exact absurd hti (by simp)
      · intro f hf hfo hfi
        rcases Finset.mem_insert.1 hf with h | h
        · rw [h, hai, hbi] at hfi
          simp at hfi
        · exact hand f h hfo hfi
    · have nu : ∀ t, IsW E t → (e.a = t ∨ e.b = t) → t i j = t j j := by
        intro t ht h1
        rcases hC t ht with h | h
        · exact absurd h1 (huse t ht h.1 h.2)
        · exact h
      have h1 := nu _ ha (Or.inl rfl)
      have h2 := nu _ hb (Or.inr rfl)
      refine Or.inr (Or.inr ⟨j, hj, ?_⟩)
      intro t ht
      rcases isW_insert.1 ht with ht | ht
      · exact (hC t ht).imp (fun h => ⟨h.1, le_trans h.2 (fle t)⟩) id
      · right
        rw [ht]
        simp [Ent.v, h1, h2]

/-- Section F: if input `i` and every entry private to `i` is read at most once, three entries go
with `i`. -/
theorem remove [Fintype ι] (hc : 3 ≤ Fintype.card ι) {E : Finset (Ent ι)} (hE : Prog E)
    (hg : IsW E goal) (hr : ∀ e ∈ E, e.v ≠ goal → 1 ≤ fan E e.v) (i : ι)
    (hi : fan E (inp i) ≤ 1) (hp : ∀ e ∈ E, Pv i e.v → fan E e.v ≤ 1) :
    ∃ F : Finset (Ent {j : ι // j ≠ i}), Prog F ∧ IsW F goal ∧ F.card + 3 ≤ E.card := by
  have h2 : 1 < ((Finset.univ : Finset ι).erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.1 h2
  have hj : j ≠ i := Finset.ne_of_mem_erase hj
  have hk : k ≠ i := Finset.ne_of_mem_erase hk
  have hok := hE.ok
  have H : ∀ t, IsW E t → Pv i t → fan E t ≤ 1 := by
    rintro t (⟨m, hm⟩ | ⟨e, he, hm⟩) ht
    · have h1 : m = i := (ht m).1 (by rw [hm]; exact inp_iff.2 (Or.inl rfl))
      rw [hm, h1]
      exact hi
    · rw [hm] at ht ⊢
      exact hp e he ht
  rcases chain i hE H with
    ⟨w, hw, hwi, hon, hoff, hand⟩ | ⟨hon, z, hz, hzo, w, y, hwi, hyi, hand, hzz⟩ | ⟨l, hl, hC⟩
  · exfalso
    obtain ⟨e, he, heo, h⟩ := conflict hE hg i j hj.symm
    obtain ⟨h3, h4⟩ := hand e he heo
    rw [h3, h4] at h
    simp at h
  · have hyj : ∀ j, j ≠ i → y j j = true := by
      intro j hj
      obtain ⟨e, he, heo, h⟩ := conflict hE hg i j hj.symm
      have h' : e.a i i = true ∨ e.b i i = true := by
        rcases h with h | h
        · exact Or.inl h.1
        · exact Or.inr h.2.2.1
      rcases hand e he heo h' with ⟨-, h1⟩ | ⟨h1, -⟩
      · rcases h with h | h
        · rw [h1] at h
          exact h.2.2.2
        · rw [h1, hyi] at h
          exact absurd h.2.2.1 (by simp)
      · rcases h with h | h
        · rw [h1, hyi] at h
          exact absurd h.1 (by simp)
        · rw [h1] at h
          exact h.2.1
    have hzy : z.a = y ∨ z.b = y := hzz.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    have hzw : z.a = w ∨ z.b = w := hzz.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have hyW : IsW E y := by
      rcases hzy with h | h
      · rw [← h]; exact hok.wa z hz
      · rw [← h]; exact hok.wb z hz
    have zv : ∀ x x', z.v x x' = true → w x x' = true ∧ y x x' = true := by
      intro x x' h
      rw [Ent.v_and hzo] at h
      rcases hzz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at h; exact h
      · rw [h1, h2] at h; exact h.symm
    let f : {j : ι // j ≠ i} → ι := Subtype.val
    let u : Tab ι := fun _ _ => false
    have hyc : Cst (rs f y) :=
      ⟨true, by funext a b; exact mono hE y hyW a.1 b.1 (hyj a.1 a.2)⟩
    have hic : Cst (rs f (inp i)) := by
      refine ⟨false, ?_⟩
      funext a b
      rw [← Bool.not_eq_true]
      intro h
      exact (inp_iff.1 h).elim a.2 b.2
    obtain ⟨ey, hey, hye⟩ : ∃ e ∈ E, y = e.v := by
      rcases hyW with ⟨m, hm⟩ | h
      · exfalso
        have h1 := hyj j hj
        have h2 := hyj k hk
        rw [hm, inp_iff, or_self] at h1 h2
        exact hjk (h1.trans h2.symm)
      · exact h
    obtain ⟨rk, hrk⟩ := hok.rk
    have hry : rk y < rk z.v := by
      rcases hzy with h | h
      · rw [← h]; exact (hrk z hz).1
      · rw [← h]; exact (hrk z hz).2
    have badY : Bad f u ey := by
      refine Or.inr (Or.inl ?_)
      rw [← hye]
      exact hyc
    have badZ : Bad f u z := bad_of hyc hzy
    have nzy : z ≠ ey := by
      intro h
      rw [h, ← hye] at hry
      exact lt_irrefl _ hry
    obtain ⟨t, ht, badT, nty, ntz⟩ : ∃ t ∈ E, Bad f u t ∧ t ≠ ey ∧ t ≠ z := by
      by_cases hwI : w = inp i
      · have hz0 : ∀ x x', x ≠ i → x' ≠ i → z.v x x' = false := by
          intro x x' hx hx'
          rw [← Bool.not_eq_true]
          intro h
          have h1 := (zv x x' h).1
          rw [hwI, inp_iff] at h1
          exact h1.elim hx hx'
        have hzc : Cst (rs f z.v) :=
          ⟨false, by funext a b; exact hz0 a.1 b.1 a.2 b.2⟩
        have hzg : z.v ≠ goal := by
          intro h
          have h1 := hz0 j k hj hk
          rw [h, ← Bool.not_eq_true, goal_iff] at h1
          exact h1 hjk
        obtain ⟨r, hrE, hrz⟩ := reader (hr z hz hzg)
        have hrr : rk z.v < rk r.v := by
          rcases hrz with h | h
          · rw [← h]; exact (hrk r hrE).1
          · rw [← h]; exact (hrk r hrE).2
        refine ⟨r, hrE, bad_of hzc hrz, ?_, ?_⟩
        · intro h
          rw [h, ← hye] at hrr
          exact lt_asymm hrr hry
        · intro h
          rw [h] at hrr
          exact lt_irrefl _ hrr
      · have hion : (inp i : Tab ι) i i = true := inp_iff.2 (Or.inl rfl)
        obtain ⟨e, he, hei⟩ := reader (hon (inp i) (Or.inl ⟨i, rfl⟩) hion).2
        have hev : e.v i i = true := by
          have hab : e.a i i = true ∨ e.b i i = true := by
            rcases hei with h | h
            · rw [h]; exact Or.inl hion
            · rw [h]; exact Or.inr hion
          cases hop : e.op
          · exact (Ent.v_or hop).2 hab
          · exfalso
            have hyn : y ≠ inp i := by
              intro h
              rw [h, hion] at hyi
              exact absurd hyi (by simp)
            rcases hand e he hop hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2] at hei
              exact hei.elim hwI hyn
            · rw [h1, h2] at hei
              exact hei.elim hyn hwI
        refine ⟨e, he, bad_of hic hei, ?_, ?_⟩
        · intro h
          rw [h, ← hye, hyi] at hev
          exact absurd hev (by simp)
        · intro h
          rw [h] at hev
          have h1 := (zv i i hev).2
          rw [hyi] at h1
          exact absurd h1 (by simp)
    have wu : ∀ t, IsW E t → t ≠ u := by
      rintro t (⟨m, hm⟩ | ⟨e, he, hm⟩) h
      · have h1 : (inp m : Tab ι) m m = true := inp_iff.2 (Or.inl rfl)
        rw [← hm, h] at h1
        exact absurd h1 (by simp [u])
      · exact hok.nc e he ⟨false, by rw [← hm, h]⟩
    obtain ⟨F, hF, hW, hcard⟩ := res (f := f) Subtype.val_injective u hE
      (fun e he => ⟨wu _ (hok.wa e he), wu _ (hok.wb e he)⟩)
    have h3 : ({ey, z, t} : Finset (Ent ι)).card = 3 :=
      Finset.card_eq_three.2 ⟨ey, z, t, nzy.symm, nty.symm, ntz.symm, rfl⟩
    have hsub : ({ey, z, t} : Finset (Ent ι)) ⊆ E.filter (Bad f u) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h
      · rw [h]; exact Finset.mem_filter.2 ⟨hey, badY⟩
      · rw [h]; exact Finset.mem_filter.2 ⟨hz, badZ⟩
      · rw [h]; exact Finset.mem_filter.2 ⟨ht, badT⟩
    have hle := Finset.card_le_card hsub
    refine ⟨F, hF, ?_, by omega⟩
    have hgg : rs f goal = goal := tab_ext fun a b => by
      rw [rs, goal_iff, goal_iff]
      exact Subtype.val_injective.ne_iff
    have hG := hW goal hg (wu _ hg)
    rw [hgg] at hG
    rcases hG with h | ⟨c, hcc⟩
    · exact h
    · exfalso
      have h1 : (goal : Tab {j : ι // j ≠ i}) ⟨j, hj⟩ ⟨k, hk⟩ = true :=
        goal_iff.2 (fun h => hjk (congrArg Subtype.val h))
      have h2 : ¬ (goal : Tab {j : ι // j ≠ i}) ⟨j, hj⟩ ⟨j, hj⟩ = true :=
        fun h => goal_iff.1 h rfl
      rw [hcc] at h1 h2
      exact h2 h1
  · exfalso
    rcases hC goal hg with h | h
    · exact goal_iff.1 ((h.1 i).2 rfl) rfl
    · have h1 : (goal : Tab ι) i l = true := goal_iff.2 hl.symm
      rw [h] at h1
      exact goal_iff.1 h1 rfl

end SecF




/-! ### Disjoint boxes of sign patterns -/

/-- The subsets of `G` that agree with the sides `s` on `D`. -/
def boxOf {γ : Type*} [DecidableEq γ] (G D : Finset γ) (s : γ → Bool) : Finset (Finset γ) :=
  (G \ D).powerset.image (fun R => R ∪ D.filter (fun g => s g = true))

theorem boxOf_card {γ : Type*} [DecidableEq γ] {G D : Finset γ} (s : γ → Bool) (h : D ⊆ G) :
    (boxOf G D s).card = 2 ^ (G.card - D.card) := by
  unfold boxOf
  rw [Finset.card_image_of_injOn, Finset.card_powerset]
  · have h1 := Finset.card_sdiff_add_card_eq_card h
    rw [show (G \ D).card = G.card - D.card by omega]
  · intro R hR S hS h1
    have hR' : R ⊆ G \ D := Finset.mem_powerset.mp (Finset.mem_coe.mp hR)
    have hS' : S ⊆ G \ D := Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
    ext a
    have ha := Finset.ext_iff.mp h1 a
    simp only [Finset.mem_union, Finset.mem_filter] at ha
    constructor
    · intro haR
      have hn := (Finset.mem_sdiff.mp (hR' haR)).2
      rcases ha.mp (Or.inl haR) with h2 | h2
      · exact h2
      · exact absurd h2.1 hn
    · intro haS
      have hn := (Finset.mem_sdiff.mp (hS' haS)).2
      rcases ha.mpr (Or.inl haS) with h2 | h2
      · exact h2
      · exact absurd h2.1 hn

theorem boxOf_sub {γ : Type*} [DecidableEq γ] {G D : Finset γ} (s : γ → Bool) (h : D ⊆ G) :
    boxOf G D s ⊆ G.powerset := by
  intro T hT
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hT
  exact Finset.mem_powerset.mpr (Finset.union_subset
    ((Finset.mem_powerset.mp hR).trans Finset.sdiff_subset) ((Finset.filter_subset _ _).trans h))

theorem boxOf_disj {γ : Type*} [DecidableEq γ] {G D D' : Finset γ} {s s' : γ → Bool} {g : γ}
    (hD : g ∈ D) (hD' : g ∈ D') (hs : s g ≠ s' g) : Disjoint (boxOf G D s) (boxOf G D' s') := by
  rw [Finset.disjoint_left]
  intro T hT hT'
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨S, hS, hSe⟩ := Finset.mem_image.mp hT'
  have hRg : g ∉ R := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hR h)).2 hD
  have hSg : g ∉ S := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS h)).2 hD'
  have e := Finset.ext_iff.mp hSe g
  simp only [Finset.mem_union, Finset.mem_filter, hRg, hSg, hD, hD', true_and, false_or] at e
  exact hs (Bool.eq_iff_iff.mpr e.symm)

theorem box {ι γ : Type*} [DecidableEq ι] [DecidableEq γ] (I : Finset ι) (dom : ι → Finset γ)
    (side : ι → γ → Bool) (G : Finset γ) (hG : ∀ i ∈ I, dom i ⊆ G)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ g ∈ dom i, g ∈ dom j ∧ side i g ≠ side j g) :
    ∑ i ∈ I, 2 ^ (G.card - (dom i).card) ≤ 2 ^ G.card := by
  have hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (boxOf G (dom i) (side i)) (boxOf G (dom j) (side j)) := by
    intro i hi j hj hij
    obtain ⟨g, hgi, hgj, hne⟩ := hd i hi j hj hij
    exact boxOf_disj hgi hgj hne
  calc ∑ i ∈ I, 2 ^ (G.card - (dom i).card)
      = ∑ i ∈ I, (boxOf G (dom i) (side i)).card :=
        Finset.sum_congr rfl (fun i hi => (boxOf_card (side i) (hG i hi)).symm)
    _ = (I.biUnion (fun i => boxOf G (dom i) (side i))).card := by
        symm
        apply Finset.card_biUnion
        intro i hi j hj hij
        exact hdisj i hi j hj hij
    _ ≤ G.powerset.card := by
        apply Finset.card_le_card
        intro T hT
        obtain ⟨i, hi, hTi⟩ := Finset.mem_biUnion.mp hT
        exact boxOf_sub (side i) (hG i hi) hTi
    _ = 2 ^ G.card := Finset.card_powerset G

theorem box' {ι γ : Type*} [DecidableEq ι] [DecidableEq γ] (I : Finset ι) (dom : ι → Finset γ)
    (side : ι → γ → Bool) (G : Finset γ) (k : ι → ℕ) (K : ℕ) (hG : ∀ i ∈ I, dom i ⊆ G)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ g ∈ dom i, g ∈ dom j ∧ side i g ≠ side j g)
    (hk : ∀ i ∈ I, (dom i).card ≤ k i) (hK : ∀ i ∈ I, k i ≤ K) :
    ∑ i ∈ I, 2 ^ (K - k i) ≤ 2 ^ K := by
  have h1 : ∑ i ∈ I, 2 ^ (K - k i) * 2 ^ G.card ≤
      ∑ i ∈ I, 2 ^ K * 2 ^ (G.card - (dom i).card) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    have a1 := hk i hi
    have a2 := hK i hi
    have a3 := Finset.card_le_card (hG i hi)
    omega
  rw [← Finset.sum_mul, ← Finset.mul_sum] at h1
  have h2 := le_trans h1 (Nat.mul_le_mul_left (2 ^ K) (box I dom side G hG hd))
  exact Nat.le_of_mul_le_mul_right h2 (pow_pos (by norm_num) _)

/-! ### The shape count -/

/-- The extra fan of the gates of `S` that input `i` turns on. -/
def xs {ι γ : Type*} (ex : γ → ℕ) (mem : ι → γ → Bool) (i : ι) (S : Finset γ) : ℕ :=
  ∑ g ∈ S.filter (fun g => mem i g = true), ex g

theorem xs_le {ι γ : Type*} (ex : γ → ℕ) (mem : ι → γ → Bool) (i : ι) {S T : Finset γ}
    (h : S ⊆ T) : xs ex mem i S ≤ ∑ g ∈ T, ex g :=
  Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans h)

theorem xs_sum {ι γ : Type*} (ex : γ → ℕ) (mem : ι → γ → Bool) (s : Finset ι) (S : Finset γ) :
    ∑ i ∈ s, xs ex mem i S = ∑ g ∈ S, ex g * (s.filter (fun i => mem i g = true)).card := by
  unfold xs
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

theorem pow_lin (E t : ℕ) (h : t ≤ E) : 2 * 2 ^ E ≤ 2 * 2 ^ (E - t) + t * 2 ^ E := by
  rcases t with _ | _ | t
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m, E = m + 1 := ⟨E - 1, by omega⟩
    rw [show m + 1 - (0 + 1) = m by omega, pow_succ]
    generalize 2 ^ m = y
    omega
  · have h1 := Nat.mul_le_mul_right (2 ^ E) (show 2 ≤ t + 1 + 1 by omega)
    exact le_trans h1 (Nat.le_add_left _ _)

theorem sum_lin {ι : Type*} (s : Finset ι) (t : ι → ℕ) (E M : ℕ) (ht : ∀ i ∈ s, t i ≤ E)
    (h : ∑ i ∈ s, 2 ^ (E - t i) ≤ M * 2 ^ E) : 2 * s.card ≤ 2 * M + ∑ i ∈ s, t i := by
  have h1 : ∑ i ∈ s, 2 * 2 ^ E ≤ ∑ i ∈ s, (2 * 2 ^ (E - t i) + t i * 2 ^ E) :=
    Finset.sum_le_sum (fun i hi => pow_lin E (t i) (ht i hi))
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at h1
  have h2 : (2 * s.card) * 2 ^ E ≤ (2 * M + ∑ i ∈ s, t i) * 2 ^ E := by
    calc (2 * s.card) * 2 ^ E = s.card * (2 * 2 ^ E) := by ring
      _ ≤ 2 * (∑ i ∈ s, 2 ^ (E - t i)) + (∑ i ∈ s, t i) * 2 ^ E := h1
      _ ≤ 2 * (M * 2 ^ E) + (∑ i ∈ s, t i) * 2 ^ E :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) _
      _ = (2 * M + ∑ i ∈ s, t i) * 2 ^ E := by ring
  exact Nat.le_of_mul_le_mul_right h2 (pow_pos (by norm_num) _)

/-- The weighted count for one set `s` of inputs and one set `S` of shared gates. -/
theorem kind_lin {ι γ : Type*} [Fintype ι] (E : ℕ) (Gs : Finset γ) (ex : γ → ℕ) (b : ι → ℕ)
    (mem : ι → γ → Bool) (hsum : (∑ i, b i) + ∑ g ∈ Gs, ex g ≤ E) (s : Finset ι) (S : Finset γ)
    (hS : S ⊆ Gs) (M : ℕ) (h : ∑ i ∈ s, 2 ^ (E - (b i + xs ex mem i S)) ≤ M * 2 ^ E) :
    2 * s.card ≤
      2 * M + ((∑ i, b i) + ∑ g ∈ S, ex g * (s.filter (fun i => mem i g = true)).card) := by
  have hb : ∀ i, b i ≤ ∑ i, b i := fun i =>
    Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h1 := sum_lin s (fun i => b i + xs ex mem i S) E M
    (fun i _ => le_trans (Nat.add_le_add (hb i) (xs_le ex mem i hS)) hsum) h
  rw [Finset.sum_add_distrib, xs_sum] at h1
  have h2 : ∑ i ∈ s, b i ≤ ∑ i, b i := Finset.sum_le_sum_of_subset (Finset.subset_univ s)
  omega

/-- Two branching gates use up the whole extra fan of two. -/
theorem two_ex {γ : Type*} [DecidableEq γ] (Gs : Finset γ) (ex : γ → ℕ) {g h : γ} (hg : g ∈ Gs)
    (hh : h ∈ Gs) (hgh : g ≠ h) (eg : 1 ≤ ex g) (eh : 1 ≤ ex h) (hX : ∑ k ∈ Gs, ex k ≤ 2) :
    ex g = 1 ∧ ex h = 1 ∧ (∑ k ∈ Gs, ex k = 2) ∧
      ∀ k ∈ Gs, k ≠ g → k ≠ h → ex k = 0 := by
  have hh' : h ∈ Gs.erase g := Finset.mem_erase.mpr ⟨hgh.symm, hh⟩
  have a1 := Finset.add_sum_erase Gs ex hg
  have a2 := Finset.add_sum_erase (Gs.erase g) ex hh'
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro k hk hkg hkh
  have hk' : k ∈ (Gs.erase g).erase h :=
    Finset.mem_erase.mpr ⟨hkh, Finset.mem_erase.mpr ⟨hkg, hk⟩⟩
  have a3 : ex k ≤ ∑ x ∈ (Gs.erase g).erase h, ex x :=
    Finset.single_le_sum (f := ex) (fun _ _ => Nat.zero_le _) hk'
  omega

theorem shape {ι γ : Type*} [Fintype ι] [DecidableEq γ] (E : ℕ) (Gs : Finset γ) (ex : γ → ℕ)
    (b : ι → ℕ) (mem : ι → γ → Bool) (cl : γ → γ → Bool) (hE : E ≤ 2)
    (hrefl : ∀ g ∈ Gs, cl g g = true)
    (hsum : (∑ i, b i) + ∑ g ∈ Gs, ex g ≤ E)
    (h0 : ∑ i, 2 ^ (E + 2 - (2 + b i + xs ex mem i Gs)) ≤ 2 ^ (E + 2))
    (h1 : ∀ g ∈ Gs, ∑ i ∈ Finset.univ.filter (fun i => mem i g = true),
      2 ^ (E + 1 - (1 + b i + xs ex mem i (Gs.filter (fun k => ¬ cl g k = true)))) ≤ 2 ^ (E + 1))
    (h2 : ∀ g ∈ Gs, ∀ h ∈ Gs, g ≠ h → ¬ cl g h = true → ¬ cl h g = true →
      ∑ i ∈ Finset.univ.filter (fun i => mem i g = true ∧ mem i h = true),
        2 ^ (E - (b i + xs ex mem i (Gs.filter (fun k => ¬ cl g k = true ∧ ¬ cl h k = true))))
          ≤ 2 ^ E) :
    Fintype.card ι ≤ E + 4 := by
  have A0 := kind_lin E Gs ex b mem hsum Finset.univ Gs (Finset.Subset.refl _) 4 (by
    have e : ∀ i, E - (b i + xs ex mem i Gs) = E + 2 - (2 + b i + xs ex mem i Gs) := by
      intro i; omega
    simp only [e]
    calc _ ≤ 2 ^ (E + 2) := h0
      _ = 4 * 2 ^ E := by rw [pow_add]; ring)
  have A1 : ∀ g ∈ Gs, _ := fun g hg => kind_lin E Gs ex b mem hsum
    (Finset.univ.filter (fun i => mem i g = true)) (Gs.filter (fun k => ¬ cl g k = true))
    (Finset.filter_subset _ _) 2 (by
      have e : ∀ i, E - (b i + xs ex mem i (Gs.filter (fun k => ¬ cl g k = true))) =
          E + 1 - (1 + b i + xs ex mem i (Gs.filter (fun k => ¬ cl g k = true))) := by
        intro i; omega
      simp only [e]
      calc _ ≤ 2 ^ (E + 1) := h1 g hg
        _ = 2 * 2 ^ E := by rw [pow_add]; ring)
  rw [Finset.card_univ] at A0
  by_cases hall : ∀ g ∈ Gs, 1 ≤ ex g → (Finset.univ.filter (fun i => mem i g = true)).card ≤ 2
  · have a : ∑ g ∈ Gs, ex g * (Finset.univ.filter (fun i => mem i g = true)).card ≤
        ∑ g ∈ Gs, ex g * 2 := by
      apply Finset.sum_le_sum
      intro g hg
      rcases Nat.eq_zero_or_pos (ex g) with h | h
      · rw [h, zero_mul, zero_mul]
      · exact Nat.mul_le_mul_left _ (hall g hg h)
    rw [← Finset.sum_mul] at a
    omega
  · push Not at hall
    obtain ⟨g, hg, hge, hgN⟩ := hall
    have a1 := A1 g hg
    have hgX : ex g ≤ ∑ k ∈ Gs, ex k :=
      Finset.single_le_sum (f := ex) (fun _ _ => Nat.zero_le _) hg
    by_cases hout : ∃ h ∈ Gs, ¬ cl g h = true ∧ 1 ≤ ex h
    · obtain ⟨h, hh, hclh, hhe⟩ := hout
      have hne : g ≠ h := by
        rintro rfl
        exact hclh (hrefl g hg)
      obtain ⟨eg, eh, eX, ez⟩ := two_ex Gs ex hg hh hne hge hhe (by omega)
      have t1 : ∑ k ∈ Gs.filter (fun k => ¬ cl g k = true), ex k *
          ((Finset.univ.filter (fun i => mem i g = true)).filter (fun i => mem i k = true)).card =
          ((Finset.univ.filter (fun i => mem i g = true)).filter
            (fun i => mem i h = true)).card := by
        rw [Finset.sum_eq_single h]
        · rw [eh, one_mul]
        · intro k hk hkh
          have hk' := Finset.mem_filter.mp hk
          have hkg : k ≠ g := by
            rintro rfl
            exact hk'.2 (hrefl k hk'.1)
          rw [ez k hk'.1 hkg hkh, zero_mul]
        · intro hn
          exact absurd (Finset.mem_filter.mpr ⟨hh, hclh⟩) hn
      rw [t1] at a1
      by_cases hgh : cl h g = true
      · have a2 := A1 h hh
        have t2 : ∑ k ∈ Gs.filter (fun k => ¬ cl h k = true), ex k *
            ((Finset.univ.filter (fun i => mem i h = true)).filter
              (fun i => mem i k = true)).card = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk' := Finset.mem_filter.mp hk
          have hkh : k ≠ h := by
            rintro rfl
            exact hk'.2 (hrefl k hk'.1)
          have hkg : k ≠ g := by
            rintro rfl
            exact hk'.2 hgh
          rw [ez k hk'.1 hkg hkh, zero_mul]
        rw [t2] at a2
        have a3 : ((Finset.univ.filter (fun i => mem i g = true)).filter
            (fun i => mem i h = true)).card ≤
            (Finset.univ.filter (fun i => mem i h = true)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        have t3 : ∑ k ∈ Gs, ex k * (Finset.univ.filter (fun i => mem i k = true)).card =
            (Finset.univ.filter (fun i => mem i g = true)).card +
            (Finset.univ.filter (fun i => mem i h = true)).card := by
          have hh' : h ∈ Gs.erase g := Finset.mem_erase.mpr ⟨hne.symm, hh⟩
          rw [← Finset.add_sum_erase Gs _ hg, ← Finset.add_sum_erase (Gs.erase g) _ hh']
          rw [Finset.sum_eq_zero (s := (Gs.erase g).erase h)]
          · rw [eg, eh, one_mul, one_mul, add_zero]
          · intro k hk
            have hk1 := Finset.mem_erase.mp hk
            have hk2 := Finset.mem_erase.mp hk1.2
            rw [ez k hk2.2 hk2.1 hk1.1, zero_mul]
        rw [t3] at A0
        omega
      · have a2 := kind_lin E Gs ex b mem hsum
          (Finset.univ.filter (fun i => mem i g = true ∧ mem i h = true))
          (Gs.filter (fun k => ¬ cl g k = true ∧ ¬ cl h k = true))
          (Finset.filter_subset _ _) 1 (by
            rw [one_mul]
            exact h2 g hg h hh hne hclh hgh)
        have t2 : ∑ k ∈ Gs.filter (fun k => ¬ cl g k = true ∧ ¬ cl h k = true), ex k *
            ((Finset.univ.filter (fun i => mem i g = true ∧ mem i h = true)).filter
              (fun i => mem i k = true)).card = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk' := Finset.mem_filter.mp hk
          have hkh : k ≠ h := by
            rintro rfl
            exact hk'.2.2 (hrefl k hk'.1)
          have hkg : k ≠ g := by
            rintro rfl
            exact hk'.2.1 (hrefl k hk'.1)
          rw [ez k hk'.1 hkg hkh, zero_mul]
        rw [t2] at a2
        rw [Finset.filter_filter] at a1
        omega
    · push Not at hout
      have t1 : ∑ k ∈ Gs.filter (fun k => ¬ cl g k = true), ex k *
          ((Finset.univ.filter (fun i => mem i g = true)).filter
            (fun i => mem i k = true)).card = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk' := Finset.mem_filter.mp hk
        have h3 := hout k hk'.1 hk'.2
        rw [show ex k = 0 by omega, zero_mul]
      rw [t1] at a1
      omega



/-- The shape count. `out g` holds only gates of `Gs` that are off at some input of `g`. -/
theorem shapeOut {ι γ : Type*} [Fintype ι] [DecidableEq γ] (E : ℕ) (Gs : Finset γ) (ex : γ → ℕ)
    (b : ι → ℕ) (mem : ι → γ → Bool) (out : γ → Finset γ) (hE : E ≤ 2)
    (hout : ∀ g ∈ Gs, ∀ k ∈ out g, k ∈ Gs ∧ ∃ i, mem i g = true ∧ ¬ mem i k = true)
    (hsum : (∑ i, b i) + ∑ g ∈ Gs, ex g ≤ E)
    (h0 : ∑ i, 2 ^ (E + 2 - (2 + b i + xs ex mem i Gs)) ≤ 2 ^ (E + 2))
    (h1 : ∀ g ∈ Gs, ∑ i ∈ Finset.univ.filter (fun i => mem i g = true),
      2 ^ (E + 1 - (1 + b i + xs ex mem i (out g))) ≤ 2 ^ (E + 1)) :
    Fintype.card ι ≤ E + 4 := by
  have A0 := kind_lin E Gs ex b mem hsum Finset.univ Gs (Finset.Subset.refl _) 4 (by
    have e : ∀ i, E - (b i + xs ex mem i Gs) = E + 2 - (2 + b i + xs ex mem i Gs) := by
      intro i; omega
    simp only [e]
    calc _ ≤ 2 ^ (E + 2) := h0
      _ = 4 * 2 ^ E := by rw [pow_add]; ring)
  have A1 : ∀ g ∈ Gs, _ := fun g hg => kind_lin E Gs ex b mem hsum
    (Finset.univ.filter (fun i => mem i g = true)) (out g)
    (fun k hk => (hout g hg k hk).1) 2 (by
      have e : ∀ i, E - (b i + xs ex mem i (out g)) = E + 1 - (1 + b i + xs ex mem i (out g)) := by
        intro i; omega
      simp only [e]
      calc _ ≤ 2 ^ (E + 1) := h1 g hg
        _ = 2 * 2 ^ E := by rw [pow_add]; ring)
  rw [Finset.card_univ] at A0
  have hself : ∀ g ∈ Gs, g ∉ out g := by
    intro g hg hgo
    obtain ⟨i, hi, hn⟩ := (hout g hg g hgo).2
    exact hn hi
  by_cases hall : ∀ g ∈ Gs, 1 ≤ ex g → (Finset.univ.filter (fun i => mem i g = true)).card ≤ 2
  · have a : ∑ g ∈ Gs, ex g * (Finset.univ.filter (fun i => mem i g = true)).card ≤
        ∑ g ∈ Gs, ex g * 2 := by
      apply Finset.sum_le_sum
      intro g hg
      rcases Nat.eq_zero_or_pos (ex g) with h | h
      · rw [h, zero_mul, zero_mul]
      · exact Nat.mul_le_mul_left _ (hall g hg h)
    rw [← Finset.sum_mul] at a
    omega
  · push Not at hall
    obtain ⟨g, hg, hge, hgN⟩ := hall
    have a1 := A1 g hg
    have hgX : ex g ≤ ∑ k ∈ Gs, ex k :=
      Finset.single_le_sum (f := ex) (fun _ _ => Nat.zero_le _) hg
    by_cases hex : ∃ h ∈ out g, 1 ≤ ex h
    · obtain ⟨h, hho, hhe⟩ := hex
      obtain ⟨hh, i₀, hi₀, hj₀⟩ := hout g hg h hho
      have hne : g ≠ h := by
        rintro rfl
        exact hself g hg hho
      obtain ⟨eg, eh, eX, ez⟩ := two_ex Gs ex hg hh hne hge hhe (by omega)
      have hh' : h ∈ Gs.erase g := Finset.mem_erase.mpr ⟨hne.symm, hh⟩
      have t1 : ∑ k ∈ out g, ex k *
          ((Finset.univ.filter (fun i => mem i g = true)).filter (fun i => mem i k = true)).card =
          ((Finset.univ.filter (fun i => mem i g = true)).filter
            (fun i => mem i h = true)).card := by
        rw [Finset.sum_eq_single h]
        · rw [eh, one_mul]
        · intro k hk hkh
          have hkg : k ≠ g := by
            rintro rfl
            exact hself k hg hk
          rw [ez k (hout g hg k hk).1 hkg hkh, zero_mul]
        · intro hn
          exact absurd hho hn
      rw [t1] at a1
      have a3 : ((Finset.univ.filter (fun i => mem i g = true)).filter
          (fun i => mem i h = true)).card ≤
          (Finset.univ.filter (fun i => mem i h = true)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have a2 := A1 h hh
      by_cases hgh : g ∈ out h
      · -- neither on-set holds the other: the exact weight of the inputs on both is needed
        have t2 : ∑ k ∈ out h, ex k * ((Finset.univ.filter (fun i => mem i h = true)).filter
            (fun i => mem i k = true)).card =
            ((Finset.univ.filter (fun i => mem i g = true)).filter
              (fun i => mem i h = true)).card := by
          rw [Finset.sum_eq_single g]
          · rw [eg, one_mul, Finset.filter_filter, Finset.filter_filter]
            simp only [and_comm]
          · intro k hk hkg
            have hkh : k ≠ h := by
              rintro rfl
              exact hself k hh hk
            rw [ez k (hout h hh k hk).1 hkg hkh, zero_mul]
          · intro hn
            exact absurd hgh hn
        rw [t2] at a2
        have a4 : ((Finset.univ.filter (fun i => mem i g = true)).filter
            (fun i => mem i h = true)).card <
            (Finset.univ.filter (fun i => mem i g = true)).card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr
            ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩, hj₀⟩)
        have hb0 : ∀ i, b i = 0 := by
          intro i
          have hbi : b i ≤ ∑ i, b i :=
            Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hx : ∀ i, xs ex mem i Gs =
            (if mem i g = true then 1 else 0) + (if mem i h = true then 1 else 0) := by
          intro i
          unfold xs
          rw [Finset.sum_filter, ← Finset.add_sum_erase Gs _ hg,
            ← Finset.add_sum_erase (Gs.erase g) _ hh',
            Finset.sum_eq_zero (s := (Gs.erase g).erase h)]
          · rw [eg, eh, add_zero]
          · intro k hk
            have hk1 := Finset.mem_erase.mp hk
            have hk2 := Finset.mem_erase.mp hk1.2
            rw [ez k hk2.2 hk2.1 hk1.1, ite_self]
        have hE2 : E = 2 := by omega
        have pt : ∀ i, 4 + (if mem i g = true ∧ mem i h = true then 1 else 0) ≤
            2 ^ (E + 2 - (2 + b i + xs ex mem i Gs)) + 2 * (if mem i g = true then 1 else 0) +
              2 * (if mem i h = true then 1 else 0) := by
          intro i
          rw [hb0 i, hx i, hE2]
          by_cases p : mem i g = true <;> by_cases q : mem i h = true <;> simp [p, q]
        have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pt i)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          smul_eq_mul] at s
        have cg : (Finset.univ.filter (fun i => mem i g = true)).card =
            ∑ i, if mem i g = true then 1 else 0 := Finset.card_filter _ _
        have ch : (Finset.univ.filter (fun i => mem i h = true)).card =
            ∑ i, if mem i h = true then 1 else 0 := Finset.card_filter _ _
        have cr : ((Finset.univ.filter (fun i => mem i g = true)).filter
            (fun i => mem i h = true)).card =
            ∑ i, if mem i g = true ∧ mem i h = true then 1 else 0 := by
          rw [Finset.filter_filter]
          exact Finset.card_filter _ _
        rw [← cg, ← ch, ← cr] at s
        have h0' : ∑ i, 2 ^ (E + 2 - (2 + b i + xs ex mem i Gs)) ≤ 16 :=
          le_trans h0 (by rw [hE2]; norm_num)
        omega
      · have t2 : ∑ k ∈ out h, ex k * ((Finset.univ.filter (fun i => mem i h = true)).filter
            (fun i => mem i k = true)).card = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hkh : k ≠ h := by
            rintro rfl
            exact hself k hh hk
          have hkg : k ≠ g := by
            rintro rfl
            exact hgh hk
          rw [ez k (hout h hh k hk).1 hkg hkh, zero_mul]
        rw [t2] at a2
        have t3 : ∑ k ∈ Gs, ex k * (Finset.univ.filter (fun i => mem i k = true)).card =
            (Finset.univ.filter (fun i => mem i g = true)).card +
            (Finset.univ.filter (fun i => mem i h = true)).card := by
          rw [← Finset.add_sum_erase Gs _ hg, ← Finset.add_sum_erase (Gs.erase g) _ hh']
          rw [Finset.sum_eq_zero (s := (Gs.erase g).erase h)]
          · rw [eg, eh, one_mul, one_mul, add_zero]
          · intro k hk
            have hk1 := Finset.mem_erase.mp hk
            have hk2 := Finset.mem_erase.mp hk1.2
            rw [ez k hk2.2 hk2.1 hk1.1, zero_mul]
        rw [t3] at A0
        omega
    · push Not at hex
      have t1 : ∑ k ∈ out g, ex k * ((Finset.univ.filter (fun i => mem i g = true)).filter
          (fun i => mem i k = true)).card = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have h3 := hex k hk
        rw [show ex k = 0 by omega, zero_mul]
      rw [t1] at a1
      omega

/-- The same with the closure of `g` read as the gates on at every input of `g`. -/
theorem shape' {ι γ : Type*} [Fintype ι] [DecidableEq γ] (E : ℕ) (Gs : Finset γ) (ex : γ → ℕ)
    (b : ι → ℕ) (mem : ι → γ → Bool) (hE : E ≤ 2)
    (hsum : (∑ i, b i) + ∑ g ∈ Gs, ex g ≤ E)
    (h0 : ∑ i, 2 ^ (E + 2 - (2 + b i + xs ex mem i Gs)) ≤ 2 ^ (E + 2))
    (h1 : ∀ g ∈ Gs, ∑ i ∈ Finset.univ.filter (fun i => mem i g = true),
      2 ^ (E + 1 - (1 + b i +
        xs ex mem i (Gs.filter (fun k => ¬ ∀ j, mem j g = true → mem j k = true)))) ≤
          2 ^ (E + 1)) :
    Fintype.card ι ≤ E + 4 := by
  refine shapeOut E Gs ex b mem
    (fun g => Gs.filter (fun k => ¬ ∀ j, mem j g = true → mem j k = true)) hE ?_ hsum h0 h1
  intro g _ k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
  refine ⟨hk1, ?_⟩
  obtain ⟨i, hi⟩ := not_forall.mp hk2
  exact ⟨i, Classical.not_imp.mp hi⟩



/-! ### The budget, and the box count relative to a closed set -/

def Shd (w : Tab ι) : Prop := ∃ i j, i ≠ j ∧ w i i = true ∧ w j j = true

/-- The reads of a wire beyond the first. -/
def ex (E : Finset (Ent ι)) (e : Ent ι) : ℕ := fan E e.v - 1

def Sh (E : Finset (Ent ι)) : Finset (Ent ι) := E.filter fun g => Shd g.v

def pr (E : Finset (Ent ι)) (i : ι) : ℕ := ∑ g ∈ E.filter (fun g => Pv i g.v), ex E g

/-- Every entry but the goal is read. -/
def Rd (E : Finset (Ent ι)) : Prop := ∀ e ∈ E, e.v ≠ goal → 1 ≤ fan E e.v

theorem shd_of {i : ι} {w : Tab ι} (h : w i i = true) (hp : ¬ Pv i w) : Shd w := by
  by_contra hs
  refine hp fun j => ⟨fun hj => ?_, fun hj => by rw [hj]; exact h⟩
  by_contra hji
  exact hs ⟨j, i, hji, hj, h⟩

theorem not_pv {i : ι} {w : Tab ι} (hs : Shd w) : ¬ Pv i w := by
  obtain ⟨j, k, hjk, hj, hk⟩ := hs
  intro hp
  exact hjk (((hp j).mp hj).trans ((hp k).mp hk).symm)

theorem bdle [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (C : Tab ι → Prop) (i : ι)
    (hC : ∀ w, C w → w i i = true) (hcl : ∀ e ∈ E, Fc C e → C e.v) (hin : ∀ k, ¬ C (inp k)) :
    (bd E C i).card + (E.filter fun e => C e.v ∧ ¬ Fc C e).card ≤
      fan E (inp i) + pr E i + ∑ g ∈ (Sh E).filter (fun g => g.v i i = true ∧ ¬ C g.v), ex E g := by
  have hs := slots h C i hC hcl hin
  have h1 : ∑ g ∈ E.filter (fun e => e.v i i = true ∧ ¬ C e.v), fan E g.v =
      ∑ g ∈ E.filter (fun e => e.v i i = true ∧ ¬ C e.v), ex E g +
        (E.filter (fun e => e.v i i = true ∧ ¬ C e.v)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨hgE, hgi, _⟩ := Finset.mem_filter.mp hg
    have := hr g hgE (fun h' => by rw [h', goal_iff] at hgi; exact hgi rfl)
    unfold ex
    omega
  have h2 : ∑ g ∈ E.filter (fun e => e.v i i = true ∧ ¬ C e.v), ex E g ≤
      pr E i + ∑ g ∈ (Sh E).filter (fun g => g.v i i = true ∧ ¬ C g.v), ex E g := by
    rw [pr, Sh, Finset.filter_filter, sum_nn, sum_nn, sum_nn, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← add_mul]
    apply Nat.mul_le_mul_right
    by_cases hp : g.v i i = true ∧ ¬ C g.v
    · by_cases hPv : Pv i g.v
      · rw [nn_t hp, nn_t hPv]
        omega
      · have hs2 : Shd g.v ∧ g.v i i = true ∧ ¬ C g.v := ⟨shd_of hp.1 hPv, hp⟩
        rw [nn_t hp, nn_t hs2]
        omega
    · rw [nn_f hp]
      exact Nat.zero_le _
  omega

/-- The reads beyond the first of the shared gates on at `i` and outside `C`. -/
def Out (E : Finset (Ent ι)) (C : Tab ι → Prop) (i : ι) : ℕ :=
  ∑ g ∈ (Sh E).filter (fun g => g.v i i = true ∧ ¬ C g.v), ex E g

theorem out_le {E : Finset (Ent ι)} {C : Tab ι → Prop} {i : ι} {T : Finset (Ent ι)}
    (h : ∀ g ∈ Sh E, g.v i i = true → ¬ C g.v → g ∈ T) :
    Out E C i ≤ xs (ex E) (fun i (g : Ent ι) => g.v i i) i T := by
  refine Finset.sum_le_sum_of_subset fun g hg => ?_
  obtain ⟨hg1, hg2, hg3⟩ := Finset.mem_filter.mp hg
  exact Finset.mem_filter.mpr ⟨h g hg1 hg2 hg3, hg2⟩

theorem goal_ent {E : Finset (Ent ι)} (hg : IsW E goal) : ∃ e ∈ E, e.v = goal := by
  rcases hg with ⟨k, hk⟩ | ⟨e, he, hv⟩
  · exfalso
    have h1 : (goal : Tab ι) k k = true := by rw [hk, inp_iff]; exact Or.inl rfl
    exact goal_iff.mp h1 rfl
  · exact ⟨e, he, hv.symm⟩

theorem budget [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (hg : IsW E goal) :
    (∑ i, (fan E (inp i) + pr E i)) + ∑ g ∈ Sh E, ex E g ≤ E.card + 1 := by
  obtain ⟨e0, he0, hv0⟩ := goal_ent hg
  have hp := places h (fun _ => True)
  beta_reduce at hp
  simp only [nn_t trivial, one_mul, Finset.sum_const, smul_eq_mul] at hp
  have h1 : ∑ g ∈ E, (ex E g + 1) ≤ ∑ g ∈ E, (fan E g.v + nn (g = e0)) := by
    refine Finset.sum_le_sum fun g hgE => ?_
    by_cases hge : g = e0
    · rw [nn_t hge]
      unfold ex
      omega
    · have := hr g hgE (fun h' => hge (h.inj g hgE e0 he0 (by rw [h', hv0])))
      unfold ex
      omega
  have h2 : ∑ g ∈ E, nn (g = e0) = 1 := by
    rw [Finset.sum_eq_single e0]
    · exact nn_t rfl
    · intro b _ hb
      exact nn_f hb
    · intro h'
      exact absurd he0 h'
  have h3 : (∑ i, pr E i) + ∑ g ∈ Sh E, ex E g ≤ ∑ g ∈ E, ex E g := by
    have : ∀ i, pr E i = ∑ g ∈ E, nn (Pv i g.v) * ex E g := fun i => by rw [pr, sum_nn]
    simp only [this]
    rw [Finset.sum_comm, Sh, sum_nn, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← Finset.sum_mul, ← add_mul]
    by_cases hs : Shd g.v
    · rw [Finset.sum_eq_zero (fun i _ => nn_f (not_pv hs)), nn_t hs]
      omega
    · rw [nn_f hs, add_zero]
      by_cases hi : ∃ i, Pv i g.v
      · obtain ⟨i, hi⟩ := hi
        rw [Finset.sum_eq_single i, nn_t hi, one_mul]
        · intro j _ hji
          refine nn_f fun hj => hji ?_
          exact (hi j).mp ((hj j).mpr rfl)
        · intro h'
          exact absurd (Finset.mem_univ i) h'
      · rw [Finset.sum_eq_zero (fun i _ => nn_f fun h' => hi ⟨i, h'⟩), zero_mul]
        exact Nat.zero_le _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2, Finset.sum_const, smul_eq_mul] at h1
  rw [Finset.sum_add_distrib]
  omega

theorem rel [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (hg : IsW E goal)
    (I : Finset ι) (C : Tab ι → Prop) (hC : ∀ w, C w → ∀ i ∈ I, w i i = true)
    (hcl : ∀ e ∈ E, Fc C e → C e.v) (hin : ∀ k, ¬ C (inp k)) (N : ℕ)
    (hN : N ≤ (E.filter fun e => C e.v ∧ ¬ Fc C e).card) (k : ι → ℕ) (K : ℕ)
    (hk : ∀ i ∈ I, fan E (inp i) + pr E i + Out E C i ≤ k i + N)
    (hK : ∀ i ∈ I, k i ≤ K) : ∑ i ∈ I, 2 ^ (K - k i) ≤ 2 ^ K := by
  refine box' I (bd E C) (fun i e => e.a i i) E k K (fun i _ => Finset.filter_subset _ _) ?_ ?_ hK
  · intro i hi j hj hij
    obtain ⟨g, hgE, hop, hcase⟩ := conflict h hg hij
    rcases hcase with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · have ca : ¬ C g.a := fun hc => by simpa [h2] using hC _ hc j hj
      have cb : ¬ C g.b := fun hc => by simpa [h3] using hC _ hc i hi
      exact ⟨g, Finset.mem_filter.mpr ⟨hgE, hop, ca, cb, by rw [h1, h3]; decide⟩,
        Finset.mem_filter.mpr ⟨hgE, hop, ca, cb, by rw [h2, h4]; decide⟩, by rw [h1, h2]; decide⟩
    · have ca : ¬ C g.a := fun hc => by simpa [h1] using hC _ hc i hi
      have cb : ¬ C g.b := fun hc => by simpa [h4] using hC _ hc j hj
      exact ⟨g, Finset.mem_filter.mpr ⟨hgE, hop, ca, cb, by rw [h1, h3]; decide⟩,
        Finset.mem_filter.mpr ⟨hgE, hop, ca, cb, by rw [h2, h4]; decide⟩, by rw [h1, h2]; decide⟩
  · intro i hi
    have h1 := bdle h hr C i (fun w hw => hC w hw i hi) hcl hin
    have h2 := hk i hi
    unfold Out at h2
    omega

theorem core [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (hg : IsW E goal)
    (hb : ∀ i, 2 ≤ fan E (inp i) + pr E i) :
    2 * Fintype.card ι ≤ E.card + 1 ∧
      (E.card ≤ 2 * Fintype.card ι + 1 → 3 * Fintype.card ι ≤ E.card + 5) := by
  have hbud := budget h hr hg
  have hs : (∑ i, (fan E (inp i) + pr E i)) =
      (∑ i, (fan E (inp i) + pr E i - 2)) + 2 * Fintype.card ι := by
    have : ∀ i : ι, fan E (inp i) + pr E i = (fan E (inp i) + pr E i - 2) + 2 := fun i => by
      have := hb i
      omega
    calc (∑ i, (fan E (inp i) + pr E i)) = ∑ i, ((fan E (inp i) + pr E i - 2) + 2) :=
          Finset.sum_congr rfl fun i _ => this i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
          mul_comm]
  refine ⟨by omega, fun hle => ?_⟩
  obtain ⟨e, he⟩ : ∃ e, E.card + 1 = e + 2 * Fintype.card ι := ⟨E.card + 1 - 2 * Fintype.card ι, by omega⟩
  have hsum : (∑ i, (fan E (inp i) + pr E i - 2)) + ∑ g ∈ Sh E, ex E g ≤ e := by omega
  have hbi : ∀ i, (fan E (inp i) + pr E i - 2) ≤ ∑ i, (fan E (inp i) + pr E i - 2) := fun i =>
    Finset.single_le_sum (f := fun i => fan E (inp i) + pr E i - 2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hxs : ∀ (i : ι) (S : Finset (Ent ι)), S ⊆ Sh E →
      xs (ex E) (fun i (g : Ent ι) => g.v i i) i S ≤ ∑ g ∈ Sh E, ex E g := fun i S hS =>
    Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans hS)
  have key := shape' e (Sh E) (ex E) (fun i => fan E (inp i) + pr E i - 2)
    (fun i (g : Ent ι) => g.v i i) (by omega) hsum
    (by
      refine rel h hr hg Finset.univ (fun _ => False) (fun _ hw => hw.elim) ?_ (fun _ hw => hw) 0
        (Nat.zero_le _) _ _ ?_ ?_
      · rintro f _ (⟨_, hf, _⟩ | ⟨_, hf | hf⟩) <;> exact hf.elim
      · intro i _
        have h1 := hb i
        have h2 : Out E (fun _ => False) i ≤ xs (ex E) (fun i (g : Ent ι) => g.v i i) i (Sh E) :=
          out_le fun g hg _ _ => hg
        omega
      · intro i _
        have h1 := hbi i
        have h2 := hxs i (Sh E) (Finset.Subset.refl _)
        omega)
    (by
      intro g hgS
      obtain ⟨hgE, i1, i2, hne, hi1, hi2⟩ := Finset.mem_filter.mp hgS
      have hin : ∀ k, ¬ ∀ i, g.v i i = true → (inp k : Tab ι) i i = true := by
        intro k hk
        have h1 := hk i1 hi1
        have h2 := hk i2 hi2
        rw [inp_iff] at h1 h2
        exact hne ((h1.elim id id).trans (h2.elim id id).symm)
      refine rel h hr hg (Finset.univ.filter fun i => g.v i i = true)
        (fun w => ∀ i, g.v i i = true → w i i = true)
        (fun w hw i hi => hw i (Finset.mem_filter.mp hi).2) ?_ hin 1
        (first_pos h _ hin (Or.inr ⟨g, hgE, rfl⟩) (fun _ hi => hi)) _ _ ?_ ?_
      · rintro f _ (⟨hop, h1, h2⟩ | ⟨hop, h1 | h1⟩) i hi
        · exact (Ent.v_and hop).mpr ⟨h1 i hi, h2 i hi⟩
        · exact (Ent.v_or hop).mpr (Or.inl (h1 i hi))
        · exact (Ent.v_or hop).mpr (Or.inr (h1 i hi))
      · intro i _
        have h1 := hb i
        have h2 : Out E (fun w => ∀ i, g.v i i = true → w i i = true) i ≤
            xs (ex E) (fun i (g : Ent ι) => g.v i i) i
              ((Sh E).filter fun k => ¬ ∀ i, g.v i i = true → k.v i i = true) :=
          out_le fun f hf _ hC => Finset.mem_filter.mpr ⟨hf, hC⟩
        omega
      · intro i _
        have h1 := hbi i
        have h2 := hxs i ((Sh E).filter fun k => ¬ ∀ i, g.v i i = true → k.v i i = true)
          (Finset.filter_subset _ _)
        omega)
  omega

/-! ### The induction -/

theorem goal_ncst {i j : ι} (hij : i ≠ j) : ¬ Cst (goal : Tab ι) := by
  rintro ⟨c, hc⟩
  have h1 := congrFun (congrFun hc i) i
  have h2 := congrFun (congrFun hc i) j
  simp [goal] at h1
  simp [goal, hij] at h2
  rw [h1] at h2
  exact absurd h2 (by simp)

theorem read_of_min {i j : ι} (hij : i ≠ j) {E : Finset (Ent ι)} (hE : Prog E) (hg : IsW E goal)
    (hmin : ∀ F : Finset (Ent ι), Prog F → IsW F goal → E.card ≤ F.card) : Rd E := by
  intro e he hne
  by_contra h0
  have h0' : fan E e.v = 0 := by omega
  rw [fan_nn, Finset.sum_eq_zero_iff] at h0'
  have hu : ∀ f ∈ E, f.a ≠ e.v ∧ f.b ≠ e.v := by
    intro f hf
    have h1 := h0' f hf
    constructor
    · intro h2
      rw [nn_t h2] at h1
      omega
    · intro h2
      rw [nn_t h2] at h1
      omega
  obtain ⟨F, hF, hw, hc⟩ := res (f := (id : ι → ι)) Function.injective_id e.v hE hu
  have h1 : 1 ≤ (E.filter (Bad (id : ι → ι) e.v)).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl rfl⟩⟩
  have h2 : Good F (goal : Tab ι) := hw goal hg hne.symm
  rcases h2 with h2 | h2
  · have := hmin F hF h2
    omega
  · exact goal_ncst hij h2

theorem inp_read {i j : ι} (hij : i ≠ j) {E : Finset (Ent ι)} (h : OK E) (hg : IsW E goal) :
    1 ≤ fan E (inp i) := by
  by_contra h0
  have h0' : fan E (inp i) = 0 := by omega
  rw [fan_nn, Finset.sum_eq_zero_iff] at h0'
  have key : ∀ w, IsW E w → (w = inp i ∨ (w i j = true → w j j = true)) := by
    refine h.ind _ ?_ ?_
    · intro k
      by_cases hk : k = i
      · exact Or.inl (by rw [hk])
      · refine Or.inr fun hw => ?_
        rw [inp_iff] at hw
        rcases hw with hw | hw
        · exact absurd hw.symm hk
        · exact inp_iff.mpr (Or.inl hw)
    · intro e he ha hb
      have h1 := h0' e he
      have ha' : e.a i j = true → e.a j j = true := by
        refine ha.resolve_left fun h2 => ?_
        rw [nn_t h2] at h1
        omega
      have hb' : e.b i j = true → e.b j j = true := by
        refine hb.resolve_left fun h2 => ?_
        rw [nn_t h2] at h1
        omega
      right
      cases hop : e.op
      · rw [Ent.v_or hop, Ent.v_or hop]
        exact Or.imp ha' hb'
      · rw [Ent.v_and hop, Ent.v_and hop]
        exact And.imp ha' hb'
  rcases key _ hg with h1 | h1
  · have h2 : (goal : Tab ι) i i = true := by rw [h1, inp_iff]; exact Or.inl rfl
    exact goal_iff.mp h2 rfl
  · exact goal_iff.mp (h1 (goal_iff.mpr hij)) rfl

theorem exists_min {E : Finset (Ent ι)} (hE : Prog E) (hg : IsW E goal) :
    ∃ F : Finset (Ent ι), Prog F ∧ IsW F goal ∧ F.card ≤ E.card ∧
      ∀ F' : Finset (Ent ι), Prog F' → IsW F' goal → F.card ≤ F'.card := by
  have hex : ∃ s, ∃ F : Finset (Ent ι), Prog F ∧ IsW F goal ∧ F.card = s := ⟨_, E, hE, hg, rfl⟩
  obtain ⟨F, hF, hFg, hs⟩ := Nat.find_spec hex
  refine ⟨F, hF, hFg, ?_, ?_⟩
  · rw [hs]
    exact Nat.find_min' hex ⟨E, hE, hg, rfl⟩
  · intro F' hF' hg'
    rw [hs]
    exact Nat.find_min' hex ⟨F', hF', hg', rfl⟩

theorem lower : ∀ (n : ℕ), 2 ≤ n → ∀ (ι : Type) [Fintype ι], Fintype.card ι = n →
    ∀ E : Finset (Ent ι), Prog E → IsW E goal →
      (n ≤ 7 → 3 * n ≤ E.card + 5) ∧ (7 ≤ n → 2 * n + 2 ≤ E.card) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro ι _ _ E _ hg
    obtain ⟨e, he, _⟩ := goal_ent hg
    have : 1 ≤ E.card := Finset.card_pos.mpr ⟨e, he⟩
    exact ⟨fun _ => by omega, fun h => by omega⟩
  | succ n hn ih =>
    intro ι _ hcard E' hE' hg'
    obtain ⟨E, hE, hg, hle, hmin⟩ := exists_min hE' hg'
    have hone : 1 < Fintype.card ι := by omega
    obtain ⟨i0, j0, hij⟩ := Fintype.one_lt_card_iff.mp hone
    have hr : Rd E := read_of_min hij hE hg hmin
    have h := hE.ok
    by_cases hb : ∀ i, 2 ≤ fan E (inp i) + pr E i
    · obtain ⟨h1, h2⟩ := core h hr hg hb
      rw [hcard] at h1 h2
      by_cases hc : E.card ≤ 2 * (n + 1) + 1
      · have := h2 hc
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · exact ⟨fun _ => by omega, fun _ => by omega⟩
    · obtain ⟨i, hi⟩ := not_forall.mp hb
      have hi1 : 1 ≤ fan E (inp i) := by
        by_cases hii : i = i0
        · exact inp_read (i := i) (j := j0) (by rw [hii]; exact hij) h hg
        · exact inp_read (i := i) (j := i0) hii h hg
      have hp0 : pr E i = 0 := by omega
      have hp : ∀ e ∈ E, Pv i e.v → fan E e.v ≤ 1 := by
        intro e he hpv
        rw [pr, Finset.sum_eq_zero_iff] at hp0
        have := hp0 e (Finset.mem_filter.mpr ⟨he, hpv⟩)
        unfold ex at this
        omega
      obtain ⟨F, hF, hFg, hFc⟩ := SecF.remove (by omega) hE hg hr i (by omega) hp
      have hcard' : Fintype.card {j : ι // j ≠ i} = n := by
        rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, hcard]
        omega
      obtain ⟨h1, h2⟩ := ih {j : ι // j ≠ i} hcard' F hF hFg
      constructor
      · intro h7
        have := h1 (by omega)
        omega
      · intro h7
        by_cases hn7 : n ≤ 7
        · have := h1 hn7
          by_cases hn7' : n = 7
          · have := h2 (by omega)
            omega
          · omega
        · have := h2 (by omega)
          omega

theorem main7 : ∀ n : ℕ, 7 ≤ n → ∀ C : Circuit, Monotone2 C →
    (∀ x : Fin n → Bool, (List.ofFn x).count true = 2 → C.eval (List.ofFn x) = true) →
    (∀ x : Fin n → Bool, (List.ofFn x).count true ≤ 1 → C.eval (List.ofFn x) = false) →
    2 * n + 2 ≤ C.size := by
  intro n hn C hC h2 h1
  obtain ⟨E, hE, hg, hc⟩ := circ (by omega) C hC h2 h1
  have := (lower n (by omega) (Fin n) (Fintype.card_fin n) E hE hg).2 hn
  omega

/-! ### A closed set with one entry -/

/-- With one entry only, some branching gate of `C` lies below every branching gate of `C`. -/
theorem one_entry [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (C : Tab ι → Prop)
    (i0 : ι) (hC : ∀ w, C w → w i0 i0 = true) (hin : ∀ k, ¬ C (inp k))
    (hN : (E.filter fun e => C e.v ∧ ¬ Fc C e).card ≤ 1) {g0 : Ent ι} (hg0 : g0 ∈ E)
    (hC0 : C g0.v) (hf0 : 2 ≤ fan E g0.v) :
    ∃ f ∈ E, C f.v ∧ 2 ≤ fan E f.v ∧
      ∀ g ∈ E, C g.v → 2 ≤ fan E g.v → ∀ i, f.v i i = true → g.v i i = true := by
  obtain ⟨r, hrk⟩ := h.rk
  obtain ⟨f, hfm, hmin⟩ := Finset.exists_min_image (E.filter fun g => C g.v ∧ 2 ≤ fan E g.v)
    (fun g => r g.v) ⟨g0, Finset.mem_filter.mpr ⟨hg0, hC0, hf0⟩⟩
  obtain ⟨hfE, hfC, hff⟩ := Finset.mem_filter.mp hfm
  obtain ⟨L, hL⟩ : ∃ L : Tab ι → Prop, ∀ w, L w ↔ C w ∧ r w < r f.v := ⟨_, fun _ => Iff.rfl⟩
  have hlow : ∀ g ∈ E, C g.v → 2 ≤ fan E g.v → ¬ L g.v := fun g hg hgC hgf hl => by
    have := hmin g (Finset.mem_filter.mpr ⟨hg, hgC, hgf⟩)
    have := ((hL _).mp hl).2
    omega
  have hp := places h L
  rw [Finset.sum_eq_zero (fun k _ => by
    rw [nn_f (fun hk => hin k ((hL _).mp hk).1), zero_mul]), zero_add] at hp
  have hl1 : ∑ g ∈ E, nn (L g.v) * fan E g.v = ∑ g ∈ E, nn (L g.v) := by
    refine Finset.sum_congr rfl fun g hg => ?_
    by_cases hg' : L g.v
    · have hgC := ((hL _).mp hg').1
      have h1 := hr g hg (fun h' => by
        have := hC _ hgC
        rw [h', goal_iff] at this
        exact this rfl)
      have h2 : ¬ 2 ≤ fan E g.v := fun h' => hlow g hg hgC h' hg'
      rw [show fan E g.v = 1 by omega, mul_one]
    · rw [nn_f hg', zero_mul]
  rw [hl1] at hp
  have hfL : ¬ L f.v := hlow f hfE hfC hff
  have hlf : ∑ g ∈ E, nn (L g.v ∨ g = f) = ∑ g ∈ E, nn (L g.v) + 1 := by
    have h1 : ∑ g ∈ E, nn (g = f) = 1 := by
      rw [Finset.sum_eq_single f]
      · exact nn_t rfl
      · intro b _ hb
        exact nn_f hb
      · intro h'
        exact absurd hfE h'
    rw [← h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg' : g = f
    · rw [nn_t (Or.inr hg'), nn_t hg', hg', nn_f hfL]
    · by_cases hg2 : L g.v
      · rw [nn_t (Or.inl hg2), nn_f hg', nn_t hg2]
      · rw [nn_f (not_or.mpr ⟨hg2, hg'⟩), nn_f hg', nn_f hg2]
  have hpt : ∀ g ∈ E, nn (L g.v ∨ g = f) +
      nn (¬ (L g.v ∨ g = f) ∧ (L g.a ∨ L g.b ∨ (C g.v ∧ ¬ Fc C g))) ≤
      (nn (L g.a) + nn (L g.b)) + nn (C g.v ∧ ¬ Fc C g) := by
    intro g hg
    have hor : L g.a ∨ L g.b ∨ (C g.v ∧ ¬ Fc C g) →
        1 ≤ (nn (L g.a) + nn (L g.b)) + nn (C g.v ∧ ¬ Fc C g) := by
      rintro (h' | h' | h')
      · rw [nn_t h']
        omega
      · rw [nn_t h']
        omega
      · rw [nn_t h']
        omega
    by_cases hg' : L g.v ∨ g = f
    · rw [nn_t hg', nn_f (fun h' => h'.1 hg')]
      refine hor ?_
      have hgr : r g.v ≤ r f.v := by
        rcases hg' with h' | h'
        · exact le_of_lt ((hL _).mp h').2
        · rw [h']
      have hgC : C g.v := by
        rcases hg' with h' | h'
        · exact ((hL _).mp h').1
        · rw [h']; exact hfC
      obtain ⟨ra, rb⟩ := hrk g hg
      by_cases hFc : Fc C g
      · rcases hFc with ⟨_, ha, _⟩ | ⟨_, ha | hb⟩
        · exact Or.inl ((hL _).mpr ⟨ha, by omega⟩)
        · exact Or.inl ((hL _).mpr ⟨ha, by omega⟩)
        · exact Or.inr (Or.inl ((hL _).mpr ⟨hb, by omega⟩))
      · exact Or.inr (Or.inr ⟨hgC, hFc⟩)
    · rw [nn_f hg', zero_add]
      by_cases ho : L g.a ∨ L g.b ∨ (C g.v ∧ ¬ Fc C g)
      · rw [nn_t ⟨hg', ho⟩]
        exact hor ho
      · rw [nn_f (fun h' => ho h'.2)]
        exact Nat.zero_le _
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hlf, ← hp] at hsum
  rw [card_nn] at hN
  have hzero : ∑ g ∈ E, nn (¬ (L g.v ∨ g = f) ∧ (L g.a ∨ L g.b ∨ (C g.v ∧ ¬ Fc C g))) = 0 := by
    omega
  rw [Finset.sum_eq_zero_iff] at hzero
  have hno : ∀ g ∈ E, ¬ (L g.v ∨ g = f) → ¬ (L g.a ∨ L g.b ∨ (C g.v ∧ ¬ Fc C g)) := by
    intro g hg h1 h2
    have := hzero g hg
    rw [nn_t ⟨h1, h2⟩] at this
    omega
  have key : ∀ w, IsW E w → (C w → L w ∨ ∀ i, f.v i i = true → w i i = true) := by
    refine h.ind _ (fun k hk => absurd hk (hin k)) ?_
    intro g hg iha ihb hgC
    by_cases hg' : L g.v ∨ g = f
    · rcases hg' with h' | h'
      · exact Or.inl h'
      · exact Or.inr fun i hi => by rw [h']; exact hi
    · have hn := hno g hg hg'
      have hna : ¬ L g.a := fun h' => hn (Or.inl h')
      have hnb : ¬ L g.b := fun h' => hn (Or.inr (Or.inl h'))
      have hFc : Fc C g := by
        by_contra h'
        exact hn (Or.inr (Or.inr ⟨hgC, h'⟩))
      right
      intro i hi
      rcases hFc with ⟨hop, ha, hb⟩ | ⟨hop, ha | hb⟩
      · exact (Ent.v_and hop).mpr
          ⟨(iha ha).resolve_left hna i hi, (ihb hb).resolve_left hnb i hi⟩
      · exact (Ent.v_or hop).mpr (Or.inl ((iha ha).resolve_left hna i hi))
      · exact (Ent.v_or hop).mpr (Or.inr ((ihb hb).resolve_left hnb i hi))
  exact ⟨f, hfE, hfC, hff, fun g hg hgC hgf =>
    (key _ (Or.inr ⟨g, hg, rfl⟩) hgC).resolve_left (hlow g hg hgC hgf)⟩

/-- On at every input of `A`. -/
def CA (A : Finset ι) (w : Tab ι) : Prop := ∀ i ∈ A, w i i = true

/-- The inputs on which the gate is on. -/
def Sg [Fintype ι] (g : Ent ι) : Finset ι := Finset.univ.filter fun i => g.v i i = true

theorem mem_sg [Fintype ι] {g : Ent ι} {i : ι} : i ∈ Sg g ↔ g.v i i = true := by
  rw [Sg, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

theorem ca_iff [Fintype ι] {A : Finset ι} {g : Ent ι} : CA A g.v ↔ A ⊆ Sg g :=
  ⟨fun h i hi => mem_sg.mpr (h i hi), fun h _ hi => mem_sg.mp (h hi)⟩

/-- The box count on `A`, the common inputs of some branching gates `Z`: two entries unless a
branching gate is on exactly at `A`. -/
theorem relA [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (hg : IsW E goal)
    (A : Finset ι) (hA : 2 ≤ A.card) (Z : Finset (Ent ι)) (hZE : ∀ g ∈ Z, g ∈ E)
    (hZf : ∀ g ∈ Z, 2 ≤ fan E g.v) (hZ0 : Z.Nonempty)
    (hZA : ∀ i, (∀ g ∈ Z, g.v i i = true) ↔ i ∈ A) (c : ℕ)
    (hc : c = 1 ∨ (c = 0 ∧ ∀ f ∈ E, 2 ≤ fan E f.v → Sg f ≠ A)) (k : ι → ℕ) (K : ℕ)
    (hk : ∀ i ∈ A, fan E (inp i) + pr E i + Out E (CA A) i + c ≤ k i + 2)
    (hK : ∀ i ∈ A, k i ≤ K) : ∑ i ∈ A, 2 ^ (K - k i) ≤ 2 ^ K := by
  obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  have hin : ∀ k, ¬ CA A (inp k) := by
    intro k hk
    have h1 := hk i1 hi1
    have h2 := hk i2 hi2
    rw [inp_iff] at h1 h2
    exact hne ((h1.elim id id).trans (h2.elim id id).symm)
  have hcl : ∀ e ∈ E, Fc (CA A) e → CA A e.v := by
    rintro f _ (⟨hop, h1, h2⟩ | ⟨hop, h1 | h1⟩) i hi
    · exact (Ent.v_and hop).mpr ⟨h1 i hi, h2 i hi⟩
    · exact (Ent.v_or hop).mpr (Or.inl (h1 i hi))
    · exact (Ent.v_or hop).mpr (Or.inr (h1 i hi))
  obtain ⟨g0, hg0⟩ := hZ0
  have hZC : ∀ g ∈ Z, CA A g.v := fun g hgZ i hi => (hZA i).mpr hi g hgZ
  have hN1 := first_pos h (CA A) hin (Or.inr ⟨g0, hZE g0 hg0, rfl⟩) (hZC g0 hg0)
  refine rel h hr hg A (CA A) (fun _ hw => hw) hcl hin (2 - c) ?_ k K ?_ hK
  · rcases hc with hc | ⟨hc, hno⟩
    · omega
    · by_contra hlt
      obtain ⟨f, hf, hfC, hff, hall⟩ := one_entry h hr (CA A) i1 (fun w hw => hw i1 hi1) hin
        (by omega) (hZE g0 hg0) (hZC g0 hg0) (hZf g0 hg0)
      refine hno f hf hff (Finset.Subset.antisymm ?_ (ca_iff.mp hfC))
      intro i hi
      exact (hZA i).mp fun g hgZ =>
        hall g (hZE g hgZ) (hZC g hgZ) (hZf g hgZ) i (mem_sg.mp hi)
  · intro i hi
    have := hk i hi
    rcases hc with hc | ⟨hc, _⟩ <;> omega

/-! ### One set of inputs for every unit of excess -/

theorem single_nn {i i' : ι} (P : Finset ι → Prop) (hP : P {i}) (hi : i' = i) :
    nn (i ∈ ({i'} : Finset ι) ∧ P {i'}) = 1 := by
  subst hi
  exact nn_t ⟨Finset.mem_singleton_self _, hP⟩

/-- Any list of sizes `b` and `ex` with total at most `e` gives `e` sets. -/
theorem make_units [Fintype ι] {E : Finset (Ent ι)} (b : ι → ℕ) (e : ℕ)
    (he : (∑ i, b i) + ∑ g ∈ Sh E, ex E g ≤ e) :
    ∃ U : Fin e → Finset ι,
      (∀ u, U u = ∅ ∨ (∃ i, U u = {i}) ∨ ∃ g ∈ Sh E, 1 ≤ ex E g ∧ U u = Sg g) ∧
      (∀ g ∈ Sh E, 1 ≤ ex E g → ∃ u, U u = Sg g) ∧
      ∀ (P : Finset ι → Prop) (i : ι), P {i} →
        b i + ∑ g ∈ Sh E, nn (g.v i i = true ∧ P (Sg g)) * ex E g ≤
          ∑ u, nn (i ∈ U u ∧ P (U u)) := by
  let T := (Σ i : ι, Fin (b i)) ⊕ (Σ g : (Sh E : Finset (Ent ι)), Fin (ex E g.1))
  let V : T → Finset ι := Sum.elim (fun x => {x.1}) (fun x => Sg x.1.1)
  have hcard : Fintype.card T ≤ Fintype.card (Fin e) := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort (Sh E) (fun g => ex E g)]
    exact he
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hU : ∀ t, Function.extend φ V (fun _ => ∅) (φ t) = V t := fun t =>
    φ.injective.extend_apply _ _ t
  refine ⟨Function.extend φ V (fun _ => ∅), ?_, ?_, ?_⟩
  · intro u
    by_cases hu : ∃ t, φ t = u
    · obtain ⟨t, rfl⟩ := hu
      rw [hU]
      rcases t with ⟨i, m⟩ | ⟨g, m⟩
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · have := m.isLt
        exact Or.inr (Or.inr ⟨g.1, g.2, by omega, rfl⟩)
    · left
      exact Function.extend_apply' _ _ _ hu
  · intro g hg h1
    refine ⟨φ (Sum.inr ⟨⟨g, hg⟩, ⟨0, h1⟩⟩), ?_⟩
    rw [hU]
    rfl
  · intro P i hPi
    have h1 : ∑ t : T, nn (i ∈ V t ∧ P (V t)) ≤
        ∑ u, nn (i ∈ Function.extend φ V (fun _ => ∅) u ∧
          P (Function.extend φ V (fun _ => ∅) u)) := by
      have h2 : ∑ t : T, nn (i ∈ V t ∧ P (V t)) =
          ∑ u ∈ Finset.univ.map φ, nn (i ∈ Function.extend φ V (fun _ => ∅) u ∧
            P (Function.extend φ V (fun _ => ∅) u)) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hU]
      rw [h2]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    refine le_trans ?_ h1
    have h3 : ∑ t : T, nn (i ∈ V t ∧ P (V t)) =
        (∑ x : Σ i : ι, Fin (b i), nn (i ∈ ({x.1} : Finset ι) ∧ P {x.1})) +
          ∑ x : (Σ g : (Sh E : Finset (Ent ι)), Fin (ex E g.1)),
            nn (i ∈ Sg x.1.1 ∧ P (Sg x.1.1)) := Fintype.sum_sum_type _
    rw [h3, Fintype.sum_sigma, Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine Nat.add_le_add ?_ ?_
    · have h4 := Finset.single_le_sum
        (f := fun i' => b i' * nn (i ∈ ({i'} : Finset ι) ∧ P {i'}))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      beta_reduce at h4
      rw [single_nn P hPi rfl, mul_one] at h4
      exact h4
    · rw [Finset.sum_coe_sort (Sh E) (fun g => ex E g * nn (i ∈ Sg g ∧ P (Sg g)))]
      refine le_of_eq (Finset.sum_congr rfl fun g _ => ?_)
      rw [mul_comm, mem_sg]

theorem units [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (hg : IsW E goal)
    (hb : ∀ i, 2 ≤ fan E (inp i) + pr E i) (e : ℕ)
    (he : E.card + 1 ≤ e + 2 * Fintype.card ι) :
    ∃ U : Fin e → Finset ι,
      (∑ i, 2 ^ (e - ∑ u, nn (i ∈ U u)) ≤ 2 ^ (e + 2)) ∧
      ∀ Z : Finset (Fin e), Z.Nonempty → ∀ A : Finset ι, (∀ i, i ∈ A ↔ ∀ u ∈ Z, i ∈ U u) →
        2 ≤ A.card →
        ((∃ u, U u = A) → ∑ i ∈ A, 2 ^ (e - ∑ u, nn (i ∈ U u ∧ ¬ A ⊆ U u)) ≤ 2 ^ (e + 1)) ∧
        ((¬ ∃ u, U u = A) → ∑ i ∈ A, 2 ^ (e - ∑ u, nn (i ∈ U u ∧ ¬ A ⊆ U u)) ≤ 2 ^ e) := by
  have hbud := budget h hr hg
  have hs : (∑ i, (fan E (inp i) + pr E i)) =
      (∑ i, (fan E (inp i) + pr E i - 2)) + 2 * Fintype.card ι := by
    have : ∀ i : ι, fan E (inp i) + pr E i = (fan E (inp i) + pr E i - 2) + 2 := fun i => by
      have := hb i
      omega
    calc (∑ i, (fan E (inp i) + pr E i)) = ∑ i, ((fan E (inp i) + pr E i - 2) + 2) :=
          Finset.sum_congr rfl fun i _ => this i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
          mul_comm]
  obtain ⟨U, hU1, hU2, hU3⟩ := make_units (E := E) (fun i => fan E (inp i) + pr E i - 2) e
    (by omega)
  have hle : ∀ P : Fin e → Prop, ∑ u, nn (P u) ≤ e := by
    intro P
    have : ∑ u : Fin e, nn (P u) ≤ ∑ _u : Fin e, 1 := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hP : P u
      · rw [nn_t hP]
      · rw [nn_f hP]
        exact Nat.zero_le _
    simpa using this
  refine ⟨U, ?_, ?_⟩
  · have key := rel h hr hg Finset.univ (fun _ => False) (fun _ hw => hw.elim)
      (by rintro f _ (⟨_, hf, _⟩ | ⟨_, hf | hf⟩) <;> exact hf.elim) (fun _ hw => hw) 0
      (Nat.zero_le _) (fun i => 2 + ∑ u, nn (i ∈ U u)) (e + 2) ?_ ?_
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) key
      congr 1
      have := hle (fun u => i ∈ U u)
      omega
    · intro i _
      have h1 := hU3 (fun _ => True) i trivial
      have h2 : Out E (fun _ => False) i =
          ∑ g ∈ Sh E, nn (g.v i i = true ∧ True) * ex E g := by
        rw [Out, sum_nn]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [not_false_iff]
      have h3 : ∑ u, nn (i ∈ U u ∧ True) = ∑ u, nn (i ∈ U u) := by simp only [and_true]
      have := hb i
      omega
    · intro i _
      have := hle (fun u => i ∈ U u)
      omega
  · intro Z hZ A hZA hA
    have hbox : ∀ c : ℕ, (c = 1 ∨ (c = 0 ∧ ¬ ∃ u, U u = A)) →
        ∑ i ∈ A, 2 ^ (e - ∑ u, nn (i ∈ U u ∧ ¬ A ⊆ U u)) ≤ 2 ^ (e + c) := by
      intro c hc
      have hform : ∀ u ∈ Z, ∃ g ∈ Sh E, 1 ≤ ex E g ∧ U u = Sg g := by
        intro u hu
        have hsub : A ⊆ U u := fun i hi => (hZA i).mp hi u hu
        have hcard := Finset.card_le_card hsub
        rcases hU1 u with h' | ⟨i, h'⟩ | h'
        · rw [h', Finset.card_empty] at hcard
          omega
        · rw [h', Finset.card_singleton] at hcard
          omega
        · exact h'
      have key := relA h hr hg A hA
        ((Sh E).filter fun g => 1 ≤ ex E g ∧ ∃ u ∈ Z, U u = Sg g)
        (fun g hgZ => (Finset.mem_filter.mp (Finset.mem_filter.mp hgZ).1).1)
        (fun g hgZ => by
          have := (Finset.mem_filter.mp hgZ).2.1
          unfold ex at this
          omega)
        (by
          obtain ⟨u, hu⟩ := hZ
          obtain ⟨g, hgS, h1, h2⟩ := hform u hu
          exact ⟨g, Finset.mem_filter.mpr ⟨hgS, h1, u, hu, h2⟩⟩)
        (by
          intro i
          rw [hZA]
          constructor
          · intro hall u hu
            obtain ⟨g, hgS, h1, h2⟩ := hform u hu
            rw [h2, mem_sg]
            exact hall g (Finset.mem_filter.mpr ⟨hgS, h1, u, hu, h2⟩)
          · intro hall g hgZ
            obtain ⟨u, hu, h2⟩ := (Finset.mem_filter.mp hgZ).2.2
            rw [← mem_sg, ← h2]
            exact hall u hu)
        c
        (by
          rcases hc with hc | ⟨hc, hno⟩
          · exact Or.inl hc
          · refine Or.inr ⟨hc, fun f hf hff hfA => hno ?_⟩
            rw [← hfA]
            refine hU2 f (Finset.mem_filter.mpr ⟨hf, ?_⟩) (by unfold ex; omega)
            obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
            rw [← hfA] at hi1 hi2
            exact ⟨i1, i2, hne, mem_sg.mp hi1, mem_sg.mp hi2⟩)
        (fun i => c + ∑ u, nn (i ∈ U u ∧ ¬ A ⊆ U u)) (e + c)
        (by
          intro i _
          have h1 := hU3 (fun S => ¬ A ⊆ S) i (fun hsub => by
            have := Finset.card_le_card hsub
            rw [Finset.card_singleton] at this
            omega)
          have h2 : Out E (CA A) i =
              ∑ g ∈ Sh E, nn (g.v i i = true ∧ ¬ A ⊆ Sg g) * ex E g := by
            rw [Out, sum_nn]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [ca_iff]
          have := hb i
          omega)
        (by
          intro i _
          have := hle (fun u => i ∈ U u ∧ ¬ A ⊆ U u)
          omega)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) key
      congr 1
      have := hle (fun u => i ∈ U u ∧ ¬ A ⊆ U u)
      omega
    exact ⟨fun hu => hbox 1 (Or.inl rfl), fun hu => hbox 0 (Or.inr ⟨rfl, hu⟩)⟩

/-! ### The ladder: `2n + 3` from 8 on, `2n + 4` from 10 on -/

/-- `e` sets that pass every box count cover at most `m` inputs. -/
def Arith (e m : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (U : Fin e → Finset ι),
    (∑ i, 2 ^ (e - ∑ u, nn (i ∈ U u)) ≤ 2 ^ (e + 2)) →
    (∀ Z : Finset (Fin e), Z.Nonempty → ∀ A : Finset ι, (∀ i, i ∈ A ↔ ∀ u ∈ Z, i ∈ U u) →
      2 ≤ A.card →
      ((∃ u, U u = A) → ∑ i ∈ A, 2 ^ (e - ∑ u, nn (i ∈ U u ∧ ¬ A ⊆ U u)) ≤ 2 ^ (e + 1)) ∧
      ((¬ ∃ u, U u = A) → ∑ i ∈ A, 2 ^ (e - ∑ u, nn (i ∈ U u ∧ ¬ A ⊆ U u)) ≤ 2 ^ e)) →
    Fintype.card ι ≤ m

theorem excess_ge [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (hg : IsW E goal)
    (hb : ∀ i, 2 ≤ fan E (inp i) + pr E i) {e m : ℕ} (hA : Arith e m)
    (hm : m < Fintype.card ι) : 2 * Fintype.card ι + e ≤ E.card := by
  by_contra hlt
  obtain ⟨U, h0, hZ⟩ := units h hr hg hb e (by omega)
  have := hA ι U h0 hZ
  omega

/-- A smallest program with every `b` at least zero, or three gates fewer without some input. -/
theorem min_or_drop {n : ℕ} (hn : 2 ≤ n) {ι : Type} [Fintype ι] (hcard : Fintype.card ι = n + 1)
    {E' : Finset (Ent ι)} (hE' : Prog E') (hg' : IsW E' goal) :
    (∃ E : Finset (Ent ι), OK E ∧ Rd E ∧ IsW E goal ∧ E.card ≤ E'.card ∧
      ∀ i, 2 ≤ fan E (inp i) + pr E i) ∨
    ∃ i : ι, ∃ F : Finset (Ent {j : ι // j ≠ i}), Prog F ∧ IsW F goal ∧ F.card + 3 ≤ E'.card ∧
      Fintype.card {j : ι // j ≠ i} = n := by
  obtain ⟨E, hE, hg, hle, hmin⟩ := exists_min hE' hg'
  obtain ⟨i0, j0, hij⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card ι by omega)
  have hr : Rd E := read_of_min hij hE hg hmin
  have h := hE.ok
  by_cases hb : ∀ i, 2 ≤ fan E (inp i) + pr E i
  · exact Or.inl ⟨E, h, hr, hg, hle, hb⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hb
    have hi1 : 1 ≤ fan E (inp i) := by
      by_cases hii : i = i0
      · exact inp_read (i := i) (j := j0) (by rw [hii]; exact hij) h hg
      · exact inp_read (i := i) (j := i0) hii h hg
    have hp0 : pr E i = 0 := by omega
    have hp : ∀ e ∈ E, Pv i e.v → fan E e.v ≤ 1 := by
      intro e he hpv
      rw [pr, Finset.sum_eq_zero_iff] at hp0
      have := hp0 e (Finset.mem_filter.mpr ⟨he, hpv⟩)
      unfold ex at this
      omega
    obtain ⟨F, hF, hFg, hFc⟩ := SecF.remove (by omega) hE hg hr i (by omega) hp
    refine Or.inr ⟨i, F, hF, hFg, by omega, ?_⟩
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, hcard]
    omega

theorem ladder (A3 : Arith 3 7) (A4 : Arith 4 9) : ∀ (n : ℕ), 8 ≤ n → ∀ (ι : Type) [Fintype ι],
    Fintype.card ι = n → ∀ E : Finset (Ent ι), Prog E → IsW E goal →
      2 * n + 3 ≤ E.card ∧ (10 ≤ n → 2 * n + 4 ≤ E.card) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro ι _ hcard E hE hg
    rcases min_or_drop (n := 7) (by omega) hcard hE hg with
      ⟨E0, h, hr, hg0, hle, hb⟩ | ⟨i, F, hF, hFg, hFc, hc⟩
    · have := excess_ge h hr hg0 hb A3 (by omega)
      exact ⟨by omega, fun _ => by omega⟩
    · have := (lower 7 (by omega) _ hc F hF hFg).2 (le_refl 7)
      exact ⟨by omega, fun _ => by omega⟩
  | succ n hn ih =>
    intro ι _ hcard E hE hg
    rcases min_or_drop (by omega) hcard hE hg with
      ⟨E0, h, hr, hg0, hle, hb⟩ | ⟨i, F, hF, hFg, hFc, hc⟩
    · have h3 := excess_ge h hr hg0 hb A3 (by omega)
      refine ⟨by omega, fun h10 => ?_⟩
      have h4 := excess_ge h hr hg0 hb A4 (by omega)
      omega
    · obtain ⟨h1, h2⟩ := ih _ hc F hF hFg
      refine ⟨by omega, fun h10 => ?_⟩
      by_cases h9 : 10 ≤ n
      · have := h2 h9
        omega
      · omega

theorem main8 (A3 : Arith 3 7) (A4 : Arith 4 9) : ∀ n : ℕ, 8 ≤ n → ∀ C : Circuit, Monotone2 C →
    (∀ x : Fin n → Bool, (List.ofFn x).count true = 2 → C.eval (List.ofFn x) = true) →
    (∀ x : Fin n → Bool, (List.ofFn x).count true ≤ 1 → C.eval (List.ofFn x) = false) →
    2 * n + 3 ≤ C.size ∧ (10 ≤ n → 2 * n + 4 ≤ C.size) := by
  intro n hn C hC h2 h1
  obtain ⟨E, hE, hg, hc⟩ := circ (by omega) C hC h2 h1
  obtain ⟨h3, h4⟩ := ladder A3 A4 n hn (Fin n) (Fintype.card_fin n) E hE hg
  refine ⟨by omega, fun h10 => ?_⟩
  have := h4 h10
  omega

/-! ### Every constant: `2n + e` gates as soon as `n > 3 + e / 2 + (3 / 2) ^ e` -/

/-- `e` sets that pass every box count cover at most `3 + e / 2 + (3 / 2) ^ e` inputs. -/
def Cnt (e : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (U : Fin e → Finset ι),
    (∑ i, 2 ^ (e - ∑ u, nn (i ∈ U u)) ≤ 2 ^ (e + 2)) →
    (∀ Z : Finset (Fin e), Z.Nonempty → ∀ A : Finset ι, (∀ i, i ∈ A ↔ ∀ u ∈ Z, i ∈ U u) →
      2 ≤ A.card →
      ((∃ u, U u = A) → ∑ i ∈ A, 2 ^ (e - ∑ u, nn (i ∈ U u ∧ ¬ A ⊆ U u)) ≤ 2 ^ (e + 1)) ∧
      ((¬ ∃ u, U u = A) → ∑ i ∈ A, 2 ^ (e - ∑ u, nn (i ∈ U u ∧ ¬ A ⊆ U u)) ≤ 2 ^ e)) →
    2 * 2 ^ e * Fintype.card ι ≤ (e + 6) * 2 ^ e + 2 * 3 ^ e

theorem arith_of_cnt {e m : ℕ} (hC : Cnt e)
    (hm : (e + 6) * 2 ^ e + 2 * 3 ^ e < 2 * 2 ^ e * (m + 1)) : Arith e m := by
  intro ι _ U h0 hZ
  by_contra hlt
  have h1 := hC ι U h0 hZ
  have h2 : 2 * 2 ^ e * (m + 1) ≤ 2 * 2 ^ e * Fintype.card ι := Nat.mul_le_mul_left _ (by omega)
  omega

theorem arith_three (hC : Cnt 3) : Arith 3 7 := arith_of_cnt hC (by norm_num)

theorem prem_step (e n : ℕ)
    (h : (e + 1 + 6) * 2 ^ (e + 1) + 2 * 3 ^ (e + 1) < 2 * 2 ^ (e + 1) * (n + 1)) :
    (e + 6) * 2 ^ e + 2 * 3 ^ e < 2 * 2 ^ e * n := by
  have hab : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by norm_num) e
  rw [pow_succ, pow_succ] at h
  generalize 2 ^ e = a at *
  generalize 3 ^ e = b at *
  nlinarith

theorem prem_three {e n : ℕ} (h : (e + 6) * 2 ^ e + 2 * 3 ^ e < 2 * 2 ^ e * n) : 4 ≤ n := by
  by_contra hlt
  have h1 : 2 * 2 ^ e * n ≤ 2 * 2 ^ e * 3 := Nat.mul_le_mul_left _ (by omega)
  have h2 : 6 * 2 ^ e ≤ (e + 6) * 2 ^ e := Nat.mul_le_mul_right _ (by omega)
  omega

theorem general (hC : ∀ e, Cnt e) : ∀ (e n : ℕ),
    (e + 6) * 2 ^ e + 2 * 3 ^ e < 2 * 2 ^ e * n → ∀ (ι : Type) [Fintype ι], Fintype.card ι = n →
      ∀ E : Finset (Ent ι), Prog E → IsW E goal → 2 * n + e ≤ E.card := by
  intro e
  induction e with
  | zero =>
    intro n hp ι _ hcard E hE hg
    have hn : 5 ≤ n := by
      norm_num at hp
      omega
    obtain ⟨h1, h2⟩ := lower n (by omega) ι hcard E hE hg
    by_cases h7 : n ≤ 7
    · have := h1 h7
      omega
    · have := h2 (by omega)
      omega
  | succ e ih =>
    intro n hp ι _ hcard E hE hg
    have h4 := prem_three hp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases min_or_drop (n := m) (by omega) hcard hE hg with
      ⟨E0, h, hr, hg0, hle, hb⟩ | ⟨i, F, hF, hFg, hFc, hc⟩
    · by_contra hlt
      obtain ⟨U, h0, hZ⟩ := units h hr hg0 hb (e + 1) (by omega)
      have h1 := hC (e + 1) ι U h0 hZ
      rw [hcard] at h1
      omega
    · have h1 := ih m (prem_step e m hp) _ hc F hF hFg
      omega

theorem main_general (hC : ∀ e, Cnt e) : ∀ e n : ℕ,
    (e + 6) * 2 ^ e + 2 * 3 ^ e < 2 * 2 ^ e * n → ∀ C : Circuit, Monotone2 C →
    (∀ x : Fin n → Bool, (List.ofFn x).count true = 2 → C.eval (List.ofFn x) = true) →
    (∀ x : Fin n → Bool, (List.ofFn x).count true ≤ 1 → C.eval (List.ofFn x) = false) →
    2 * n + e ≤ C.size := by
  intro e n hp C hCm h2 h1
  have h4 := prem_three hp
  obtain ⟨E, hE, hg, hc⟩ := circ (by omega) C hCm h2 h1
  have := general hC e n hp (Fin n) (Fintype.card_fin n) E hE hg
  omega


/-! ### The branching gates on at one input come from at most `fan + pr` of them

The counting of operand places below follows the graph idea of Lemma 13 of arXiv:2603.28954 and of
Kucera, Savicky and Vorel (inputs as edges). -/

/-- Forced on by `S`: in every set that holds `S` and is closed under `Fc`. -/
def Cl (E S : Finset (Ent ι)) (w : Tab ι) : Prop :=
  ∀ Q : Tab ι → Prop, (∀ g ∈ S, Q g.v) → (∀ e ∈ E, Fc Q e → Q e.v) → Q w

theorem cl_base {E S : Finset (Ent ι)} {g : Ent ι} (hg : g ∈ S) : Cl E S g.v :=
  fun _ h1 _ => h1 g hg

theorem cl_step {E S : Finset (Ent ι)} {e : Ent ι} (he : e ∈ E) (hF : Fc (Cl E S) e) :
    Cl E S e.v := by
  intro Q h1 h2
  refine h2 e he ?_
  rcases hF with ⟨hop, ha, hb⟩ | ⟨hop, ha | hb⟩
  · exact Or.inl ⟨hop, ha Q h1 h2, hb Q h1 h2⟩
  · exact Or.inr ⟨hop, Or.inl (ha Q h1 h2)⟩
  · exact Or.inr ⟨hop, Or.inr (hb Q h1 h2)⟩

theorem cl_on {E S : Finset (Ent ι)} {i : ι} (hS : ∀ g ∈ S, g.v i i = true) {w : Tab ι}
    (hw : Cl E S w) : w i i = true := by
  refine hw (fun w => w i i = true) hS ?_
  rintro e _ (⟨hop, ha, hb⟩ | ⟨hop, ha | hb⟩)
  · exact (Ent.v_and hop).mpr ⟨ha, hb⟩
  · exact (Ent.v_or hop).mpr (Or.inl ha)
  · exact (Ent.v_or hop).mpr (Or.inr hb)

theorem cl_inp {E S : Finset (Ent ι)} (h : OK E) (hS : S ⊆ E) (k : ι) : ¬ Cl E S (inp k) := by
  intro hc
  exact hc (fun w => w ≠ inp k) (fun g hg => h.ni g (hS hg) k) (fun e he _ => h.ni e he k) rfl

theorem cl_low {E S : Finset (Ent ι)} {r : Tab ι → ℕ}
    (hr : ∀ e ∈ E, r e.a < r e.v ∧ r e.b < r e.v) (R : ℕ) {w : Tab ι} (hw : Cl E S w)
    (hR : r w < R) : Cl E (S.filter fun f => r f.v < R) w := by
  refine hw (fun w => r w < R → Cl E (S.filter fun f => r f.v < R) w) ?_ ?_ hR
  · intro g hg hgR
    exact cl_base (Finset.mem_filter.mpr ⟨hg, hgR⟩)
  · intro e he hF heR
    obtain ⟨ra, rb⟩ := hr e he
    refine cl_step he ?_
    rcases hF with ⟨hop, ha, hb⟩ | ⟨hop, ha | hb⟩
    · exact Or.inl ⟨hop, ha (by omega), hb (by omega)⟩
    · exact Or.inr ⟨hop, Or.inl (ha (by omega))⟩
    · exact Or.inr ⟨hop, Or.inr (hb (by omega))⟩

/-- The shared gates that are read at least twice. -/
def Br (E : Finset (Ent ι)) : Finset (Ent ι) := (Sh E).filter fun g => 1 ≤ ex E g

/-- Those of them that are on at `i`. -/
def Xs (E : Finset (Ent ι)) (i : ι) : Finset (Ent ι) := (Br E).filter fun g => g.v i i = true

/-- Those that the lower ones do not force. -/
def Pk (E : Finset (Ent ι)) (r : Tab ι → ℕ) (i : ι) : Finset (Ent ι) :=
  (Xs E i).filter fun g => ¬ Cl E ((Xs E i).filter fun f => r f.v < r g.v) g.v

theorem br_sub {E : Finset (Ent ι)} : Br E ⊆ E :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem mem_xs {E : Finset (Ent ι)} {i : ι} {g : Ent ι} :
    g ∈ Xs E i ↔ g ∈ Br E ∧ g.v i i = true := Finset.mem_filter

theorem use_place {g : Ent ι} {i : ι} {C D : Tab ι → Prop} (hv : g.v i i = true)
    (hF : ¬ Fc D g) (ha : C g.a → D g.a) (hb : C g.b → D g.b) :
    (g.a i i = true ∧ ¬ C g.a) ∨ (g.b i i = true ∧ ¬ C g.b) := by
  cases hop : g.op
  · rcases (Ent.v_or hop).mp hv with h' | h'
    · exact Or.inl ⟨h', fun hc => hF (Or.inr ⟨hop, Or.inl (ha hc)⟩)⟩
    · exact Or.inr ⟨h', fun hc => hF (Or.inr ⟨hop, Or.inr (hb hc)⟩)⟩
  · obtain ⟨h1, h2⟩ := (Ent.v_and hop).mp hv
    by_cases hc : C g.a
    · exact Or.inr ⟨h2, fun hc' => hF (Or.inl ⟨hop, ha hc, hb hc'⟩)⟩
    · exact Or.inl ⟨h1, hc⟩

theorem pk_le [Fintype ι] {E : Finset (Ent ι)} (h : OK E) {r : Tab ι → ℕ}
    (hr : ∀ e ∈ E, r e.a < r e.v ∧ r e.b < r e.v) (i : ι) :
    (Pk E r i).card ≤ fan E (inp i) + pr E i := by
  have hXE : Xs E i ⊆ E := (Finset.filter_subset _ _).trans br_sub
  have hPE : Pk E r i ⊆ E := (Finset.filter_subset _ _).trans hXE
  have hp := places h (fun w => w i i = true ∧ ¬ Cl E (Xs E i) w)
  beta_reduce at hp
  have h1 : (∑ k : ι, nn (inp k i i = true ∧ ¬ Cl E (Xs E i) (inp k)) * fan E (inp k)) =
      fan E (inp i) := by
    rw [Finset.sum_eq_single i]
    · rw [nn_t ⟨inp_iff.mpr (Or.inl rfl), cl_inp h hXE i⟩, one_mul]
    · intro k _ hk
      rw [nn_f, zero_mul]
      rintro ⟨h', _⟩
      rw [inp_iff] at h'
      rcases h' with h' | h' <;> exact hk h'.symm
    · intro h'
      exact absurd (Finset.mem_univ i) h'
  have h2 : ∑ g ∈ E, nn (g.v i i = true ∧ ¬ Cl E (Xs E i) g.v) * fan E g.v ≤
      pr E i + ∑ g ∈ E, nn (g.v i i = true ∧ ¬ Cl E (Xs E i) g.v) := by
    rw [pr, sum_nn, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g hg => ?_
    by_cases hL : g.v i i = true ∧ ¬ Cl E (Xs E i) g.v
    · rw [nn_t hL, one_mul]
      by_cases hPv : Pv i g.v
      · rw [nn_t hPv, one_mul]
        unfold ex
        omega
      · have hs : Shd g.v := shd_of hL.1 hPv
        have h0 : ¬ 1 ≤ ex E g := fun h' => hL.2 (cl_base (mem_xs.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hg, hs⟩, h'⟩, hL.1⟩))
        unfold ex at h0
        omega
    · rw [nn_f hL, zero_mul]
      exact Nat.zero_le _
  have h3 : ∑ g ∈ E, (nn (g.v i i = true ∧ ¬ Cl E (Xs E i) g.v) + nn (g ∈ Pk E r i)) ≤
      ∑ g ∈ E, (nn (g.a i i = true ∧ ¬ Cl E (Xs E i) g.a) +
        nn (g.b i i = true ∧ ¬ Cl E (Xs E i) g.b)) := by
    refine Finset.sum_le_sum fun g hg => ?_
    have hor : (g.a i i = true ∧ ¬ Cl E (Xs E i) g.a) ∨ (g.b i i = true ∧ ¬ Cl E (Xs E i) g.b) →
        1 ≤ nn (g.a i i = true ∧ ¬ Cl E (Xs E i) g.a) +
          nn (g.b i i = true ∧ ¬ Cl E (Xs E i) g.b) := by
      rintro (h' | h')
      · rw [nn_t h']
        omega
      · rw [nn_t h']
        omega
    by_cases hP : g ∈ Pk E r i
    · obtain ⟨hgX, hgn⟩ := Finset.mem_filter.mp hP
      rw [nn_t hP, nn_f (fun h' => h'.2 (cl_base hgX)), zero_add]
      obtain ⟨ra, rb⟩ := hr g hg
      exact hor (use_place (mem_xs.mp hgX).2 (fun hF => hgn (cl_step hg hF))
        (fun hc => cl_low hr _ hc ra) (fun hc => cl_low hr _ hc rb))
    · rw [nn_f hP, add_zero]
      by_cases hL : g.v i i = true ∧ ¬ Cl E (Xs E i) g.v
      · rw [nn_t hL]
        exact hor (use_place hL.1 (fun hF => hL.2 (cl_step hg hF)) id id)
      · rw [nn_f hL]
        exact Nat.zero_le _
  have h4 : ∑ g ∈ E, nn (g ∈ Pk E r i) = (Pk E r i).card := by
    rw [← card_nn]
    congr 1
    exact Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hPE)
  rw [Finset.sum_add_distrib, h4, ← hp, h1] at h3
  omega

theorem xs_of_pk {E : Finset (Ent ι)} {r : Tab ι → ℕ} {i j : ι} (hP : Pk E r i = Pk E r j)
    {g : Ent ι} (hlow : ∀ f ∈ Br E, r f.v < r g.v → (f ∈ Xs E i → f ∈ Xs E j))
    (hg : g ∈ Xs E i) : g ∈ Xs E j := by
  by_cases hgP : g ∈ Pk E r i
  · rw [hP] at hgP
    exact (Finset.mem_filter.mp hgP).1
  · have hc : Cl E ((Xs E i).filter fun f => r f.v < r g.v) g.v := by
      by_contra hc
      exact hgP (Finset.mem_filter.mpr ⟨hg, hc⟩)
    refine mem_xs.mpr ⟨(mem_xs.mp hg).1, cl_on (fun f hf => ?_) hc⟩
    obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
    exact (mem_xs.mp (hlow f (mem_xs.mp hf1).1 hf2 hf1)).2

theorem xs_inj {E : Finset (Ent ι)} {r : Tab ι → ℕ} {i j : ι} (hP : Pk E r i = Pk E r j) :
    Xs E i = Xs E j := by
  have key : ∀ (m : ℕ), ∀ g ∈ Br E, r g.v < m → (g ∈ Xs E i ↔ g ∈ Xs E j) := by
    intro m
    induction m with
    | zero => intro g _ h0; exact absurd h0 (Nat.not_lt_zero _)
    | succ m ih =>
      intro g _ hm
      exact ⟨xs_of_pk hP fun f hf hfg => (ih f hf (by omega)).mp,
        xs_of_pk hP.symm fun f hf hfg => (ih f hf (by omega)).mpr⟩
  ext g
  by_cases hg : g ∈ Br E
  · exact key _ g hg (Nat.lt_succ_self _)
  · exact ⟨fun h' => absurd (mem_xs.mp h').1 hg, fun h' => absurd (mem_xs.mp h').1 hg⟩

/-! ### Counting the inputs -/

theorem cnt_pow {I F : Finset ι} {k : ι → ℕ} {K c : ℕ} (hF : F ⊆ I)
    (hs : ∑ i ∈ I, 2 ^ (K - k i) ≤ 2 ^ K) (hk : ∀ i ∈ I, k i ≤ K) (hc : ∀ i ∈ F, k i = c) :
    F.card ≤ 2 ^ c := by
  by_cases h0 : F = ∅
  · rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    have hcK : c ≤ K := by
      have := hk i0 (hF hi0)
      rw [hc i0 hi0] at this
      exact this
    have h1 : F.card * 2 ^ (K - c) ≤ 2 ^ c * 2 ^ (K - c) := by
      rw [← pow_add, Nat.add_sub_cancel' hcK]
      refine le_trans ?_ hs
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset hF)
      rw [Finset.sum_congr rfl (fun i hi => by rw [hc i hi]), Finset.sum_const, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos (by norm_num))

theorem out_zero {E : Finset (Ent ι)} {C : Tab ι → Prop} {i : ι}
    (hZ : ∀ g ∈ Xs E i, C g.v) : Out E C i = 0 := by
  refine Finset.sum_eq_zero fun g hg => ?_
  obtain ⟨hgS, hgi, hgC⟩ := Finset.mem_filter.mp hg
  by_contra h0
  exact hgC (hZ g (mem_xs.mpr ⟨Finset.mem_filter.mpr ⟨hgS, by omega⟩, hgi⟩))

/-- The inputs where all of `Z` are on. -/
def Cm [Fintype ι] (Z : Finset (Ent ι)) : Finset ι :=
  Finset.univ.filter fun i => ∀ g ∈ Z, g.v i i = true

theorem mem_cm [Fintype ι] {Z : Finset (Ent ι)} {i : ι} :
    i ∈ Cm Z ↔ ∀ g ∈ Z, g.v i i = true := by
  rw [Cm, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

/-- The inputs with no excess of their own. -/
def Pl [Fintype ι] (E : Finset (Ent ι)) : Finset ι :=
  Finset.univ.filter fun i => fan E (inp i) + pr E i = 2

theorem mem_pl [Fintype ι] {E : Finset (Ent ι)} {i : ι} :
    i ∈ Pl E ↔ fan E (inp i) + pr E i = 2 := by
  rw [Pl, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

theorem fib_empty [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (hg : IsW E goal) :
    ((Pl E).filter fun i => Xs E i = ∅).card ≤ 4 := by
  have hk : ∀ i ∈ (Finset.univ : Finset ι), fan E (inp i) + pr E i + Out E (fun _ => False) i ≤
      ∑ j, (fan E (inp j) + pr E j + Out E (fun _ => False) j) := fun i hi =>
    Finset.single_le_sum (f := fun j => fan E (inp j) + pr E j + Out E (fun _ => False) j)
      (fun _ _ => Nat.zero_le _) hi
  have key := rel h hr hg Finset.univ (fun _ => False) (fun _ hw => hw.elim)
    (by rintro f _ (⟨_, hf, _⟩ | ⟨_, hf | hf⟩) <;> exact hf.elim) (fun _ hw => hw) 0
    (Nat.zero_le _) (fun i => fan E (inp i) + pr E i + Out E (fun _ => False) i) _
    (fun i _ => le_of_eq (Nat.add_zero _).symm) hk
  refine cnt_pow (c := 2) (Finset.subset_univ _) key hk ?_
  intro i hi
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
  have h3 : Out E (fun _ => False) i = 0 := out_zero (by
    intro g hg'
    rw [h2] at hg'
    exact absurd hg' (Finset.notMem_empty g))
  have := mem_pl.mp h1
  beta_reduce
  omega

theorem fib_full [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (hg : IsW E goal)
    (Z : Finset (Ent ι)) (hZ : Z ⊆ Br E) (hZ0 : Z.Nonempty) (c : ℕ)
    (hc : c = 1 ∨ (c = 0 ∧ ∀ f ∈ Br E, Sg f ≠ Cm Z)) :
    ((Pl E).filter fun i => Xs E i = Z).card ≤ 2 ^ c := by
  have hsub : ((Pl E).filter fun i => Xs E i = Z) ⊆ Cm Z := by
    intro i hi
    obtain ⟨_, h2⟩ := Finset.mem_filter.mp hi
    refine mem_cm.mpr fun g hg' => ?_
    rw [← h2] at hg'
    exact (mem_xs.mp hg').2
  by_cases hA : 2 ≤ (Cm Z).card
  · have hkK : ∀ i ∈ Cm Z, fan E (inp i) + pr E i + Out E (CA (Cm Z)) i + c - 2 ≤
        ∑ j ∈ Cm Z, (fan E (inp j) + pr E j + Out E (CA (Cm Z)) j + c - 2) := fun i hi =>
      Finset.single_le_sum
        (f := fun j => fan E (inp j) + pr E j + Out E (CA (Cm Z)) j + c - 2)
        (fun _ _ => Nat.zero_le _) hi
    have key := relA h hr hg (Cm Z) hA Z (fun g hg' => br_sub (hZ hg'))
      (fun g hg' => by
        have := (Finset.mem_filter.mp (hZ hg')).2
        unfold ex at this
        omega) hZ0 (fun i => mem_cm.symm) c
      (by
        rcases hc with hc | ⟨hc, hno⟩
        · exact Or.inl hc
        · refine Or.inr ⟨hc, fun f hf hff hfA => hno f ?_ hfA⟩
          obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp (show 1 < (Cm Z).card by omega)
          rw [← hfA] at hi1 hi2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨hf, i1, i2, hne, mem_sg.mp hi1, mem_sg.mp hi2⟩, ?_⟩
          unfold ex
          omega)
      (fun i => fan E (inp i) + pr E i + Out E (CA (Cm Z)) i + c - 2) _
      (fun i _ => by omega) hkK
    refine cnt_pow hsub key hkK ?_
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
    have h3 : Out E (CA (Cm Z)) i = 0 := out_zero (by
      intro g hg' j hj
      rw [h2] at hg'
      exact mem_cm.mp hj g hg')
    have := mem_pl.mp h1
    beta_reduce
    omega
  · have h1 := Finset.card_le_card hsub
    have h2 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega

theorem two_choose (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    nlinarith

theorem img_le [Fintype ι] {E : Finset (Ent ι)} (h : OK E) {r : Tab ι → ℕ}
    (hr : ∀ e ∈ E, r e.a < r e.v ∧ r e.b < r e.v) :
    ((Pl E).image (Xs E)).card ≤ 1 + (Br E).card + (Br E).card.choose 2 := by
  have h1 : ((Pl E).image (Xs E)).card ≤ (Finset.powersetCard 0 (Br E) ∪
      Finset.powersetCard 1 (Br E) ∪ Finset.powersetCard 2 (Br E)).card := by
    refine Finset.card_le_card_of_forall_subsingleton
      (fun Z p => ∃ i ∈ Pl E, Xs E i = Z ∧ Pk E r i = p) ?_ ?_
    · intro Z hZ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hZ
      refine ⟨Pk E r i, ?_, i, hi, rfl, rfl⟩
      have hs : Pk E r i ⊆ Br E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hc := pk_le h hr i
      rw [mem_pl.mp hi] at hc
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard,
        Finset.mem_powersetCard]
      have : (Pk E r i).card = 0 ∨ (Pk E r i).card = 1 ∨ (Pk E r i).card = 2 := by omega
      rcases this with h' | h' | h'
      · exact Or.inl (Or.inl ⟨hs, h'⟩)
      · exact Or.inl (Or.inr ⟨hs, h'⟩)
      · exact Or.inr ⟨hs, h'⟩
    · rintro p _ Z ⟨_, i, _, hZ, hp⟩ Z' ⟨_, i', _, hZ', hp'⟩
      rw [← hZ, ← hZ']
      exact xs_inj (hp.trans hp'.symm)
  refine le_trans h1 (le_trans (Finset.card_union_le _ _) ?_)
  have h2 := Finset.card_union_le (Finset.powersetCard 0 (Br E)) (Finset.powersetCard 1 (Br E))
  rw [Finset.card_powersetCard, Finset.card_powersetCard, Nat.choose_zero_right,
    Nat.choose_one_right] at h2
  rw [Finset.card_powersetCard]
  omega

theorem big_le [Fintype ι] {E : Finset (Ent ι)} :
    (((Pl E).image (Xs E)).filter fun Z => ∃ f ∈ Br E, Sg f = Cm Z).card ≤ (Br E).card := by
  refine Finset.card_le_card_of_forall_subsingleton (fun Z f => Sg f = Cm Z) ?_ ?_
  · intro Z hZ
    exact (Finset.mem_filter.mp hZ).2
  · rintro f _ Z ⟨hZ, hf⟩ Z' ⟨hZ', hf'⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hZ).1
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hZ').1
    have hC : Cm (Xs E i) = Cm (Xs E i') := hf.symm.trans hf'
    have one : ∀ a b : ι, Cm (Xs E a) = Cm (Xs E b) → Xs E b ⊆ Xs E a := by
      intro a b hab g hg
      have ha : a ∈ Cm (Xs E b) := by
        rw [← hab]
        exact mem_cm.mpr fun g' hg' => (mem_xs.mp hg').2
      exact mem_xs.mpr ⟨(mem_xs.mp hg).1, mem_cm.mp ha g hg⟩
    exact Finset.Subset.antisymm (one i' i hC.symm) (one i i' hC)

theorem pl_le [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (hg : IsW E goal) :
    (Pl E).card ≤ 4 + 2 * (Br E).card + (Br E).card.choose 2 := by
  obtain ⟨r, hrk⟩ := h.rk
  rw [Finset.card_eq_sum_card_image (Xs E) (Pl E)]
  have h1 : ∀ Z ∈ (Pl E).image (Xs E), ((Pl E).filter fun i => Xs E i = Z).card ≤
      1 + nn (Z = ∅) * 3 + nn (∃ f ∈ Br E, Sg f = Cm Z) := by
    intro Z hZ
    obtain ⟨i, _, hiZ⟩ := Finset.mem_image.mp hZ
    have hZB : Z ⊆ Br E := by
      rw [← hiZ]
      exact Finset.filter_subset _ _
    by_cases h0 : Z = ∅
    · rw [nn_t h0, h0]
      have := fib_empty h hr hg
      omega
    · rw [nn_f h0]
      have hne := Finset.nonempty_iff_ne_empty.mpr h0
      by_cases hb : ∃ f ∈ Br E, Sg f = Cm Z
      · rw [nn_t hb]
        have := fib_full h hr hg Z hZB hne 1 (Or.inl rfl)
        omega
      · rw [nn_f hb]
        have := fib_full h hr hg Z hZB hne 0
          (Or.inr ⟨rfl, fun f hf hfZ => hb ⟨f, hf, hfZ⟩⟩)
        omega
  refine le_trans (Finset.sum_le_sum h1) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← card_nn, Finset.sum_const, smul_eq_mul,
    mul_one, ← Finset.sum_mul]
  have h2 := img_le h hrk
  have h3 := big_le (E := E)
  have h4 : ∑ Z ∈ (Pl E).image (Xs E), nn (Z = ∅) ≤ 1 := by
    rw [← card_nn]
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  omega

/-- The count: `n ≤ e (e - 1) / 2 + 2 e + 4`. -/
theorem quad [Fintype ι] {E : Finset (Ent ι)} (h : OK E) (hr : Rd E) (hg : IsW E goal)
    (hb : ∀ i, 2 ≤ fan E (inp i) + pr E i) (e : ℕ)
    (he : E.card + 1 ≤ e + 2 * Fintype.card ι) : 2 * Fintype.card ι ≤ e * e + 3 * e + 8 := by
  have hbud := budget h hr hg
  have hB : (Br E).card ≤ ∑ g ∈ Sh E, ex E g := by
    rw [Br, card_nn]
    refine Finset.sum_le_sum fun g _ => ?_
    by_cases h' : 1 ≤ ex E g
    · rw [nn_t h']
      exact h'
    · rw [nn_f h']
      exact Nat.zero_le _
  have hn : 3 * Fintype.card ι ≤ (∑ i, (fan E (inp i) + pr E i)) + (Pl E).card := by
    have h1 : ∑ _i : ι, 3 ≤ ∑ i, ((fan E (inp i) + pr E i) + nn (fan E (inp i) + pr E i = 2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := hb i
      by_cases h' : fan E (inp i) + pr E i = 2
      · rw [nn_t h']
        omega
      · rw [nn_f h']
        omega
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Finset.sum_add_distrib] at h1
    rw [Pl, card_nn]
    omega
  have hp := pl_le h hr hg
  have hc := two_choose (Br E).card
  have hBe : (Br E).card ≤ e := by
    have : 2 * Fintype.card ι ≤ ∑ i, (fan E (inp i) + pr E i) := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) (fun (i : ι) _ => hb i)
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ] at h1
      omega
    omega
  have hsq : (Br E).card * (Br E).card ≤ e * e := Nat.mul_le_mul hBe hBe
  omega

theorem quad_prog : ∀ (e n : ℕ), e * e + 3 * e + 8 < 2 * n → ∀ (ι : Type) [Fintype ι],
    Fintype.card ι = n → ∀ E : Finset (Ent ι), Prog E → IsW E goal → 2 * n + e ≤ E.card := by
  intro e
  induction e with
  | zero =>
    intro n hp ι _ hcard E hE hg
    obtain ⟨h1, h2⟩ := lower n (by omega) ι hcard E hE hg
    by_cases h7 : n ≤ 7
    · have := h1 h7
      omega
    · have := h2 (by omega)
      omega
  | succ e ih =>
    intro n hp ι _ hcard E hE hg
    have hexp : (e + 1) * (e + 1) + 3 * (e + 1) + 8 = e * e + 5 * e + 12 := by ring
    rw [hexp] at hp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases min_or_drop (n := m) (by omega) hcard hE hg with
      ⟨E0, h, hr, hg0, hle, hb⟩ | ⟨i, F, hF, hFg, hFc, hc⟩
    · by_contra hlt
      have h1 := quad h hr hg0 hb (e + 1) (by omega)
      rw [hcard, hexp] at h1
      omega
    · have h1 := ih m (by omega) _ hc F hF hFg
      omega

theorem crown_quad : ∀ e n s : ℕ, e * e + 3 * e + 8 < 2 * n →
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → 3 * n + e ≤ s := by
  intro e n s hp hr
  obtain ⟨C, hC, hs, h2, h1⟩ := L_meta_18508 n s (by omega) hr
  obtain ⟨E, hE, hg, hc⟩ := circ (by omega) C hC h2 h1
  have := quad_prog e n hp (Fin n) (Fintype.card_fin n) E hE hg
  omega

end




/-! ### Units of excess: sets `U u` of inputs, one for each unit `u` -/

/-- The inputs that lie in every set of `Z`. -/
def inAll {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι)
    (Z : Finset (Fin E)) : Finset ι :=
  Finset.univ.filter (fun i => ∀ u ∈ Z, i ∈ U u)

/-- The number of sets that hold `i`. -/
def dAll {ι : Type*} [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι) (i : ι) : ℕ :=
  (Finset.univ.filter (fun u => i ∈ U u)).card

/-- The number of sets that hold `i` and do not hold all of `A`. -/
def dOut {ι : Type*} [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι) (A : Finset ι) (i : ι) : ℕ :=
  (Finset.univ.filter (fun u => i ∈ U u ∧ ¬ A ⊆ U u)).card

/-- The sets that hold all of `A`. -/
def clo {ι : Type*} [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι) (A : Finset ι) :
    Finset (Fin E) :=
  Finset.univ.filter (fun u => A ⊆ U u)

/-- The weight of `A`, times `2 ^ E`. -/
def wt {ι : Type*} [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι) (A : Finset ι) : ℕ :=
  ∑ i ∈ A, 2 ^ (E - dAll U i)

theorem dAll_split {ι : Type*} [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι) {A : Finset ι}
    {i : ι} (hi : i ∈ A) : dAll U i = (clo U A).card + dOut U A i := by
  unfold dAll clo dOut
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : A ⊆ U u
  · have h2 := h hi
    simp [h, h2]
  · by_cases h2 : i ∈ U u <;> simp [h, h2]

theorem dAll_le {ι : Type*} [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι) (i : ι) :
    dAll U i ≤ E := by
  have h := Finset.card_le_univ (Finset.univ.filter (fun u => i ∈ U u))
  rw [Fintype.card_fin] at h
  exact h

theorem wt_mul {ι : Type*} [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι) (A : Finset ι) :
    wt U A * 2 ^ (clo U A).card = ∑ i ∈ A, 2 ^ (E - dOut U A i) := by
  unfold wt
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h1 := dAll_split U hi
  have h2 := dAll_le U i
  rw [← pow_add]
  congr 1
  omega

theorem wt_small {ι : Type*} [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι) (A : Finset ι)
    (hA : A.card ≤ 1) : wt U A * 2 ^ (clo U A).card ≤ 2 ^ E := by
  rw [wt_mul]
  calc ∑ i ∈ A, 2 ^ (E - dOut U A i) ≤ ∑ _i ∈ A, 2 ^ E :=
        Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    _ = A.card * 2 ^ E := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 1 * 2 ^ E := Nat.mul_le_mul_right _ hA
    _ = 2 ^ E := one_mul _

theorem wt_one {ι : Type*} [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι)
    (h1 : ∀ u, 2 ≤ (U u).card →
      ∑ i ∈ U u, 2 ^ (E - dOut U (U u) i) ≤ 2 ^ (E + 1)) (u : Fin E) :
    wt U (U u) * 2 ^ (clo U (U u)).card ≤ 2 * 2 ^ E := by
  rcases Nat.lt_or_ge (U u).card 2 with h | h
  · have := wt_small U (U u) (by omega)
    omega
  · rw [wt_mul]
    calc _ ≤ 2 ^ (E + 1) := h1 u h
      _ = 2 * 2 ^ E := by rw [pow_succ, mul_comm]

/-- A family without a smallest set has small weight. -/
theorem wt_noMin {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι)
    (h1 : ∀ u, 2 ≤ (U u).card →
      ∑ i ∈ U u, 2 ^ (E - dOut U (U u) i) ≤ 2 ^ (E + 1))
    (h2 : ∀ Z : Finset (Fin E), Z.Nonempty → 2 ≤ (inAll U Z).card → (∀ u, U u ≠ inAll U Z) →
      ∑ i ∈ inAll U Z, 2 ^ (E - dOut U (inAll U Z) i) ≤ 2 ^ E)
    (Z : Finset (Fin E)) (hZ : Z.Nonempty) (hm : ∀ u ∈ Z, ∃ v ∈ Z, ¬ U u ⊆ U v) :
    wt U (inAll U Z) * 2 ^ Z.card ≤ 2 ^ E := by
  have hsub : ∀ u ∈ Z, inAll U Z ⊆ U u := by
    intro u hu i hi
    exact (Finset.mem_filter.mp hi).2 u hu
  have hZc : Z ⊆ clo U (inAll U Z) := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub u hu⟩
  by_cases hex : ∃ u, U u = inAll U Z
  · obtain ⟨u, hu⟩ := hex
    have huZ : u ∉ Z := by
      intro h
      obtain ⟨v, hv, hn⟩ := hm u h
      rw [hu] at hn
      exact hn (hsub v hv)
    have huc : u ∈ clo U (inAll U Z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu]⟩
    have hc : Z.card + 1 ≤ (clo U (inAll U Z)).card := by
      rw [← Finset.card_insert_of_notMem huZ]
      exact Finset.card_le_card (Finset.insert_subset huc hZc)
    have a := wt_one U h1 u
    rw [hu] at a
    have b := Nat.mul_le_mul_left (wt U (inAll U Z))
      (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hc)
    rw [pow_succ, ← mul_assoc] at b
    omega
  · have hne : ∀ u, U u ≠ inAll U Z := fun u hu => hex ⟨u, hu⟩
    have a : wt U (inAll U Z) * 2 ^ (clo U (inAll U Z)).card ≤ 2 ^ E := by
      rcases Nat.lt_or_ge (inAll U Z).card 2 with h | h
      · exact wt_small U _ (by omega)
      · rw [wt_mul]
        exact h2 Z hZ h hne
    exact le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card hZc))) a

/-- Every input is counted once by each family of sets that hold it. -/
theorem wt_total {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι) :
    ∑ Z : Finset (Fin E), wt U (inAll U Z) = 2 ^ E * Fintype.card ι := by
  unfold wt inAll
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have e : ∀ i : ι, ∑ Z : Finset (Fin E),
      (if ∀ u ∈ Z, i ∈ U u then 2 ^ (E - dAll U i) else 0) = 2 ^ E := by
    intro i
    have hf : (Finset.univ.filter (fun Z : Finset (Fin E) => ∀ u ∈ Z, i ∈ U u)) =
        (Finset.univ.filter (fun u => i ∈ U u)).powerset := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Finset.subset_iff]
    rw [← Finset.sum_filter, hf, Finset.sum_const, Finset.card_powerset, smul_eq_mul, ← pow_add]
    have h := dAll_le U i
    unfold dAll at h ⊢
    congr 1
    omega
  simp only [e]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- The families whose smallest set is `u` weigh at most one set. -/
theorem wt_min {ι : Type*} [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι)
    (h1 : ∀ u, 2 ≤ (U u).card →
      ∑ i ∈ U u, 2 ^ (E - dOut U (U u) i) ≤ 2 ^ (E + 1)) (u : Fin E) :
    ∑ Z : Finset (Fin E), (if u ∈ Z ∧ Z ⊆ clo U (U u) then wt U (U u) else 0) ≤ 2 ^ E := by
  have hu : u ∈ clo U (U u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _⟩
  have hsub : (Finset.univ.filter (fun Z : Finset (Fin E) => u ∈ Z ∧ Z ⊆ clo U (U u))) ⊆
      ((clo U (U u)).erase u).powerset.image (fun Z => insert u Z) := by
    intro Z hZ
    obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp hZ).2
    refine Finset.mem_image.mpr ⟨Z.erase u, ?_, Finset.insert_erase h3⟩
    exact Finset.mem_powerset.mpr (Finset.erase_subset_erase u h4)
  have hc : (Finset.univ.filter (fun Z : Finset (Fin E) => u ∈ Z ∧ Z ⊆ clo U (U u))).card ≤
      2 ^ ((clo U (U u)).card - 1) := by
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ = _ := by rw [Finset.card_powerset, Finset.card_erase_of_mem hu]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have a := wt_one U h1 u
  have hpos : 1 ≤ (clo U (U u)).card := Finset.card_pos.mpr ⟨u, hu⟩
  have e : 2 ^ (clo U (U u)).card = 2 ^ ((clo U (U u)).card - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [e, ← mul_assoc] at a
  have b := Nat.mul_le_mul_right (wt U (U u)) hc
  rw [mul_comm (2 ^ ((clo U (U u)).card - 1))] at b
  omega

/-- The main count: only families without a smallest set are left over. -/
theorem units_split {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι)
    (h0 : ∑ i, 2 ^ (E - dAll U i) ≤ 2 ^ (E + 2))
    (h1 : ∀ u, 2 ≤ (U u).card →
      ∑ i ∈ U u, 2 ^ (E - dOut U (U u) i) ≤ 2 ^ (E + 1)) :
    2 ^ E * Fintype.card ι ≤ (E + 4) * 2 ^ E + ∑ Z : Finset (Fin E),
      (if 2 ≤ Z.card ∧ ∀ u ∈ Z, ∃ v ∈ Z, ¬ U u ⊆ U v then wt U (inAll U Z) else 0) := by
  have hw0 : wt U (inAll U ∅) ≤ 4 * 2 ^ E := by
    have e0 : inAll U ∅ = Finset.univ := by
      unfold inAll
      simp
    rw [e0]
    unfold wt
    calc _ ≤ 2 ^ (E + 2) := h0
      _ = 4 * 2 ^ E := by rw [pow_add]; ring
  have pt : ∀ Z : Finset (Fin E), wt U (inAll U Z) ≤ (if Z = ∅ then 4 * 2 ^ E else 0) +
      (∑ u, if u ∈ Z ∧ Z ⊆ clo U (U u) then wt U (U u) else 0) +
      (if 2 ≤ Z.card ∧ ∀ u ∈ Z, ∃ v ∈ Z, ¬ U u ⊆ U v then wt U (inAll U Z) else 0) := by
    intro Z
    by_cases hZ : Z = ∅
    · rw [if_pos hZ, hZ]
      omega
    · by_cases hm : ∀ u ∈ Z, ∃ v ∈ Z, ¬ U u ⊆ U v
      · have hc : 2 ≤ Z.card := by
          obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hZ
          obtain ⟨v, hv, hn⟩ := hm u hu
          have huv : u ≠ v := by
            rintro rfl
            exact hn (Finset.Subset.refl _)
          exact Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
        rw [if_pos (And.intro hc hm)]
        omega
      · push Not at hm
        obtain ⟨u, hu, hmin⟩ := hm
        have hA : inAll U Z = U u := by
          apply Finset.Subset.antisymm
          · intro i hi
            exact (Finset.mem_filter.mp hi).2 u hu
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => hmin v hv hi⟩
        have hZc : Z ⊆ clo U (U u) := by
          intro v hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin v hv⟩
        have hs := Finset.single_le_sum
          (f := fun u => if u ∈ Z ∧ Z ⊆ clo U (U u) then wt U (U u) else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
        simp only [if_pos (And.intro hu hZc)] at hs
        rw [hA]
        omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun Z _ => pt Z)
  rw [wt_total, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at hs
  have hE : ∑ u : Fin E, ∑ Z : Finset (Fin E),
      (if u ∈ Z ∧ Z ⊆ clo U (U u) then wt U (U u) else 0) ≤ E * 2 ^ E := by
    calc _ ≤ ∑ _u : Fin E, 2 ^ E := Finset.sum_le_sum (fun u _ => wt_min U h1 u)
      _ = E * 2 ^ E := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h4 : ∑ Z : Finset (Fin E), (if Z = ∅ then 4 * 2 ^ E else 0) = 4 * 2 ^ E := by
    rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin E)), if_pos (Finset.mem_univ _)]
  rw [h4] at hs
  have e : (E + 4) * 2 ^ E = E * 2 ^ E + 4 * 2 ^ E := by ring
  omega

theorem rest_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι)
    (h1 : ∀ u, 2 ≤ (U u).card → ∑ i ∈ U u, 2 ^ (E - dOut U (U u) i) ≤ 2 ^ (E + 1))
    (h2 : ∀ Z : Finset (Fin E), Z.Nonempty → 2 ≤ (inAll U Z).card → (∀ u, U u ≠ inAll U Z) →
      ∑ i ∈ inAll U Z, 2 ^ (E - dOut U (inAll U Z) i) ≤ 2 ^ E) (Z : Finset (Fin E)) :
    (if 2 ≤ Z.card ∧ ∀ u ∈ Z, ∃ v ∈ Z, ¬ U u ⊆ U v then wt U (inAll U Z) else 0) ≤
      (if 2 ≤ Z.card then 2 ^ (E - Z.card) else 0) := by
  by_cases h : 2 ≤ Z.card
  · rw [if_pos h]
    by_cases hm : ∀ u ∈ Z, ∃ v ∈ Z, ¬ U u ⊆ U v
    · rw [if_pos (And.intro h hm)]
      have hZ : Z.Nonempty := Finset.card_pos.mp (by omega)
      have a := wt_noMin U h1 h2 Z hZ hm
      have hZE : Z.card ≤ E := by
        have := Finset.card_le_univ Z
        rwa [Fintype.card_fin] at this
      have e : 2 ^ E = 2 ^ (E - Z.card) * 2 ^ Z.card := by
        rw [← pow_add]
        congr 1
        omega
      rw [e] at a
      exact Nat.le_of_mul_le_mul_right a (pow_pos (by norm_num) _)
    · rw [if_neg (fun hh => hm hh.2)]
      exact Nat.zero_le _
  · rw [if_neg h, if_neg (fun hh => h hh.1)]

/-- The bound for every number of units. -/
theorem units_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι)
    (h0 : ∑ i, 2 ^ (E - dAll U i) ≤ 2 ^ (E + 2))
    (h1 : ∀ u, 2 ≤ (U u).card → ∑ i ∈ U u, 2 ^ (E - dOut U (U u) i) ≤ 2 ^ (E + 1))
    (h2 : ∀ Z : Finset (Fin E), Z.Nonempty → 2 ≤ (inAll U Z).card → (∀ u, U u ≠ inAll U Z) →
      ∑ i ∈ inAll U Z, 2 ^ (E - dOut U (inAll U Z) i) ≤ 2 ^ E) :
    2 ^ E * Fintype.card ι ≤ (E + 4) * 2 ^ E +
      ∑ Z : Finset (Fin E), (if 2 ≤ Z.card then 2 ^ (E - Z.card) else 0) :=
  le_trans (units_split U h0 h1)
    (Nat.add_le_add_left (Finset.sum_le_sum (fun Z _ => rest_le U h1 h2 Z)) _)

theorem inAll_one {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι)
    (u : Fin E) : inAll U {u} = U u := by
  ext i
  simp [inAll]

/-- The joint hypothesis on every nonempty family, split into the two that are used. -/
theorem units_hyp {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι)
    (hZ : ∀ Z : Finset (Fin E), Z.Nonempty → 2 ≤ (inAll U Z).card →
      ((∃ u, U u = inAll U Z) →
        ∑ i ∈ inAll U Z, 2 ^ (E - dOut U (inAll U Z) i) ≤ 2 ^ (E + 1)) ∧
      ((¬ ∃ u, U u = inAll U Z) →
        ∑ i ∈ inAll U Z, 2 ^ (E - dOut U (inAll U Z) i) ≤ 2 ^ E)) :
    (∀ u, 2 ≤ (U u).card → ∑ i ∈ U u, 2 ^ (E - dOut U (U u) i) ≤ 2 ^ (E + 1)) ∧
    (∀ Z : Finset (Fin E), Z.Nonempty → 2 ≤ (inAll U Z).card → (∀ u, U u ≠ inAll U Z) →
      ∑ i ∈ inAll U Z, 2 ^ (E - dOut U (inAll U Z) i) ≤ 2 ^ E) := by
  constructor
  · intro u hu
    have a := (hZ {u} (Finset.singleton_nonempty u) (by rw [inAll_one]; exact hu)).1
      ⟨u, (inAll_one U u).symm⟩
    rwa [inAll_one] at a
  · intro Z hne hc hno
    exact (hZ Z hne hc).2 (fun ⟨u, hu⟩ => hno u hu)

/-- Three units of excess allow at most seven inputs. -/
theorem units3 {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Fin 3 → Finset ι)
    (h0 : ∑ i, 2 ^ (3 - dAll U i) ≤ 2 ^ (3 + 2))
    (hZ : ∀ Z : Finset (Fin 3), Z.Nonempty → 2 ≤ (inAll U Z).card →
      ((∃ u, U u = inAll U Z) →
        ∑ i ∈ inAll U Z, 2 ^ (3 - dOut U (inAll U Z) i) ≤ 2 ^ (3 + 1)) ∧
      ((¬ ∃ u, U u = inAll U Z) →
        ∑ i ∈ inAll U Z, 2 ^ (3 - dOut U (inAll U Z) i) ≤ 2 ^ 3)) : Fintype.card ι ≤ 7 := by
  obtain ⟨h1, h2⟩ := units_hyp U hZ
  have a := units_le U h0 h1 h2
  have e : ∑ Z : Finset (Fin 3), (if 2 ≤ Z.card then 2 ^ (3 - Z.card) else 0) = 7 := by decide
  rw [e] at a
  omega



theorem sum_drop {α : Type*} [Fintype α] [DecidableEq α] (f g : α → ℕ) (h : ∀ x, f x ≤ g x)
    (Q : Finset α) : (∑ x, f x) + ∑ x ∈ Q, g x ≤ (∑ x, g x) + ∑ x ∈ Q, f x := by
  have a1 := Finset.sum_sdiff (f := f) (Finset.subset_univ Q)
  have a2 := Finset.sum_sdiff (f := g) (Finset.subset_univ Q)
  have a3 := Finset.sum_le_sum (s := Finset.univ \ Q) (fun x _ => h x)
  omega

theorem wt_ite {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι)
    (Z : Finset (Fin E)) :
    wt U (inAll U Z) = ∑ i, if ∀ u ∈ Z, i ∈ U u then 2 ^ (E - dAll U i) else 0 := by
  unfold wt inAll
  rw [Finset.sum_filter]

theorem dAll4 {ι : Type*} [DecidableEq ι] (U : Fin 4 → Finset ι) (i : ι) :
    dAll U i = (if i ∈ U 0 then 1 else 0) + (if i ∈ U 1 then 1 else 0) +
      (if i ∈ U 2 then 1 else 0) + (if i ∈ U 3 then 1 else 0) := by
  unfold dAll
  rw [Finset.card_filter, Fin.sum_univ_four]

/-- The inputs on the sets 0, 1, 2 (or 0, 1, 3) and no other weigh two each. -/
theorem par3 {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Fin 4 → Finset ι) :
    (∃ a, wt U (inAll U {0, 1, 2}) = wt U (inAll U {0, 1, 2, 3}) + 2 * a) ∧
    (∃ a, wt U (inAll U {0, 1, 3}) = wt U (inAll U {0, 1, 2, 3}) + 2 * a) := by
  constructor
  · refine ⟨∑ i, if i ∈ U 0 ∧ i ∈ U 1 ∧ i ∈ U 2 ∧ i ∉ U 3 then 1 else 0, ?_⟩
    rw [wt_ite, wt_ite, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [dAll4]
    by_cases h0 : i ∈ U 0 <;> by_cases h1 : i ∈ U 1 <;> by_cases h2 : i ∈ U 2 <;>
      by_cases h3 : i ∈ U 3 <;> simp [h0, h1, h2, h3]
  · refine ⟨∑ i, if i ∈ U 0 ∧ i ∈ U 1 ∧ i ∈ U 3 ∧ i ∉ U 2 then 1 else 0, ?_⟩
    rw [wt_ite, wt_ite, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [dAll4]
    by_cases h0 : i ∈ U 0 <;> by_cases h1 : i ∈ U 1 <;> by_cases h2 : i ∈ U 2 <;>
      by_cases h3 : i ∈ U 3 <;> simp [h0, h1, h2, h3]

/-- The inputs on the set 0 only weigh eight each: inclusion and exclusion over the others. -/
theorem par1 {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Fin 4 → Finset ι) :
    ∃ a, wt U (inAll U {0}) + wt U (inAll U {0, 1, 2}) + wt U (inAll U {0, 1, 3}) +
        wt U (inAll U {0, 2, 3}) =
      8 * a + wt U (inAll U {0, 1}) + wt U (inAll U {0, 2}) + wt U (inAll U {0, 3}) +
        wt U (inAll U {0, 1, 2, 3}) := by
  refine ⟨∑ i, if i ∈ U 0 ∧ i ∉ U 1 ∧ i ∉ U 2 ∧ i ∉ U 3 then 1 else 0, ?_⟩
  simp only [wt_ite]
  rw [Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dAll4]
  by_cases h0 : i ∈ U 0 <;> by_cases h1 : i ∈ U 1 <;> by_cases h2 : i ∈ U 2 <;>
    by_cases h3 : i ∈ U 3 <;> simp [h0, h1, h2, h3]

/-- The largest weight of a family of this size, when no two sets are comparable. -/
def cap4 (Z : Finset (Fin 4)) : ℕ :=
  if Z.card = 0 then 64 else if Z.card = 1 then 16 else 2 ^ (4 - Z.card)

/-- Four units of excess allow at most nine inputs. -/
theorem units4 {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Fin 4 → Finset ι)
    (h0 : ∑ i, 2 ^ (4 - dAll U i) ≤ 2 ^ (4 + 2))
    (hZ : ∀ Z : Finset (Fin 4), Z.Nonempty → 2 ≤ (inAll U Z).card →
      ((∃ u, U u = inAll U Z) →
        ∑ i ∈ inAll U Z, 2 ^ (4 - dOut U (inAll U Z) i) ≤ 2 ^ (4 + 1)) ∧
      ((¬ ∃ u, U u = inAll U Z) →
        ∑ i ∈ inAll U Z, 2 ^ (4 - dOut U (inAll U Z) i) ≤ 2 ^ 4)) : Fintype.card ι ≤ 9 := by
  obtain ⟨h1, h2⟩ := units_hyp U hZ
  by_contra hn
  have hS := units_split U h0 h1
  -- no two sets are comparable
  have hpair : ∀ u v, u ≠ v → ¬ U u ⊆ U v := by
    intro u v huv hsub
    have h3 := sum_drop
      (fun Z : Finset (Fin 4) =>
        if 2 ≤ Z.card ∧ ∀ u ∈ Z, ∃ v ∈ Z, ¬ U u ⊆ U v then wt U (inAll U Z) else 0)
      (fun Z : Finset (Fin 4) => if 2 ≤ Z.card then 2 ^ (4 - Z.card) else 0)
      (fun Z => rest_le U h1 h2 Z) {{u, v}}
    have hneg : ¬ (2 ≤ ({u, v} : Finset (Fin 4)).card ∧
        ∀ a ∈ ({u, v} : Finset (Fin 4)), ∃ b ∈ ({u, v} : Finset (Fin 4)), ¬ U a ⊆ U b) := by
      intro hh
      obtain ⟨b, hb, hnb⟩ := hh.2 u (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp hb with h | h
      · rw [h] at hnb
        exact hnb (Finset.Subset.refl _)
      · rw [Finset.mem_singleton.mp h] at hnb
        exact hnb hsub
    have e : ∑ Z : Finset (Fin 4), (if 2 ≤ Z.card then 2 ^ (4 - Z.card) else 0) = 33 := by
      decide +kernel
    rw [Finset.sum_singleton, Finset.sum_singleton, if_neg hneg, e,
      if_pos (by rw [Finset.card_pair huv]), Finset.card_pair huv] at h3
    omega
  have hN : ∀ Z : Finset (Fin 4), 2 ≤ Z.card → wt U (inAll U Z) * 2 ^ Z.card ≤ 2 ^ 4 := by
    intro Z hc
    apply wt_noMin U h1 h2 Z (Finset.card_pos.mp (by omega))
    intro u _
    obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne (s := Z) (by omega) u
    exact ⟨v, hv, hpair u v hvu.symm⟩
  have hN1 : ∀ u, wt U (inAll U {u}) ≤ 16 := by
    intro u
    rw [inAll_one]
    have a := wt_one U h1 u
    have hu : u ∈ clo U (U u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _⟩
    have b := Nat.mul_le_mul_left (wt U (U u))
      (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Finset.card_pos.mpr ⟨u, hu⟩))
    omega
  have hN0 : wt U (inAll U ∅) ≤ 64 := by
    rw [wt_ite]
    simpa using h0
  have hcap : ∀ Z : Finset (Fin 4), wt U (inAll U Z) ≤ cap4 Z := by
    intro Z
    unfold cap4
    by_cases c0 : Z.card = 0
    · rw [if_pos c0, Finset.card_eq_zero.mp c0]
      exact hN0
    · by_cases c1 : Z.card = 1
      · rw [if_neg c0, if_pos c1]
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp c1
        rw [hu]
        exact hN1 u
      · rw [if_neg c0, if_neg c1]
        have a := hN Z (by omega)
        have hZE : Z.card ≤ 4 := by
          have := Finset.card_le_univ Z
          rwa [Fintype.card_fin] at this
        have e : 2 ^ 4 = 2 ^ (4 - Z.card) * 2 ^ Z.card := by
          rw [← pow_add]
          congr 1
          omega
        rw [e] at a
        exact Nat.le_of_mul_le_mul_right a (pow_pos (by norm_num) _)
  have hsum := wt_total U
  have e161 : ∑ Z : Finset (Fin 4), cap4 Z = 161 := by decide +kernel
  have d1 := sum_drop (fun Z : Finset (Fin 4) => wt U (inAll U Z)) cap4 hcap
    {{0, 1, 2}, {0, 1, 3}}
  have d2 := sum_drop (fun Z : Finset (Fin 4) => wt U (inAll U Z)) cap4 hcap
    {{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 2, 3}}
  have c1 : ∑ Z ∈ ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))), cap4 Z = 4 := by
    decide +kernel
  have c2 : ∑ Z ∈ ({{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3},
      {0, 1, 2, 3}} : Finset (Finset (Fin 4))), cap4 Z = 35 := by decide +kernel
  have s1 : ∑ Z ∈ ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))), wt U (inAll U Z) =
      wt U (inAll U {0, 1, 2}) + wt U (inAll U {0, 1, 3}) := by
    rw [Finset.sum_insert, Finset.sum_singleton]
    decide
  have s2 : ∑ Z ∈ ({{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3},
      {0, 1, 2, 3}} : Finset (Finset (Fin 4))), wt U (inAll U Z) =
      wt U (inAll U {0}) + (wt U (inAll U {0, 1}) + (wt U (inAll U {0, 2}) +
      (wt U (inAll U {0, 3}) + (wt U (inAll U {0, 1, 2}) + (wt U (inAll U {0, 1, 3}) +
      (wt U (inAll U {0, 2, 3}) + wt U (inAll U {0, 1, 2, 3}))))))) := by
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] <;> decide
  simp only [hsum, e161, c1, c2, s1, s2] at d1 d2
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := par3 U
  obtain ⟨c, hc⟩ := par1 U
  have q1 := hN1 0
  have q2 := hN {0, 1} (by decide)
  have q3 := hN {0, 2} (by decide)
  have q4 := hN {0, 3} (by decide)
  have q5 := hN {0, 1, 2} (by decide)
  have q6 := hN {0, 1, 3} (by decide)
  have q7 := hN {0, 2, 3} (by decide)
  have q8 := hN {0, 1, 2, 3} (by decide)
  rw [show ({0, 1} : Finset (Fin 4)).card = 2 by decide] at q2
  rw [show ({0, 2} : Finset (Fin 4)).card = 2 by decide] at q3
  rw [show ({0, 3} : Finset (Fin 4)).card = 2 by decide] at q4
  rw [show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide] at q5
  rw [show ({0, 1, 3} : Finset (Fin 4)).card = 3 by decide] at q6
  rw [show ({0, 2, 3} : Finset (Fin 4)).card = 3 by decide] at q7
  rw [show ({0, 1, 2, 3} : Finset (Fin 4)).card = 4 by decide] at q8
  omega



theorem sum_by_size (E : ℕ) :
    2 ^ E + E * 2 ^ (E - 1) +
      ∑ Z : Finset (Fin E), (if 2 ≤ Z.card then 2 ^ (E - Z.card) else 0) = 3 ^ E := by
  have pt : ∀ Z : Finset (Fin E), (if Z = ∅ then 2 ^ E else 0) +
      (∑ u : Fin E, if Z = {u} then 2 ^ (E - 1) else 0) +
      (if 2 ≤ Z.card then 2 ^ (E - Z.card) else 0) = 1 ^ Z.card * 2 ^ (E - Z.card) := by
    intro Z
    by_cases h0 : Z = ∅
    · rw [h0, if_pos rfl, Finset.sum_eq_zero
        (fun u _ => if_neg (fun h => (Finset.singleton_ne_empty u) h.symm))]
      simp
    · rw [if_neg h0]
      by_cases h1 : Z.card = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        rw [hu, Finset.sum_eq_single u]
        · simp
        · intro v _ hv
          exact if_neg (fun h => hv (Finset.singleton_injective h).symm)
        · intro h
          exact absurd (Finset.mem_univ u) h
      · have h2 : 2 ≤ Z.card := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
          omega
        rw [if_pos h2, Finset.sum_eq_zero]
        · simp
        · intro u _
          apply if_neg
          intro h
          rw [h, Finset.card_singleton] at h1
          exact h1 rfl
  have a := Fintype.sum_pow_mul_eq_add_pow (Fin E) (1 : ℕ) 2
  simp only [Fintype.card_fin] at a
  rw [← Finset.sum_congr rfl (fun Z _ => pt Z), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_comm] at a
  have e0 : ∑ Z : Finset (Fin E), (if Z = ∅ then 2 ^ E else 0) = 2 ^ E := by
    rw [Finset.sum_ite_eq' Finset.univ (∅ : Finset (Fin E)), if_pos (Finset.mem_univ _)]
  have e1 : ∑ u : Fin E, ∑ Z : Finset (Fin E), (if Z = {u} then 2 ^ (E - 1) else 0) =
      E * 2 ^ (E - 1) := by
    have e2 : ∀ u : Fin E, ∑ Z : Finset (Fin E), (if Z = {u} then 2 ^ (E - 1) else 0) =
        2 ^ (E - 1) := by
      intro u
      rw [Finset.sum_ite_eq' Finset.univ ({u} : Finset (Fin E)), if_pos (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl (fun u _ => e2 u), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [e0, e1] at a
  exact a

/-- The closed form, for every number of units. -/
theorem gen {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ℕ} (U : Fin E → Finset ι)
    (h0 : ∑ i, 2 ^ (E - dAll U i) ≤ 2 ^ (E + 2))
    (hZ : ∀ Z : Finset (Fin E), Z.Nonempty → 2 ≤ (inAll U Z).card →
      ((∃ u, U u = inAll U Z) →
        ∑ i ∈ inAll U Z, 2 ^ (E - dOut U (inAll U Z) i) ≤ 2 ^ (E + 1)) ∧
      ((¬ ∃ u, U u = inAll U Z) →
        ∑ i ∈ inAll U Z, 2 ^ (E - dOut U (inAll U Z) i) ≤ 2 ^ E)) :
    2 * 2 ^ E * Fintype.card ι ≤ (E + 6) * 2 ^ E + 2 * 3 ^ E := by
  obtain ⟨h1, h2⟩ := units_hyp U hZ
  have a := units_le U h0 h1 h2
  have b := sum_by_size E
  have c : 2 * (E * 2 ^ (E - 1)) = E * 2 ^ E := by
    rcases E with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      ring
  have e1 : (E + 4) * 2 ^ E = E * 2 ^ E + 4 * 2 ^ E := by ring
  have e2 : (E + 6) * 2 ^ E = E * 2 ^ E + 6 * 2 ^ E := by ring
  have e3 : 2 * 2 ^ E * Fintype.card ι = 2 * (2 ^ E * Fintype.card ι) := by ring
  rw [e3, e2, ← b]
  rw [e1] at a
  omega



theorem dAll_nn {ι : Type} [DecidableEq ι] {e : ℕ} (U : Fin e → Finset ι) (i : ι) :
    dAll U i = ∑ u, nn (i ∈ U u) := by
  unfold dAll
  exact card_nn _ _

theorem dOut_nn {ι : Type} [DecidableEq ι] {e : ℕ} (U : Fin e → Finset ι) (A : Finset ι) (i : ι) :
    dOut U A i = ∑ u, nn (i ∈ U u ∧ ¬ A ⊆ U u) := by
  unfold dOut
  exact card_nn _ _

theorem mem_inAll {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℕ} (U : Fin e → Finset ι)
    (Z : Finset (Fin e)) (i : ι) : i ∈ inAll U Z ↔ ∀ u ∈ Z, i ∈ U u := by
  unfold inAll
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

theorem arith_four : Arith 4 9 := by
  classical
  intro ι _ U h0 hZ
  refine units4 U ?_ ?_
  · simpa only [dAll_nn] using h0
  · intro Z hZ0 hA
    have := hZ Z hZ0 (inAll U Z) (mem_inAll U Z) hA
    simpa only [dOut_nn] using this

theorem cnt_all : ∀ e, Cnt e := by
  classical
  intro e ι _ U h0 hZ
  refine gen U ?_ ?_
  · simpa only [dAll_nn] using h0
  · intro Z hZ0 hA
    have := hZ Z hZ0 (inAll U Z) (mem_inAll U Z) hA
    simpa only [dOut_nn] using this


theorem crown8 (A3 : Arith 3 7) (A4 : Arith 4 9) :
    ∀ n s : ℕ, 8 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s →
      3 * n + 3 ≤ s ∧ (10 ≤ n → 3 * n + 4 ≤ s) := by
  intro n s hn hr
  obtain ⟨C, hC, hs, h2, h1⟩ := L_meta_18508 n s (by omega) hr
  obtain ⟨h3, h4⟩ := main8 A3 A4 n hn C hC h2 h1
  refine ⟨by omega, fun h10 => ?_⟩
  have := h4 h10
  omega

/-- (a) `3n + e` gates as soon as `n > 3 + e / 2 + (3 / 2) ^ e`. -/
theorem crown_general (hC : ∀ e, Cnt e) : ∀ e n s : ℕ,
    (e + 6) * 2 ^ e + 2 * 3 ^ e < 2 * 2 ^ e * n →
      PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → 3 * n + e ≤ s := by
  intro e n s hp hr
  have h4 := prem_three hp
  obtain ⟨C, hCm, hs, h2, h1⟩ := L_meta_18508 n s (by omega) hr
  have := main_general hC e n hp C hCm h2 h1
  omega

/-- (b) past every `3n + c`. -/
theorem crown_every (hC : ∀ e, Cnt e) : ∀ c : ℕ, ∃ N : ℕ, ∀ n s : ℕ, N ≤ n →
      PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → 3 * n + c ≤ s := by
  intro c
  refine ⟨(c + 6) + 2 * 3 ^ c, fun n s hn hr => crown_general hC c n s ?_ hr⟩
  have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have h2 : (2 * 2 ^ c) * ((c + 6) + 2 * 3 ^ c) ≤ (2 * 2 ^ c) * n := Nat.mul_le_mul_left _ hn
  have h3 : 1 ≤ 3 ^ c := Nat.one_le_pow _ _ (by norm_num)
  refine lt_of_lt_of_le ?_ h2
  generalize 2 ^ c = a at *
  generalize 3 ^ c = b at *
  nlinarith [Nat.mul_le_mul h1 h3, Nat.zero_le (c * a)]

theorem final_8 : ∀ n s : ℕ, 8 ≤ n →
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → 3 * n + 3 ≤ s :=
  fun n s hn hr => (crown8 (arith_three (cnt_all 3)) arith_four n s hn hr).1

theorem final_10 : ∀ n s : ℕ, 10 ≤ n →
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → 3 * n + 4 ≤ s :=
  fun n s hn hr => (crown8 (arith_three (cnt_all 3)) arith_four n s (by omega) hr).2 hn

theorem final_a : ∀ e n s : ℕ, (e + 6) * 2 ^ e + 2 * 3 ^ e < 2 * 2 ^ e * n →
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → 3 * n + e ≤ s :=
  crown_general cnt_all

theorem final_b : ∀ c : ℕ, ∃ N : ℕ, ∀ n s : ℕ, N ≤ n →
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s → 3 * n + c ≤ s :=
  crown_every cnt_all

/-- The crown bound from the bound on the discounted program. -/
theorem crown_of_main7
    (main7 : ∀ n : ℕ, 7 ≤ n → ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C →
      (∀ x : Fin n → Bool, (List.ofFn x).count true = 2 → C.eval (List.ofFn x) = true) →
      (∀ x : Fin n → Bool, (List.ofFn x).count true ≤ 1 → C.eval (List.ofFn x) = false) →
      2 * n + 2 ≤ C.size) :
    ∀ n s : ℕ, 7 ≤ n → PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s →
      3 * n + 2 ≤ s := by
  intro n s hn hr
  obtain ⟨C, hC, hs, h2, h1⟩ := L_meta_18508 n s (by omega) hr
  have h := main7 n hn C hC h2 h1
  omega

theorem crown_sqrt : ∀ n s : ℕ, 7 ≤ n →
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u ≠ v)) s →
      3 * n + Nat.sqrt (2 * n) ≤ s + 2 := by
  intro n s hn hr
  have hm := Nat.sqrt_le (2 * n)
  generalize Nat.sqrt (2 * n) = m at hm ⊢
  by_cases h7 : 7 ≤ m
  · obtain ⟨e, rfl⟩ : ∃ e, m = e + 2 := ⟨m - 2, by omega⟩
    have hexp : (e + 2) * (e + 2) = e * e + 4 * e + 4 := by ring
    rw [hexp] at hm
    have := crown_quad e n s (by omega) hr
    omega
  · by_cases h10 : 10 ≤ n
    · have := final_10 n s h10 hr
      omega
    · by_cases h8 : 8 ≤ n
      · have := final_8 n s h8 hr
        have h4 : m ≤ 4 := by
          by_contra h5
          have : 5 * 5 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
          omega
        omega
      · have h3 : m ≤ 3 := by
          by_contra h4
          have : 4 * 4 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
          omega
        have := final_a 1 n s (by omega) hr
        omega

end T2

end PEqualNP.Outside.L_meta_94317

theorem PEqualNP.Outside.L_meta_94317 : forall n s : Nat, 7 <= n ->
    PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (u != v)) s -> 3 * n + Nat.sqrt (2 * n) <= s + 2 := by
  intro n s h hr
  have hf : (fun u v : Fin n => decide (u != v)) = (fun u v : Fin n => decide (u ≠ v)) := by
    funext u v
    by_cases huv : u = v <;> simp [huv]
  rw [hf] at hr
  exact PEqualNP.Outside.L_meta_94317.T2.crown_sqrt n s h hr
