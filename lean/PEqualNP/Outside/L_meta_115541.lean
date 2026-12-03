import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115541_aux.Abstract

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

end PEqualNP.Outside.L_meta_115541_aux.Abstract

namespace PEqualNP.Outside.L_meta_115541_aux.FourLibrary

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

theorem build_mono {ops : α → α → Finset α} {goal : α} {k : ℕ} {s t : Finset α}
    (hsub : s ⊆ t) (h : build ops goal k s) : build ops goal k t := by
  induction k generalizing s t with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih hsub skip)
    · exact Or.inr ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih (Finset.insert_subset_insert z hsub) tail⟩

def liveChain (ops : α → α → Finset α) (goal : α) : List (α × α × α) → Finset α → Prop
  | [], s => s = {goal}
  | (a, b, z) :: gs, s =>
    a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ z ∈ ops a b ∧ z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ liveChain ops goal gs (insert z rest)

theorem compress_chain {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ ∃ s ⊆ available, liveChain ops goal gs s := by
  induction k generalizing available with
  | zero =>
    exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨gs, hlen, s, hs, hrun⟩ := ih skip
      exact ⟨gs, Nat.le_succ_of_le hlen, s, hs, hrun⟩
    · obtain ⟨gs, hlen, t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨gs, Nat.le_succ_of_le hlen, t, sub, hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨(a, b, z) :: gs, Nat.succ_le_succ hlen, s, hs,
          by simp [s], by simp [s], hab, hz, fun h => hzout (hs h), rest, rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem chain_to_build {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : build ops goal gs.length s := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [build, h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, _, rest, hs, tail⟩
    refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ (ih tail)⟩
    intro u hu
    rw [hs]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

theorem chain_card {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : s.card ≤ gs.length + 1 := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨_, _, _, _, hout, rest, rfl, tail⟩
    have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
    have htail := ih tail
    rw [Finset.card_insert_of_notMem hzrest] at htail
    have h₁ := Finset.card_insert_le a (insert b rest)
    have h₂ := Finset.card_insert_le b rest
    simp only [List.length_cons]
    omega

theorem chain_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {gs : List (α × α × α)} {s : Finset α} (h : liveChain ops goal gs s) : ∃ w ∈ s, D w := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, _, hz, _, rest, rfl, tail⟩
    obtain ⟨w, hw, hD⟩ := ih tail
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hops a b w hz hD with h | h
      · exact ⟨a, ha, h⟩
      · exact ⟨b, hb, h⟩
    · exact ⟨w, by simp [hw], hD⟩

theorem swap_two {ops : α → α → Finset α} {goal : α}
    {g₁ g₂ : α × α × α} {gs : List (α × α × α)} {s₀ : Finset α}
    (h : liveChain ops goal (g₁ :: g₂ :: gs) s₀)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (g₂ :: g₁ :: gs) s₀ ∨ build ops goal (gs.length + 1) s₀ := by
  rcases g₁ with ⟨a₁, b₁, z₁⟩
  rcases g₂ with ⟨a₂, b₂, z₂⟩
  rcases h with ⟨ha₁, hb₁, hab₁, hz₁, hout₁, rest₁, hs₀,
                 ha₂, hb₂, hab₂, hz₂, hout₂, rest₂, hs₁, tail⟩
  dsimp only at h1 h2
  have hz₁_r₂ : z₁ ∈ rest₂ := by
    have hm : z₁ ∈ insert a₂ (insert b₂ rest₂) := hs₁ ▸ Finset.mem_insert_self z₁ rest₁
    rcases Finset.mem_insert.mp hm with h | hm
    · exact absurd h.symm h1
    · rcases Finset.mem_insert.mp hm with h | hm
      · exact absurd h.symm h2
      · exact hm
  let core := rest₂.erase z₁
  have hcore_eq : insert z₁ core = rest₂ := Finset.insert_erase hz₁_r₂
  have hz₁_core : z₁ ∉ core := Finset.notMem_erase z₁ rest₂
  have hz₁_r₁ : z₁ ∉ rest₁ := fun hm => hout₁ (hs₀ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hr₁ : rest₁ = insert a₂ (insert b₂ core) := by
    ext u
    by_cases hu : u = z₁
    · subst hu
      simp [hz₁_r₁, h1.symm, h2.symm, hz₁_core]
    · have hmem : u ∈ insert z₁ rest₁ ↔ u ∈ insert a₂ (insert b₂ (insert z₁ core)) := by
        rw [hcore_eq, hs₁]
      simp [hu] at hmem
      simpa using hmem
  by_cases hz₂_s₀ : z₂ ∈ s₀
  · right
    refine Or.inr ⟨a₁, ha₁, b₁, hb₁, hab₁, z₁, hz₁, build_mono ?_ (chain_to_build tail)⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_of_mem hz₂_s₀
    · rw [← hcore_eq] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u s₀
      · rw [hs₀, hr₁]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))))
  · left
    have hs₀' : s₀ = insert a₂ (insert b₂ (insert a₁ (insert b₁ core))) := by
      rw [hs₀, hr₁]
      ext u; simp [or_left_comm]
    have ha₂_s₀ : a₂ ∈ s₀ := by rw [hs₀']; simp
    have hb₂_s₀ : b₂ ∈ s₀ := by rw [hs₀']; simp
    have hz₁_ne_z₂ : z₁ ≠ z₂ := fun heq => hout₂ (heq ▸ Finset.mem_insert_self z₁ rest₁)
    have hs₁' : insert z₂ (insert a₁ (insert b₁ core)) = insert a₁ (insert b₁ (insert z₂ core)) := by
      ext u; simp [or_left_comm]
    have hz₁_out' : z₁ ∉ insert z₂ (insert a₁ (insert b₁ core)) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | hm
      · exact hz₁_ne_z₂ h
      · exact hout₁ (hs₀' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    refine ⟨ha₂_s₀, hb₂_s₀, hab₂, hz₂, hz₂_s₀, insert a₁ (insert b₁ core), hs₀',
            by rw [hs₁']; simp, by rw [hs₁']; simp, hab₁, hz₁, hz₁_out', insert z₂ core, hs₁', ?_⟩
    have hs₂' : insert z₁ (insert z₂ core) = insert z₂ rest₂ := by
      rw [← hcore_eq, Finset.insert_comm]
    simpa only [hs₂'] using tail

def chainOrd (key : α → ℕ) : ℕ → List (α × α × α) → Prop
  | _, [] => True
  | last, (a, b, z) :: gs =>
    (key a = last ∨ key b = last ∨ last ≤ key z) ∧ chainOrd key (key z) gs

def invCount (key : α → ℕ) : List (α × α × α) → ℕ
  | [] => 0
  | g :: gs => (gs.filter (fun h => decide (key h.2.2 < key g.2.2))).length + invCount key gs

theorem invCount_swap_lt (key : α → ℕ) (pre suf : List (α × α × α)) (g₁ g₂ : α × α × α)
    (hlt : key g₂.2.2 < key g₁.2.2) :
    invCount key (pre ++ g₂ :: g₁ :: suf) < invCount key (pre ++ g₁ :: g₂ :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, invCount, List.filter_cons]
    have h1 : decide (key g₂.2.2 < key g₁.2.2) = true := decide_eq_true hlt
    have h2 : decide (key g₁.2.2 < key g₂.2.2) = false := decide_eq_false (by omega)
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
    omega
  | cons x xs ih =>
    simp only [List.cons_append, invCount]
    have hperm : (xs ++ g₂ :: g₁ :: suf).Perm (xs ++ g₁ :: g₂ :: suf) :=
      List.Perm.append_left xs (List.Perm.swap g₁ g₂ suf)
    have hlen : ((xs ++ g₂ :: g₁ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length =
                ((xs ++ g₁ :: g₂ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length :=
      (hperm.filter _).length_eq
    omega

theorem swap_in_chain {ops : α → α → Finset α} {goal : α}
    (pre : List (α × α × α)) (g₁ g₂ : α × α × α) (suf : List (α × α × α)) {s : Finset α}
    (h : liveChain ops goal (pre ++ g₁ :: g₂ :: suf) s)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (pre ++ g₂ :: g₁ :: suf) s ∨ build ops goal (pre.length + suf.length + 1) s := by
  induction pre generalizing s with
  | nil =>
    simpa using swap_two h h1 h2
  | cons g pre ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, hout, rest, hs, tail⟩
    rcases ih tail with hswap | hshort
    · exact Or.inl ⟨ha, hb, hab, hz, hout, rest, hs, hswap⟩
    · right
      have hlen : ((a, b, z) :: pre).length + suf.length + 1 = (pre.length + suf.length + 1) + 1 := by
        simp; omega
      rw [hlen]
      refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ hshort⟩
      intro u hu
      rw [hs]
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

omit [DecidableEq α] in
theorem find_violation (key : α → ℕ) (last : ℕ) (gs : List (α × α × α))
    (hstart : ∀ g gs', gs = g :: gs' → key g.1 = last ∨ key g.2.1 = last ∨ last ≤ key g.2.2) :
    chainOrd key last gs ∨
    ∃ pre g₁ g₂ suf, gs = pre ++ g₁ :: g₂ :: suf ∧
      key g₂.1 ≠ key g₁.2.2 ∧ key g₂.2.1 ≠ key g₁.2.2 ∧ key g₂.2.2 < key g₁.2.2 := by
  induction gs generalizing last with
  | nil => exact Or.inl trivial
  | cons g₁ rest ih =>
    have hg₁ := hstart g₁ rest rfl
    cases rest with
    | nil => exact Or.inl ⟨hg₁, trivial⟩
    | cons g₂ suf =>
      by_cases hok : key g₂.1 = key g₁.2.2 ∨ key g₂.2.1 = key g₁.2.2 ∨ key g₁.2.2 ≤ key g₂.2.2
      · rcases ih (key g₁.2.2) (fun g gs' heq => by cases heq; exact hok) with hord | ⟨pre, a, b, s', heq, h1, h2, hlt⟩
        · exact Or.inl ⟨hg₁, hord⟩
        · exact Or.inr ⟨g₁ :: pre, a, b, s', by simp [heq], h1, h2, hlt⟩
      · push_neg at hok
        exact Or.inr ⟨[], g₁, g₂, suf, rfl, hok.1, hok.2.1, hok.2.2⟩

theorem normalize_aux {ops : α → α → Finset α} {goal : α} (key : α → ℕ) (av : Finset α) :
    ∀ (m inv : ℕ) (gs : List (α × α × α)) (s : Finset α),
      gs.length ≤ m → invCount key gs ≤ inv → s ⊆ av → liveChain ops goal gs s →
      ∃ gs' : List (α × α × α), gs'.length ≤ m ∧ chainOrd key 0 gs' ∧
        ∃ s' ⊆ av, liveChain ops goal gs' s' := by
  intro m
  induction m with
  | zero =>
    intro inv gs s hlen _ hsub hrun
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨[], Nat.le_refl 0, trivial, s, hsub, hrun⟩
  | succ m ihm =>
    intro inv
    induction inv with
    | zero =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · exfalso
        have hpos : 0 < invCount key (pre ++ g₁ :: g₂ :: suf) :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (invCount_swap_lt key pre suf g₁ g₂ hlt)
        omega
    | succ inv ihi =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · have hne1 : g₂.1 ≠ g₁.2.2 := fun heq => h1 (congrArg key heq)
        have hne2 : g₂.2.1 ≠ g₁.2.2 := fun heq => h2 (congrArg key heq)
        rcases swap_in_chain pre g₁ g₂ suf hrun hne1 hne2 with hswap | hshort
        · have hlt' := invCount_swap_lt key pre suf g₁ g₂ hlt
          have hlen' : (pre ++ g₂ :: g₁ :: suf).length ≤ m + 1 := by
            simp only [List.length_append, List.length_cons] at hlen ⊢; omega
          exact ihi (pre ++ g₂ :: g₁ :: suf) s hlen' (by omega) hsub hswap
        · have hbm : build ops goal m av := by
            have hle : pre.length + suf.length + 1 ≤ m := by
              simp only [List.length_append, List.length_cons] at hlen; omega
            have hb1 : build ops goal (pre.length + suf.length + 1) av := build_mono hsub hshort
            clear hshort hsub hrun hlen ihm ihi hinv h1 h2 hlt hne1 hne2
            induction hle with
            | refl => exact hb1
            | step _ ih => exact Or.inl ih
          obtain ⟨gs', hlen', s', hsub', hrun'⟩ := compress_chain hbm
          obtain ⟨gs'', hlen'', hord'', s'', hsub'', hrun''⟩ :=
            ihm (invCount key gs') gs' s' hlen' (Nat.le_refl _) hsub' hrun'
          exact ⟨gs'', Nat.le_succ_of_le hlen'', hord'', s'', hsub'', hrun''⟩

theorem normalize_build {ops : α → α → Finset α} {goal : α} (key : α → ℕ)
    {k : ℕ} {av : Finset α} (h : build ops goal k av) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ chainOrd key 0 gs ∧
      ∃ s ⊆ av, liveChain ops goal gs s := by
  obtain ⟨gs, hlen, s, hsub, hrun⟩ := compress_chain h
  exact normalize_aux key av k (invCount key gs) gs s hlen (Nat.le_refl _) hsub hrun

theorem chain_score {ops : α → α → Finset α} {goal : α} (val : α → Nat)
    (sub : ∀ a b, ∀ z ∈ ops a b, val z ≤ val a + val b)
    {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) (hc : s.card = gs.length + 1) :
    val goal ≤ s.sum val := by
  induction gs generalizing s with
  | nil =>
    change s = {goal} at h
    simp [h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨_, _, _, hgate, hout, rest, rfl, tail⟩
    have hz : z ∉ rest := fun hm => hout (by simp [hm])
    have hnext := chain_card tail
    rw [Finset.card_insert_of_notMem hz] at hnext
    simp only [List.length_cons] at hc
    have ha₀ := Finset.card_insert_le a (insert b rest)
    have hb₀ := Finset.card_insert_le b rest
    have ha : a ∉ insert b rest := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hc
      omega
    have hb : b ∉ rest := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at ha₀
      rw [Finset.insert_eq_of_mem hm] at hc
      omega
    have ih' := ih tail (by rw [Finset.card_insert_of_notMem hz]; omega)
    rw [Finset.sum_insert hz] at ih'
    rw [Finset.sum_insert ha, Finset.sum_insert hb]
    have hz' := sub a b z hgate
    omega

theorem sum_list_score (val : α → Nat) {ws : List α} (hn : ws.Nodup) :
    ws.toFinset.sum val = (ws.map val).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨hw, hws⟩ := List.nodup_cons.mp hn
    simp [Finset.sum_insert, hw, ih hws]

end Live

abbrev W := BitVec 128

def ops (x y : W) : List W := [x &&& y, x ||| y].filter (fun z => z != 0 && z != BitVec.allOnes 128)

def sep (x : W) : BitVec 64 := ((x >>> 64) &&& ~~~x).setWidth 64

def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294]

def inputs : List W := rawInputs

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (64 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (64 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 64, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 64) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 128 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {gs : List (W × W × W)} {ws : List W} (h : liveChain basicOps goal gs ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := chain_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 128 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 128) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 128, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 128 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · by_cases h0 : x &&& y = 0
      · exact .inl h0
      · by_cases h1 : x &&& y = BitVec.allOnes 128
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by
            simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons,
              List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
            exact ⟨by simp, h0, h1⟩⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · by_cases h0 : x ||| y = 0
      · exact .inl h0
      · by_cases h1 : x ||| y = BitVec.allOnes 128
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by
            simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons,
              List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
            exact ⟨by simp, h0, h1⟩⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 128) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def dispatch (extra last : ℕ) (next : ℕ → ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    if w == a || w == b || r.elem w || (a.toNat != last && b.toNat != last && w.toNat < last) then false
    else
      let v := sep w ||| base
      let wn := w.toNat
      ((v == -1) && next extra wn (w :: r)) ||
      ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) wn (w :: a :: r)) ||
                         ((v ||| sep b == -1) && next (extra - 1) wn (w :: b :: r)))) ||
      ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) wn (w :: a :: b :: r))

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

abbrev ScorePoints := Nat × Nat × Nat × Nat × Nat × Nat

def wireScore (q : ScorePoints) (w : W) : Nat :=
  let x := w.toNat
  value6 (x.testBit q.1) (x.testBit q.2.1) (x.testBit q.2.2.1)
    (x.testBit q.2.2.2.1) (x.testBit q.2.2.2.2.1) (x.testBit q.2.2.2.2.2)

theorem score_ops (q : ScorePoints) (a b : W) (z : W) (hz : z ∈ basicOps a b) :
    wireScore q z ≤ wireScore q a + wireScore q b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz.1 with rfl | rfl
  · simpa only [wireScore, BitVec.toNat_and, Nat.testBit_and] using value6_and
      (a.toNat.testBit q.1) (a.toNat.testBit q.2.1) (a.toNat.testBit q.2.2.1)
      (a.toNat.testBit q.2.2.2.1) (a.toNat.testBit q.2.2.2.2.1) (a.toNat.testBit q.2.2.2.2.2)
      (b.toNat.testBit q.1) (b.toNat.testBit q.2.1) (b.toNat.testBit q.2.2.1)
      (b.toNat.testBit q.2.2.2.1) (b.toNat.testBit q.2.2.2.2.1) (b.toNat.testBit q.2.2.2.2.2)
  · simpa only [wireScore, BitVec.toNat_or, Nat.testBit_or] using value6_or
      (a.toNat.testBit q.1) (a.toNat.testBit q.2.1) (a.toNat.testBit q.2.2.1)
      (a.toNat.testBit q.2.2.2.1) (a.toNat.testBit q.2.2.2.2.1) (a.toNat.testBit q.2.2.2.2.2)
      (b.toNat.testBit q.1) (b.toNat.testBit q.2.1) (b.toNat.testBit q.2.2.1)
      (b.toNat.testBit q.2.2.2.1) (b.toNat.testBit q.2.2.2.2.1) (b.toNat.testBit q.2.2.2.2.2)

def enoughScore (q : ScorePoints) : List W → Nat → Bool
  | [], need => need == 0
  | w :: ws, need =>
    let v := wireScore q w
    if need ≤ v then true else enoughScore q ws (need - v)

theorem enoughScore_of_sum (q : ScorePoints) (ws : List W) (need : Nat)
    (h : need ≤ (ws.map (wireScore q)).sum) : enoughScore q ws need = true := by
  induction ws generalizing need with
  | nil => simp at h; simp [enoughScore, h]
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons] at h
    dsimp only [enoughScore]
    split
    · rfl
    · apply ih; omega

def scorePool : List ScorePoints :=
  [⟨64, 69, 114, 3, 0, 1⟩,
   ⟨79, 89, 94, 2, 0, 1⟩,
   ⟨104, 84, 99, 1, 2, 3⟩,
   ⟨74, 64, 89, 1, 0, 2⟩,
   ⟨114, 64, 109, 0, 1, 3⟩,
   ⟨89, 74, 79, 0, 1, 2⟩]

theorem pool_score : ∀ q ∈ scorePool, wireScore q goal = 3 := by
  intro q hq
  simp only [scorePool, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def scoreGuard (extra : Nat) (ws : List W) : Bool :=
  extra != 0 || scorePool.all (fun q => enoughScore q ws 3)

theorem scoreGuard_ok {n extra : Nat} {ws : List W} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ n) (room : extra + ws.length = n + 1)
    (h : liveChain basicOps goal gs ws.toFinset) : scoreGuard extra ws = true := by
  by_cases he : extra = 0
  · subst extra
    simp only [scoreGuard, ne_eq, bne_self_eq_false, Bool.false_or, List.all_eq_true]
    intro q hq
    apply enoughScore_of_sum
    have hcard := chain_card h
    rw [List.toFinset_card_of_nodup hn] at hcard
    have exactCard : ws.toFinset.card = gs.length + 1 := by
      rw [List.toFinset_card_of_nodup hn]
      omega
    have hsum := chain_score (wireScore q) (score_ops q) h exactCard
    rw [sum_list_score _ hn, pool_score q hq] at hsum
    exact hsum
  · simp [scoreGuard, he]

def optimized : ℕ → ℕ → ℕ → List W → Bool
  | 0, _, _, ws => ws == [goal]
  | 1, _, _, [a] => a == goal
  | 1, _, _, [a, b] => (a &&& b == goal) || (a ||| b == goal)
  | 1, _, _, _ => false
  | 2, _, _, [a] => a == goal
  | 2, _, _, [a, b] => a == goal || b == goal || (a &&& b == goal) || (a ||| b == goal)
  | 2, _, _, [a, b, c] =>
    (a &&& b &&& c == goal) || (a ||| b ||| c == goal) ||
    ((a &&& b) ||| c == goal) || ((a ||| b) &&& c == goal) ||
    ((a &&& c) ||| b == goal) || ((a ||| c) &&& b == goal) ||
    ((b &&& c) ||| a == goal) || ((b ||| c) &&& a == goal)
  | 2, _, _, _ => false
  | k + 3, extra, last, ws => scoreGuard extra ws && (ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra last (optimized (k + 2)) a b r))

theorem dispatch_complete {k extra last : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hna : z ≠ a) (hnb : z ≠ b) (hnr : z ∉ r)
    (hord : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat)
    (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) z.toNat (z :: kept) = true) :
    dispatch extra last next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  have hordb : (a.toNat != last && b.toNat != last && decide (z.toNat < last)) = false := by
    rcases hord with h | h | h
    · simp [h]
    · simp [h]
    · have : ¬ (z.toNat < last) := by omega
      simp [this]
  have hcond : (z == a || z == b || r.elem z || (a.toNat != last && b.toNat != last && decide (z.toNat < last))) = false := by
    simp [hna, hnb, hnr, hordb]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem chain_one_pair {a b : W} {gs : List (W × W × W)}
    (h : liveChain basicOps goal gs {a, b}) (hab : a ≠ b) (hlen : gs.length ≤ 1) :
    goal ∈ basicOps a b := by
  cases gs with
  | nil =>
    change ({a, b} : Finset W) = {goal} at h
    have hc := congrArg Finset.card h
    rw [Finset.card_pair hab, Finset.card_singleton] at hc
    omega
  | cons g gs' =>
    cases gs' with
    | cons => simp at hlen
    | nil =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      change insert z rest = {goal} at tail
      have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hzg ▸ hz
      · rw [ops_swap]; exact hzg ▸ hz

theorem optimized_one {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 1) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 1 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := by
        have hm : a ∈ ({goal} : Finset W) := h ▸ Finset.mem_singleton_self a
        exact Finset.mem_singleton.mp hm
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    have hzg := chain_one_pair h hab hlen
    simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hzg
    simp only [optimized, Bool.or_eq_true, beq_iff_eq]
    exact hzg.1.imp Eq.symm Eq.symm
  | _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega

theorem abs_ops {a b z : W} (hz : z ∈ basicOps a b) (w : W) (hw : w ∈ basicOps z a ∨ w ∈ basicOps z b) :
    w = a ∨ w = b ∨ w = (a &&& b) ∨ w = (a ||| b) := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz hw
  rcases hz.1 with rfl | rfl <;> rcases hw with (⟨rfl | rfl, _⟩) | (⟨rfl | rfl, _⟩)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)

theorem optimized_two {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 2) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 2 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self a)
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    cases gs with
    | nil =>
      change ({a, b} : Finset W) = {goal} at h
      have hcard := congrArg Finset.card h
      rw [Finset.card_pair hab, Finset.card_singleton] at hcard
      omega
    | cons g gs' =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      have hz_ab : z ∈ basicOps a b := by
        rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz
        · rw [ops_swap]; exact hz
      cases gs' with
      | nil =>
        change insert z rest = {goal} at tail
        have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
        have hmem : goal ∈ basicOps a b := hzg ▸ hz_ab
        simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [optimized, Bool.or_eq_true, beq_iff_eq]
        rcases hmem.1 with h1 | h2
        · left; right; exact h1.symm
        · right; exact h2.symm
      | cons g2 gs'' =>
        cases gs'' with
        | cons => simp at hlen
        | nil =>
          have hsub : rest ⊆ {a, b} := by
            intro u hu; rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
          have hcard2 := chain_card tail
          have hzrest : z ∉ rest := fun hm => hout (hsub hm)
          rw [Finset.card_insert_of_notMem hzrest] at hcard2
          simp only [List.length_singleton] at hcard2
          have hrest1 : rest.card = 1 := by
            by_cases he : rest = ∅
            · subst he
              rcases g2 with ⟨u, v, _⟩
              rcases tail with ⟨hu, hv, huv, _⟩
              simp at hu hv
              exact absurd (hu.trans hv.symm) huv
            · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
          rw [hw] at tail hsub
          have hw_ab : w = a ∨ w = b := by
            have := hsub (Finset.mem_singleton_self w); simpa using this
          have hzw : z ≠ w := fun heq => hout (heq ▸ hsub (Finset.mem_singleton_self w))
          have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
          have hres := abs_ops hz_ab goal (hw_ab.elim (fun h => .inl (h ▸ hzg)) (fun h => .inr (h ▸ hzg)))
          simp only [optimized, Bool.or_eq_true, beq_iff_eq]
          rcases hres with h1 | h2 | h3 | h4
          · left; left; left; exact h1.symm
          · left; left; right; exact h2.symm
          · left; right; exact h3.symm
          · right; exact h4.symm
  | [a, b, c], hn, _, h =>
    have hnd1 := List.nodup_cons.mp hn
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab : a ≠ b := fun heq => hnd1.1 (by simp [heq])
    have hac : a ≠ c := fun heq => hnd1.1 (by simp [heq])
    have hbc : b ≠ c := fun heq => hnd2.1 (by simp [heq])
    have hlen2 : gs.length = 2 := by
      have hc' := chain_card h
      rw [List.toFinset_card_of_nodup hn] at hc'
      simp at hc'; omega
    match gs, hlen2, h with
    | [(x, y, z), g2], _, h =>
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hcard2 := chain_card tail
      have hzrest : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hzrest] at hcard2
      simp only [List.length_singleton] at hcard2
      have hset3 : ([a, b, c] : List W).toFinset = {a, b, c} := by simp
      rw [hset3] at hs hx hy hout
      have hcard3 : ({a, b, c} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      have hrest1 : rest.card = 1 := by
        have h1 := Finset.card_insert_le x (insert y rest)
        have h2 := Finset.card_insert_le y rest
        rw [← hs, hcard3] at h1
        omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
      rw [hw] at hs tail
      have hzw : z ≠ w := fun heq => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸ Finset.mem_singleton_self w)))
      have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
      have htri : (z ∈ basicOps a b ∧ w = c) ∨ (z ∈ basicOps a c ∧ w = b) ∨ (z ∈ basicOps b c ∧ w = a) := by
        have hwx : w ≠ x := by
          intro heq; subst heq
          have : (insert w (insert y ({w} : Finset W))).card ≤ 2 := by
            rw [Finset.insert_comm, show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le y {w}
          rw [← hs, hcard3] at this; omega
        have hwy : w ≠ y := by
          intro heq; subst heq
          have : (insert x (insert w ({w} : Finset W))).card ≤ 2 := by
            rw [show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le x {w}
          rw [← hs, hcard3] at this; omega
        have hwm : w ∈ ({a, b, c} : Finset W) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hwm
        rcases hwm with rfl | rfl | rfl
        · rcases hx with rfl | rfl | rfl
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact absurd rfl hxy
            · exact .inr (.inr ⟨hz, rfl⟩)
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact .inr (.inr ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact absurd rfl hwy
            · exact .inr (.inl ⟨hz, rfl⟩)
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact .inr (.inl ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hwy
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact .inl ⟨hz, rfl⟩
            · exact absurd rfl hwy
          · rcases hy with rfl | rfl | rfl
            · exact .inl ⟨ops_swap _ _ ▸ hz, rfl⟩
            · exact absurd rfl hxy
            · exact absurd rfl hwy
          · exact absurd rfl hwx
      simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at htri hzg
      simp only [optimized, Bool.or_eq_true, beq_iff_eq]
      rcases htri with ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ <;>
        (subst hz1; rcases hzg.1 with hzg | hzg)
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr hzg.symm)))))
      · exact .inl (.inl (.inl (.inl (.inr hzg.symm))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inr hzg.symm)))
      · exact .inl (.inl (.inr hzg.symm))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inr hzg.symm)
      · exact .inr hzg.symm
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
  | _ :: _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega

theorem optimized_complete (n : ℕ) (ws : List W) (extra last : ℕ) (gs : List (W × W × W))
    (hn : ws.Nodup) (hlen : gs.length ≤ n)
    (room : extra + ws.length = n + 1)
    (hord : chainOrd BitVec.toNat last gs)
    (h : liveChain basicOps goal gs ws.toFinset) :
    optimized n extra last ws = true := by
  induction n generalizing ws extra last gs with
  | zero =>
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    simp [optimized, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact optimized_one hn hlen h
    | succ m =>
      cases m with
      | zero => exact optimized_two hn hlen h
      | succ p =>
        have pass := scoreGuard_ok hn hlen room h
        cases gs with
        | nil =>
          simp only [optimized, pass, Bool.true_and]
          simp [singleton_list hn h]
        | cons g gs' =>
          rcases g with ⟨a, b, z⟩
          rcases h with ⟨ha, hb, hab, hz, hout, needed, hs, tail⟩
          rcases hord with ⟨hg_ord, hgs_ord⟩
          obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
          have go {a b : W} (perm : ws.Perm (a :: b :: r))
              (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b)
              (hord' : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat) :
              dispatch extra last (optimized (p + 2)) a b r = true := by
            obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
            have hzws : z ∉ a :: b :: r := fun hu => hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hu))
            have hna : z ≠ a := fun h => hzws (h ▸ List.mem_cons_self)
            have hnb : z ≠ b := fun h => hzws (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
            have hnr : z ∉ r := fun h => hzws (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
            have hznew : z ∉ kept := by
              intro hu
              apply hout
              rw [hset]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
            have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
            have hl : liveChain basicOps goal gs' (z :: kept).toFinset := by
              simpa [hfin] using tail
            have hlen' : gs'.length ≤ p + 2 := by simp at hlen; omega
            have hc := chain_card hl
            rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
            have len := perm.length_eq
            simp only [List.length_cons] at len
            apply dispatch_complete (k := p + 2) (extra := extra) (last := last) (optimized (p + 2))
              hop hna hnb hnr hord' hk (by omega) (by omega) (cuts_full hl)
            apply ih _ _ _ gs' hnd hlen' _ hgs_ord hl
            simp; omega
          simp only [optimized, pass, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
          right
          rcases hm with direct | swap
          · exact ⟨(a, b, r), direct, go hp hs hz hg_ord⟩
          · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
              (ops_swap a b ▸ hz) (by rcases hg_ord with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))⟩

def A : Fin 4 → Fin 4 → Bool := fun u v : Fin 4 => (14302 : ℕ).testBit (4 * u.val + v.val)

def posL : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1)]

def negL : List (Fin 4 × Fin 4) := [(0, 0), (1, 1), (2, 3), (3, 2), (3, 3)]

def samp (k : Fin 128) : Fin 4 × Fin 4 :=
  if k.val < 64 then negL.getD (k.val % 5) (0, 0) else posL.getD (((k.val - 64) / 5) % 11) (0, 0)

theorem input_rows : ∀ k : Fin 128,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 128, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 128) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem inputs_nodup : inputs.Nodup := by decide +kernel

def tab0 : List (ℕ × ℕ × List W) :=
  [(1, 0xff8000003fffffff318c6318c6318c63, [0xff8000003fffffff318c6318c6318c63, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab1 : List (ℕ × ℕ × List W) :=
  [(1, 0xff801fffc0007fff5294a5294a5294a5, [0xff801fffc0007fff5294a5294a5294a5, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab2 : List (ℕ × ℕ × List W) :=
  [(1, 0xffffe00000007fff9ce739ce739ce739, [0xffffe00000007fff9ce739ce739ce739, 0xff80000000007fff1084210842108421, 0x7fe000000000008c6318c6318c6318, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab3 : List (ℕ × ℕ × List W) :=
  [(1, 0x1084210842108421, [0x1084210842108421, 0xff80000000007fff1084210842108421, 0x3e007c00f80001084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab4 : List (ℕ × ℕ × List W) :=
  [(3, 0xff83e007c00fffff1084210842108421, [0xff83e007c00fffff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab5 : List (ℕ × ℕ × List W) :=
  [(2, 0xff83e007c00fffff1084210842108421, [0xff83e007c00fffff1084210842108421, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab6 : List (ℕ × ℕ × List W) :=
  [(2, 0xff83e007c00fffff1084210842108421, [0xff83e007c00fffff1084210842108421, 0x3e007c00f80001084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab7 : List (ℕ × ℕ × List W) :=
  [(1, 0xff83e007c00fffff1084210842108421, [0xff83e007c00fffff1084210842108421, 0xff80000000007fff1084210842108421, 0x3e007c00f80001084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab8 : List (ℕ × ℕ × List W) :=
  [(1, 0xf8000000000001f0000000000000000, [0xf8000000000001f0000000000000000, 0xff80000000007fff1084210842108421, 0xffc00f80000001f2108421084210842, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab9 : List (ℕ × ℕ × List W) :=
  [(1, 0xfffc00f800007fff318c6318c6318c63, [0xfffc00f800007fff318c6318c6318c63, 0xff80000000007fff1084210842108421, 0xffc00f80000001f2108421084210842, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab10 : List (ℕ × ℕ × List W) :=
  [(1, 0xf0000000000003e00000000000000000, [0xf0000000000003e00000000000000000, 0xff80000000007fff1084210842108421, 0xf0001f0001f003e08421084210842108, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab11 : List (ℕ × ℕ × List W) :=
  [(1, 0xff801f0001f07fff94a5294a5294a529, [0xff801f0001f07fff94a5294a5294a529, 0xff80000000007fff1084210842108421, 0xf0001f0001f003e08421084210842108, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab12 : List (ℕ × ℕ × List W) :=
  [(1, 0x7c000000000000000000, [0x7c000000000000000000, 0xff80000000007fff1084210842108421, 0x3e007c004a5294a5294a5294, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab13 : List (ℕ × ℕ × List W) :=
  [(1, 0xff8000003e007fff5ad6b5ad6b5ad6b5, [0xff8000003e007fff5ad6b5ad6b5ad6b5, 0xff80000000007fff1084210842108421, 0x3e007c004a5294a5294a5294, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab14 : List (ℕ × ℕ × List W) :=
  [(1, 0x1fffffff80006318c6318c6318c6, [0x1fffffff80006318c6318c6318c6, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0xff80000000007fff1084210842108421, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab15 : List (ℕ × ℕ × List W) :=
  [(1, 0x7fe0003fff8000ad6b5ad6b5ad6b5a, [0x7fe0003fff8000ad6b5ad6b5ad6b5a, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab16 : List (ℕ × ℕ × List W) :=
  [(1, 0xf80000000000000000000, [0xf80000000000000000000, 0x3fff80002108421084210842, 0x3e007c00f80001084210842108421, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab17 : List (ℕ × ℕ × List W) :=
  [(1, 0x3e007ffff8000318c6318c6318c63, [0x3e007ffff8000318c6318c6318c63, 0x3fff80002108421084210842, 0x3e007c00f80001084210842108421, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab18 : List (ℕ × ℕ × List W) :=
  [(1, 0x2108421084210842, [0x2108421084210842, 0x3fff80002108421084210842, 0xffc00f80000001f2108421084210842, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab19 : List (ℕ × ℕ × List W) :=
  [(3, 0xffc00f83fff801f2108421084210842, [0xffc00f83fff801f2108421084210842, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab20 : List (ℕ × ℕ × List W) :=
  [(2, 0xffc00f83fff801f2108421084210842, [0xffc00f83fff801f2108421084210842, 0x3fff80002108421084210842, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab21 : List (ℕ × ℕ × List W) :=
  [(2, 0xffc00f83fff801f2108421084210842, [0xffc00f83fff801f2108421084210842, 0xffc00f80000001f2108421084210842, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab22 : List (ℕ × ℕ × List W) :=
  [(1, 0xffc00f83fff801f2108421084210842, [0xffc00f83fff801f2108421084210842, 0x3fff80002108421084210842, 0xffc00f80000001f2108421084210842, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab23 : List (ℕ × ℕ × List W) :=
  [(1, 0x1f000000000000000000000, [0x1f000000000000000000000, 0x3fff80002108421084210842, 0xf0001f0001f003e08421084210842108, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab24 : List (ℕ × ℕ × List W) :=
  [(1, 0xf0001f003fff83e0a5294a5294a5294a, [0xf0001f003fff83e0a5294a5294a5294a, 0x3fff80002108421084210842, 0xf0001f0001f003e08421084210842108, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab25 : List (ℕ × ℕ × List W) :=
  [(1, 0x3e0000000000000000000000, [0x3e0000000000000000000000, 0x3fff80002108421084210842, 0x3e007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab26 : List (ℕ × ℕ × List W) :=
  [(1, 0x3ffffc006b5ad6b5ad6b5ad6, [0x3ffffc006b5ad6b5ad6b5ad6, 0x3fff80002108421084210842, 0x3e007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab27 : List (ℕ × ℕ × List W) :=
  [(2, 0x7fffffc0000000ce739ce739ce739c, [0x7fffffc0000000ce739ce739ce739c, 0x1fffc00000004210842108421084, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab28 : List (ℕ × ℕ × List W) :=
  [(1, 0x7fffffc0000000ce739ce739ce739c, [0x7fffffc0000000ce739ce739ce739c, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab29 : List (ℕ × ℕ × List W) :=
  [(1, 0x7c00000000000000000000000, [0x7c00000000000000000000000, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab30 : List (ℕ × ℕ × List W) :=
  [(1, 0x3ffffc00f80005294a5294a5294a5, [0x3ffffc00f80005294a5294a5294a5, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab31 : List (ℕ × ℕ × List W) :=
  [(1, 0xf8000000000000000000000000, [0xf8000000000000000000000000, 0x1fffc00000004210842108421084, 0xffc00f80000001f2108421084210842, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab32 : List (ℕ × ℕ × List W) :=
  [(1, 0xffc1fffc000001f6318c6318c6318c6, [0xffc1fffc000001f6318c6318c6318c6, 0x1fffc00000004210842108421084, 0xffc00f80000001f2108421084210842, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab33 : List (ℕ × ℕ × List W) :=
  [(1, 0x1f00000000000000000000000000, [0x1f00000000000000000000000000, 0x1fffc00000004210842108421084, 0xf0001f0001f003e08421084210842108, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab34 : List (ℕ × ℕ × List W) :=
  [(1, 0xf0001fffc1f003e0c6318c6318c6318c, [0xf0001fffc1f003e0c6318c6318c6318c, 0x1fffc00000004210842108421084, 0xf0001f0001f003e08421084210842108, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab35 : List (ℕ × ℕ × List W) :=
  [(1, 0x4210842108421084, [0x4210842108421084, 0x1fffc00000004210842108421084, 0x3e007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab36 : List (ℕ × ℕ × List W) :=
  [(3, 0x1ffffe007c004a5294a5294a5294, [0x1ffffe007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab37 : List (ℕ × ℕ × List W) :=
  [(2, 0x1ffffe007c004a5294a5294a5294, [0x1ffffe007c004a5294a5294a5294, 0x1fffc00000004210842108421084, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab38 : List (ℕ × ℕ × List W) :=
  [(2, 0x1ffffe007c004a5294a5294a5294, [0x1ffffe007c004a5294a5294a5294, 0x3e007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab39 : List (ℕ × ℕ × List W) :=
  [(1, 0x1ffffe007c004a5294a5294a5294, [0x1ffffe007c004a5294a5294a5294, 0x1fffc00000004210842108421084, 0x3e007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab40 : List (ℕ × ℕ × List W) :=
  [(1, 0x3e000000000000000000000000000, [0x3e000000000000000000000000000, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab41 : List (ℕ × ℕ × List W) :=
  [(1, 0x7fe007c00f80009ce739ce739ce739, [0x7fe007c00f80009ce739ce739ce739, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab42 : List (ℕ × ℕ × List W) :=
  [(1, 0x7c0000000000000000000000000000, [0x7c0000000000000000000000000000, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab43 : List (ℕ × ℕ × List W) :=
  [(1, 0xfffe0f80000001fad6b5ad6b5ad6b5a, [0xfffe0f80000001fad6b5ad6b5ad6b5a, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab44 : List (ℕ × ℕ × List W) :=
  [(1, 0x8421084210842108, [0x8421084210842108, 0x7fe000000000008c6318c6318c6318, 0xf0001f0001f003e08421084210842108, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab45 : List (ℕ × ℕ × List W) :=
  [(3, 0xf07fff0001f003e08c6318c6318c6318, [0xf07fff0001f003e08c6318c6318c6318, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab46 : List (ℕ × ℕ × List W) :=
  [(2, 0xf07fff0001f003e08c6318c6318c6318, [0xf07fff0001f003e08c6318c6318c6318, 0x7fe000000000008c6318c6318c6318, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab47 : List (ℕ × ℕ × List W) :=
  [(2, 0xf07fff0001f003e08c6318c6318c6318, [0xf07fff0001f003e08c6318c6318c6318, 0xf0001f0001f003e08421084210842108, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab48 : List (ℕ × ℕ × List W) :=
  [(1, 0xf07fff0001f003e08c6318c6318c6318, [0xf07fff0001f003e08c6318c6318c6318, 0x7fe000000000008c6318c6318c6318, 0xf0001f0001f003e08421084210842108, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab49 : List (ℕ × ℕ × List W) :=
  [(1, 0x842108421084210, [0x842108421084210, 0x7fe000000000008c6318c6318c6318, 0x3e007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab50 : List (ℕ × ℕ × List W) :=
  [(3, 0x7fe0003e007c00ce739ce739ce739c, [0x7fe0003e007c00ce739ce739ce739c, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab51 : List (ℕ × ℕ × List W) :=
  [(2, 0x7fe0003e007c00ce739ce739ce739c, [0x7fe0003e007c00ce739ce739ce739c, 0x7fe000000000008c6318c6318c6318, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab52 : List (ℕ × ℕ × List W) :=
  [(2, 0x7fe0003e007c00ce739ce739ce739c, [0x7fe0003e007c00ce739ce739ce739c, 0x3e007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab53 : List (ℕ × ℕ × List W) :=
  [(1, 0x7fe0003e007c00ce739ce739ce739c, [0x7fe0003e007c00ce739ce739ce739c, 0x7fe000000000008c6318c6318c6318, 0x3e007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab54 : List (ℕ × ℕ × List W) :=
  [(1, 0xfffe0ffc00f801f318c6318c6318c63, [0xfffe0ffc00f801f318c6318c6318c63, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294])]

def tab55 : List (ℕ × ℕ × List W) :=
  [(1, 0xf003ff07c1ff83e094a5294a5294a529, [0xf003ff07c1ff83e094a5294a5294a529, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294])]

def tab56 : List (ℕ × ℕ × List W) :=
  [(1, 0x3e007fe0ffc005ad6b5ad6b5ad6b5, [0x3e007fe0ffc005ad6b5ad6b5ad6b5, 0x3e007c00f80001084210842108421, 0x3e007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108])]

def tab57 : List (ℕ × ℕ × List W) :=
  [(1, 0xfffc1ff801f003ffa5294a5294a5294a, [0xfffc1ff801f003ffa5294a5294a5294a, 0xffc00f80000001f2108421084210842, 0xf0001f0001f003e08421084210842108, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0x3e007c004a5294a5294a5294])]

def tab58 : List (ℕ × ℕ × List W) :=
  [(1, 0xffc00f83e007c1f6b5ad6b5ad6b5ad6, [0xffc00f83e007c1f6b5ad6b5ad6b5ad6, 0xffc00f80000001f2108421084210842, 0x3e007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xf0001f0001f003e08421084210842108])]

def tab59 : List (ℕ × ℕ × List W) :=
  [(2, 0xf0001f003ff07fe0ce739ce739ce739c, [0xf0001f003ff07fe0ce739ce739ce739c, 0xf0001f0001f003e08421084210842108, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842])]

def tab60 : List (ℕ × ℕ × List W) :=
  [(1, 0xf0001f003ff07fe0ce739ce739ce739c, [0xf0001f003ff07fe0ce739ce739ce739c, 0xf0001f0001f003e08421084210842108, 0x3e007c004a5294a5294a5294, 0xff80000000007fff1084210842108421, 0x3fff80002108421084210842, 0x1fffc00000004210842108421084, 0x7fe000000000008c6318c6318c6318, 0x3e007c00f80001084210842108421, 0xffc00f80000001f2108421084210842])]

def table : List (ℕ × ℕ × List W) := tab0 ++ tab1 ++ tab2 ++ tab3 ++ tab4 ++ tab5 ++ tab6 ++ tab7 ++ tab8 ++ tab9 ++ tab10 ++ tab11 ++ tab12 ++ tab13 ++ tab14 ++ tab15 ++ tab16 ++ tab17 ++ tab18 ++ tab19 ++ tab20 ++ tab21 ++ tab22 ++ tab23 ++ tab24 ++ tab25 ++ tab26 ++ tab27 ++ tab28 ++ tab29 ++ tab30 ++ tab31 ++ tab32 ++ tab33 ++ tab34 ++ tab35 ++ tab36 ++ tab37 ++ tab38 ++ tab39 ++ tab40 ++ tab41 ++ tab42 ++ tab43 ++ tab44 ++ tab45 ++ tab46 ++ tab47 ++ tab48 ++ tab49 ++ tab50 ++ tab51 ++ tab52 ++ tab53 ++ tab54 ++ tab55 ++ tab56 ++ tab57 ++ tab58 ++ tab59 ++ tab60

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf0 : tab0.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf1 : tab1.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf2 : tab2.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf3 : tab3.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf4 : tab4.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf5 : tab5.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf6 : tab6.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf7 : tab7.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf8 : tab8.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf9 : tab9.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf10 : tab10.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf11 : tab11.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf12 : tab12.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf13 : tab13.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf14 : tab14.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf15 : tab15.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf16 : tab16.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf17 : tab17.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf18 : tab18.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf19 : tab19.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf20 : tab20.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf21 : tab21.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf22 : tab22.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf23 : tab23.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf24 : tab24.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf25 : tab25.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf26 : tab26.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf27 : tab27.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf28 : tab28.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf29 : tab29.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf30 : tab30.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf31 : tab31.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf32 : tab32.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf33 : tab33.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf34 : tab34.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf35 : tab35.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf36 : tab36.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf37 : tab37.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf38 : tab38.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf39 : tab39.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf40 : tab40.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf41 : tab41.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf42 : tab42.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf43 : tab43.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf44 : tab44.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf45 : tab45.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf46 : tab46.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf47 : tab47.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf48 : tab48.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf49 : tab49.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf50 : tab50.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf51 : tab51.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf52 : tab52.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf53 : tab53.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf54 : tab54.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf55 : tab55.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf56 : tab56.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf57 : tab57.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf58 : tab58.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf59 : tab59.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf60 : tab60.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf_all : table.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  simp only [table, List.all_append, leaf0, leaf1, leaf2, leaf3, leaf4, leaf5, leaf6, leaf7, leaf8, leaf9, leaf10, leaf11, leaf12, leaf13, leaf14, leaf15, leaf16, leaf17, leaf18, leaf19, leaf20, leaf21, leaf22, leaf23, leaf24, leaf25, leaf26, leaf27, leaf28, leaf29, leaf30, leaf31, leaf32, leaf33, leaf34, leaf35, leaf36, leaf37, leaf38, leaf39, leaf40, leaf41, leaf42, leaf43, leaf44, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf53, leaf54, leaf55, leaf56, leaf57, leaf58, leaf59, leaf60, Bool.and_self]

def optT (e last : ℕ) (ws : List W) : Bool := if (e, last, ws) ∈ table then false else optimized 9 e last ws

theorem optT_eq : optT = optimized 9 := by
  funext e last ws
  unfold optT
  split_ifs with h
  · have hc := List.all_eq_true.mp leaf_all _ h
    dsimp only at hc
    revert hc
    cases optimized 9 e last ws <;> simp
  · rfl

def optRoot (e last : ℕ) (ws : List W) : Bool :=
  scoreGuard e ws && (ws == [goal] || (pairs ws).any (fun (a, b, r) => dispatch e last optT a b r))

theorem optRoot_eq : optRoot = optimized 10 := by
  funext e last ws
  simp only [optRoot, optT_eq, optimized]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem all_front : inputs.sublists.all
    (fun l => decide (11 < l.length) || (cuts l != -1) || !(optRoot (11 - l.length) 0 l)) = true := by
  decide +kernel

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 10)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨gs, hlen, hord, S, hsub, hl⟩ := normalize_build BitVec.toNat (get_build C hm hr)
  have hlenk : gs.length ≤ 10 := Nat.le_trans hlen hs
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := chain_card hl
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcuts : cuts l = -1 := cuts_full (hlS ▸ hl)
  have hsearch := optimized_complete 10 l (11 - l.length) 0 gs hnd hlenk (by omega) hord (hlS ▸ hl)
  rw [← optRoot_eq] at hsearch
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (11 < l.length) = false := by simp; omega
  have h5 : (cuts l != -1) = false := by simp [hcuts]
  rw [h4, h5, hsearch] at hrow
  exact Bool.noConfusion hrow

end PEqualNP.Outside.L_meta_115541_aux.FourLibrary

namespace PEqualNP.Outside.L_meta_115541_aux.Crown

open PEqualNP.Outside.L_meta_115541_aux.Abstract

def adj (u v : ℕ) : Bool := decide (u ≠ v ∧ ¬ (u = 0 ∧ v = 1))

def Solves (K M S : Finset ℕ) (g : Gates) (o : ℕ) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, val S g (point M u v) o = adj u v

end PEqualNP.Outside.L_meta_115541_aux.Crown

namespace PEqualNP.Outside.L_meta_115541_aux.Crown

open PEqualNP.Outside.L_meta_115541_aux.Abstract

def Dark (K M S : Finset ℕ) (g : Gates) (w : ℕ) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, adj u v = false → val S g (point M u v) w = false

def Normal (K M S : Finset ℕ) (g : Gates) : Prop :=
  ∀ w ∈ S, Dark K M S g (g w).2.1 ∨ Dark K M S g (g w).2.2 → Dark K M S g w

theorem nrChoice {K M S : Finset ℕ} {g : Gates} {H t : ℕ} (hg : Good H S g) (ht : t ∈ S)
    (hc : Dark K M S g (g t).2.1 ∨ Dark K M S g (g t).2.2) (hn : ¬Dark K M S g t) :
    ∃ d b : ℕ, d < t ∧ b < t ∧ Dark K M S g d ∧
      ∀ x, val S g x t = (val S g x d || val S g x b) := by
  have hop : (g t).1 = false := by
    cases hh : (g t).1 with
    | false => rfl
    | true =>
      exfalso
      apply hn
      intro u hu v hv hz
      rw [vin hg ht, hh]
      rcases hc with hd | hd <;> simp [bin, hd u hu v hv hz]
  rcases hc with hd | hd
  · refine ⟨(g t).2.1, (g t).2.2, (hg t ht).2.1, (hg t ht).2.2, hd, ?_⟩
    intro x
    rw [vin hg ht, hop]
    rfl
  · refine ⟨(g t).2.2, (g t).2.1, (hg t ht).2.2, (hg t ht).2.1, hd, ?_⟩
    intro x
    rw [vin hg ht, hop]
    exact Bool.or_comm _ _

noncomputable def nrLit (K M S : Finset ℕ) (g : Gates) : Finset ℕ := by
  classical
  exact S.filter (fun w => ¬Dark K M S g w)

theorem nrStep {K M S : Finset ℕ} {g : Gates} {H o : ℕ}
    (hg : Good H S g) (hs : Solves K M S g o) (hn : ¬Normal K M S g) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ, Good H T h ∧ Solves K M T h p ∧
      T.card ≤ S.card ∧ (nrLit K M T h).card < (nrLit K M S g).card := by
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
      cases eq : adj u v with
      | true => rfl
      | false => exact False.elim (Bool.false_ne_true ((hdark u hu v hw eq).symm.trans hdx))
  have hfdark : Dark K M T h f := by
    intro u hu v hv hz
    exact (hsol u hu v hv).trans hz
  have hsub : nrLit K M T h ⊆ (nrLit K M S g).erase t := by
    intro w hw
    obtain ⟨hwT, hnw⟩ := Finset.mem_filter.mp hw
    rcases Finset.mem_insert.mp hwT with he | he
    · exact (hnw (he ▸ hfdark)).elim
    · obtain ⟨hwt, hws⟩ := Finset.mem_erase.mp he
      apply Finset.mem_erase.mpr
      refine ⟨hwt, Finset.mem_filter.mpr ⟨hws, ?_⟩⟩
      intro hd
      apply hnw
      intro u hu v hv hz
      have hval := heq (point M u v) w (hf w hws) (Or.inr (hdark u hu v hv hz))
      simpa only [nrAlias, ite_eq_right hwt, hd u hu v hv hz] using hval
  have hcs : T.card ≤ S.card := by
    exact (Finset.card_insert_le f (S.erase t)).trans (Finset.card_erase_add_one ht).le
  have htLit : t ∈ nrLit K M S g := Finset.mem_filter.mpr ⟨ht, hnt⟩
  exact ⟨T, h, f, hT, hsol, hcs, (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem htLit)⟩

theorem nrNormalize {n : ℕ} {K M S : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) :
    ∃ T : Finset ℕ, ∃ h : Gates, ∃ p : ℕ,
      Good (2*n+2) T h ∧ Solves K M T h p ∧ Normal K M T h ∧ T.card ≤ S.card := by
  classical
  generalize hq : (nrLit K M S g).card = q
  induction q using Nat.strong_induction_on generalizing S g o with
  | ind q ih =>
    by_cases hn : Normal K M S g
    · exact ⟨S, g, o, hg, hs, hn, le_rfl⟩
    · obtain ⟨T, h, p, hT, hsol, hle, hlt⟩ := nrStep hg hs hn
      obtain ⟨U, k, a, hU, hsol', hnorm, hle'⟩ := ih _ (hlt.trans_le hq.le) hT hsol rfl
      exact ⟨U, k, a, hU, hsol', hnorm, hle'.trans hle⟩

end PEqualNP.Outside.L_meta_115541_aux.Crown

namespace PEqualNP.Outside.L_meta_115541_aux.Crown

open PEqualNP.Outside.L_meta_115541_aux.Abstract

def Ordinary (i : ℕ) : Prop := i ≠ 0 ∧ i ≠ 1

theorem posLeft {i j : ℕ} (hi : Ordinary i) (hne : i ≠ j) : adj i j = true := by
  simp [adj, hne, hi.1]

theorem posRight {i j : ℕ} (hi : Ordinary i) (hne : i ≠ j) : adj j i = true := by
  simp [adj, hne.symm, hi.2]

theorem diagFalse {K M S g o i} (hs : Solves K M S g o) (hi : i ∈ K) :
    val S g (point ∅ i i) o = false := by
  simpa [adj, crDiagM] using hs i hi i hi

theorem ordinaryPositive {K M S g o i j} {b : Bool} (hs : Solves K M S g o)
    (ord : Ordinary i) (hi : i ∈ K) (hj : j ∈ K) (hne : i ≠ j) :
    val S g (crOriented M b i j) o = true := by
  cases b
  · exact (hs i hi j hj).trans (posLeft ord hne)
  · exact (hs j hj i hi).trans (posRight ord hne)

theorem outputOfPositive {K M S g o i j} (hs : Solves K M S g o) (hi : i ∈ K)
    (hj : j ∈ K) (hpos : adj i j = true) : o ∈ S := by
  by_contra ho
  have hx : val S g (crOriented M false i j) o = true := (hs i hi j hj).trans hpos
  rw [vout ho, crHit] at hx
  have a := diagFalse hs hi
  have b := diagFalse hs hj
  rw [vout ho] at a b
  have aux (u : ℕ) (hu : point ∅ u u o = false) : ¬ (o = 0 ∨ o = crPort false u ∨ o = crPort true u) :=
    fun h => by have := (crDiag (b := false)).2 h; simp_all
  have := aux i a
  have := aux j b
  simp [crSide] at hx
  tauto

theorem ordinarySeen {n K M S g o i j} (hg : Good (2*n+2) S g) (hs : Solves K M S g o)
    (ord : Ordinary i) (hi : i ∈ M) (him : i ∈ K) (hin : i ∈ Finset.range n)
    (hj : j ∈ K) (hij : i ≠ j) (b : Bool) : ∃ t ∈ S, crReads g t (crPort b i) := by
  by_contra! h
  have hout := outputOfPositive hs him hj (posLeft ord hij)
  have ho : o ≠ crPort b i := fun e => crRaw hg hin b (e ▸ hout)
  have hz := crCut (B := fun w => w = crPort b i) hg (fun _ hw _ => crAgainst hi hw)
    (fun w hw _ _ hr => False.elim (h w hw hr)) (Nat.le_refl o) ho
    (ordinaryPositive (b := b) hs ord him hj hij)
  simp [diagFalse hs hj] at hz

theorem ordinaryForce {n K M S g o i b t} (hg : Good (2*n+2) S g) (hs : Solves K M S g o)
    (ord : Ordinary i) (hi : i ∈ M) (him : i ∈ K) (hin : i ∈ Finset.range n)
    (honly : ∀ w ∈ S, crReads g w (crPort b i) → w = t) {j} (hj : j ∈ K) (hij : i ≠ j) :
    val S g (crOriented M b i j) t = true ∧ val S g (point ∅ j j) t = false := by
  have ho : o ≠ crPort b i := fun e => crRaw hg hin b (e ▸ outputOfPositive hs him hj (posLeft ord hij))
  have hh : ¬(val S g (crOriented M b i j) t = true → val S g (point ∅ j j) t = true) := by
    intro h
    have hz := crCut (B := fun w => w = crPort b i) hg (fun _ hw _ => crAgainst hi hw)
      (fun w hw _ _ hr => honly w hw hr ▸ h) (Nat.le_refl o) ho
      (ordinaryPositive (b := b) hs ord him hj hij)
    simp [diagFalse hs hj] at hz
  simpa using hh

theorem ordinaryForceAt {n K M S g o i b t j k} (hg : Good (2*n+2) S g)
    (hs : Solves K M S g o) (ord : Ordinary i) (hi : i ∈ M) (him : i ∈ K)
    (hin : i ∈ Finset.range n) (honly : ∀ w ∈ S, crReads g w (crPort b i) → w = t)
    (hj : j ∈ K) (hij : i ≠ j) (hz : val S g (crOriented M b k j) o = false) :
    val S g (crOriented M b k j) t = false := by
  have ho : o ≠ crPort b i := fun e => crRaw hg hin b (e ▸ outputOfPositive hs him hj (posLeft ord hij))
  have left (w) (hw : w ≠ crPort b i) (hx : crOriented M b i j w = true) : crOriented M b k j w = true := by
    rw [crHit] at hx ⊢
    simp only [crSide, hi, not_true_eq_false, false_and, or_false, hw, false_or] at hx
    tauto
  cases h : val S g (crOriented M b k j) t with
  | false => rfl
  | true =>
    have z := crCut (B := fun w => w = crPort b i) hg (fun w hw _ => left w hw)
      (fun w hw _ _ hr _ => honly w hw hr ▸ h) (Nat.le_refl o) ho
      (ordinaryPositive (b := b) hs ord him hj hij)
    simp [hz] at z

theorem negativeAway {u v i : ℕ} (ord : Ordinary i) (hneg : adj u v = false)
    (hdiag : ¬(u=i ∧ v=i)) : u≠i ∧ v≠i := by
  have h : u=v ∨ (u=0 ∧ v=1) := by by_cases e : u=v <;> simp_all [adj]
  rcases h with rfl | ⟨rfl,rfl⟩
  · simp_all
  · exact ⟨ord.1.symm, ord.2.symm⟩

theorem positiveWitness {K : Finset ℕ} {i} (hi : i ∈ K) (h3 : 3 ≤ K.card) :
    ∃ j ∈ K, ∃ k ∈ K, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ adj j k = true := by
  obtain ⟨j,hj,k,hk,hji,hki,hjk⟩ := crTwo hi h3
  by_cases h : j = 0 ∧ k = 1
  · exact ⟨k,hk,j,hj,hki,hji,hjk.symm,by simp [adj,h.1,h.2]⟩
  · exact ⟨j,hj,k,hk,hji,hki,hjk,by simp [adj,hjk,h]⟩

theorem ordinaryAndHard {n K M S g o i b t W} (ord : Ordinary i) (hK : K ⊆ Finset.range n) (hi : i ∈ M) (him : i ∈ K) (h3 : 3 ≤ K.card)
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hn : Normal K M S g)
    (ht : t ∈ S) (hp : crReads g t (crPort b i)) (honly : ∀ w ∈ S, crReads g w (crPort b i) → w = t)
    (hnq : ¬crReads g t (crPort (!b) i))
    (hf : ((g t).2.1 = crPort b i ∧ (g t).2.2 = W) ∨ ((g t).2.1 = W ∧ (g t).2.2 = crPort b i))
    (hop : (g t).1 = true) (hW : W ≠ crPort b i) (hd : val S g (point ∅ i i) W = false) :
    ∃ F : Finset ℕ, F ⊆ S ∧ 4 ≤ F.card ∧ ∀ w ∈ F, Alias (K.erase i) (M.erase i) S g w := by
  have hin := hK him
  have hlt := (crLess hg ht hf).2
  have raw := crRaw hg hin b
  have qraw := crRaw hg hin (!b)
  obtain ⟨j, hj, k, hk, hji, hki, hjk, hposjk⟩ := positiveWitness him h3
  have hpos (a : ℕ) (ha : a ∈ K) (hia : i ≠ a) : val S g (crOriented M b i a) W = true := by
    have h := (ordinaryForce hg hs ord hi him hin honly ha hia).1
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
  have hDark : Dark K M S g t := by
    intro u hu v hv hz
    by_cases d : u=i ∧ v=i
    · rcases d with ⟨rfl,rfl⟩
      simp [crDiagM, crEval hg ht hf, hop, bin, hd]
    · obtain ⟨hu',hv'⟩ := negativeAway ord hz d
      simp [crEval hg ht hf, hop, vout raw, crGone hu' hv', bin]
  have hDead (u : ℕ) (hu : u ∈ K.erase i) (v : ℕ) (hv : v ∈ K.erase i) : val S g (point (M.erase i) u v) t = false := by
    simp [crEval hg ht hf, hop, bin, vout raw, crGone (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1]
  have hWq : ¬crReads g W (crPort (!b) i) := by
    intro h; obtain ⟨V, hv⟩ := crView h
    cases he : (g W).1
    · simp [crEval hg hgate hv, he, bin, vout qraw, crDiagPort] at hd
    · have hz := hpos j hj hji.symm
      simp [crEval hg hgate hv, he, bin, vout qraw, crOff hi hji.symm] at hz
  have ho : o ≠ t := by
    intro e; have hz := (hs j hj k hk).trans hposjk
    simp [e, crEval hg ht hf, hop, bin, vout raw, crGone hji hki] at hz
  have hor : o ≠ crPort b i := fun e => raw (e ▸ outputOfPositive hs hj hk hposjk)
  have hr : ∃ a ∈ S, crReads g a t ∧ ¬crReads g a (crPort (!b) i) := by
    by_contra! h
    have hnDark (a : ℕ) (ha : a ∈ S) (hat : crReads g a t) : Dark K M S g a := by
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
        · have hdi := hnDark a ha hat i him i him (by simp [adj])
          rw [crDiagM] at hdi
          simp [crEval hg ha hv, he, bin, vout qraw, crDiagPort] at hdi
        · simp [crEval hg ha hv, he, bin, vout qraw, crOff hi hji.symm] at hx)
      (Nat.le_refl _) (not_or_intro hor ho) (ordinaryPositive (b := b) hs ord him hj hji.symm)
    simp [diagFalse hs hj] at hz
  obtain ⟨a, ha, hat, haq⟩ := hr
  obtain ⟨d, hdS, hdq⟩ := ordinarySeen hg hs ord hi him hin hj hji.symm (!b)
  have hta : t < a := by obtain ⟨V, hv⟩ := crView hat; exact (crLess hg ha hv).1
  exact crFour hgate ht ha hdS (by omega) (by omega) (fun e => hWq (e ▸ hdq)) (by omega) (fun e => hnq (e ▸ hdq)) (fun e => haq (e ▸ hdq)) hAW (crDeadPort hg hin ht hp) (crKilled hg ha hat hDead) (crDeadPort hg hin hdS hdq)

theorem ordinaryUnique {n K M S g o i b t} (ord : Ordinary i) (hK : K ⊆ Finset.range n) (hi : i ∈ M) (him : i ∈ K) (h3 : 3 ≤ K.card)
    (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hn : Normal K M S g)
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
  · have hnd : ¬Dark K M S g W := by
      intro hd
      have hh : Dark K M S g t := by
        apply hn t ht; rcases hf with h | h
        · exact Or.inr (h.2 ▸ hd)
        · exact Or.inl (h.1 ▸ hd)
      have h := hh i him i him (by simp [adj])
      rw [crDiagM] at h
      simp [crEval hg ht hf, hop, bin, vout raw, crDiagPort] at h
    unfold Dark at hnd
    push Not at hnd
    obtain ⟨u,hu,v,hv,hneg,hwa⟩ := hnd
    have e : u=i ∧ v=i := by
      by_contra! h
      have hd : ¬ (u=i ∧ v=i) := by tauto
      obtain ⟨hui,hvi⟩ := negativeAway ord hneg hd
      have hz : val S g (point M u v) t = false := by
        cases b
        · exact ordinaryForceAt (b := false) (k := u) hg hs ord hi him hin honly hv hvi.symm
            ((hs u hu v hv).trans hneg)
        · exact ordinaryForceAt (b := true) (k := v) hg hs ord hi him hin honly hu hui.symm
            ((hs u hu v hv).trans hneg)
      simp [crEval hg ht hf, hop, bin, hwa] at hz
    obtain ⟨hui, hvi⟩ := e
    subst u
    subst v
    rw [crDiagM] at hwa
    refine Or.inl ⟨t, ht, W, (crLess hg ht hf).2, fun u hu v hv => ?_⟩
    rw [crEval hg ht hf, hop]
    have h := hsoft (by simpa using hwa) u v
    cases e : val S g (point (M.erase i) u v) (crPort b i) <;> simp_all [bin]
  · cases hd : val S g (point ∅ i i) W
    · exact Or.inr (ordinaryAndHard ord hK hi him h3 hg hs hn ht hp honly hnq hf hop he hd)
    · refine Or.inl ⟨t, ht, crPort b i, (crLess hg ht hf).1, fun u hu v hv => ?_⟩
      rw [crEval hg ht hf, hop]
      have h := hsoft hd u v
      cases e : val S g (point (M.erase i) u v) (crPort b i) <;> simp_all [bin]

theorem ordinaryStep {n : ℕ} {K M S : Finset ℕ} {g : Gates} {o i : ℕ} (ord : Ordinary i) (hK : K ⊆ Finset.range n) (hM : M ⊆ K) (hi : i ∈ M) (h3 : 3 ≤ K.card) (hg : Good (2*n+2) S g) (hs : Solves K M S g o) (hn : Normal K M S g) : (∃ w ∈ S, Alias K (M.erase i) S g w) ∨ ∃ F : Finset ℕ, F ⊆ S ∧ 4 ≤ F.card ∧ ∀ w ∈ F, Alias (K.erase i) (M.erase i) S g w := by
  have him := hM hi
  have hin := hK him
  by_cases hp : ∃ w ∈ S, crReads g w (crPort false i) ∧ crReads g w (crPort true i)
  · obtain ⟨w, hw, hl, hr⟩ := hp
    exact Or.inl ⟨w, hw, crPair hg hin hw hl hr⟩
  obtain ⟨j, hj, _, _, hji, _, _⟩ := crTwo him h3
  obtain ⟨a, ha, al⟩ := ordinarySeen hg hs ord hi him hin hj hji.symm false
  obtain ⟨c, hc, cr⟩ := ordinarySeen hg hs ord hi him hin hj hji.symm true
  by_cases au : ∀ w ∈ S, crReads g w (crPort false i) → w = a
  · exact ordinaryUnique ord hK hi him h3 hg hs hn ha al au (crNotBoth hp ha al)
  by_cases cu : ∀ w ∈ S, crReads g w (crPort true i) → w = c
  · exact ordinaryUnique ord hK hi him h3 hg hs hn hc cr cu (crNotBoth hp hc cr)
  push Not at au cu
  obtain ⟨b, hb, bl, hba⟩ := au
  obtain ⟨d, hd, dr, hdc⟩ := cu
  have dis : ∀ x ∈ S, crReads g x (crPort false i) → ∀ y, crReads g y (crPort true i) → x ≠ y := by
    intro x hx hl y hr e; subst y; exact hp ⟨_, hx, hl, hr⟩
  exact Or.inr (crFour ha hb hc hd hba.symm (dis a ha al c cr) (dis a ha al d dr) (dis b hb bl c cr) (dis b hb bl d dr) hdc.symm (crDeadPort hg hin ha al) (crDeadPort hg hin hb bl) (crDeadPort hg hin hc cr) (crDeadPort hg hin hd dr))

end PEqualNP.Outside.L_meta_115541_aux.Crown

namespace PEqualNP.Outside.L_meta_115541_aux.Crown

open PEqualNP.Outside.L_meta_115541_aux.Abstract

theorem pruneHole {H : ℕ} {K M S F : Finset ℕ} {g : Gates} {o : ℕ}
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

theorem mergeSolves {H K M S g o i} (hg : Good H S g) (hs : Solves K M S g o)
    (ord : Ordinary i) : Solves K (M.erase i) S g o := by
  intro u hu v hv
  have h := hs u hu v hv
  by_cases eq : u = v
  · subst v
    simpa only [crDiagM] using h
  by_cases hole : u = 0 ∧ v = 1
  · rcases hole with ⟨rfl,rfl⟩
    have e : point (M.erase i) 0 1 = point M 0 1 := by
      funext w
      simp [point, ord.1.symm, ord.2.symm]
    simpa only [e] using h
  · have pos : adj u v = true := by simp [adj,eq,hole]
    rw [pos]
    exact val_mono hg (fun _ => point_grow) o (h.trans pos)

def NoDeletion : Prop := ∀ {M T : Finset ℕ} {i p : ℕ} {h : Gates},
  (i = 2 ∨ i = 3 ∨ i = 4) → M ⊆ Finset.range 5 → 0 ∈ M → 1 ∈ M → i ∈ M →
  Good 12 T h → Solves ((Finset.range 5).erase i) (M.erase i) T h p →
  T.card + (5 - M.card) ≤ 10 → False

theorem advance (noDelete : NoDeletion) {M S : Finset ℕ} {i o : ℕ} {g : Gates}
    (hi : i=2 ∨ i=3 ∨ i=4) (sub : M ⊆ Finset.range 5)
    (h0 : 0 ∈ M) (h1 : 1 ∈ M) (hiM : i ∈ M) (hg : Good 12 S g)
    (hs : Solves (Finset.range 5) M S g o) (cost : S.card + (5-M.card) ≤ 14) :
    ∃ T h p, Good 12 T h ∧ Solves (Finset.range 5) (M.erase i) T h p ∧ T.card+1 ≤ S.card := by
  classical
  have ord : Ordinary i := by rcases hi with rfl | rfl | rfl <;> norm_num [Ordinary]
  obtain ⟨N,d,q,good,sol,norm,sz⟩ := nrNormalize (n := 5) hg hs
  have merged := mergeSolves good sol ord
  rcases ordinaryStep (n := 5) ord (fun _ h => h) sub hiM (by decide) good sol norm with
    ⟨w,hw,halias⟩ | ⟨F,hF,cf,halias⟩
  · have subw : {w} ⊆ N := Finset.singleton_subset_iff.mpr hw
    obtain ⟨h,p,gh,sh⟩ := pruneHole good merged subw (by simpa using halias)
    refine ⟨_,h,p,gh,sh,?_⟩
    have c := Finset.card_sdiff_add_card_eq_card subw
    simp only [Finset.card_singleton] at c
    omega
  · have deleted : Solves ((Finset.range 5).erase i) (M.erase i) N d q :=
      fun u hu v hv => merged u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
    obtain ⟨h,p,gh,sh⟩ := pruneHole good deleted hF halias
    have c := Finset.card_sdiff_add_card_eq_card hF
    exact (noDelete hi sub h0 h1 hiM gh sh (by omega)).elim

theorem threeMerges (noDelete : NoDeletion) {S : Finset ℕ} {g : Gates} {o : ℕ}
    (hg : Good 12 S g) (hs : Solves (Finset.range 5) (Finset.range 5) S g o)
    (hc : S.card ≤ 14) :
    ∃ T h p, Good 12 T h ∧ Solves (Finset.range 5) {0,1} T h p ∧ T.card ≤ 11 := by
  let m₀ := Finset.range 5
  let m₁ := m₀.erase 4
  let m₂ := m₁.erase 3
  have c₀ : 5-m₀.card = 0 := by decide
  have c₁ : 5-m₁.card = 1 := by decide
  have c₂ : 5-m₂.card = 2 := by decide
  obtain ⟨S₁,g₁,o₁,hg₁,hs₁,b₁⟩ := advance (M := m₀) (i := 4) noDelete (by decide)
    (by decide) (by decide) (by decide) (by decide) hg hs (by omega)
  obtain ⟨S₂,g₂,o₂,hg₂,hs₂,b₂⟩ := advance (M := m₁) (i := 3) noDelete (by decide)
    (by decide) (by decide) (by decide) (by decide) hg₁ hs₁ (by omega)
  obtain ⟨S₃,g₃,o₃,hg₃,hs₃,b₃⟩ := advance (M := m₂) (i := 2) noDelete (by decide)
    (by decide) (by decide) (by decide) (by decide) hg₂ hs₂ (by omega)
  have finalSet : m₂.erase 2 = {0,1} := by decide
  exact ⟨S₃,g₃,o₃,hg₃,finalSet ▸ hs₃,by omega⟩

end PEqualNP.Outside.L_meta_115541_aux.Crown

namespace PEqualNP.Outside.L_meta_115541_aux.Crown

open PEqualNP.Outside.L_meta_115541_aux.Abstract PEqualNP.CircuitLowerBounds

-- Compile an abstract gate family after an already constructed input adapter.
-- Every retained abstract gate costs at most one additional physical gate.
theorem compileAfter {n H : ℕ} {T : Finset ℕ} {g : Gates} (hg : Good H T g)
    (initialGates : List Gate) (ok : ∀ q ∈ initialGates, ioOK q) (seed : ℕ → Bool ⊕ ℕ)
    (bound : ∀ w t, seed w = .inr t → t < n+initialGates.length) (k : ℕ) :
    ∃ (hs : List Gate) (m : ℕ → Bool ⊕ ℕ), (∃ extra, hs = initialGates++extra) ∧
      (∀ q ∈ hs, ioOK q) ∧ hs.length ≤ initialGates.length+(T.filter (· < k)).card ∧
      (∀ w < k, ∀ t, m w = .inr t → t < n+hs.length) ∧
      ∀ w < k, ∀ x : Fin n → Bool, ioRv (ioRun hs (List.ofFn x)) (m w) =
        val T g (fun i => ioRv (ioRun initialGates (List.ofFn x)) (seed i)) w := by
  induction k with
  | zero => exact ⟨initialGates,fun _ => .inl false,⟨[],by simp⟩,ok,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨hs,m,⟨suffix,ePrefix⟩,hok,hlen,hb,he⟩ := ih
    have step : ∃ (e : List Gate) (r : Bool ⊕ ℕ), (∀ q ∈ e, ioOK q) ∧
        hs.length+e.length ≤ initialGates.length + (T.filter (· < k+1)).card ∧
        (∀ t, r = .inr t → t < n+hs.length+e.length) ∧
        ∀ x : Fin n → Bool, ioRv (ioRun (hs++e) (List.ofFn x)) r =
          val T g (fun i => ioRv (ioRun initialGates (List.ofFn x)) (seed i)) k := by
      by_cases hk : k ∈ T
      · have ha := (hg k hk).2
        obtain ⟨e,r,h1,h2,h3,h4⟩ := ioEmit n hs (g k).1 (m (g k).2.1) (m (g k).2.2)
        have hf : T.filter (· < k+1) = insert k (T.filter (· < k)) := by
          ext i
          by_cases eq : i=k
          · subst i; simp [hk]
          · simp only [Finset.mem_filter, Finset.mem_insert, eq, false_or]
            rw [show i < k+1 ↔ i < k by omega]
        refine ⟨e,r,h1,?_,h3 (hb _ ha.1) (hb _ ha.2),?_⟩
        · rw [hf,Finset.card_insert_of_notMem (by simp)]; omega
        · intro x; rw [h4,he _ ha.1,he _ ha.2,vin hg hk]
      · refine ⟨[],seed k,by simp,?_,?_,?_⟩
        · have sub : T.filter (· < k) ⊆ T.filter (· < k+1) := by
            intro i hi
            obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr ⟨mem,by omega⟩
          have := Finset.card_le_card sub
          simp only [List.length_nil,Nat.add_zero]; omega
        · intro t hr
          have := bound k t hr
          simp [ePrefix]; omega
        · intro x
          rw [List.append_nil,vout hk]
          cases eq : seed k with
          | inl b => rfl
          | inr t =>
            change (ioRun hs (List.ofFn x)).getD t false = (ioRun initialGates (List.ofFn x)).getD t false
            rw [ePrefix]
            exact ioPrefix _ _ _ _ (by simpa using bound k t eq)
    obtain ⟨e,r,hq,hl,hr,hev⟩ := step
    refine ⟨hs++e,Function.update m k r,⟨suffix++e,by simp [ePrefix]⟩,
      fun q h => (List.mem_append.mp h).elim (hok q) (hq q),by simpa using hl,?_,?_⟩
    · intro w hw t ht
      by_cases h : w=k
      · subst w; simpa [Function.update_self,List.length_append,Nat.add_assoc] using hr t (by simpa using ht)
      · rw [Function.update_of_ne h] at ht
        have := hb w (by omega) t ht
        rw [List.length_append]; omega
    · intro w hw x
      by_cases h : w=k
      · subst w; simpa using hev x
      · rw [Function.update_of_ne h,← he w (by omega) x]
        cases eq : m w with
        | inl b => rfl
        | inr t => exact ioPrefix _ _ _ _ (by simpa using hb w (by omega) t eq)

end PEqualNP.Outside.L_meta_115541_aux.Crown

namespace PEqualNP.Outside.L_meta_115541_aux.Crown

open PEqualNP.Outside.L_meta_115541_aux.Abstract PEqualNP.CircuitLowerBounds PEqualNP.Represents

def firstOrdinary (i : ℕ) := if i=2 then 3 else 2
def secondOrdinary (i : ℕ) := if i=4 then 3 else 4

def rowName (i : ℕ) (u : Fin 4) : ℕ := [firstOrdinary i,secondOrdinary i,1,0].getD u.val 0
def colName (i : ℕ) (v : Fin 4) : ℕ := [firstOrdinary i,secondOrdinary i,0,1].getD v.val 0

-- Label 0 and label 1 keep separate ports. Each merged ordinary label needs
-- one OR of its physical row and column. The other ordinary label is deleted.
def adapter (i : ℕ) (M : Finset ℕ) : List Gate :=
  (if firstOrdinary i ∈ M then [] else [⟨GateOp.or,[0,4]⟩]) ++
  (if secondOrdinary i ∈ M then [] else [⟨GateOp.or,[1,5]⟩])

lemma adapter_valid (i : ℕ) (M : Finset ℕ) : ∀ q ∈ adapter i M, ioOK q := by
  intro q hq
  unfold adapter at hq
  rcases List.mem_append.mp hq with h | h <;> split at h <;> simp_all [ioOK]

def inputRef (i : ℕ) (M : Finset ℕ) (w : ℕ) : Bool ⊕ ℕ :=
  if 12 ≤ w then .inl false
  else if w=0 then .inl true
  else if w=1 then .inl false
  else
    let label := (w-2)/2
    if label=0 then .inr (if w%2=0 then 3 else 6)
    else if label=1 then .inr (if w%2=0 then 2 else 7)
    else if label=firstOrdinary i then
      .inr (if label∈M then (if w%2=0 then 0 else 4) else 8)
    else if label=secondOrdinary i then
      .inr (if label∈M then (if w%2=0 then 1 else 5) else if firstOrdinary i∈M then 8 else 9)
    else .inl false

def physicalBits (u v : Fin 4) (s : Fin 8) : Bool := (oneEach u v).getD s.val false
lemma physicalList : ∀ u v : Fin 4, List.ofFn (physicalBits u v) = oneEach u v := by decide

def arrangements : List (ℕ × Finset ℕ) :=
  [(2,{0,1,2}),(2,{0,1,2,3}),(2,{0,1,2,4}),(2,{0,1,2,3,4}),
   (3,{0,1,3}),(3,{0,1,2,3}),(3,{0,1,3,4}),(3,{0,1,2,3,4}),
   (4,{0,1,4}),(4,{0,1,2,4}),(4,{0,1,3,4}),(4,{0,1,2,3,4})]

theorem arrangement_mem {i : ℕ} {M : Finset ℕ} (hi : i=2 ∨ i=3 ∨ i=4)
    (sub : M ⊆ Finset.range 5) (h0 : 0∈M) (h1 : 1∈M) (hiM : i∈M) :
    (i,M) ∈ arrangements := by
  have table : ∀ j ∈ ({2,3,4} : Finset ℕ), ∀ m ∈ (Finset.range 5).powerset,
      0∈m → 1∈m → j∈m → (j,m)∈arrangements := by decide
  exact table i (by simpa using hi) M (Finset.mem_powerset.mpr sub) h0 h1 hiM

def AdapterFacts (i : ℕ) (M : Finset ℕ) : Prop :=
  (adapter i M).length = 5-M.card ∧
  (∀ w : Fin 12, (match inputRef i M w.val with
    | .inl _ => true
    | .inr t => decide (t < 8+(adapter i M).length)) = true) ∧
  (∀ u : Fin 4, rowName i u ∈ (Finset.range 5).erase i) ∧
  (∀ v : Fin 4, colName i v ∈ (Finset.range 5).erase i) ∧
  (∀ u v : Fin 4, adj (rowName i u) (colName i v) =
    (14302 : ℕ).testBit (4*u.val+v.val)) ∧
  ∀ (u v : Fin 4) (w : Fin 12),
    ioRv (ioRun (adapter i M) (oneEach u v)) (inputRef i M w.val) =
      point (M.erase i) (rowName i u) (colName i v) w.val

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem all_adapter_facts : ∀ c ∈ arrangements, AdapterFacts c.1 c.2 := by
  intro c hc
  simp only [arrangements,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold AdapterFacts
  all_goals decide +kernel

lemma point_above {M : Finset ℕ} {u v w : ℕ} (hu : u<5) (hv : v<5) (hw : 12≤w) :
    point M u v w = false := by
  apply Bool.eq_false_iff.mpr
  intro eq
  unfold point at eq
  rcases of_decide_eq_true eq with h | h | h | ⟨_,h⟩ | ⟨_,h⟩ <;>
    try simp only [lport,rport] at h
  all_goals omega

end PEqualNP.Outside.L_meta_115541_aux.Crown

namespace PEqualNP.Outside.L_meta_115541_aux.Crown

open PEqualNP.Outside.L_meta_115541_aux.Abstract PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem deleted_representation {M T : Finset ℕ} {i p : ℕ} {g : Gates}
    (hi : i=2 ∨ i=3 ∨ i=4) (sub : M ⊆ Finset.range 5)
    (h0 : 0∈M) (h1 : 1∈M) (hiM : i∈M) (hg : Good 12 T g)
    (sol : PEqualNP.Outside.L_meta_115541_aux.Crown.Solves ((Finset.range 5).erase i) (M.erase i) T g p) :
    PEqualNP.Represents.RepSizeAtMost
      (fun u v : Fin 4 => (14302 : ℕ).testBit (4*u.val+v.val)) (T.card + (5-M.card)) := by
  obtain ⟨cost,bounded,rows,cols,table,inputs⟩ :=
    all_adapter_facts (i,M) (arrangement_mem hi sub h0 h1 hiM)
  have bound (w t : ℕ) (eq : inputRef i M w = .inr t) : t < 8+(adapter i M).length := by
    by_cases hw : w<12
    · have h := bounded ⟨w,hw⟩
      change (match inputRef i M w with
        | .inl _ => true
        | .inr t => decide (t < 8+(adapter i M).length)) = true at h
      rw [eq] at h
      exact of_decide_eq_true h
    · simp [inputRef,show 12≤w by omega] at eq
  obtain ⟨qs,m,_,allowed,short,_,eval⟩ :=
    compileAfter (n:=8) hg (adapter i M) (adapter_valid i M) (inputRef i M) bound (p+1)
  have computes (u v : Fin 4) : ioRv (ioRun qs (oneEach u v)) (m p) =
      (14302 : ℕ).testBit (4*u.val+v.val) := by
    have ev := eval p (by omega) (physicalBits u v)
    rw [physicalList] at ev
    have eq : (fun w => ioRv (ioRun (adapter i M) (oneEach u v)) (inputRef i M w)) =
        point (M.erase i) (rowName i u) (colName i v) := by
      funext w
      by_cases hw : w<12
      · exact inputs u v ⟨w,hw⟩
      · have hu := Finset.mem_range.mp (Finset.mem_erase.mp (rows u)).2
        have hv := Finset.mem_range.mp (Finset.mem_erase.mp (cols v)).2
        have high : 12≤w := by omega
        rw [point_above hu hv high]
        simp [inputRef,high,ioRv]
    rw [eq] at ev
    exact ev.trans ((sol _ (rows u) _ (cols v)).trans (table u v))
  cases eq : m p with
  | inl b =>
    have no := computes 0 0
    have yes := computes 0 1
    rw [eq] at no yes
    change b = false at no
    change b = true at yes
    simp_all
  | inr t =>
    let C : Circuit := ⟨qs,t⟩
    refine ⟨C,fun q hq => ⟨by simpa using (allowed q hq).1,(allowed q hq).2⟩,?_,?_⟩
    · change qs.length ≤ T.card + (5-M.card)
      have lim := Finset.card_le_card (Finset.filter_subset (fun w => w < p+1) T)
      change (adapter i M).length = 5-M.card at cost
      exact short.trans (by rw [cost,Nat.add_comm]; exact Nat.add_le_add_right lim _)
    · intro u v
      simpa [eq,ioRv,C,Circuit.eval,Circuit.wires,ioRun] using computes u v

end PEqualNP.Outside.L_meta_115541_aux.Crown

namespace PEqualNP.Outside.L_meta_115541_aux.Crown

open PEqualNP.Outside.L_meta_115541_aux.Abstract

theorem deleted_impossible {M T : Finset ℕ} {i p : ℕ} {g : Gates}
    (hi : i=2 ∨ i=3 ∨ i=4) (sub : M ⊆ Finset.range 5)
    (h0 : 0∈M) (h1 : 1∈M) (hiM : i∈M) (hg : Good 12 T g)
    (sol : PEqualNP.Outside.L_meta_115541_aux.Crown.Solves ((Finset.range 5).erase i) (M.erase i) T g p)
    (hc : T.card + (5-M.card) ≤ 10) : False := by
  obtain ⟨C,mono,size,rep⟩ := deleted_representation hi sub h0 h1 hiM hg sol
  exact PEqualNP.Outside.L_meta_115541_aux.FourLibrary.no_small C mono (size.trans hc) rep

end PEqualNP.Outside.L_meta_115541_aux.Crown

namespace PEqualNP.Outside.L_meta_115541_aux.Crown

open PEqualNP.Outside.L_meta_115541_aux.Abstract PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def renamedColumn (n w : ℕ) : ℕ := if n=5 then [4,3,2,0,1].getD w 0 else w

lemma renamedColumn_lt (n w : ℕ) (h : w<n) : renamedColumn n w < n := by
  by_cases eq : n=5
  · subst n
    interval_cases w <;> decide
  · simpa [renamedColumn,eq] using h

def toPhysical (v : Fin 5) : Fin 5 := ([3,4,2,1,0] : List (Fin 5)).getD v.val 0

lemma normalizedTable : ∀ u v : Fin 5,
    (32435687 : ℕ).testBit (5*u.val+(toPhysical v).val) = adj u.val v.val := by decide

def deletionWire (n j i : ℕ) := if i < n then lport i else if i < 2*n then rport (renamedColumn n (i-n))
  else if i < 2*n+j then i+2 else 1

theorem deletionWireLt (n j i : ℕ) : deletionWire n j i < 2*n+2+j := by
  have hcol (h : i-n<n) := renamedColumn_lt n (i-n) h
  unfold deletionWire lport rport; split_ifs <;> omega

def deletionArg (n j k : ℕ) (b : Bool) (l : List ℕ) :=
  (l[k]?.map (deletionWire n j)).getD (if b then 0 else 1)

theorem deletionArgLt (n j k : ℕ) (b : Bool) (l : List ℕ) : deletionArg n j k b l < 2*n+2+j := by
  unfold deletionArg
  cases l[k]? with
  | none => cases b <;> simp; omega
  | some i => exact deletionWireLt n j i

def deletionGate (n j : ℕ) (q : Gate) : Bool × ℕ × ℕ :=
  let b := match q.op with | .and => true | _ => false
  (b, deletionArg n j 0 b q.inputs, deletionArg n j 1 b q.inputs)

theorem deletionEval (n j : ℕ) (q : Gate) (V R : ℕ → Bool) (h0 : V 0 = true) (h1 : V 1 = false)
    (hv : ∀ i, V (deletionWire n j i) = R i) (hop : q.op = GateOp.and ∨ q.op = GateOp.or)
    (hq : q.inputs.length ≤ 2) :
    bin (deletionGate n j q).1 (V (deletionGate n j q).2.1) (V (deletionGate n j q).2.2) = q.op.eval (q.inputs.map R) := by
  rcases q with ⟨op,l⟩
  change op = _ ∨ op = _ at hop
  change l.length ≤ 2 at hq
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c,l⟩⟩⟩ <;> rcases hop with rfl | rfl <;>
    simp_all [deletionGate, deletionArg, bin, GateOp.eval]


lemma rawWireEq (j : ℕ) (w : Fin 10) : deletionWire 5 j w.val = deletionWire 5 0 w.val := by
  unfold deletionWire
  split_ifs <;> omega

lemma inputCoordinates : ∀ (u v : Fin 5) (w : Fin 10),
    point (Finset.range 5) u.val v.val (deletionWire 5 0 w.val) =
      (oneEach u (toPhysical v)).getD w.val false := by decide

theorem initial {s : ℕ} (hr : RepSizeAtMost
    (fun u v : Fin 5 => (32435687 : ℕ).testBit (5*u.val+v.val)) s) :
    ∃ S : Finset ℕ, ∃ g : Gates, ∃ o : ℕ, Good 12 S g ∧
      PEqualNP.Outside.L_meta_115541_aux.Crown.Solves (Finset.range 5) (Finset.range 5) S g o ∧ S.card ≤ s := by
  obtain ⟨C, hC, hc, hrep⟩ := hr
  let H := 2*5+2
  let S := Finset.Ico H (H + C.gates.length)
  let g : Gates := fun w => if h : w-H < C.gates.length then deletionGate 5 (w-H) C.gates[w-H] else (false,0,0)
  have good : Good H S g := by
    intro w hw
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hw
    have hj : w-H < C.gates.length := by omega
    simp only [g, dite_eq_left hj, deletionGate]
    have h : 2*5+2+(w-H) = w := by dsimp [H] at ha ⊢; omega
    exact ⟨ha, (deletionArgLt _ _ _ _ _).trans_le h.le, (deletionArgLt _ _ _ _ _).trans_le h.le⟩
  refine ⟨S, g, deletionWire 5 C.gates.length C.output, good, ?_, by simpa [S, Circuit.size] using hc⟩
  intro u hu v hv
  have hu' := Finset.mem_range.mp hu
  have hv' := Finset.mem_range.mp hv
  let U : Fin 5 := ⟨u,hu'⟩
  let Vn : Fin 5 := ⟨v,hv'⟩
  let V := toPhysical Vn
  let x := oneEach U V
  let p := point (Finset.range 5) u v
  have px (w : ℕ) : p w = decide (w = 0 ∨ w = lport u ∨ w = rport v) := by simp [p,point,hu,hv]
  have xl : x.length = 2*5 := by simp [x,oneEach]
  have lower (w : ℕ) (hw : w < H) : val S g p w = p w := vout (by simp [S, not_le.mpr hw])
  have h0 : val S g p 0 = true := by rw [lower 0 (by dsimp [H]; omega),px]; simp
  have h1 : val S g p 1 = false := by rw [lower 1 (by dsimp [H]; omega),px]; simp [lport,rport]
  have simw : ∀ w, val S g p (deletionWire 5 C.gates.length w) = (ioRun C.gates x).getD w false := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases hin : w < 2*5
      · have hwin : w < x.length := by omega
        rw [ioInput C.gates x w hwin]
        have eq := rawWireEq C.gates.length ⟨w,hin⟩
        have small := deletionWireLt 5 0 w
        rw [eq,lower _ (by dsimp [H]; omega)]
        exact inputCoordinates U Vn ⟨w,hin⟩
      · by_cases hw : w < 2*5+C.gates.length
        · let j := w-2*5
          have hj : j < C.gates.length := by dsimp [j]; omega
          have hwj : 2*5+j = w := by dsimp [j]; omega
          have hsub : w+2-H = j := by dsimp [H,j]; omega
          have hgp : g (w+2) = deletionGate 5 j C.gates[j] := by simp [g,hsub,hj]
          have hwm : w+2 ∈ S := by simp [S,H]; omega
          rw [deletionWire, ite_eq_right (by omega), ite_eq_right hin, ite_eq_left hw, vin good hwm, hgp]
          have hg := ioGate C.gates x j hj
          rw [xl, hwj] at hg
          rw [hg]
          apply deletionEval _ _ _ _ _ h0 h1 _ (by simpa using (hC _ (List.getElem_mem hj)).1) (hC _ (List.getElem_mem hj)).2
          intro i
          split_ifs with h
          · rw [← ih i h]; congr 1; unfold deletionWire; split_ifs <;> omega
          · have e : deletionWire 5 j i = 1 := by unfold deletionWire; split_ifs <;> omega
            rw [e,h1]
        · rw [deletionWire, ite_eq_right (by omega), ite_eq_right hin, ite_eq_right hw, h1,
            List.getD_eq_default _ _ (by rw [ioLen,xl]; omega)]
  rw [simw]
  change C.eval (oneEach U V) = _
  exact (hrep U V).trans (normalizedTable U Vn)


end PEqualNP.Outside.L_meta_115541_aux.Crown

namespace PEqualNP.Outside.L_meta_115541_aux.Crown

open PEqualNP.Outside.L_meta_115541_aux.Abstract

def rewired (g : Gates) (t b : Nat) : Gates := fun w =>
  ((g w).1, nrAlias t b (g w).2.1, nrAlias t b (g w).2.2)

lemma rewired_good {H S g t b} (hg : Good H S g) (hb : b < t) :
    Good H (S.erase t) (rewired g t b) := by
  intro w hw
  have hw' := hg w (Finset.mem_of_mem_erase hw)
  exact ⟨hw'.1,(nrAliasLe hb _).trans_lt hw'.2.1,(nrAliasLe hb _).trans_lt hw'.2.2⟩

lemma rewired_eval {H S g t b} (hg : Good H S g) (hb : b < t)
    (x : Nat → Bool) (same : val S g x t = val S g x b) (w : Nat) :
    val (S.erase t) (rewired g t b) x (nrAlias t b w) = val S g x w := by
  have good := rewired_good hg hb
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases eq : w = t
    · subst w
      simpa [nrAlias, Nat.ne_of_lt hb, same] using ih b hb
    · have fixed : nrAlias t b w = w := by simp [nrAlias,eq]
      rw [fixed]
      by_cases hw : w ∈ S
      · rw [vin good (Finset.mem_erase.mpr ⟨eq,hw⟩),vin hg hw]
        exact congrArg₂ (bin (g w).1) (ih _ (hg w hw).2.1) (ih _ (hg w hw).2.2)
      · rw [vout (by simp [hw] : w ∉ S.erase t),vout hw]

lemma necessary_reader {H S g o p} (hg : Good H S g) (out : o ≠ p)
    {x y : Nat → Bool} (agree : ∀ w, w ≠ p → x w = true → y w = true)
    (hx : val S g x o = true) (hy : val S g y o = false) :
    ∃ t ∈ S, crReads g t p := by
  by_contra h
  have h' := crCut hg (x:=x) (y:=y) (B:=fun w => w=p) (d:=o)
    (fun w hw _ => agree w hw)
    (fun w hw _ _ rd => (h ⟨w,hw,rd⟩).elim) (w:=o) (by omega) out hx
  simp_all

lemma remove_zero_reader {H S g o p} (hg : Good H S g) (hp : p < H)
    (reader : ∃ t ∈ S, crReads g t p) :
    ∃ T h q, Good H T h ∧ T.card + 1 = S.card ∧
      ∀ x : Nat → Bool, x p = false → val T h x q = val S g x o := by
  obtain ⟨t, ht, rd⟩ := reader
  obtain ⟨u, hu⟩ := crView rd
  obtain ⟨pt,ut⟩ := crLess hg ht hu
  let b := if (g t).1 then p else u
  have bt : b < t := by dsimp [b]; split <;> assumption
  refine ⟨S.erase t,rewired g t b,nrAlias t b o,rewired_good hg bt,Finset.card_erase_add_one ht,?_⟩
  intro x hx
  apply rewired_eval hg bt
  rw [crEval hg ht hu x]
  have pn : p ∉ S := fun mem => (Nat.not_le_of_lt hp) (hg p mem).1
  rw [vout pn,hx]
  cases tag : (g t).1 <;> simp [b,tag,bin,vout pn,hx]

def splitPair : Finset Nat := {0,1}
def withoutEnds (x : Nat → Bool) (w : Nat) := if w = 2 ∨ w = 5 then false else x w

lemma point_high {M : Finset Nat} {u v w : Nat} (hu : u < 5) (hv : v < 5) (hw : 12 ≤ w) :
    point M u v w = false := by
  unfold point
  apply decide_eq_false
  unfold lport rport
  omega

lemma compare_02 (w : Nat) (h : w ≠ 2) :
    point splitPair 0 2 w = true → point splitPair 2 2 w = true := by
  simp [point,splitPair,lport,rport] at *
  tauto

lemma compare_21 (w : Nat) (h : w ≠ 5) :
    point splitPair 2 1 w = true → point splitPair 2 2 w = true := by
  simp [point,splitPair,lport,rport] at *
  tauto

theorem save_two {S g o} (hg : Good 12 S g)
    (sol : Solves (Finset.range 5) splitPair S g o) :
    ∃ T h q, Good 12 T h ∧ T.card + 2 = S.card ∧
      ∀ x : Nat → Bool, x 2 = false → x 5 = false → val T h x q = val S g x o := by
  have atPoint (u v : Nat) (hu : u < 5) (hv : v < 5) :=
    sol u (Finset.mem_range.mpr hu) v (Finset.mem_range.mpr hv)
  have p02 : val S g (point splitPair 0 2) o = true := atPoint 0 2 (by decide) (by decide)
  have p21 : val S g (point splitPair 2 1) o = true := atPoint 2 1 (by decide) (by decide)
  have p22 : val S g (point splitPair 2 2) o = false := atPoint 2 2 (by decide) (by decide)
  have p23 : val S g (point splitPair 2 3) o = true := atPoint 2 3 (by decide) (by decide)
  have n2 : 2 ∉ S := fun h => (by omega : ¬12 ≤ 2) (hg 2 h).1
  have out2 : o ≠ 2 := by
    rintro rfl
    rw [vout n2] at p23
    contradiction
  obtain ⟨T,h,q,hg',ct,ev⟩ := remove_zero_reader (o:=o) hg (by decide : 2 < 12)
    (necessary_reader hg out2 compare_02 p02 p22)
  have q21 : val T h (point splitPair 2 1) q = true := (ev _ (by decide)).trans p21
  have q22 : val T h (point splitPair 2 2) q = false := (ev _ (by decide)).trans p22
  have q23 : val T h (point splitPair 2 3) q = true := (ev _ (by decide)).trans p23
  have n5 : 5 ∉ T := fun h => (by omega : ¬12 ≤ 5) (hg' 5 h).1
  have out5 : q ≠ 5 := by
    rintro rfl
    rw [vout n5] at q23
    contradiction
  obtain ⟨U,h',q',good,cu,ev'⟩ := remove_zero_reader (o:=q) hg' (by decide : 5 < 12)
    (necessary_reader hg' out5 compare_21 q21 q22)
  exact ⟨U,h',q',good,by omega,fun x hx hy => (ev' x hy).trans (ev x hx)⟩

def maskEnd (w : Nat) := if w = 2 ∨ w = 5 then 1 else w

lemma maskEnd_le (w : Nat) : maskEnd w ≤ w := by
  unfold maskEnd
  split_ifs <;> omega

def endGate (h : Gates) : Gates := fun w =>
  ((h w).1,maskEnd (h w).2.1,maskEnd (h w).2.2)

lemma endGate_good {T h} (hg : Good 12 T h) : Good 12 T (endGate h) := by
  intro w hw
  have d := hg w hw
  exact ⟨d.1,(maskEnd_le _).trans_lt d.2.1,(maskEnd_le _).trans_lt d.2.2⟩

lemma endGate_eval {T h} (hg : Good 12 T h) {x : Nat → Bool} (h1 : x 1 = false) (w : Nat) :
    val T (endGate h) x (maskEnd w) = val T h (withoutEnds x) w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases mem : w ∈ T
    · obtain ⟨hw,hl,hr⟩ := hg w mem
      have fx : maskEnd w = w := by simp [maskEnd,show w ≠ 2 by omega,show w ≠ 5 by omega]
      rw [fx,vin (endGate_good hg) mem,vin hg mem]
      exact congrArg₂ (bin (h w).1) (ih _ hl) (ih _ hr)
    · have one : 1 ∉ T := fun hm => (by decide : ¬12 ≤ 1) (hg 1 hm).1
      have no : maskEnd w ∉ T := by
        unfold maskEnd
        split <;> assumption
      rw [vout no,vout mem]
      unfold maskEnd withoutEnds
      split <;> simp_all

lemma coveredPos : ∀ i j : Fin 5, i ≠ j →
    ∃ u v : Fin 5, adj u v = true ∧ ∀ k : Fin 12,
      point splitPair u v k = true → withoutEnds (point ∅ i j) k = true := by decide +kernel

lemma coveredNeg : ∀ i : Fin 5,
    ∃ u v : Fin 5, adj u v = false ∧ ∀ k : Fin 12,
      withoutEnds (point ∅ i i) k = true → point splitPair u v k = true := by decide +kernel

lemma killedPair {S g o} (hg : Good 12 S g) (sol : Solves (Finset.range 5) splitPair S g o)
    (i j : Fin 5) : val S g (withoutEnds (point ∅ i j)) o = decide (i ≠ j) := by
  by_cases eq : i = j
  · subst j
    obtain ⟨u,v,hn,bound⟩ := coveredNeg i
    have off := (sol u (Finset.mem_range.mpr u.isLt) v (Finset.mem_range.mpr v.isLt)).trans hn
    rw [decide_eq_false (by simp)]
    by_contra ne
    have on : val S g (withoutEnds (point ∅ i i)) o = true := by cases e : val S g _ o <;> simp_all
    have along (w : Nat) (ok : withoutEnds (point ∅ i i) w = true) : point splitPair u v w = true := by
      by_cases hw : w < 12
      · exact bound ⟨w,hw⟩ ok
      · have high := point_high (M:=∅) i.isLt i.isLt (Nat.le_of_not_gt hw)
        simp [withoutEnds,high] at ok
    have wrong := crMono hg along on
    simp_all
  · obtain ⟨u,v,yes,bound⟩ := coveredPos i j eq
    have yes' := (sol u (Finset.mem_range.mpr u.isLt) v (Finset.mem_range.mpr v.isLt)).trans yes
    rw [decide_eq_true eq]
    apply crMono hg (x:=point splitPair u v) _ yes'
    intro w hw
    by_cases hw' : w < 12
    · exact bound ⟨w,hw'⟩ hw
    · rw [point_high u.isLt v.isLt (Nat.le_of_not_gt hw')] at hw
      contradiction

theorem mergedDiscount {S g o} (hg : Good 12 S g)
    (sol : Solves (Finset.range 5) splitPair S g o) :
    ∃ T h q, Good 12 T h ∧ PEqualNP.Outside.L_meta_115541_aux.Abstract.Solves (Finset.range 5) ∅ T h q ∧
      T.card + 2 = S.card := by
  obtain ⟨T,h,q,good,ct,ev⟩ := save_two hg sol
  refine ⟨T,endGate h,maskEnd q,endGate_good good,?_,ct⟩
  intro i hi j hj
  let u : Fin 5 := ⟨i, Finset.mem_range.mp hi⟩
  let v : Fin 5 := ⟨j, Finset.mem_range.mp hj⟩
  have one : point ∅ i j 1 = false := by
    unfold point
    apply decide_eq_false
    unfold lport rport
    omega
  rw [endGate_eval good one, ev _ (by simp [withoutEnds]) (by simp [withoutEnds])]
  simpa [u,v,Fin.ext_iff] using killedPair hg sol u v

end PEqualNP.Outside.L_meta_115541_aux.Crown

namespace PEqualNP.Outside.L_meta_115541_aux.Crown

-- The analytical threshold argument is specialized from the published L-meta-18163.
namespace ThresholdFive

def zeroGate (k : Fin 4) (a b : Bool) : Bool :=
  match k.val with
  | 0 => a && b
  | 1 => a || b
  | 2 => a && !b
  | _ => !a && b

theorem zeroGate_canalizes :
    ∀ k : Fin 4,
      (∃ b c : Bool, ∀ a : Bool, zeroGate k a b = c) ∧
      (∃ a c : Bool, ∀ b : Bool, zeroGate k a b = c) := by
  decide

abbrev Formula (n : Nat) := BinaryTree (Sum (Fin n) Bool)

def formEval {n : Nat} : Formula n → (Fin n → Bool) → Bool
  | .nil, _ => false
  | .node (.inl i) _ _, x => x i
  | .node (.inr false) l r, x => formEval l x || formEval r x
  | .node (.inr true) l r, x => formEval l x && formEval r x

def singleInput {n : Nat} (i : Fin n) : Fin n → Bool :=
  fun j => decide (j = i)

def pairInput {n : Nat} (i j : Fin n) : Fin n → Bool :=
  fun k => decide (k = i ∨ k = j)

def formOcc {n : Nat} : Formula n → Fin n → Nat
  | .nil, _ => 0
  | .node (.inl j) _ _, i => if j = i then 1 else 0
  | .node (.inr _) l r, i => formOcc l i + formOcc r i

def formCut {n : Nat} (l r : Formula n) (i : Fin n) : Option Bool :=
  match formEval l (singleInput i), formEval r (singleInput i) with
  | true, false => some false
  | false, true => some true
  | _, _ => none

def formCuts {n : Nat} : Formula n → List (Fin n → Option Bool)
  | .nil => []
  | .node (.inl _) _ _ => []
  | .node (.inr false) l r => formCuts l ++ formCuts r
  | .node (.inr true) l r => formCut l r :: (formCuts l ++ formCuts r)

def formDegree {n : Nat} (t : Formula n) (i : Fin n) : Nat :=
  (formCuts t).countP fun c => (c i).isSome

theorem form_charge {n : Nat} (t : Formula n) (i : Fin n) :
    formDegree t i + (formEval t (singleInput i)).toNat ≤ formOcc t i := by
  induction t with
  | nil => simp [formDegree, formCuts, formEval, formOcc]
  | node a l r hl hr =>
    cases a with
    | inl j =>
      by_cases h : j = i <;>
        simp [formDegree, formCuts, formEval, formOcc, singleInput, h]
    | inr op =>
      cases op <;>
        cases el : formEval l (singleInput i) <;>
        cases er : formEval r (singleInput i) <;>
        simp [formDegree, formCuts, formEval, formOcc, formCut, el, er,
          List.countP_append] at * <;> omega

theorem form_pair_separator {n : Nat} (t : Formula n) (i j : Fin n)
    (hp : formEval t (pairInput i j) = true)
    (hi : formEval t (singleInput i) = false)
    (hj : formEval t (singleInput j) = false) :
    ∃ c ∈ formCuts t,
      (c i = some false ∧ c j = some true) ∨
      (c i = some true ∧ c j = some false) := by
  induction t with
  | nil => simp [formEval] at hp
  | node a l r hl hr =>
    cases a with
    | inl k =>
      simp [formEval, pairInput] at hp
      simp [formEval, singleInput] at hi hj
      rcases hp with hp | hp
      · exact (hi hp).elim
      · exact (hj hp).elim
    | inr op =>
      cases op with
      | false =>
        simp only [formEval, Bool.or_eq_true] at hp
        simp only [formEval, Bool.or_eq_false_iff] at hi hj
        rcases hp with hp | hp
        · obtain ⟨c, hc, hs⟩ := hl hp hi.1 hj.1
          exact ⟨c, by simp [formCuts, hc], hs⟩
        · obtain ⟨c, hc, hs⟩ := hr hp hi.2 hj.2
          exact ⟨c, by simp [formCuts, hc], hs⟩
      | true =>
        simp only [formEval, Bool.and_eq_true] at hp
        have liftL (hli : formEval l (singleInput i) = false)
            (hlj : formEval l (singleInput j) = false) :
            ∃ c ∈ formCuts (.node (.inr true) l r),
              (c i = some false ∧ c j = some true) ∨
              (c i = some true ∧ c j = some false) := by
          obtain ⟨c, hc, hs⟩ := hl hp.1 hli hlj
          exact ⟨c, by simp [formCuts, hc], hs⟩
        have liftR (hri : formEval r (singleInput i) = false)
            (hrj : formEval r (singleInput j) = false) :
            ∃ c ∈ formCuts (.node (.inr true) l r),
              (c i = some false ∧ c j = some true) ∨
              (c i = some true ∧ c j = some false) := by
          obtain ⟨c, hc, hs⟩ := hr hp.2 hri hrj
          exact ⟨c, by simp [formCuts, hc], hs⟩
        cases eli : formEval l (singleInput i) with
        | false =>
          cases elj : formEval l (singleInput j) with
          | false => exact liftL eli elj
          | true =>
            have erj : formEval r (singleInput j) = false := by
              simpa [formEval, elj] using hj
            cases eri : formEval r (singleInput i) with
            | false => exact liftR eri erj
            | true =>
              refine ⟨formCut l r, by simp [formCuts], Or.inr ?_⟩
              simp [formCut, eli, elj, eri, erj]
        | true =>
          have eri : formEval r (singleInput i) = false := by
            simpa [formEval, eli] using hi
          cases erj : formEval r (singleInput j) with
          | false => exact liftR eri erj
          | true =>
            have elj : formEval l (singleInput j) = false := by
              simpa [formEval, erj] using hj
            refine ⟨formCut l r, by simp [formCuts], Or.inl ?_⟩
            simp [formCut, eli, elj, eri, erj]

open scoped BigOperators

def cCube {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (b : α → Bool) : Finset (α → Bool) :=
  Fintype.piFinset fun a => if a ∈ s then {b a} else Finset.univ

theorem cCubeMember {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (b f : α → Bool) :
    f ∈ cCube s b ↔ ∀ a ∈ s, f a = b a := by
  simp only [cCube, Fintype.mem_piFinset]
  constructor
  · intro h a ha
    simpa only [ite_eq_left ha, Finset.mem_singleton] using h a
  · intro h a
    by_cases ha : a ∈ s
    · simpa only [ite_eq_left ha, Finset.mem_singleton] using h a ha
    · simp only [ite_eq_right ha, Finset.mem_univ]

theorem cCubeCard {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (b : α → Bool) :
    (cCube s b).card = ∏ a : α, if a ∈ s then 1 else 2 := by
  rw [cCube, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro a ha
  by_cases hs : a ∈ s <;> simp [hs]

theorem cCubeVolume {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (b : α → Bool) :
    (cCube s b).card * 2 ^ s.card = 2 ^ Fintype.card α := by
  rw [cCubeCard]
  have hs : (∏ a : α, if a ∈ s then 2 else 1) = 2 ^ s.card := by simp
  rw [← hs, ← Finset.prod_mul_distrib]
  have he : (∏ a : α, (if a ∈ s then 1 else 2) * (if a ∈ s then 2 else 1)) =
      ∏ _a : α, 2 := by
    apply Finset.prod_congr rfl
    intro a ha
    by_cases h : a ∈ s <;> simp [h]
  rw [he]
  simp

theorem cCubeQuarter {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (b : α → Bool) (hs : s.card ≤ 2) :
    2 ^ Fintype.card α ≤ (cCube s b).card * 4 := by
  have hpow : 2 ^ s.card ≤ 4 := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hs
  calc
    2 ^ Fintype.card α = (cCube s b).card * 2 ^ s.card := (cCubeVolume s b).symm
    _ ≤ (cCube s b).card * 4 := Nat.mul_le_mul_left _ hpow

theorem cFiveSeparatedImpossible {α : Type*} [Fintype α] [DecidableEq α]
    (s : Fin 5 → Finset α) (b : Fin 5 → α → Bool)
    (small : ∀ i, (s i).card ≤ 2)
    (separates : ∀ i j, i ≠ j → ∃ a, a ∈ s i ∧ a ∈ s j ∧ b i a ≠ b j a) :
    False := by
  classical
  have hd : ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint
      (fun i => cCube (s i) (b i)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro f hfi hfj
    obtain ⟨a, hai, haj, hab⟩ := separates i j hij
    have hia := (cCubeMember (s i) (b i) f).mp hfi a hai
    have hja := (cCubeMember (s j) (b j) f).mp hfj a haj
    exact hab (hia.symm.trans hja)
  have upper : (∑ i : Fin 5, (cCube (s i) (b i)).card) ≤ 2 ^ Fintype.card α := by
    rw [← Finset.card_biUnion hd]
    have h := Finset.card_le_univ
      ((Finset.univ : Finset (Fin 5)).biUnion fun i => cCube (s i) (b i))
    simpa using h
  have lower : 5 * 2 ^ Fintype.card α ≤
      (∑ i : Fin 5, (cCube (s i) (b i)).card) * 4 := by
    calc
      5 * 2 ^ Fintype.card α = ∑ _i : Fin 5, 2 ^ Fintype.card α := by simp
      _ ≤ ∑ i : Fin 5, (cCube (s i) (b i)).card * 4 := by
        apply Finset.sum_le_sum
        intro i hi
        exact cCubeQuarter (s i) (b i) (small i)
      _ = (∑ i : Fin 5, (cCube (s i) (b i)).card) * 4 :=
        (Finset.sum_mul _ _ _).symm
  have hp : 0 < 2 ^ Fintype.card α := Nat.pow_pos (by decide)
  omega

theorem no_readtwice_five (t : Formula 5)
    (hocc : ∀ i, formOcc t i ≤ 2)
    (hs : ∀ i, formEval t (singleInput i) = false)
    (hp : ∀ i j, i ≠ j → formEval t (pairInput i j) = true) : False := by
  let L := formCuts t
  let s : Fin 5 → Finset (Fin L.length) := fun i =>
    Finset.univ.filter fun k => ((L.get k) i).isSome
  let b : Fin 5 → Fin L.length → Bool := fun i k => ((L.get k) i).getD false
  apply cFiveSeparatedImpossible s b
  · intro i
    have hcard : (s i).card = formDegree t i := by
      simpa [s, formDegree, L, List.ofFn_get] using
        (List.countP_ofFn (List.get L) (fun c => (c i).isSome)).symm
    rw [hcard]
    have hc := form_charge t i
    have ho := hocc i
    omega
  · intro i j hij
    obtain ⟨c, hc, hsep⟩ := form_pair_separator t i j (hp i j hij) (hs i) (hs j)
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hc
    change (formCuts t)[k.val] = c at hk
    rcases hsep with ⟨hci, hcj⟩ | ⟨hci, hcj⟩
    · refine ⟨k, ?_, ?_, ?_⟩ <;> simp [s, b, L, hk, hci, hcj]
    · refine ⟨k, ?_, ?_, ?_⟩ <;> simp [s, b, L, hk, hci, hcj]

section Generic
variable {α : Type} {β : Type}

def UC (G : Fin 4 → α → α → α) (A : Fin 4 → Prop) : ℕ → (α → Prop) → α → Prop
  | 0, S, f => S f
  | t + 1, S, f => UC G A t S f ∨
      ∃ k a b, A k ∧ S a ∧ S b ∧ UC G A t (fun w => w = G k a b ∨ S w) f

theorem UC_monoS (G : Fin 4 → α → α → α) (A : Fin 4 → Prop) :
    ∀ (t : ℕ) (S S' : α → Prop) (f : α), (∀ w, S w → S' w) → UC G A t S f → UC G A t S' f
  | 0, _, _, f, h, hu => h f hu
  | t + 1, S, S', f, h, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (UC_monoS G A t S S' f h hu)
    · exact Or.inr ⟨k, a, b, hk, h a ha, h b hb,
        UC_monoS G A t _ _ f (fun w hw => hw.imp id (h w)) hu⟩

theorem UC_le {G : Fin 4 → α → α → α} {A : Fin 4 → Prop} {t t' : ℕ} {S : α → Prop} {f : α}
    (h : t ≤ t') (hu : UC G A t S f) : UC G A t' S f := by
  induction h with
  | refl => exact hu
  | step _ ih => exact Or.inl ih

theorem UC_gate {G : Fin 4 → α → α → α} {A : Fin 4 → Prop} {t : ℕ} {S : α → Prop} {f : α}
    (k : Fin 4) (a b : α) (hk : A k) (ha : S a) (hb : S b)
    (hu : UC G A t (fun w => w = G k a b ∨ S w) f) : UC G A (t + 1) S f :=
  Or.inr ⟨k, a, b, hk, ha, hb, hu⟩

theorem UC_map {G : Fin 4 → α → α → α} {G' : Fin 4 → β → β → β} {A : Fin 4 → Prop} (e : α → β)
    (he : ∀ k a b, e (G k a b) = G' k (e a) (e b)) :
    ∀ (t : ℕ) (S : α → Prop) (S' : β → Prop) (f : α), (∀ w, S w → S' (e w)) →
      UC G A t S f → UC G' A t S' (e f)
  | 0, _, _, f, h, hu => h f hu
  | t + 1, S, S', f, h, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (UC_map e he t S S' f h hu)
    · refine Or.inr ⟨k, e a, e b, hk, h a ha, h b hb, UC_map e he t _ _ f ?_ hu⟩
      intro w hw
      rcases hw with rfl | hw
      · exact Or.inl (he k a b)
      · exact Or.inr (h w hw)

def TR (G : Fin 4 → α → α → α) (C : Fin 4 → α → α → Prop) (ys : List α) (t : ℕ)
    (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 ys →
    (∀ s xs zs, List.Perm xs zs → P s xs → P s zs) →
    (∀ s a b r (k : Fin 4) (u : ℕ), C k a b →
      P s (List.replicate (u + 1) (G k a b) ++ r) → P (s + 1) (a :: b :: r)) →
    P t ws

section Run
variable {G : Fin 4 → α → α → α} {C : Fin 4 → α → α → Prop} {ys : List α}

theorem TR.done : TR G C ys 0 ys := fun _ d _ _ => d

theorem TR.perm {s : ℕ} {xs zs : List α} (p : List.Perm xs zs) (h : TR G C ys s xs) :
    TR G C ys s zs := fun P d q st => q s xs zs p (h P d q st)

theorem TR.step {s : ℕ} {a b : α} {r : List α} (k : Fin 4) (u : ℕ) (hc : C k a b)
    (h : TR G C ys s (List.replicate (u + 1) (G k a b) ++ r)) :
    TR G C ys (s + 1) (a :: b :: r) := fun P d q st => st s a b r k u hc (h P d q st)

theorem TR.ind {P : ℕ → List α → Prop} {t : ℕ} {ws : List α} (h : TR G C ys t ws)
    (d : P 0 ys)
    (p : ∀ s xs zs, List.Perm xs zs → TR G C ys s xs → P s xs → P s zs)
    (st : ∀ s a b r (k : Fin 4) (u : ℕ), C k a b →
      TR G C ys s (List.replicate (u + 1) (G k a b) ++ r) →
      P s (List.replicate (u + 1) (G k a b) ++ r) → P (s + 1) (a :: b :: r)) : P t ws :=
  (h (fun s xs => TR G C ys s xs ∧ P s xs) ⟨TR.done, d⟩
    (fun s xs zs hp hx => ⟨TR.perm hp hx.1, p s xs zs hp hx.1 hx.2⟩)
    (fun s a b r k u hc hx => ⟨TR.step k u hc hx.1, st s a b r k u hc hx.1 hx.2⟩)).2

theorem TR.inv {t : ℕ} {ws : List α} (h : TR G C ys t ws) :
    (t = 0 → List.Perm ws ys) ∧
    (∀ s, t = s + 1 → ∃ (k : Fin 4) (u : ℕ) (a b : α) (r : List α), C k a b ∧
      List.Perm ws (a :: b :: r) ∧ TR G C ys s (List.replicate (u + 1) (G k a b) ++ r)) := by
  refine TR.ind (P := fun t ws => (t = 0 → List.Perm ws ys) ∧
    (∀ s, t = s + 1 → ∃ (k : Fin 4) (u : ℕ) (a b : α) (r : List α), C k a b ∧
      List.Perm ws (a :: b :: r) ∧ TR G C ys s (List.replicate (u + 1) (G k a b) ++ r))) h
    ⟨fun _ => List.Perm.refl _, fun s hs => by omega⟩ ?_ ?_
  · intro s xs zs hp _ ih
    refine ⟨fun h0 => hp.symm.trans (ih.1 h0), fun s' hs => ?_⟩
    obtain ⟨k, u, a, b, r, hc, hq, hr⟩ := ih.2 s' hs
    exact ⟨k, u, a, b, r, hc, hp.symm.trans hq, hr⟩
  · intro s a b r k u hc hr _
    refine ⟨fun h0 => by omega, fun s' hs => ?_⟩
    have : s = s' := by omega
    subst this
    exact ⟨k, u, a, b, r, hc, List.Perm.refl _, hr⟩

theorem TR.len {t : ℕ} {ws : List α} (h : TR G C ys t ws) : ws.length ≤ t + ys.length := by
  refine TR.ind (P := fun t ws => ws.length ≤ t + ys.length) h (by simp) ?_ ?_
  · intro s xs zs hp _ ih
    rw [← hp.length_eq]; exact ih
  · intro s a b r k u _ _ ih
    simp only [List.length_append, List.length_replicate, List.length_cons] at ih ⊢
    omega

theorem TR.monoC {C' : Fin 4 → α → α → Prop} (hC : ∀ k a b, C k a b → C' k a b) {t : ℕ}
    {ws : List α} (h : TR G C ys t ws) : TR G C' ys t ws :=
  TR.ind (P := fun t ws => TR G C' ys t ws) h TR.done (fun _ _ _ hp _ ih => TR.perm hp ih)
    (fun _ _ _ _ k u hc _ ih => TR.step k u (hC _ _ _ hc) ih)

end Run

def strictC (G : Fin 4 → α → α → α) (z : α) (A : Fin 4 → Prop) (I : α → Prop) :
    Fin 4 → α → α → Prop :=
  fun k a b => A k ∧ I a ∧ I b ∧ a ≠ b ∧ G k a b ≠ a ∧ G k a b ≠ b ∧ G k a b ≠ z

theorem normalize [DecidableEq α] (G : Fin 4 → α → α → α) (z : α) (A : Fin 4 → Prop)
    (I : α → Prop) (hI : ∀ k a b, I a → I b → I (G k a b))
    (hz1 : ∀ k b, G k z b = z ∨ G k z b = b) (hz2 : ∀ k a, G k a z = z ∨ G k a z = a)
    (hd : ∀ k a, G k a a = z ∨ G k a a = a) :
    ∀ (t : ℕ) (S : α → Prop) (f : α), (∀ w, S w → I w) → f ≠ z → UC G A t S f →
      ∃ t', t' ≤ t ∧ ∃ ws : List α, (∀ w ∈ ws, S w ∧ w ≠ z) ∧
        TR G (strictC G z A I) [f] t' ws
  | 0, S, f, _, hf, hu => ⟨0, le_rfl, [f], by simpa using ⟨hu, hf⟩, TR.done⟩
  | t + 1, S, f, hS, hf, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · obtain ⟨t', ht, ws, hws, hr⟩ := normalize G z A I hI hz1 hz2 hd t S f hS hf hu
      exact ⟨t', by omega, ws, hws, hr⟩
    · obtain ⟨t', ht, ws, hws, hr⟩ := normalize G z A I hI hz1 hz2 hd t _ f (by
        rintro w (rfl | hw)
        · exact hI k a b (hS a ha) (hS b hb)
        · exact hS w hw) hf hu
      by_cases hg : S (G k a b)
      · refine ⟨t', by omega, ws, fun w hw => ⟨?_, (hws w hw).2⟩, hr⟩
        rcases (hws w hw).1 with rfl | h
        · exact hg
        · exact h
      by_cases hc : G k a b ∈ ws
      · have hgz : G k a b ≠ z := (hws _ hc).2
        have hga : G k a b ≠ a := fun h => hg (by rw [h]; exact ha)
        have hgb : G k a b ≠ b := fun h => hg (by rw [h]; exact hb)
        have hab : a ≠ b := by
          rintro rfl
          rcases hd k a with h | h
          · exact hgz h
          · exact hga h
        have haz : a ≠ z := by
          rintro rfl
          rcases hz1 k b with h | h
          · exact hgz h
          · exact hgb h
        have hbz : b ≠ z := by
          rintro rfl
          rcases hz2 k a with h | h
          · exact hgz h
          · exact hga h
        obtain ⟨u, hu1⟩ : ∃ u, List.count (G k a b) ws = u + 1 :=
          ⟨List.count (G k a b) ws - 1, by have := List.count_pos_iff.2 hc; omega⟩
        have hperm : ws.Perm (List.replicate (u + 1) (G k a b) ++ ws.filter (· ≠ G k a b)) := by
          rw [← hu1, ← List.filter_eq]
          have := List.filter_append_perm (fun x => decide (x = G k a b)) ws
          refine this.symm.trans ?_
          simp
        refine ⟨t' + 1, by omega, a :: b :: ws.filter (· ≠ G k a b), ?_,
          TR.step k u ⟨hk, hS a ha, hS b hb, hab, hga, hgb, hgz⟩ (TR.perm hperm hr)⟩
        intro w hw
        simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hw
        rcases hw with rfl | rfl | ⟨hw, hne⟩
        · exact ⟨ha, haz⟩
        · exact ⟨hb, hbz⟩
        · rcases (hws w hw).1 with h | h
          · exact absurd h hne
          · exact ⟨h, (hws w hw).2⟩
      · refine ⟨t', by omega, ws, fun w hw => ⟨?_, (hws w hw).2⟩, hr⟩
        rcases (hws w hw).1 with rfl | h
        · exact absurd hw hc
        · exact h

theorem TR.map {G : Fin 4 → α → α → α} {G' : Fin 4 → β → β → β} {C : Fin 4 → α → α → Prop}
    {C' : Fin 4 → β → β → Prop} (e : α → β) (he : ∀ k a b, e (G k a b) = G' k (e a) (e b))
    (hC : ∀ k a b, C k a b → C' k (e a) (e b)) {ys : List α} {t : ℕ} {ws : List α}
    (h : TR G C ys t ws) : TR G' C' (ys.map e) t (ws.map e) := by
  refine TR.ind (P := fun t ws => TR G' C' (ys.map e) t (ws.map e)) h TR.done
    (fun _ _ _ hp _ ih => TR.perm (hp.map e) ih) ?_
  intro s a b r k u hc _ ih
  rw [List.map_append, List.map_replicate, he] at ih
  exact TR.step k u (hC _ _ _ hc) ih

theorem TR.rel {G : Fin 4 → α → α → α} {A : Fin 4 → Prop} (R : α → α → Prop)
    (hR : ∀ k a a' b b', R a a' → R b b' → R (G k a b) (G k a' b')) {ys : List α} {t : ℕ}
    {ws : List α} (h : TR G (fun k _ _ => A k) ys t ws) :
    ∀ ws', List.Forall₂ R ws ws' →
      ∃ ys', List.Forall₂ R ys ys' ∧ TR G (fun k _ _ => A k) ys' t ws' := by
  refine TR.ind (P := fun t ws => ∀ ws', List.Forall₂ R ws ws' →
      ∃ ys', List.Forall₂ R ys ys' ∧ TR G (fun k _ _ => A k) ys' t ws') h
    (fun ws' hw => ⟨ws', hw, TR.done⟩) ?_ ?_
  · intro s xs zs hp _ ih zs' hz
    obtain ⟨xs', hx, hp'⟩ := List.perm_comp_forall₂ hp hz
    obtain ⟨ys', hy, hr⟩ := ih xs' hx
    exact ⟨ys', hy, TR.perm hp' hr⟩
  · intro s a b r k u hc _ ih ws' hw
    obtain ⟨a', t1, ha, ht1, rfl⟩ := List.forall₂_cons_left_iff.1 hw
    obtain ⟨b', r', hb, hr', rfl⟩ := List.forall₂_cons_left_iff.1 ht1
    have h1 : List.Forall₂ R (List.replicate (u + 1) (G k a b) ++ r)
        (List.replicate (u + 1) (G k a' b') ++ r') := by
      refine List.rel_append ?_ hr'
      generalize u + 1 = n
      induction n with
      | zero => exact List.Forall₂.nil
      | succ n ih => exact List.Forall₂.cons (hR k a a' b b' ha hb) ih
    obtain ⟨ys', hy, hrun⟩ := ih _ h1
    exact ⟨ys', hy, TR.step k u hc hrun⟩

end Generic

abbrev BF := (Fin 5 → Bool) → Bool

def gF (k : Fin 4) (a b : BF) : BF := fun x => zeroGate k (a x) (b x)

def var (i : Fin 5) : BF := fun x => x i

def gM (k a b : ℕ) : ℕ :=
  match k with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)

def gN (k : Fin 4) (a b : ℕ) : ℕ := gM k.val a b

theorem gN_testBit (k : Fin 4) (a b i : ℕ) :
    (gN k a b).testBit i = zeroGate k (a.testBit i) (b.testBit i) := by
  fin_cases k <;>
    simp [gN, gM, zeroGate, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit i <;> cases b.testBit i <;> rfl

theorem gN_zero_left (k : Fin 4) (b : ℕ) : gN k 0 b = 0 ∨ gN k 0 b = b := by
  fin_cases k <;> simp [gN, gM]

theorem gN_zero_right (k : Fin 4) (a : ℕ) : gN k a 0 = 0 ∨ gN k a 0 = a := by
  fin_cases k <;> simp [gN, gM]

theorem gN_self (k : Fin 4) (a : ℕ) : gN k a a = 0 ∨ gN k a a = a := by
  fin_cases k <;> simp [gN, gM]

theorem gN_lt (k : Fin 4) (a b : ℕ) (ha : a < 1024) (hb : b < 1024) : gN k a b < 1024 := by
  apply Nat.lt_pow_two_of_testBit (n := 10)
  intro i hi
  have hp : (1024 : ℕ) ≤ 2 ^ i :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (show 0 < 2 by norm_num) hi)
  rw [gN_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hp),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hp)]
  fin_cases k <;> rfl

def enc {ρ : Type} (w : ρ → Bool) : List ρ → ℕ
  | [] => 0
  | p :: t => Nat.bit (w p) (enc w t)

theorem enc_testBit {ρ : Type} (w : ρ → Bool) : ∀ (l : List ρ) (j : ℕ),
    (enc w l).testBit j = (l.map w).getD j false
  | [], j => by simp [enc]
  | p :: t, 0 => by simp [enc]
  | p :: t, j + 1 => by simp [enc, Nat.testBit_bit_succ, enc_testBit w t j]

theorem enc_gate {ρ : Type} (k : Fin 4) (a b : ρ → Bool) (l : List ρ) :
    enc (fun r => zeroGate k (a r) (b r)) l = gN k (enc a l) (enc b l) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [gN_testBit, enc_testBit, enc_testBit, enc_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    fin_cases k <;> rfl

theorem enc_gF (k : Fin 4) (a b : BF) (l : List (Fin 5 → Bool)) :
    enc (gF k a b) l = gN k (enc a l) (enc b l) := enc_gate k a b l

theorem enc_lt {ρ : Type} (w : ρ → Bool) (l : List ρ) : enc w l < 2 ^ l.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [enc_testBit, List.getD_eq_default _ _ (by simp; omega)]

theorem TRN_det {C : Fin 4 → ℕ → ℕ → Prop} {y : ℕ} {s : ℕ} {ws : List ℕ}
    (h : TR gN C [y] s ws) (i j : ℕ) :
    (∀ t ∈ ws, t.testBit i = t.testBit j) → y.testBit i = y.testBit j := by
  refine TR.ind (P := fun _ ws => (∀ t ∈ ws, t.testBit i = t.testBit j) →
    y.testBit i = y.testBit j) h (fun h => h y (by simp)) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht, gN_testBit, gN_testBit, hz a (by simp), hz b (by simp)]
    · exact hz t (by simp [ht])

theorem TRN_zp {C : Fin 4 → ℕ → ℕ → Prop} {y : ℕ} {s : ℕ} {ws : List ℕ}
    (h : TR gN C [y] s ws) (i : ℕ) :
    (∀ t ∈ ws, t.testBit i = false) → y.testBit i = false := by
  refine TR.ind (P := fun _ ws => (∀ t ∈ ws, t.testBit i = false) →
    y.testBit i = false) h (fun h => h y (by simp)) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht, gN_testBit, hz a (by simp), hz b (by simp)]
      fin_cases k <;> rfl
    · exact hz t (by simp [ht])

def sg (p t : ℕ) : ℕ := if t.testBit p then t ^^^ 1023 else t

def covB (f : ℕ → ℕ) (ws : List ℕ) : Bool :=
  ws.foldl (fun acc t => acc ||| f t) 0 &&& 1008 == 1008

def cov (ws : List ℕ) : Bool :=
  covB id ws && covB (sg 0) ws && covB (sg 1) ws && covB (sg 2) ws && covB (sg 3) ws

theorem fold_bit (f : ℕ → ℕ) (i : ℕ) : ∀ (ws : List ℕ) (a : ℕ),
    (ws.foldl (fun acc t => acc ||| f t) a).testBit i =
      (a.testBit i || ws.any fun t => (f t).testBit i)
  | [], a => by simp
  | t :: ws, a => by
    rw [List.foldl_cons, fold_bit f i ws, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem covB_iff (f : ℕ → ℕ) (ws : List ℕ) :
    covB f ws = true ↔
      ∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ ws, (f t).testBit i = true := by
  unfold covB
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    have h1 := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_and, hi, Bool.and_true, fold_bit, Nat.zero_testBit, Bool.false_or,
      List.any_eq_true] at h1
    exact h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : (1008 : ℕ).testBit i
    · simp
    · rw [Bool.and_true, fold_bit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
      exact h i hi

theorem sg_bit (p t i : ℕ) (hi : (1008 : ℕ).testBit i = true) :
    (sg p t).testBit i = (t.testBit i != t.testBit p) := by
  have h1023 : (1023 : ℕ).testBit i = true := by
    have hlt : i < 10 := by
      by_contra hc
      have h2 : (1008 : ℕ) < 2 ^ i :=
        lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc))
      rw [Nat.testBit_lt_two_pow h2] at hi
      exact Bool.noConfusion hi
    interval_cases i <;> rfl
  have e : (sg p t).testBit i =
      if t.testBit p = true then (t.testBit i ^^ true) else t.testBit i := by
    unfold sg
    split_ifs with h
    · rw [Nat.testBit_xor, h1023]
    · rfl
  rw [e]
  cases t.testBit i <;> cases t.testBit p <;> rfl

theorem TRN_cov {C : Fin 4 → ℕ → ℕ → Prop} {s : ℕ} {ws : List ℕ}
    (h : TR gN C [1008] s ws) : cov ws = true := by
  have hd := TRN_det h
  have hz := TRN_zp h
  have k1 : ∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ ws, (id t).testBit i = true := by
    intro i hi
    by_contra hc
    have h1 : ∀ t ∈ ws, t.testBit i = false := by
      intro t ht
      by_contra h2
      exact hc ⟨t, ht, by simpa using h2⟩
    rw [hz i h1] at hi
    exact Bool.noConfusion hi
  have k2 : ∀ p, (1008 : ℕ).testBit p = false → ∀ i, (1008 : ℕ).testBit i = true →
      ∃ t ∈ ws, (sg p t).testBit i = true := by
    intro p hp i hi
    by_contra hc
    have h1 : ∀ t ∈ ws, t.testBit i = t.testBit p := by
      intro t ht
      by_contra h2
      refine hc ⟨t, ht, ?_⟩
      rw [sg_bit p t i hi]
      simpa using h2
    rw [hd i p h1, hp] at hi
    exact Bool.noConfusion hi
  simp only [cov, Bool.and_eq_true, covB_iff]
  exact ⟨⟨⟨⟨k1, k2 0 (by decide)⟩, k2 1 (by decide)⟩, k2 2 (by decide)⟩, k2 3 (by decide)⟩

def tryG (g a b : ℕ) (f : ℕ → Bool) : Bool :=
  match g with
  | 0 => false
  | g' + 1 => g' + 1 != a && g' + 1 != b && f (g' + 1)

theorem tryG_iff (g a b : ℕ) (f : ℕ → Bool) :
    tryG g a b f = true ↔ g ≠ 0 ∧ g ≠ a ∧ g ≠ b ∧ f g = true := by
  cases g <;> simp [tryG, and_assoc]

def search : ℕ → List ℕ → Bool
  | 0, ws => decide (ws = [1008])
  | s + 1, ws =>
    decide (ws.length ≤ s + 2) && cov ws &&
      ws.dedup.any fun a => ws.dedup.any fun b => decide (a < b) &&
        [0, 1, 2, 3].any fun k =>
          tryG (gM k a b) a b fun g =>
            (List.range (s + 3 - ws.length)).any fun u =>
              search s (List.replicate (u + 1) g ++ (ws.erase a).erase b)

theorem search_succ (s : ℕ) (ws : List ℕ) :
    search (s + 1) ws = true ↔ ws.length ≤ s + 2 ∧ cov ws = true ∧
      ∃ a ∈ ws, ∃ b ∈ ws, a < b ∧ ∃ k, k < 4 ∧ gM k a b ≠ 0 ∧ gM k a b ≠ a ∧ gM k a b ≠ b ∧
        ∃ u, u < s + 3 - ws.length ∧
          search s (List.replicate (u + 1) (gM k a b) ++ (ws.erase a).erase b) = true := by
  simp only [search, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_dedup,
    tryG_iff, List.mem_range, and_assoc]
  constructor
  · rintro ⟨h1, h2, a, ha, b, hb, hab, k, hk, h3⟩
    refine ⟨h1, h2, a, ha, b, hb, hab, k, ?_, h3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  · rintro ⟨h1, h2, a, ha, b, hb, hab, k, hk, h3⟩
    refine ⟨h1, h2, a, ha, b, hb, hab, k, ?_, h3⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem cov_perm {xs zs : List ℕ} (hp : xs.Perm zs) (h : cov xs = true) : cov zs = true := by
  simp only [cov, Bool.and_eq_true, covB_iff] at h ⊢
  have key : ∀ f : ℕ → ℕ,
      (∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ xs, (f t).testBit i = true) →
      ∀ i, (1008 : ℕ).testBit i = true → ∃ t ∈ zs, (f t).testBit i = true :=
    fun f hf i hi => let ⟨t, ht, h3⟩ := hf i hi; ⟨t, hp.mem_iff.1 ht, h3⟩
  exact ⟨⟨⟨⟨key _ h.1.1.1.1, key _ h.1.1.1.2⟩, key _ h.1.1.2⟩, key _ h.1.2⟩, key _ h.2⟩

theorem search_perm : ∀ (s : ℕ) (xs zs : List ℕ), xs.Perm zs → search s xs = true →
    search s zs = true
  | 0, xs, zs, hp, h => by
    simp only [search, decide_eq_true_eq] at h ⊢
    subst h
    exact List.perm_singleton.1 hp.symm
  | s + 1, xs, zs, hp, h => by
    rw [search_succ] at h ⊢
    obtain ⟨h1, h2, a, ha, b, hb, hab, k, hk, h3, h4, h5, u, hu, h6⟩ := h
    refine ⟨hp.length_eq ▸ h1, cov_perm hp h2, a, hp.mem_iff.1 ha, b, hp.mem_iff.1 hb, hab, k,
      hk, h3, h4, h5, u, hp.length_eq ▸ hu, ?_⟩
    exact search_perm s _ _ (List.Perm.append_left _ ((hp.erase a).erase b)) h6

theorem gM_swap (k a b : ℕ) (hk : k < 4) :
    ∃ k', k' < 4 ∧ gM k' b a = gM k a b := by
  interval_cases k
  · exact ⟨0, by omega, by simp [gM, Nat.and_comm]⟩
  · exact ⟨1, by omega, by simp [gM, Nat.or_comm]⟩
  · exact ⟨3, by omega, by simp [gM, Nat.and_comm]⟩
  · exact ⟨2, by omega, by simp [gM, Nat.and_comm]⟩

abbrev NR (s : ℕ) (ws : List ℕ) : Prop :=
  TR gN (strictC gN 0 (fun _ => True) fun t => t < 1024) [1008] s ws

theorem run_search {s : ℕ} {ws : List ℕ} (h : NR s ws) : search s ws = true := by
  refine TR.ind (P := fun s ws => search s ws = true) h (by simp [search]) ?_ ?_
  · intro s xs zs hp _ ih
    exact search_perm s xs zs hp ih
  · intro s a b r k u hc hr ih
    have hrun := TR.step k u hc hr
    obtain ⟨-, -, -, hab, hga, hgb, hgz⟩ := hc
    have hlen := TR.len hr
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    rw [search_succ]
    refine ⟨by have := TR.len hrun; simpa using this, TRN_cov hrun, ?_⟩
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨a, by simp, b, by simp, hlt, k.val, k.isLt, hgz, hga, hgb, u, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · have : ((a :: b :: r).erase a).erase b = r := by simp
        rw [this]
        exact ih
    · obtain ⟨k', hk', he⟩ := gM_swap k.val a b k.isLt
      have he' : gM k' b a = gN k a b := he
      refine ⟨b, by simp, a, by simp, hlt, k', hk', by rw [he']; exact hgz, by rw [he']; exact hgb,
        by rw [he']; exact hga, u, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · rw [he']
        have : ((a :: b :: r).erase b).erase a = r := by
          rw [List.erase_cons_tail (by simpa using hab), List.erase_cons_head,
            List.erase_cons_head]
        rw [this]
        exact ih

def bperm (rho : List ℕ) (t : ℕ) : ℕ := enc (fun i => t.testBit i) rho

theorem bperm_gN (rho : List ℕ) (k : Fin 4) (a b : ℕ) :
    bperm rho (gN k a b) = gN k (bperm rho a) (bperm rho b) := by
  unfold bperm
  rw [← enc_gate]
  congr 1
  funext i
  exact gN_testBit k a b i

theorem NR_perm (rho : List ℕ) (hlen : rho.length = 10)
    (hinv : ∀ t, t < 1024 → bperm rho (bperm rho t) = t) (h0 : bperm rho 0 = 0)
    (h1008 : bperm rho 1008 = 1008) {s : ℕ} {ws : List ℕ} (h : NR s ws) :
    NR s (ws.map (bperm rho)) := by
  have hlt : ∀ t, bperm rho t < 1024 := fun t => by
    have := enc_lt (fun i => t.testBit i) rho
    rw [hlen] at this
    exact this
  have hinj : ∀ a b, a < 1024 → b < 1024 → bperm rho a = bperm rho b → a = b := by
    intro a b ha hb he
    rw [← hinv a ha, ← hinv b hb, he]
  have h1 := TR.map (C' := strictC gN 0 (fun _ => True) fun t => t < 1024) (bperm rho)
    (bperm_gN rho) (by
      rintro k a b ⟨hk, ha, hb, hab, hga, hgb, hgz⟩
      have hg := gN_lt k a b ha hb
      refine ⟨hk, hlt a, hlt b, fun e => hab (hinj a b ha hb e), ?_, ?_, ?_⟩
      · rw [← bperm_gN]; exact fun e => hga (hinj _ _ hg ha e)
      · rw [← bperm_gN]; exact fun e => hgb (hinj _ _ hg hb e)
      · rw [← bperm_gN, ← h0]; exact fun e => hgz (hinj _ _ hg (by norm_num) e)) h
  simp only [List.map_cons, List.map_nil, h1008] at h1
  exact h1

def mk (m0 m1 m2 m3 : ℕ) : List ℕ :=
  List.replicate m0 113 ++ List.replicate m1 402 ++ List.replicate m2 676 ++ List.replicate m3 840

theorem mk_perm (ws : List ℕ) (h : ∀ w ∈ ws, w = 113 ∨ w = 402 ∨ w = 676 ∨ w = 840) :
    ws.Perm (mk (ws.count 113) (ws.count 402) (ws.count 676) (ws.count 840)) := by
  rw [List.perm_iff_count]
  intro a
  simp only [mk, List.count_append, List.count_replicate]
  by_cases h0 : a = 113
  · subst h0; simp
  by_cases h1 : a = 402
  · subst h1; simp
  by_cases h2 : a = 676
  · subst h2; simp
  by_cases h3 : a = 840
  · subst h3; simp
  have : a ∉ ws := fun hm => by rcases h a hm with h | h | h | h <;> contradiction
  simp [List.count_eq_zero_of_not_mem this, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3]

def Good (s m0 m1 m2 m3 : ℕ) : Prop := ∃ ws : List ℕ, ws.Perm (mk m0 m1 m2 m3) ∧ NR s ws

def rho01 : List ℕ := [1, 0, 2, 3, 4, 7, 8, 5, 6, 9]

def rho12 : List ℕ := [0, 2, 1, 3, 5, 4, 6, 7, 9, 8]

def rho23 : List ℕ := [0, 1, 3, 2, 4, 6, 5, 8, 7, 9]

theorem inv01 : ∀ t, t < 1024 → bperm rho01 (bperm rho01 t) = t := by decide +kernel

theorem inv12 : ∀ t, t < 1024 → bperm rho12 (bperm rho12 t) = t := by decide +kernel

theorem inv23 : ∀ t, t < 1024 → bperm rho23 (bperm rho23 t) = t := by decide +kernel

theorem good01 {s m0 m1 m2 m3 : ℕ} (h : Good s m0 m1 m2 m3) : Good s m1 m0 m2 m3 := by
  obtain ⟨ws, hp, hr⟩ := h
  refine ⟨ws.map (bperm rho01), (hp.map _).trans ?_,
    NR_perm rho01 rfl inv01 (by decide) (by decide) hr⟩
  have e1 : bperm rho01 113 = 402 := by decide
  have e2 : bperm rho01 402 = 113 := by decide
  have e3 : bperm rho01 676 = 676 := by decide
  have e4 : bperm rho01 840 = 840 := by decide
  simp only [mk, List.map_append, List.map_replicate, e1, e2, e3, e4]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate]
  omega

theorem good12 {s m0 m1 m2 m3 : ℕ} (h : Good s m0 m1 m2 m3) : Good s m0 m2 m1 m3 := by
  obtain ⟨ws, hp, hr⟩ := h
  refine ⟨ws.map (bperm rho12), (hp.map _).trans ?_,
    NR_perm rho12 rfl inv12 (by decide) (by decide) hr⟩
  have e1 : bperm rho12 113 = 113 := by decide
  have e2 : bperm rho12 402 = 676 := by decide
  have e3 : bperm rho12 676 = 402 := by decide
  have e4 : bperm rho12 840 = 840 := by decide
  simp only [mk, List.map_append, List.map_replicate, e1, e2, e3, e4]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate]
  omega

theorem good23 {s m0 m1 m2 m3 : ℕ} (h : Good s m0 m1 m2 m3) : Good s m0 m1 m3 m2 := by
  obtain ⟨ws, hp, hr⟩ := h
  refine ⟨ws.map (bperm rho23), (hp.map _).trans ?_,
    NR_perm rho23 rfl inv23 (by decide) (by decide) hr⟩
  have e1 : bperm rho23 113 = 113 := by decide
  have e2 : bperm rho23 402 = 402 := by decide
  have e3 : bperm rho23 676 = 840 := by decide
  have e4 : bperm rho23 840 = 676 := by decide
  simp only [mk, List.map_append, List.map_replicate, e1, e2, e3, e4]
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append, List.count_replicate]
  omega

theorem good_sorted (s : ℕ) : ∀ (n m0 m1 m2 m3 : ℕ), m1 + 2 * m2 + 3 * m3 ≤ n →
    Good s m0 m1 m2 m3 →
    ∃ a b c d, d ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a + b + c + d = m0 + m1 + m2 + m3 ∧ Good s a b c d
  | 0, m0, m1, m2, m3, hn, h => ⟨m0, m1, m2, m3, by omega, by omega, by omega, rfl, h⟩
  | n + 1, m0, m1, m2, m3, hn, h => by
    by_cases h1 : m1 ≤ m0
    · by_cases h2 : m2 ≤ m1
      · by_cases h3 : m3 ≤ m2
        · exact ⟨m0, m1, m2, m3, h3, h2, h1, rfl, h⟩
        · obtain ⟨a, b, c, d, q1, q2, q3, q4, q5⟩ :=
            good_sorted s n m0 m1 m3 m2 (by omega) (good23 h)
          exact ⟨a, b, c, d, q1, q2, q3, by omega, q5⟩
      · obtain ⟨a, b, c, d, q1, q2, q3, q4, q5⟩ :=
          good_sorted s n m0 m2 m1 m3 (by omega) (good12 h)
        exact ⟨a, b, c, d, q1, q2, q3, by omega, q5⟩
    · obtain ⟨a, b, c, d, q1, q2, q3, q4, q5⟩ :=
        good_sorted s n m1 m0 m2 m3 (by omega) (good01 h)
      exact ⟨a, b, c, d, q1, q2, q3, by omega, q5⟩

def searchS (s : ℕ) : Bool :=
  (List.range (s + 2)).any fun m0 => (List.range (m0 + 1)).any fun m1 =>
    (List.range (m1 + 1)).any fun m2 => (List.range (m2 + 1)).any fun m3 =>
      search s (mk m0 m1 m2 m3)

theorem run_searchS {s : ℕ} {ws : List ℕ} (h : NR s ws)
    (hw : ∀ w ∈ ws, w = 113 ∨ w = 402 ∨ w = 676 ∨ w = 840) : searchS s = true := by
  have hp := mk_perm ws hw
  have hl := TR.len h
  rw [hp.length_eq] at hl
  simp only [mk, List.length_append, List.length_replicate, List.length_singleton] at hl
  obtain ⟨a, b, c, d, q1, q2, q3, q4, ws', hp', hr'⟩ :=
    good_sorted s _ _ _ _ _ le_rfl ⟨ws, hp, h⟩
  have hs := search_perm s _ _ hp' (run_search hr')
  simp only [searchS, List.any_eq_true, List.mem_range]
  exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, hs⟩

set_option maxRecDepth 100000 in
theorem searchS_false : (List.range 7).all (fun s => !searchS s) = true := by
  decide +kernel

theorem U4 (ι : Fin 4 → Fin 5) (hι : Function.Injective ι) (F : BF)
    (hs : ∀ j, F (singleInput (ι j)) = false)
    (hp : ∀ j j', j ≠ j' → F (pairInput (ι j) (ι j')) = true) :
    ¬ UC gF (fun _ => True) 6 (fun w => ∃ j, w = var (ι j)) F := by
  intro hu
  let rows : List (Fin 5 → Bool) := [singleInput (ι 0), singleInput (ι 1), singleInput (ι 2),
    singleInput (ι 3), pairInput (ι 0) (ι 1), pairInput (ι 0) (ι 2), pairInput (ι 0) (ι 3),
    pairInput (ι 1) (ι 2), pairInput (ι 1) (ι 3), pairInput (ι 2) (ι 3)]
  have hF : enc F rows = 1008 := by
    simp only [rows, enc, hs, hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide),
      hp 1 2 (by decide), hp 1 3 (by decide), hp 2 3 (by decide)]
    rfl
  have hv : ∀ j, enc (var (ι j)) rows = 113 ∨ enc (var (ι j)) rows = 402 ∨
      enc (var (ι j)) rows = 676 ∨ enc (var (ι j)) rows = 840 := by
    intro j
    fin_cases j <;>
      simp [rows, enc, var, singleInput, pairInput, hι.eq_iff, Nat.bit]
  have hu2 : UC gN (fun _ => True) 6
      (fun w => w = 113 ∨ w = 402 ∨ w = 676 ∨ w = 840) (enc F rows) :=
    UC_map (fun w => enc w rows) (fun k a b => enc_gF k a b rows) 6 _ _ F
      (by rintro w ⟨j, rfl⟩; exact hv j) hu
  rw [hF] at hu2
  obtain ⟨t', ht, ws, hws, hr⟩ := normalize gN 0 (fun _ => True) (fun t => t < 1024) gN_lt
    gN_zero_left gN_zero_right gN_self 6 _ 1008
    (by rintro w (rfl | rfl | rfl | rfl) <;> norm_num) (by decide) hu2
  have h1 := run_searchS hr fun w hw => (hws w hw).1
  have h2 := searchS_false
  rw [List.all_eq_true] at h2
  have h3 := h2 t' (List.mem_range.2 (by omega))
  rw [h1] at h3
  exact Bool.noConfusion h3

def zF : BF := fun _ => false

def rst (p : Fin 5) (a : BF) : BF := fun x => a (Function.update x p false)

def ThrL (V : Fin 5 → Prop) (F : BF) : Prop :=
  (∀ i, V i → F (singleInput i) = false) ∧
    ∀ i j, V i → V j → i ≠ j → F (pairInput i j) = true

theorem gF_zero_left (k : Fin 4) (b : BF) : gF k zF b = zF ∨ gF k zF b = b := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_zero_right (k : Fin 4) (a : BF) : gF k a zF = zF ∨ gF k a zF = a := by
  fin_cases k
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_self (k : Fin 4) (a : BF) : gF k a a = zF ∨ gF k a a = a := by
  fin_cases k
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inr (funext fun x => by simp [gF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])
  · exact Or.inl (funext fun x => by simp [gF, zF, zeroGate])

theorem gF_zero_zero (k : Fin 4) : gF k zF zF = zF := by
  fin_cases k <;> exact funext fun x => by simp [gF, zF, zeroGate]

theorem upd_single {i p : Fin 5} (h : i ≠ p) :
    Function.update (singleInput i) p false = singleInput i := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [singleInput, Ne.symm h]
  · simp [Function.update_of_ne hm]

theorem upd_pair {i j p : Fin 5} (hi : i ≠ p) (hj : j ≠ p) :
    Function.update (pairInput i j) p false = pairInput i j := by
  funext m
  by_cases hm : m = p
  · subst hm; simp [pairInput, Ne.symm hi, Ne.symm hj]
  · simp [Function.update_of_ne hm]

theorem rst_var_self (p : Fin 5) : rst p (var p) = zF :=
  funext fun x => by simp [rst, var, zF]

theorem rst_var_ne {i p : Fin 5} (h : i ≠ p) : rst p (var i) = var i :=
  funext fun x => by simp [rst, var, Function.update_of_ne h]

theorem var_inj {i j : Fin 5} (h : var i = var j) : i = j := by
  have := congrFun h (singleInput i)
  exact (by simpa [var, singleInput] using this : j = i).symm

theorem TRF_det {C : Fin 4 → BF → BF → Prop} {ys : List BF} {s : ℕ} {ws : List BF}
    (h : TR gF C ys s ws) (x x' : Fin 5 → Bool) :
    (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x' := by
  refine TR.ind (P := fun _ ws => (∀ w ∈ ws, w x = w x') → ∀ y ∈ ys, y x = y x') h
    (fun h => h) ?_ ?_
  · intro s xs zs hp _ ih hz
    exact ih fun t ht => hz t (hp.mem_iff.1 ht)
  · intro s a b r k u _ _ ih hz
    apply ih
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · rw [List.eq_of_mem_replicate ht]
      show zeroGate k (a x) (b x) = zeroGate k (a x') (b x')
      rw [hz a (by simp), hz b (by simp)]
    · exact hz t (by simp [ht])

def dcount (p : Fin 5) (ws : List BF) : ℕ := ws.countP fun w => decide (rst p w = zF)

theorem dcount_cons (p : Fin 5) (a : BF) (l : List BF) :
    dcount p (a :: l) = dcount p l + if rst p a = zF then 1 else 0 := by
  simp [dcount, List.countP_cons]

theorem dcount_rep (p : Fin 5) (n : ℕ) (g : BF) (r : List BF) :
    dcount p (List.replicate n g ++ r) = (if rst p g = zF then n else 0) + dcount p r := by
  simp only [dcount, List.countP_append, List.countP_replicate]
  split_ifs <;> simp_all

theorem pot_dead {A : Fin 4 → Prop} (p : Fin 5) {F : BF} (hF : rst p F ≠ zF) {s : ℕ}
    {ws : List BF} (h : TR gF (fun k _ _ => A k) [F] s ws) :
    dcount p ws ≤ s ∧ ∀ S : BF → Prop, (∀ w ∈ ws, rst p w ≠ zF → S (rst p w)) →
      UC gF A (s - dcount p ws) S (rst p F) := by
  refine TR.ind (P := fun s ws => dcount p ws ≤ s ∧ ∀ S : BF → Prop,
    (∀ w ∈ ws, rst p w ≠ zF → S (rst p w)) → UC gF A (s - dcount p ws) S (rst p F)) h ?_ ?_ ?_
  · refine ⟨by simp [dcount, hF], fun S hS => ?_⟩
    have : dcount p [F] = 0 := by simp [dcount, hF]
    rw [this]
    exact hS F (by simp) hF
  · intro s xs zs hp _ ih
    have hc : dcount p zs = dcount p xs := (hp.countP_eq _).symm
    rw [hc]
    exact ⟨ih.1, fun S hS => ih.2 S fun w hw => hS w (hp.mem_iff.1 hw)⟩
  · intro s a b r k u hk _ ih
    obtain ⟨ih1, ih2⟩ := ih
    have hg : rst p (gF k a b) = gF k (rst p a) (rst p b) := rfl
    rw [dcount_rep] at ih1 ih2
    rw [dcount_cons, dcount_cons]
    have hmem : ∀ (S : BF → Prop), (∀ w ∈ a :: b :: r, rst p w ≠ zF → S (rst p w)) →
        ∀ w ∈ r, rst p w ≠ zF → S (rst p w) := fun S hS w hw => hS w (by simp [hw])
    by_cases ha : rst p a = zF <;> by_cases hb : rst p b = zF
    · have hgz : rst p (gF k a b) = zF := by rw [hg, ha, hb, gF_zero_zero]
      simp only [hgz, ha, hb, ite_true] at ih1 ih2 ⊢
      refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
      intro w hw hwz
      rcases List.mem_append.1 hw with hw | hw
      · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
      · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hgb : rst p (gF k a b) = rst p b := by
          rcases gF_zero_left k (rst p b) with h | h
          · exact absurd (by rw [hg, ha, h]) hgz
          · rw [hg, ha, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hgb]
          exact hS b (by simp) hb
        · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · have hga : rst p (gF k a b) = rst p a := by
          rcases gF_zero_right k (rst p a) with h | h
          · exact absurd (by rw [hg, hb, h]) hgz
          · rw [hg, hb, h]
        simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hga]
          exact hS a (by simp) ha
        · exact hmem S hS w hw hwz
    · by_cases hgz : rst p (gF k a b) = zF
      · simp only [hgz, ha, hb, ite_true, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => UC_le (by omega) (ih2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hgz) hwz
        · exact hmem S hS w hw hwz
      · simp only [hgz, ha, hb, ite_false] at ih1 ih2 ⊢
        refine ⟨by omega, fun S hS => ?_⟩
        have h1 := ih2 (fun w => w = gF k (rst p a) (rst p b) ∨ S w) (by
          intro w hw hwz
          rcases List.mem_append.1 hw with hw | hw
          · exact Or.inl (by rw [List.eq_of_mem_replicate hw, hg])
          · exact Or.inr (hmem S hS w hw hwz))
        have h2 := UC_gate k (rst p a) (rst p b) hk (hS a (by simp) ha) (hS b (by simp) hb) h1
        exact UC_le (by omega) h2

theorem ex_third : ∀ p q : Fin 5, ∃ r, r ≠ p ∧ r ≠ q := by decide

theorem thr_rst {F : BF} (hF : ThrL (fun _ => True) F) (p : Fin 5) :
    (∀ j, rst p F (singleInput (p.succAbove j)) = false) ∧
    (∀ j j', j ≠ j' → rst p F (pairInput (p.succAbove j) (p.succAbove j')) = true) := by
  refine ⟨fun j => ?_, fun j j' hj => ?_⟩
  · show F (Function.update (singleInput (p.succAbove j)) p false) = false
    rw [upd_single (Fin.succAbove_ne p j)]
    exact hF.1 _ trivial
  · show F (Function.update (pairInput (p.succAbove j) (p.succAbove j')) p false) = true
    rw [upd_pair (Fin.succAbove_ne p j) (Fin.succAbove_ne p j')]
    exact hF.2 _ _ trivial trivial fun h => hj (Fin.succAbove_right_injective h)

theorem thr_rst_ne {F : BF} (hF : ThrL (fun _ => True) F) (p : Fin 5) : rst p F ≠ zF := by
  intro h
  have := (thr_rst hF p).2 0 1 (by decide)
  rw [h] at this
  exact Bool.noConfusion this

theorem U5T {F : BF} (hF : ThrL (fun _ => True) F) {s : ℕ} {ws : List BF}
    (h : TR gF (fun _ _ _ => True) [F] s ws) (hw : ∀ w ∈ ws, ∃ i, w = var i) : 9 ≤ s := by
  rcases s with _ | s
  · have hp := (TR.inv h).1 rfl
    obtain ⟨i, hi⟩ := hw F (hp.mem_iff.2 (by simp))
    have := hF.1 i trivial
    rw [hi] at this
    simp [var, singleInput] at this
  · obtain ⟨k, u, a, b, r, -, hp, hr⟩ := (TR.inv h).2 s rfl
    obtain ⟨p, rfl⟩ := hw a (hp.mem_iff.2 (by simp))
    obtain ⟨q, rfl⟩ := hw b (hp.mem_iff.2 (by simp))
    have hcnt : dcount p ws = dcount p (var p :: var q :: r) := hp.countP_eq _
    have key : 2 ≤ dcount p ws := by
      rw [hcnt, dcount_cons, dcount_cons]
      by_cases hpq : p = q
      · subst hpq; simp [rst_var_self]
      by_cases hmem : var p ∈ r
      · have : 1 ≤ dcount p r := by
          unfold dcount
          exact List.countP_pos_iff.2 ⟨var p, hmem, by simp [rst_var_self]⟩
        simp only [rst_var_self, ite_true]
        omega
      exfalso
      have hrv : ∀ w ∈ r, ∃ i, i ≠ p ∧ w = var i := by
        intro w hw'
        obtain ⟨i, hi⟩ := hw w (hp.mem_iff.2 (by simp [hw']))
        refine ⟨i, ?_, hi⟩
        rintro rfl
        exact hmem (hi ▸ hw')
      obtain ⟨β, c, hβ⟩ := (zeroGate_canalizes k).1
      cases β
      · obtain ⟨r₀, hr1, hr2⟩ := ex_third p q
        have hd := TRF_det hr (pairInput p r₀) (singleInput r₀) (by
          intro w hw'
          rcases List.mem_append.1 hw' with hw' | hw'
          · rw [List.eq_of_mem_replicate hw']
            have e1 : var q (pairInput p r₀) = false := by
              simp [var, pairInput, Ne.symm hpq, Ne.symm hr2]
            have e2 : var q (singleInput r₀) = false := by simp [var, singleInput, Ne.symm hr2]
            show zeroGate k (var p _) (var q _) = zeroGate k (var p _) (var q _)
            rw [e1, e2, hβ, hβ]
          · obtain ⟨i, hi, rfl⟩ := hrv w hw'
            simp [var, pairInput, singleInput, hi]) F (by simp)
        rw [hF.1 r₀ trivial, hF.2 p r₀ trivial trivial (Ne.symm hr1)] at hd
        exact Bool.noConfusion hd
      · have hd := TRF_det hr (pairInput p q) (singleInput q) (by
          intro w hw'
          rcases List.mem_append.1 hw' with hw' | hw'
          · rw [List.eq_of_mem_replicate hw']
            have e1 : var q (pairInput p q) = true := by simp [var, pairInput]
            have e2 : var q (singleInput q) = true := by simp [var, singleInput]
            show zeroGate k (var p _) (var q _) = zeroGate k (var p _) (var q _)
            rw [e1, e2, hβ, hβ]
          · obtain ⟨i, hi, rfl⟩ := hrv w hw'
            simp [var, pairInput, singleInput, hi]) F (by simp)
        rw [hF.1 q trivial, hF.2 p q trivial trivial hpq] at hd
        exact Bool.noConfusion hd
    obtain ⟨h1, h2⟩ := pot_dead p (thr_rst_ne hF p) h
    have h3 := h2 (fun w => ∃ j, w = var (p.succAbove j)) (by
      intro w hw' hwz
      obtain ⟨i, rfl⟩ := hw w hw'
      by_cases hi : i = p
      · subst hi; exact absurd (rst_var_self i) hwz
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
        exact ⟨j, by rw [rst_var_ne hi, hj]⟩)
    by_contra hlt
    exact U4 p.succAbove Fin.succAbove_right_injective (rst p F) (thr_rst hF p).1
      (thr_rst hF p).2 (UC_le (by omega) h3)

theorem thr_ne_zero {F : BF} (hF : ThrL (fun _ => True) F) : F ≠ zF := by
  intro h
  have := hF.2 0 1 trivial trivial (by decide)
  rw [h] at this
  exact Bool.noConfusion this

theorem to_run {A : Fin 4 → Prop} {F : BF} (hF : ThrL (fun _ => True) F) {t : ℕ}
    (hu : UC gF A t (fun w => ∃ i, w = var i) F) :
    ∃ t', t' ≤ t ∧ ∃ ws : List BF, (∀ w ∈ ws, ∃ i, w = var i) ∧
      TR gF (fun k _ _ => A k) [F] t' ws := by
  obtain ⟨t', ht, ws, hws, hr⟩ := normalize gF zF A (fun _ => True) (fun _ _ _ _ _ => trivial)
    gF_zero_left gF_zero_right gF_self t _ F (fun _ _ => trivial) (thr_ne_zero hF) hu
  exact ⟨t', ht, ws, fun w hw => (hws w hw).1, TR.monoC (fun _ _ _ h => h.1) hr⟩

theorem U5 {F : BF} (hF : ThrL (fun _ => True) F) {t : ℕ}
    (hu : UC gF (fun _ => True) t (fun w => ∃ i, w = var i) F) : 9 ≤ t := by
  obtain ⟨t', ht, ws, hws, hr⟩ := to_run hF hu
  have := U5T hF hr hws
  omega

def MonoA : Fin 4 → Prop := fun k => k.val < 2

abbrev MR (ys : List BF) (s : ℕ) (ws : List BF) : Prop := TR gF (fun k _ _ => MonoA k) ys s ws

def outF (ys : List BF) : BF := fun x => ys.any fun y => y x

def otop (x : Fin 5) : BF := fun p => decide (∃ i, i ≠ x ∧ p i = true)

theorem mono_cases (k : Fin 4) (hk : MonoA k) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all [MonoA]

theorem gF_and (a b : BF) : gF 0 a b = fun p => a p && b p := rfl

theorem gF_or (a b : BF) : gF 1 a b = fun p => a p || b p := rfl

theorem UC_monoA {α : Type} {G : Fin 4 → α → α → α} {A A' : Fin 4 → Prop}
    (hA : ∀ k, A k → A' k) :
    ∀ (t : ℕ) (S : α → Prop) (f : α), UC G A t S f → UC G A' t S f
  | 0, _, _, hu => hu
  | t + 1, S, f, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (UC_monoA hA t S f hu)
    · exact Or.inr ⟨k, a, b, hA k hk, ha, hb, UC_monoA hA t _ f hu⟩

theorem top_elim (O : BF) :
    ∀ (m : ℕ) (S : BF → Prop) (F : BF), (∀ w, S w → ∀ p, w p = true → O p = true) → F ≠ O →
      UC gF MonoA m (fun w => w = O ∨ S w) F → UC gF MonoA m S F
  | 0, S, F, _, hF, hu => by
    rcases hu with h | h
    · exact absurd h hF
    · exact h
  | m + 1, S, F, hS, hF, hu => by
    rcases hu with hu | ⟨k, a, b, hk, ha, hb, hu⟩
    · exact Or.inl (top_elim O m S F hS hF hu)
    · have hle : ∀ w, (w = O ∨ S w) → ∀ p, w p = true → O p = true := by
        rintro w (rfl | hw) p hp
        · exact hp
        · exact hS w hw p hp
      have free : (gF k a b = O ∨ S (gF k a b)) → UC gF MonoA (m + 1) S F := by
        intro hg
        refine Or.inl (top_elim O m S F hS hF (UC_monoS gF MonoA m _ _ F ?_ hu))
        rintro w (rfl | hw)
        · exact hg
        · exact hw
      by_cases hao : a = O
      · subst hao
        apply free
        rcases mono_cases k hk with rfl | rfl
        · have : gF 0 a b = b := by
            rw [gF_and]
            funext p
            cases hbp : b p
            · simp
            · simp [hle b hb p hbp]
          rw [this]; exact hb
        · have : gF 1 a b = a := by
            rw [gF_or]
            funext p
            cases hbp : b p
            · simp
            · simp [hle b hb p hbp]
          rw [this]; exact Or.inl rfl
      by_cases hbo : b = O
      · subst hbo
        apply free
        rcases mono_cases k hk with rfl | rfl
        · have : gF 0 a b = a := by
            rw [gF_and]
            funext p
            cases hap : a p
            · simp
            · simp [hle a ha p hap]
          rw [this]; exact ha
        · have : gF 1 a b = b := by
            rw [gF_or]
            funext p
            cases hap : a p
            · simp
            · simp [hle a ha p hap]
          rw [this]; exact Or.inl rfl
      have ha' : S a := ha.resolve_left hao
      have hb' : S b := hb.resolve_left hbo
      refine UC_gate k a b hk ha' hb' (top_elim O m _ F ?_ hF (UC_monoS gF MonoA m _ _ F ?_ hu))
      · rintro w (rfl | hw) p hp
        · rcases mono_cases k hk with rfl | rfl
          · rw [gF_and] at hp
            simp only [Bool.and_eq_true] at hp
            exact hS a ha' p hp.1
          · rw [gF_or] at hp
            simp only [Bool.or_eq_true] at hp
            rcases hp with hp | hp
            · exact hS a ha' p hp
            · exact hS b hb' p hp
        · exact hS w hw p hp
      · rintro w (rfl | rfl | hw)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hw)

theorem outF_true (ys : List BF) (p : Fin 5 → Bool) :
    outF ys p = true ↔ ∃ y ∈ ys, y p = true := by
  simp [outF]

theorem outF_congr (ys : List BF) (p p' : Fin 5 → Bool) (h : ∀ y ∈ ys, y p = y p') :
    outF ys p = outF ys p' := by
  rw [Bool.eq_iff_iff, outF_true, outF_true]
  constructor
  · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, by rw [← h y hy]; exact hp⟩
  · rintro ⟨y, hy, hp⟩; exact ⟨y, hy, by rw [h y hy]; exact hp⟩

theorem or_chain : ∀ (ys : List BF) (y : BF), MR [outF (y :: ys)] ys.length (y :: ys)
  | [], y => by
    have : outF [y] = y := funext fun x => by simp [outF]
    rw [this]
    exact TR.done
  | y2 :: rest, y => by
    have h := or_chain rest (gF 1 y y2)
    have e : outF (gF 1 y y2 :: rest) = outF (y :: y2 :: rest) :=
      funext fun x => by simp [outF, gF_or, Bool.or_assoc]
    rw [e] at h
    exact TR.step (r := rest) 1 0 (by simp [MonoA]) h

theorem complete_run (y0 : BF) (yt : List BF) {s : ℕ} {ws : List BF} (h : MR (y0 :: yt) s ws) :
    MR [outF (y0 :: yt)] (s + yt.length) ws := by
  refine TR.ind (P := fun s ws => MR [outF (y0 :: yt)] (s + yt.length) ws) h ?_ ?_ ?_
  · rw [Nat.zero_add]; exact or_chain yt y0
  · intro s xs zs hp _ ih; exact TR.perm hp ih
  · intro s a b r k u hc _ ih
    have e : s + 1 + yt.length = s + yt.length + 1 := by omega
    rw [e]
    exact TR.step k u hc ih

theorem frame (h0 : BF) {ys : List BF} {s : ℕ} {ws : List BF} (h : MR ys s ws) :
    MR (h0 :: ys) s (h0 :: ws) := by
  refine TR.ind (P := fun s ws => MR (h0 :: ys) s (h0 :: ws)) h TR.done ?_ ?_
  · intro s xs zs hp _ ih; exact TR.perm (hp.cons h0) ih
  · intro s a b r k u hc _ ih
    have p1 : (a :: b :: h0 :: r).Perm (h0 :: a :: b :: r) :=
      List.perm_middle (l₁ := [a, b])
    have p2 : (h0 :: (List.replicate (u + 1) (gF k a b) ++ r)).Perm
        (List.replicate (u + 1) (gF k a b) ++ h0 :: r) := List.perm_middle.symm
    exact TR.perm p1 (TR.step k u hc (TR.perm p2 ih))

def XI (x : Fin 5) (w : BF) : Prop := ∀ p b, w (Function.update p x b) = w p

def MonoF (w : BF) : Prop :=
  ∀ p q : Fin 5 → Bool, (∀ i, p i = true → q i = true) → w p = true → w q = true

def InvX (x : Fin 5) (w : BF) : Prop := XI x w ∧ MonoF w ∧ w (fun _ => false) = false

theorem InvX_gate {x : Fin 5} {k : Fin 4} (hk : MonoA k) {a b : BF} (ha : InvX x a)
    (hb : InvX x b) : InvX x (gF k a b) := by
  rcases mono_cases k hk with rfl | rfl
  · refine ⟨fun p v => ?_, fun p q hpq h => ?_, ?_⟩
    · show (a _ && b _) = (a _ && b _)
      rw [ha.1 p v, hb.1 p v]
    · rw [gF_and] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨ha.2.1 p q hpq h.1, hb.2.1 p q hpq h.2⟩
    · show (a _ && b _) = false
      rw [ha.2.2]; rfl
  · refine ⟨fun p v => ?_, fun p q hpq h => ?_, ?_⟩
    · show (a _ || b _) = (a _ || b _)
      rw [ha.1 p v, hb.1 p v]
    · rw [gF_or] at h ⊢
      simp only [Bool.or_eq_true] at h ⊢
      exact h.imp (ha.2.1 p q hpq) (hb.2.1 p q hpq)
    · show (a _ || b _) = false
      rw [ha.2.2, hb.2.2]; rfl

theorem InvX_var {x m : Fin 5} (h : m ≠ x) : InvX x (var m) :=
  ⟨fun p v => by simp [var, Function.update_of_ne h], fun p q hpq hp => hpq m hp, rfl⟩

theorem mono_comm {k : Fin 4} (hk : MonoA k) (a b : BF) : gF k a b = gF k b a := by
  rcases mono_cases k hk with rfl | rfl
  · rw [gF_and, gF_and]; funext p; exact Bool.and_comm _ _
  · rw [gF_or, gF_or]; funext p; exact Bool.or_comm _ _

theorem upd_single_true (i x : Fin 5) :
    Function.update (singleInput i) x true = pairInput i x := by
  funext m
  by_cases hm : m = x
  · subst hm; simp [pairInput]
  · simp [singleInput, pairInput, hm]

theorem single_eq_upd (x : Fin 5) :
    singleInput x = Function.update (fun _ => false) x true := by
  funext m
  by_cases hm : m = x
  · subst hm; simp [singleInput]
  · simp [singleInput, hm]

theorem outF_rel (b' : BF) (p : Fin 5 → Bool) (hb : b' p = false) :
    ∀ (ys ys' : List BF), List.Forall₂ (fun w w' => ∀ q, b' q = false → w q = w' q) ys ys' →
      outF ys p = outF ys' p
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons h t => by
    have ih := outF_rel b' p hb _ _ t
    simp only [outF, List.any_cons] at ih ⊢
    rw [h p hb, ih]

def SUc (x : Fin 5) (y0 : BF) (yt : List BF) (s : ℕ) (r : List BF) : Prop :=
  ((if otop x ∈ r then 2 else 3) ≤ s + yt.length ∧
    ∀ S : BF → Prop, (∀ w ∈ r, S w) → S (otop x) →
      UC gF MonoA (s + yt.length - (if otop x ∈ r then 2 else 3)) S
        (rst x (outF (y0 :: yt)))) ∨
  ∃ (c : ℕ) (h0 : BF) (ys' : List BF) (s' : ℕ), s = s' + 1 ∧ ys'.length = yt.length + 1 ∧
    ThrL (fun _ => True) (outF (h0 :: ys')) ∧
    MR (h0 :: ys') s' (List.replicate (c + 1) (var x) ++ r)

theorem SU (x : Fin 5) (y0 : BF) (yt : List BF)
    (hF : ThrL (fun _ => True) (outF (y0 :: yt))) :
    ∀ (s : ℕ) (r : List BF), MR (y0 :: yt) s (var x :: r) → (∀ w ∈ r, InvX x w) →
      SUc x y0 yt s r := by
  intro s
  induction s with
  | zero =>
    intro r h _
    exfalso
    have hp := (TR.inv h).1 rfl
    have hm : var x ∈ y0 :: yt := hp.mem_iff.1 (by simp)
    have h1 : outF (y0 :: yt) (singleInput x) = true :=
      (outF_true _ _).2 ⟨var x, hm, by simp [var, singleInput]⟩
    rw [hF.1 x trivial] at h1
    exact Bool.noConfusion h1
  | succ s ih =>
    intro r h hinv
    obtain ⟨k, u, a, b, r₁, hk, hp, hr⟩ := (TR.inv h).2 s rfl
    have consume : ∀ b' : BF, r.Perm (b' :: r₁) → gF k a b = gF k (var x) b' →
        SUc x y0 yt (s + 1) r := by
      intro b' hrp hg
      unfold SUc
      rw [hg] at hr
      have hb' : InvX x b' := hinv b' (hrp.mem_iff.2 (by simp))
      have hr1 : ∀ w ∈ r₁, InvX x w := fun w hw => hinv w (hrp.mem_iff.2 (by simp [hw]))
      have sens : ∀ i, i ≠ x → gF k (var x) b' (pairInput i x) =
          gF k (var x) b' (singleInput i) → False := by
        intro i hi hgg
        have hd := TRF_det hr (pairInput i x) (singleInput i) (by
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · rw [List.eq_of_mem_replicate hw]; exact hgg
          · rw [← upd_single_true]
            exact (hr1 w hw).1 _ _)
        have h2 := outF_congr _ _ _ hd
        rw [hF.1 i trivial, hF.2 i x trivial trivial hi] at h2
        exact Bool.noConfusion h2
      have hbx : ∀ i, i ≠ x → b' (pairInput i x) = b' (singleInput i) := fun i _ => by
        rw [← upd_single_true]; exact hb'.1 _ _
      have hv1 : ∀ i, var x (pairInput i x) = true := fun i => by simp [var, pairInput]
      have hv2 : ∀ i, i ≠ x → var x (singleInput i) = false := fun i hi => by
        simp [var, singleInput, Ne.symm hi]
      rcases mono_cases k hk with rfl | rfl
      · left
        have hone : ∀ i, i ≠ x → b' (singleInput i) = true := by
          intro i hi
          by_contra hc
          have hc' : b' (singleInput i) = false := by simpa using hc
          apply sens i hi
          rw [gF_and]
          show (var x _ && b' _) = (var x _ && b' _)
          rw [hbx i hi, hc', hv2 i hi]; simp
        have hbo : b' = otop x := by
          funext p
          rw [← hb'.1 p false]
          by_cases hex : ∃ i, i ≠ x ∧ p i = true
          · obtain ⟨i, hi, hpi⟩ := hex
            have : otop x p = true := by simp only [otop, decide_eq_true_eq]; exact ⟨i, hi, hpi⟩
            rw [this]
            refine hb'.2.1 (singleInput i) _ ?_ (hone i hi)
            intro m hm
            have : m = i := by simpa [singleInput] using hm
            subst this
            rw [Function.update_of_ne hi]; exact hpi
          · have : otop x p = false := by simp only [otop, decide_eq_false_iff_not]; exact hex
            rw [this]
            have hz : Function.update p x false = fun _ => false := by
              funext m
              by_cases hm : m = x
              · subst hm; simp
              · rw [Function.update_of_ne hm]
                by_contra hc
                exact hex ⟨m, hm, by simpa using hc⟩
            rw [hz]; exact hb'.2.2
        have hmem : otop x ∈ r := hrp.mem_iff.2 (by simp [hbo])
        have hdead : rst x (gF 0 (var x) b') = zF := by
          funext p
          show (var x _ && b' _) = false
          simp [var]
        have hc := complete_run y0 yt hr
        obtain ⟨hd1, hd2⟩ := pot_dead x (thr_rst_ne hF x) hc
        rw [dcount_rep] at hd1 hd2
        simp only [hdead, ite_true] at hd1 hd2
        simp only [hmem, ite_true]
        refine ⟨by omega, fun S hS _ => UC_le (by omega) (hd2 S ?_)⟩
        intro w hw hwz
        rcases List.mem_append.1 hw with hw | hw
        · exact absurd (List.eq_of_mem_replicate hw ▸ hdead) hwz
        · have : rst x w = w := funext fun p => (hr1 w hw).1 p false
          rw [this]
          exact hS w (hrp.mem_iff.2 (by simp [hw]))
      · right
        have hzero : ∀ i, b' (singleInput i) = false := by
          intro i
          by_cases hi : i = x
          · subst hi
            rw [single_eq_upd, hb'.1]; exact hb'.2.2
          · by_contra hc
            have hc' : b' (singleInput i) = true := by simpa using hc
            apply sens i hi
            rw [gF_or]
            show (var x _ || b' _) = (var x _ || b' _)
            rw [hbx i hi, hc', hv1 i]; simp
        have hrel : List.Forall₂ (fun w w' => ∀ q, b' q = false → w q = w' q)
            (List.replicate (u + 1) (gF 1 (var x) b') ++ r₁)
            (List.replicate (u + 1) (var x) ++ r₁) := by
          refine List.rel_append ?_ (List.forall₂_same.2 fun _ _ _ _ => rfl)
          generalize u + 1 = n
          induction n with
          | zero => exact List.Forall₂.nil
          | succ n ihn =>
            refine List.Forall₂.cons (fun q hq => ?_) ihn
            show (var x q || b' q) = var x q
            rw [hq]; simp
        obtain ⟨ys', hy, hrun⟩ := TR.rel (A := MonoA)
          (fun w w' => ∀ q, b' q = false → w q = w' q)
          (fun k a a' b b' ha hb q hq => by
            show zeroGate k (a q) (b q) = zeroGate k (a' q) (b' q)
            rw [ha q hq, hb q hq]) hr _ hrel
        refine ⟨u, b', ys', s, rfl, ?_, ⟨fun i _ => ?_, fun i j _ _ hij => ?_⟩, ?_⟩
        · have := hy.length_eq
          simpa using this.symm
        · have e := outF_rel b' (singleInput i) (hzero i) _ _ hy
          have h3 : outF (b' :: ys') (singleInput i) =
              (b' (singleInput i) || outF ys' (singleInput i)) := by simp [outF]
          rw [h3, hzero i, ← e, hF.1 i trivial]; rfl
        · have h3 : outF (b' :: ys') (pairInput i j) =
              (b' (pairInput i j) || outF ys' (pairInput i j)) := by simp [outF]
          rw [h3]
          cases hbp : b' (pairInput i j)
          · have e := outF_rel b' (pairInput i j) hbp _ _ hy
            rw [← e, hF.2 i j trivial trivial hij]; rfl
          · rfl
        · have p1 : (b' :: (List.replicate (u + 1) (var x) ++ r₁)).Perm
              (List.replicate (u + 1) (var x) ++ r) :=
            List.perm_middle.symm.trans (List.Perm.append_left _ hrp.symm)
          exact TR.perm p1 (frame b' hrun)
    by_cases hax : a = var x
    · subst hax
      exact consume b hp.cons_inv rfl
    by_cases hbx : b = var x
    · subst hbx
      have hp' : (var x :: r).Perm (var x :: a :: r₁) := hp.trans (List.Perm.swap _ _ _)
      exact consume a hp'.cons_inv (mono_comm hk a (var x))
    have hx1 : var x ∈ r₁ := by
      have : var x ∈ a :: b :: r₁ := hp.mem_iff.1 (by simp)
      simp only [List.mem_cons] at this
      rcases this with h1 | h1 | h1
      · exact absurd h1.symm hax
      · exact absurd h1.symm hbx
      · exact h1
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx1
    have hr2 : r.Perm (a :: b :: (l₁ ++ l₂)) := by
      have p1 : (a :: b :: (l₁ ++ var x :: l₂)).Perm (var x :: a :: b :: (l₁ ++ l₂)) :=
        List.perm_middle (l₁ := a :: b :: l₁)
      exact (hp.trans p1).cons_inv
    have ha : InvX x a := hinv a (hr2.mem_iff.2 (by simp))
    have hb : InvX x b := hinv b (hr2.mem_iff.2 (by simp))
    have hsub : ∀ w ∈ l₁ ++ l₂, w ∈ r := fun w hw => hr2.mem_iff.2 (by simp [List.mem_append.1 hw])
    have p2 : (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ var x :: l₂)).Perm
        (var x :: (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂))) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_middle
    have hinv2 : ∀ w ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂), InvX x w := by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · rw [List.eq_of_mem_replicate hw]; exact InvX_gate hk ha hb
      · exact hinv w (hsub w hw)
    have hih := ih _ (TR.perm p2 hr) hinv2
    unfold SUc at hih ⊢
    rcases hih with ⟨hA1, hA2⟩ | ⟨c, h0, ys', s', hs', hl, hthr, hrun⟩
    · left
      by_cases hgo : gF k a b = otop x
      · have hm : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) := by
          rw [hgo]; simp
        simp only [hm, ite_true] at hA1 hA2
        refine ⟨by split_ifs <;> omega, fun S hS hSo => ?_⟩
        refine UC_le (by split_ifs <;> omega) (hA2 S ?_ hSo)
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · rw [List.eq_of_mem_replicate hw, hgo]; exact hSo
        · exact hS w (hsub w hw)
      · have hiff : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) → otop x ∈ r := by
          intro hm
          rcases List.mem_append.1 hm with hm | hm
          · exact absurd (List.eq_of_mem_replicate hm).symm hgo
          · exact hsub _ hm
        have hcc : (if otop x ∈ r then 2 else 3) ≤
            (if otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂) then 2 else 3) := by
          by_cases h1 : otop x ∈ List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂)
          · simp [h1, hiff h1]
          · simp only [h1, ite_false]; split_ifs <;> omega
        refine ⟨by omega, fun S hS hSo => ?_⟩
        have h1 := hA2 (fun w => w = gF k a b ∨ S w) (by
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact Or.inl (List.eq_of_mem_replicate hw)
          · exact Or.inr (hS w (hsub w hw))) (Or.inr hSo)
        have h2 := UC_gate k a b hk (hS a (hr2.mem_iff.2 (by simp)))
          (hS b (hr2.mem_iff.2 (by simp))) h1
        exact UC_le (by omega) h2
    · right
      refine ⟨c, h0, ys', s' + 1, by omega, hl, hthr, ?_⟩
      have p3 : (List.replicate (c + 1) (var x) ++ r).Perm
          (a :: b :: (List.replicate (c + 1) (var x) ++ (l₁ ++ l₂))) := by
        refine (List.Perm.append_left _ hr2).trans ?_
        exact List.perm_middle.trans (List.Perm.cons a List.perm_middle)
      have p4 : (List.replicate (c + 1) (var x) ++
          (List.replicate (u + 1) (gF k a b) ++ (l₁ ++ l₂))).Perm
          (List.replicate (u + 1) (gF k a b) ++
            (List.replicate (c + 1) (var x) ++ (l₁ ++ l₂))) :=
        List.perm_append_comm_assoc _ _ _
      subst hs'
      exact TR.perm p3.symm (TR.step k u hk (TR.perm p4 hrun))

theorem map_perm_cons {β γ : Type} (f : β → γ) {l : List β} {a : γ} {r : List γ}
    (h : (l.map f).Perm (a :: r)) :
    ∃ x l', l.Perm (x :: l') ∧ f x = a ∧ (l'.map f).Perm r := by
  have ha : a ∈ l.map f := h.mem_iff.2 (by simp)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  refine ⟨x, l₁ ++ l₂, List.perm_middle, rfl, ?_⟩
  have h1 := (List.perm_middle (a := x) (l₁ := l₁) (l₂ := l₂)).map f
  exact (h1.symm.trans h).cons_inv

def occSum (ts : List (Formula 5)) (i : Fin 5) : ℕ := (ts.map fun t => formOcc t i).sum

theorem occSum_perm {ts ts' : List (Formula 5)} (h : ts.Perm ts') (i : Fin 5) :
    occSum ts i = occSum ts' i := (h.map _).sum_eq

theorem forest {ys : List BF} {s : ℕ} {ws : List BF} (h : MR ys s ws) :
    ∀ ts : List (Formula 5), (ts.map formEval).Perm ws → ws.length = s + ys.length →
      ∃ ts' : List (Formula 5), (ts'.map formEval).Perm ys ∧
        ∀ i, occSum ts' i = occSum ts i := by
  refine TR.ind (P := fun s ws => ∀ ts : List (Formula 5), (ts.map formEval).Perm ws →
    ws.length = s + ys.length → ∃ ts' : List (Formula 5), (ts'.map formEval).Perm ys ∧
      ∀ i, occSum ts' i = occSum ts i) h ?_ ?_ ?_
  · intro ts hts _
    exact ⟨ts, hts, fun _ => rfl⟩
  · intro s xs zs hp _ ih ts hts hlen
    exact ih ts (hts.trans hp.symm) (by rw [hp.length_eq]; exact hlen)
  · intro s a b r k u hk hr ih ts hts hlen
    have hl := TR.len hr
    simp only [List.length_append, List.length_replicate, List.length_cons] at hl hlen
    obtain rfl : u = 0 := by omega
    obtain ⟨ta, ts₁, hp1, rfl, h1⟩ := map_perm_cons formEval hts
    obtain ⟨tb, ts₂, hp2, rfl, h2⟩ := map_perm_cons formEval h1
    have hev : formEval (BinaryTree.node (Sum.inr (decide (k = 0))) ta tb : Formula 5) =
        gF k (formEval ta) (formEval tb) := by
      rcases mono_cases k hk with rfl | rfl
      · funext x; simp [formEval, gF_and]
      · funext x; simp [formEval, gF_or]
    obtain ⟨ts', hy, hocc⟩ := ih (BinaryTree.node (Sum.inr (decide (k = 0))) ta tb :: ts₂)
      (by
        rw [List.map_cons, hev]
        exact h2.cons _)
      (by simp only [List.length_append, List.length_replicate]; omega)
    refine ⟨ts', hy, fun i => ?_⟩
    rw [hocc i, occSum_perm hp1 i]
    have e2 := occSum_perm hp2 i
    simp only [occSum, List.map_cons, List.sum_cons, formOcc] at e2 ⊢
    omega

def orAll : List (Formula 5) → Formula 5
  | [] => BinaryTree.nil
  | t :: l => BinaryTree.node (Sum.inr false) t (orAll l)

theorem orAll_eval : ∀ (l : List (Formula 5)) (p : Fin 5 → Bool),
    formEval (orAll l) p = outF (l.map formEval) p
  | [], p => by simp [orAll, formEval, outF]
  | t :: l, p => by
    have ih := orAll_eval l p
    simp only [orAll, formEval, outF, List.map_cons, List.any_cons] at ih ⊢
    rw [ih]

theorem orAll_occ : ∀ (l : List (Formula 5)) (i : Fin 5), formOcc (orAll l) i = occSum l i
  | [], i => by simp [orAll, formOcc, occSum]
  | t :: l, i => by
    have ih := orAll_occ l i
    simp only [orAll, formOcc, occSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

def leafF (i : Fin 5) : Formula 5 := BinaryTree.node (Sum.inl i) BinaryTree.nil BinaryTree.nil

theorem leaf_eval (idx : List (Fin 5)) : (idx.map leafF).map formEval = idx.map var := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  funext x
  simp [leafF, formEval, var]

theorem leaf_occ : ∀ (idx : List (Fin 5)) (i : Fin 5), occSum (idx.map leafF) i = idx.count i
  | [], i => by simp [occSum]
  | j :: idx, i => by
    have ih := leaf_occ idx i
    simp only [occSum, List.map_cons, List.sum_cons, leafF, formOcc, List.count_cons] at ih ⊢
    rw [ih]
    by_cases h : j = i
    · simp [h]; omega
    · simp [h]

theorem vars_list : ∀ (ws : List BF), (∀ w ∈ ws, ∃ i, w = var i) →
    ∃ idx : List (Fin 5), ws = idx.map var
  | [], _ => ⟨[], rfl⟩
  | w :: ws, h => by
    obtain ⟨i, rfl⟩ := h w (by simp)
    obtain ⟨idx, rfl⟩ := vars_list ws fun w hw => h w (by simp [hw])
    exact ⟨i :: idx, rfl⟩

theorem len_counts : ∀ (idx : List (Fin 5)),
    idx.length = idx.count 0 + idx.count 1 + idx.count 2 + idx.count 3 + idx.count 4
  | [] => rfl
  | j :: idx => by
    have ih := len_counts idx
    fin_cases j <;> simp <;> omega

theorem outF_perm {ys ys' : List BF} (h : ys.Perm ys') (p : Fin 5 → Bool) :
    outF ys p = outF ys' p := h.any_eq

theorem GS : ∀ (s : ℕ) (y0 : BF) (yt : List BF) (ws : List BF), MR (y0 :: yt) s ws →
    (∀ w ∈ ws, ∃ i, w = var i) → s + yt.length = 9 →
    ThrL (fun _ => True) (outF (y0 :: yt)) → False := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro y0 yt ws h hw hs hF
    have hlen := TR.len h
    obtain ⟨idx, rfl⟩ := vars_list ws hw
    have hpres : ∀ i, i ∈ idx := by
      intro i
      by_contra hi
      obtain ⟨j, hj, -⟩ := ex_third i i
      have hd := TRF_det h (pairInput i j) (singleInput j) (by
        intro w hw'
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
        have : m ≠ i := fun e => hi (e ▸ hm)
        simp [var, pairInput, singleInput, this])
      have h2 := outF_congr _ _ _ hd
      rw [hF.1 j trivial, hF.2 i j trivial trivial (Ne.symm hj)] at h2
      exact Bool.noConfusion h2
    simp only [List.length_map, List.length_cons] at hlen
    by_cases hall : ∀ i, 2 ≤ idx.count i
    · have hc := len_counts idx
      have h0 := hall 0
      have h1 := hall 1
      have h2 := hall 2
      have h3 := hall 3
      have h4 := hall 4
      have hle : ∀ i, idx.count i ≤ 2 := by
        intro i
        fin_cases i
        · show idx.count 0 ≤ 2; omega
        · show idx.count 1 ≤ 2; omega
        · show idx.count 2 ≤ 2; omega
        · show idx.count 3 ≤ 2; omega
        · show idx.count 4 ≤ 2; omega
      obtain ⟨ts', hy, hocc⟩ := forest h (idx.map leafF) (by rw [leaf_eval])
        (by simp only [List.length_map, List.length_cons]; omega)
      refine no_readtwice_five (orAll ts') ?_ ?_ ?_
      · intro i; rw [orAll_occ, hocc, leaf_occ]; exact hle i
      · intro i; rw [orAll_eval, outF_perm hy]; exact hF.1 i trivial
      · intro i j hij; rw [orAll_eval, outF_perm hy]; exact hF.2 i j trivial trivial hij
    · obtain ⟨x, hx⟩ := not_forall.1 hall
      have hx1 : idx.count x = 1 := by
        have := List.count_pos_iff.2 (hpres x)
        omega
      have hp : (idx.map var).Perm (var x :: (idx.erase x).map var) :=
        (List.perm_cons_erase (hpres x)).map var
      have hnx : x ∉ idx.erase x := by
        intro hm
        have := List.count_pos_iff.2 hm
        rw [List.count_erase_self] at this
        omega
      have hinv : ∀ w ∈ (idx.erase x).map var, InvX x w := by
        intro w hw'
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
        exact InvX_var fun e => hnx (e ▸ hm)
      have hsu := SU x y0 yt hF s _ (TR.perm hp h) hinv
      unfold SUc at hsu
      rcases hsu with ⟨hA1, hA2⟩ | ⟨c, h0, ys', s', hs', hl, hthr, hrun⟩
      · have hno : otop x ∉ (idx.erase x).map var := by
          intro hm
          obtain ⟨m, -, he⟩ := List.mem_map.1 hm
          obtain ⟨j, hj1, hj2⟩ := ex_third m x
          have h5 := congrFun he (singleInput j)
          have h6 : var m (singleInput j) = false := by simp [var, singleInput, Ne.symm hj1]
          have h7 : otop x (singleInput j) = true := by
            simp only [otop, decide_eq_true_eq]
            exact ⟨j, hj2, by simp [singleInput]⟩
          rw [h6, h7] at h5
          exact Bool.noConfusion h5
        simp only [hno, ite_false] at hA1 hA2
        have h6 := hA2 (fun w => w = otop x ∨ ∃ j, w = var (x.succAbove j)) (by
          intro w hw'
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw'
          have hmx : m ≠ x := fun e => hnx (e ▸ hm)
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hmx
          exact Or.inr ⟨j, by rw [hj]⟩) (Or.inl rfl)
        have h7 := top_elim (otop x) _ (fun w => ∃ j, w = var (x.succAbove j)) _ (by
          rintro w ⟨j, rfl⟩ p hp'
          simp only [otop, decide_eq_true_eq]
          exact ⟨x.succAbove j, Fin.succAbove_ne x j, hp'⟩) (by
          intro he
          have h8 := (thr_rst hF x).1 0
          rw [he] at h8
          have h9 : otop x (singleInput (x.succAbove 0)) = true := by
            simp only [otop, decide_eq_true_eq]
            exact ⟨x.succAbove 0, Fin.succAbove_ne x 0, by simp [singleInput]⟩
          rw [h9] at h8
          exact Bool.noConfusion h8) h6
        have h8 := UC_monoA (A' := fun _ => True) (fun _ _ => trivial) _ _ _ h7
        exact U4 x.succAbove Fin.succAbove_right_injective _ (thr_rst hF x).1 (thr_rst hF x).2
          (UC_le (by omega) h8)
      · refine ih s' (by omega) h0 ys' _ hrun ?_ (by omega) hthr
        intro w hw'
        rcases List.mem_append.1 hw' with hw' | hw'
        · exact ⟨x, List.eq_of_mem_replicate hw'⟩
        · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hw'
          exact ⟨m, rfl⟩

theorem M5 {F : BF} (hF : ThrL (fun _ => True) F) :
    ¬ UC gF MonoA 9 (fun w => ∃ i, w = var i) F := by
  intro hu
  obtain ⟨t', ht, ws, hws, hr⟩ := to_run hF hu
  have h9 := U5T hF (TR.monoC (fun _ _ _ _ => trivial) hr) hws
  have ht9 : t' = 9 := by omega
  subst ht9
  have e : outF [F] = F := funext fun x => by simp [outF]
  exact GS 9 F [] ws hr hws rfl (by rw [e]; exact hF)

end ThresholdFive
namespace ThresholdFive
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gv (g : Gate) (W : List BF) : BF :=
  fun x => g.op.eval (g.inputs.map fun i => (W.getD i zF) x)

def wiresF : List Gate → List BF → List BF
  | [], W => W
  | g :: gs, W => wiresF gs (W ++ [gv g W])

theorem getD_map_x (W : List BF) (i : ℕ) (x : Fin 5 → Bool) :
    (W.map fun w => w x).getD i false = (W.getD i zF) x := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> rfl

theorem wires_eq (x : Fin 5 → Bool) : ∀ (gs : List Gate) (W : List BF),
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (W.map fun w => w x) = (wiresF gs W).map fun w => w x
  | [], W => rfl
  | g :: gs, W => by
    simp only [List.foldl_cons, wiresF]
    rw [← wires_eq x gs (W ++ [gv g W])]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, gv, getD_map_x]

theorem getD_mem (W : List BF) (i : ℕ) : W.getD i zF ∈ W ∨ W.getD i zF = zF := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : W[i]? with _ | a
  · exact Or.inr rfl
  · exact Or.inl (List.mem_of_getElem? h)

def oneF : BF := fun _ => true
def Ready (S : BF → Prop) (w : BF) := w=zF ∨ w=oneF ∨ S w

theorem monoForm (g : Gate) (W : List BF) (op : g.op = GateOp.and ∨ g.op = GateOp.or)
    (arity : g.inputs.length≤2) (S : BF → Prop) (available : ∀ w∈W, Ready S w) :
    Ready S (gv g W) ∨ ∃ k a b, MonoA k ∧ S a ∧ S b ∧ gv g W=gF k a b := by
  have get (i : ℕ) : Ready S (W.getD i zF) :=
    (getD_mem W i).elim (available _) Or.inl
  have binary (k : Fin 4) (hk : MonoA k) (a b : BF) (h : gv g W=gF k a b)
      (ha : Ready S a) (hb : Ready S b) :
      Ready S (gv g W) ∨ ∃ k a b, MonoA k ∧ S a ∧ S b ∧ gv g W=gF k a b := by
    rcases mono_cases k hk with rfl|rfl <;> rw [h]
    · rcases ha with rfl|rfl|aS
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl hb
      · rcases hb with rfl|rfl|bS
        · exact Or.inl (Or.inl (funext fun x => Bool.and_false _))
        · exact Or.inl (Or.inr (Or.inr (by simpa [gF_and,oneF] using aS)))
        · exact Or.inr ⟨0,a,b,hk,aS,bS,rfl⟩
    · rcases ha with rfl|rfl|aS
      · exact Or.inl hb
      · exact Or.inl (Or.inr (Or.inl rfl))
      · rcases hb with rfl|rfl|bS
        · exact Or.inl (Or.inr (Or.inr (by simpa [gF_or,zF] using aS)))
        · exact Or.inl (Or.inr (Or.inl (funext fun x => Bool.or_true _)))
        · exact Or.inr ⟨1,a,b,hk,aS,bS,rfl⟩
  rcases g with ⟨operation,ins⟩
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨l, rest⟩⟩⟩
  · rcases op with rfl|rfl
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inl rfl)
  · rcases op with rfl|rfl <;> apply Or.inl <;> convert get i using 1 <;> congr 1 <;> funext x <;> simp [gv,GateOp.eval]
  · rcases op with rfl|rfl
    · exact binary 0 (by simp [MonoA] : MonoA 0) _ _ (by funext x; simp [gv,GateOp.eval,gF_and]) (get i) (get j)
    · exact binary 1 (by simp [MonoA] : MonoA 1) _ _ (by funext x; simp [gv,GateOp.eval,gF_or]) (get i) (get j)
  · simp at arity

theorem circuitRun (gs : List Gate) (o : ℕ) (mono : ∀ g∈gs,
    (g.op=GateOp.and ∨ g.op=GateOp.or) ∧ g.inputs.length≤2) (S : BF → Prop)
    (W : List BF) (stored : ∀ w∈W, Ready S w) :
    Ready (UC gF MonoA gs.length S) ((wiresF gs W).getD o zF) := by
  induction gs generalizing S W with
  | nil => exact (getD_mem W o).elim (stored _) Or.inl
  | cons g gs ih =>
    have tail := fun f (hf : f∈gs) => mono f (List.mem_cons_of_mem _ hf)
    obtain ⟨op,arity⟩ := mono g (by simp)
    rcases monoForm g W op arity S stored with free|⟨k,a,b,hk,ha,hb,eq⟩
    · have prev := ih tail S (W++[gv g W]) (by
        intro w hw
        rcases List.mem_append.mp hw with left|right
        · exact stored _ left
        · simpa using (List.mem_singleton.mp right ▸ free : Ready S w))
      rcases prev with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (UC_le (by simp) h))
    · let A (w : BF) := w=gF k a b ∨ S w
      have prev := ih tail A (W++[gv g W]) (by
        intro w hw
        rcases List.mem_append.mp hw with left|right
        · exact (stored w left).imp id (fun q => q.imp id Or.inr)
        · obtain rfl := List.mem_singleton.mp right
          exact Or.inr (Or.inr (Or.inl eq)))
      rcases prev with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (UC_gate k a b hk ha hb h))

end ThresholdFive

namespace ThresholdFive

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem thresholdTen {C : Circuit} (mono : Monotone2 C)
    (pos : ∀ x : Fin 5 → Bool, (List.ofFn x).count true = 2 → C.eval (List.ofFn x) = true)
    (neg : ∀ x : Fin 5 → Bool, (List.ofFn x).count true ≤ 1 → C.eval (List.ofFn x) = false) :
    10 ≤ C.size := by
  let F : BF := fun x => C.eval (List.ofFn x)
  have singles : ∀ i : Fin 5, (List.ofFn (singleInput i)).count true ≤ 1 := by decide
  have doubles : ∀ i j : Fin 5, i ≠ j → (List.ofFn (pairInput i j)).count true = 2 := by decide
  have thr : ThrL (fun _ => True) F := by
    refine ⟨?_, ?_⟩
    · intro i _
      exact neg _ (singles i)
    · intro i j _ _ h
      exact pos _ (doubles i j h)
  have same : (wiresF C.gates (List.ofFn var)).getD C.output zF = F := by
    funext x
    change _ = C.eval (List.ofFn x)
    rw [← getD_map_x, ← wires_eq]
    simp only [Circuit.eval, Circuit.wires, List.map_ofFn]
    rfl
  have h := circuitRun C.gates C.output mono (fun w => ∃ i, w = var i) (List.ofFn var) (by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact Or.inr (Or.inr ⟨i, rfl⟩))
  rw [same] at h
  rcases h with hz | hu | real
  · exact False.elim (thr_ne_zero thr hz)
  · have bad := thr.1 0 trivial
    rw [hu] at bad
    contradiction
  · by_contra! small
    apply M5 thr
    change C.gates.length < 10 at small
    exact UC_le (show C.gates.length ≤ 9 by omega) real

end ThresholdFive

open PEqualNP.Outside.L_meta_115541_aux.Abstract

theorem merged_impossible {S g o} (hg : Good 12 S g)
    (sol : Solves (Finset.range 5) {0,1} S g o) (small : S.card ≤ 11) : False := by
  obtain ⟨T,h,q,good,solves,saved⟩ := mergedDiscount hg sol
  obtain ⟨C,mon,sz,pos,neg⟩ := ioTo (n:=5) (by decide) good solves
  have ten := ThresholdFive.thresholdTen mon pos neg
  omega

end PEqualNP.Outside.L_meta_115541_aux.Crown

theorem PEqualNP.Outside.L_meta_115541 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 5) (v : Fin 5) => (32435687 : ℕ).testBit (5 * u.val + v.val)) 14) := by
  intro candidate
  obtain ⟨S,g,o,good,sol,size⟩ := PEqualNP.Outside.L_meta_115541_aux.Crown.initial candidate
  have deletion : PEqualNP.Outside.L_meta_115541_aux.Crown.NoDeletion := by
    intro M T i p h hi sub h0 h1 mem ok sh budget
    exact PEqualNP.Outside.L_meta_115541_aux.Crown.deleted_impossible hi sub h0 h1 mem ok sh budget
  obtain ⟨T,h,p,ht,st,ct⟩ := PEqualNP.Outside.L_meta_115541_aux.Crown.threeMerges deletion good sol size
  exact PEqualNP.Outside.L_meta_115541_aux.Crown.merged_impossible ht st ct
