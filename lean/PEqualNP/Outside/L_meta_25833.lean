import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25833_aux

open PEqualNP.CircuitLowerBounds
abbrev K := ZMod 2
abbrev V (d : ℕ) := Fin d → K
abbrev M (d : ℕ) := V d × K
abbrev Raw (d : ℕ) := ℕ →₀ M d

def bit (x : Bool) : K := if x then 1 else 0

theorem bit_dec (a : K) : bit (decide (a = 1)) = a := by revert a; decide

def ar (g : Gate) := g.inputs.length == 2

def nl (g : Gate) := ar g &&
  xor (xor (g.op.eval [false,false]) (g.op.eval [false,true]))
    (xor (g.op.eval [true,false]) (g.op.eval [true,true]))

def weights {d : ℕ} (w : Raw d) (x : ℕ → Bool) : M d :=
  w.sum fun i a => if x i then a else 0

theorem weights_add {d : ℕ} (w u : Raw d) (x : ℕ → Bool) :
    weights (w + u) x = weights w x + weights u x := by
  apply Finsupp.sum_add_index
  · simp
  · intro i _ a b
    cases x i <;> simp

theorem weights_single {d : ℕ} (i : ℕ) (v : M d) (x : ℕ → Bool) :
    weights (Finsupp.single i v) x = if x i then v else 0 := by
  apply Finsupp.sum_single_index
  simp

theorem weights_update {d : ℕ} (w : Raw d) (i : ℕ) (b : Bool) (x : ℕ → Bool) :
    weights w (Function.update x i b) = weights (w.erase i) x + (if b then w i else 0) := by
  conv_lhs => rw [← Finsupp.erase_add_single i w]
  rw [weights_add, weights_single, Function.update_self]
  congr 1
  apply Finsupp.sum_congr
  intro j hj
  rw [Finsupp.support_erase, Finset.mem_erase] at hj
  rw [Function.update_of_ne hj.1]

def invoke {d : ℕ} (f : V d → K) (v : M d) := f v.1 + v.2

def translate {d : ℕ} (f : V d → K) (v : M d) := fun a => f (a + v.1) + v.2

theorem trans_eval {d : ℕ} (f : V d → K) (v u : M d) :
    invoke (translate f v) u = invoke f (u + v) := by simp [invoke, translate]; abel

def mixed {d : ℕ} (a : M d) := a.1 ≠ 0 ∧ a.2 ≠ 0

def covered {d : ℕ} (R : Finset (V d)) (flag : ℕ) (a : M d) : Prop :=
  (a.1 ≠ 0 → a.1 ∈ R) ∧ (mixed a → 1 ≤ flag)

def covers {d : ℕ} (R : Finset (V d)) (flag : ℕ) (w : Raw d) :=
  ∀ i, covered R flag (w i)

theorem cov_zero {d : ℕ} (R : Finset (V d)) (flag : ℕ) : covered R flag 0 := by
  simp [covered, mixed]

theorem cov_mono {d : ℕ} {R S : Finset (V d)} {i j : ℕ} {v : M d}
    (h : covered R i v) (hR : R ⊆ S) (hi : i ≤ j) : covered S j v :=
  ⟨fun hn => hR (h.1 hn), fun hm => (h.2 hm).trans hi⟩

theorem join {d : ℕ} {R : Finset (V d)} {f : ℕ} (w : Raw d) (i : ℕ) (v : M d)
    (hw : covers R f w) (hv : covered R f v) :
    ∃ (S : Finset (V d)) (g : ℕ), R ⊆ S ∧ f ≤ g ∧
      covers S g (Finsupp.single i v + w) ∧
      (Finsupp.single i v + w).support.card + S.card + g ≤
        w.support.card + R.card + f + 1 := by
  classical
  let u := w i
  let z := v + u
  let S := if z.1 = 0 then R else insert z.1 R
  let g := if mixed z then max f 1 else f
  have hRS : R ⊆ S := by dsimp [S]; split <;> simp
  have hfg : f ≤ g := by dsimp [g]; split <;> simp
  refine ⟨S, g, hRS, hfg, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      change covered S g z
      constructor
      · intro hn
        simp [S, hn]
      · intro hm
        simp [g, hm]
    · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne h, zero_add]
      exact cov_mono (hw j) hRS hfg
  · have hsup : (Finsupp.single i v + w).support ⊆ insert i w.support := by
      intro j hj
      by_cases hij : i = j
      · simp [hij]
      · simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hij), zero_add] at hj
        exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hj)
    have hsc := Finset.card_le_card hsup
    have hSR : S.card ≤ R.card + 1 := by
      dsimp [S]; split
      · omega
      · exact Finset.card_insert_le _ _
    have hg : g ≤ f + 1 := by dsimp [g]; split <;> omega
    by_cases hu : i ∈ w.support
    · rw [Finset.insert_eq_of_mem hu] at hsc
      by_cases hgf : g ≤ f
      · omega
      have hh : mixed z ∧ f = 0 := by dsimp [g] at hgf; split at hgf <;> simp_all
      have hp : v.1 = 0 ∨ u.1 = 0 := by
        by_contra! h
        have h1 : v.2 = 0 := by by_contra h'; have := hv.2 ⟨h.1, h'⟩; omega
        have h2 : u.2 = 0 := by by_contra h'; have := (hw i).2 ⟨h.2, h'⟩; omega
        exact hh.1.2 (by simp [z, h1, h2])
      have hz : z.1 ∈ R := by
        rcases hp with h | h
        · have he : z.1 = u.1 := by simp [z, h]
          exact he ▸ (hw i).1 (he ▸ hh.1.1)
        · have he : z.1 = v.1 := by simp [z, h]
          exact he ▸ hv.1 (he ▸ hh.1.1)
      have he : S = R := by simp [S, hh.1.1, Finset.insert_eq_of_mem hz]
      rw [he]
      omega
    · have hui : u = 0 := Finsupp.notMem_support_iff.mp hu
      have hz : z = v := by simp [z, hui]
      have he : S = R := by
        dsimp [S]
        rw [hz]
        split
        · rfl
        · exact Finset.insert_eq_of_mem (hv.1 (by assumption))
      have hge : g = f := by
        dsimp [g]
        rw [hz]
        split
        · exact max_eq_left (hv.2 (by assumption))
        · rfl
      have hle := Finset.card_insert_le i w.support
      rw [he, hge]
      omega

def pref {d : ℕ} (a b : K) (v : V d) : V (d+2) := Fin.cons a (Fin.cons b v)

def rest {d : ℕ} (v : V (d+2)) : V d := fun i => v i.succ.succ

theorem pref_ext {d : ℕ} {x y : V (d+2)} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1)
    (hr : rest x = rest y) : x = y := by
  funext j
  refine Fin.cases h₀ (fun j => ?_) j
  exact Fin.cases h₁ (congrFun hr) j

theorem parts {d : ℕ} (x : V (d+2)) : pref (x 0) (x 1) (rest x) = x := by
  apply pref_ext <;> rfl

theorem pref_add {d : ℕ} (a b c e : K) (u v : V d) :
    pref a b u + pref c e v = pref (a+c) (b+e) (u+v) := by
  apply pref_ext <;> rfl

@[simp] theorem pref_zero {d : ℕ} : pref 0 0 (0 : V d) = 0 := by apply pref_ext <;> rfl

def up {d : ℕ} (v : M d) : M (d+2) := (pref 0 0 v.1, v.2)

@[simp] theorem up_zero {d : ℕ} : up (0 : M d) = 0 := by simp [up]

noncomputable def raised {d : ℕ} (w : Raw d) : Raw (d+2) := Finsupp.mapRange up up_zero w

theorem weights_up {d : ℕ} (w : Raw d) (x : ℕ → Bool) :
    weights (raised w) x = up (weights w x) := by
  let L : M d →+ M (d+2) :=
    { toFun := up
      map_zero' := up_zero
      map_add' := fun a b => by ext1; · simp [up, pref_add]
                                · rfl }
  change _ = L _
  unfold weights raised
  rw [Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
  apply Finsupp.sum_congr
  intro i _
  cases x i <;> simp [L]

def eL (d : ℕ) : M (d+2) := (pref 1 0 0, 0)
def eR (d : ℕ) : M (d+2) := (pref 0 1 0, 0)

def expand {d : ℕ} (op : Bool → Bool → Bool) (f : V d → K) (v : M d) :
    V (d+2) → K := fun z =>
  invoke f ((rest z, 0) + if op (decide (z 0 = 1)) (decide (z 1 = 1)) then v else 0)

theorem expand_eval {d : ℕ} (op : Bool → Bool → Bool) (f : V d → K) (v a : M d)
    (x y : Bool) : invoke (expand op f v)
      ((if x then eL d else 0) + (if y then eR d else 0) + up a) =
      invoke f (a + if op x y then v else 0) := by
  have hz : ((if x then eL d else 0) + (if y then eR d else 0) + up a : M (d+2)) =
      (pref (bit x) (bit y) a.1, a.2) := by
    cases x <;> cases y <;> simp [eL, eR, up, bit, Prod.mk_add_mk, pref_add]
  rw [hz]
  have hb (b : Bool) : decide (bit b = 1) = b := by cases b <;> decide
  change invoke f ((a.1, 0) + if op (decide (bit x = 1)) (decide (bit y = 1)) then v else 0) + a.2 = _
  rw [hb, hb]
  cases op x y <;> simp [invoke]; abel

theorem lift_cover {d : ℕ} (R : Finset (V d)) (f : ℕ) (w : Raw d) (hw : covers R f w) :
    ∃ S : Finset (V (d+2)), covers S f (raised w) ∧ covered S f (eL d) ∧
      covered S f (eR d) ∧ S.card ≤ R.card + 2 := by
  classical
  let S := R.image (pref 0 0)
  let U := insert (eL d).1 (insert (eR d).1 S)
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro i
    change covered U f (up (w i))
    have h := hw i
    have hn : (up (w i)).1 ≠ 0 → (w i).1 ≠ 0 := by
      intro hp he
      apply hp
      simp [up, he]
    constructor
    · intro hp
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (h.1 (hn hp))))
    · exact fun hm => h.2 ⟨hn hm.1, hm.2⟩
  · simp [covered, mixed, U, eL]
  · simp [covered, mixed, U, eR]
  · have := Finset.card_insert_le (eL d).1 (insert (eR d).1 S)
    have := Finset.card_insert_le (eR d).1 S
    have : S.card ≤ R.card := Finset.card_image_le
    dsimp [U]
    omega

theorem erase_cov {d : ℕ} {w : Raw d} {R f} (hw : covers R f w) (i : ℕ) :
    covers R f (w.erase i) := by
  intro j
  rw [Finsupp.erase_apply]
  split
  · exact cov_zero _ _
  · exact hw _

def readBits (x : List Bool) (i : ℕ) := x.getD i false

theorem appendBits (x : List Bool) (b : Bool) :
    readBits (x ++ [b]) = Function.update (readBits x) x.length b := by
  funext i
  rcases lt_trichotomy i x.length with hi | rfl | hi
  · rw [Function.update_of_ne hi.ne]
    exact List.getD_append _ _ _ _ hi
  · rw [Function.update_self]
    simp [readBits]
  · rw [Function.update_of_ne hi.ne']
    simp only [readBits, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (x ++ [b]).length ≤ i by simp; omega),
      List.getElem?_eq_none hi.le, Option.getD_none]

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map (readBits w))]) x

def parity (op : Bool → Bool → Bool) :=
  xor (xor (op false false) (op false true)) (xor (op true false) (op true true))

theorem affine2 : ∀ op : Bool → Bool → Bool, parity op = false →
    ∃ k l r : Bool, ∀ x y, op x y = xor k (xor (l && x) (r && y)) := by decide

theorem affine1 : ∀ op : Bool → Bool, ∃ k l : Bool, ∀ x, op x = xor k (l && x) := by decide

theorem two_self (x : K) : x + x = 0 := by revert x; decide

theorem mask_self {d : ℕ} (v : M d) : v + v = 0 := by
  ext <;> apply two_self

theorem xor_mask {d : ℕ} (a b : Bool) (v : M d) :
    (if xor a b then v else 0) = (if a then v else 0) + (if b then v else 0) := by
  cases a <;> cases b <;> simp [mask_self]

def parityBits (x : ℕ → Bool) (is : List ℕ) := (is.map x).foldr xor false

theorem gateAff (g : Gate) (h : g.inputs.length ≤ 2) (hn : nl g = false) :
    ∃ (is : List ℕ) (k : Bool), is.length ≤ g.inputs.length ∧ ∀ x : ℕ → Bool,
      g.op.eval (g.inputs.map x) = xor k (parityBits x is) := by
  cases hi : g.inputs with
  | nil => exact ⟨[], g.op.eval [], by simp, fun x => by simp [parityBits]⟩
  | cons i is =>
    cases is with
    | nil =>
      obtain ⟨k, l, he⟩ := affine1 fun b => g.op.eval [b]
      refine ⟨if l then [i] else [], k, ?_, ?_⟩
      · cases l <;> simp
      · intro x
        cases l <;> simpa [parityBits] using he (x i)
    | cons j js =>
      have hz : js = [] := by simpa [hi] using h
      subst js
      let op := fun a b => g.op.eval [a,b]
      have hp : parity op = false := by simpa [nl, ar, hi, op, parity] using hn
      obtain ⟨k, l, r, he⟩ := affine2 op hp
      refine ⟨(if l then [i] else []) ++ (if r then [j] else []), k, ?_, ?_⟩
      · cases l <;> cases r <;> simp
      · intro x
        cases l <;> cases r <;> simpa [op, parityBits] using he (x i) (x j)

noncomputable def scatter {d : ℕ} (v : M d) (w : Raw d) : List ℕ → Raw d
  | [] => w
  | i :: is => Finsupp.single i v + scatter v w is

theorem scatter_eval {d : ℕ} (v : M d) (w : Raw d) (is : List ℕ) (x : ℕ → Bool) :
    weights (scatter v w is) x = weights w x + if parityBits x is then v else 0 := by
  induction is with
  | nil => simp [scatter, parityBits]
  | cons i is ih =>
    rw [scatter, weights_add, weights_single, ih]
    change _ = _ + if xor (x i) (parityBits x is) then v else 0
    rw [xor_mask]
    abel

theorem scatter_cov {d : ℕ} (v : M d) (w : Raw d) (is : List ℕ) {R f}
    (hv : covered R f v) (hw : covers R f w) :
    ∃ S g, covers S g (scatter v w is) ∧ R ⊆ S ∧ f ≤ g ∧
      (scatter v w is).support.card + S.card + g ≤ w.support.card + R.card + f + is.length := by
  induction is with
  | nil => exact ⟨R, f, hw, Finset.Subset.rfl, le_rfl, by simp [scatter]⟩
  | cons i is ih =>
    obtain ⟨S, g, hS, hRS, hfg, hcnt⟩ := ih
    obtain ⟨U, b, hSU, hgb, hU, hb⟩ := join _ i v hS (cov_mono hv hRS hfg)
    exact ⟨U, b, hU, hRS.trans hSU, hfg.trans hgb, by simp only [scatter, List.length_cons]; omega⟩

def model {d : ℕ} (gs : List Gate) (n out : ℕ) (w : Raw d) (f : V d → K) : Prop :=
  ∀ x : List Bool, x.length = n →
    bit ((W gs x).getD out false) = invoke f (weights w (readBits x))

theorem descend {d : ℕ} {gs : List Gate} {g : Gate} {n out : ℕ}
    {w : Raw d} {f : V d → K} (h : model gs (n+1) out w f)
    (x : List Bool) (hx : x.length = n) :
    bit ((W (g :: gs) x).getD out false) =
      invoke f (weights (w.erase n) (readBits x) +
        if g.op.eval (g.inputs.map (readBits x)) then w n else 0) := by
  change bit ((W gs (x ++ [_])).getD out false) = _
  rw [h _ (by simp [hx]), appendBits, hx, weights_update]

theorem representation (Good : (d : ℕ) → (V d → K) → Prop)
    (hbase : Good 0 (fun _ => 0))
    (htrans : ∀ {d} {f : V d → K}, Good d f → ∀ v, Good d (translate f v))
    (hexp : ∀ {d} {f : V d → K}, Good d f → ∀ op, parity op = true → ∀ v, Good (d+2) (expand op f v))
    (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) (n out : ℕ) :
    ∃ (d : ℕ) (w : Raw d) (R : Finset (V d)) (flag : ℕ) (f : V d → K),
      model gs n out w f ∧ Good d f ∧ covers R flag w ∧
      d ≤ 2 * gs.countP nl ∧ w.support.card + R.card + flag ≤ gs.countP ar + d + 1 := by
  classical
  induction gs generalizing n with
  | nil =>
    let a : M 0 := (0, 1)
    refine ⟨0, Finsupp.single out a, ∅, 0, _, ?_, hbase, ?_, by simp, ?_⟩
    · intro x _
      rw [weights_single]
      change bit (readBits x out) = _
      cases readBits x out <;> rfl
    · intro i
      by_cases h : i = out
      · subst i; simp [a, covered, mixed]
      · simp [Finsupp.single_eq_of_ne h, cov_zero]
    · simp [a]
  | cons g gs ih =>
    obtain ⟨d, w, R, flag, f, hm, hG, hcov, hd, hc⟩ :=
      ih (fun a ha => hg a (List.mem_cons_of_mem _ ha)) (n+1)
    have hw := erase_cov hcov n
    have hv := hcov n
    have hlen := hg g (by simp)
    by_cases hn : w n = 0
    · refine ⟨d, w.erase n, R, flag, f, ?_, hG, hw, ?_, ?_⟩
      · intro x hx
        simpa [hn] using descend hm (g := g) x hx
      · simp only [List.countP_cons]; split <;> omega
      · have he := Finset.card_le_card (Finset.erase_subset (s := w.support) (a := n))
        rw [Finsupp.support_erase]
        simp only [List.countP_cons]; split <;> omega
    have hpop : (w.erase n).support.card + 1 = w.support.card := by
      rw [Finsupp.support_erase]
      exact Finset.card_erase_add_one (Finsupp.mem_support_iff.mpr hn)
    cases hnl : nl g with
    | false =>
      obtain ⟨is, k, hk, hop⟩ := gateAff g hlen hnl
      obtain ⟨U, b, hU, _, _, hb⟩ := scatter_cov (w n) (w.erase n) is hv hw
      refine ⟨d, scatter (w n) (w.erase n) is, U, b, translate f (if k then w n else 0),
        ?_, htrans hG _, hU, ?_, ?_⟩
      · intro x hx
        rw [descend hm x hx, hop, trans_eval, scatter_eval, xor_mask]
        congr 1
        abel
      · simpa [List.countP_cons, hnl] using hd
      · simp only [List.countP_cons, ar, beq_iff_eq]
        split <;> omega
    | true =>
      have har : ar g = true := (Bool.and_eq_true_iff.mp hnl).1
      have htwo : g.inputs.length = 2 := by simpa [ar] using har
      obtain ⟨i, j, hij⟩ : ∃ i j, g.inputs = [i,j] := by
        cases h : g.inputs with
        | nil => simp [h] at htwo
        | cons a l =>
          cases l with
          | nil => simp [h] at htwo
          | cons b l =>
            have : l = [] := by simpa [h] using htwo
            exact ⟨a,b,by rw [this]⟩
      let op := fun a b => g.op.eval [a,b]
      have hp : parity op = true := (Bool.and_eq_true_iff.mp hnl).2
      obtain ⟨S, hS, hL, hR, hSc⟩ := lift_cover R flag (w.erase n) hw
      obtain ⟨U, a, hSU, hfa, hU, hUc⟩ := join _ j _ hS hR
      obtain ⟨D, b, _, _, hD, hDc⟩ := join _ i _ hU (cov_mono hL hSU hfa)
      refine ⟨d+2, _, D, b, expand op f (w n), ?_, hexp hG op hp _, hD, ?_, ?_⟩
      · intro x hx
        rw [descend hm x hx, weights_add, weights_add, weights_single, weights_single, weights_up,
          ← add_assoc, expand_eval, hij]
        rfl
      · simp only [List.countP_cons, hnl, ite_true]; omega
      · have hr : (raised (w.erase n)).support.card ≤ (w.erase n).support.card :=
          Finset.card_le_card Finsupp.support_mapRange
        simp only [List.countP_cons, har, ite_true]
        omega

theorem hotRead {n : ℕ} (i j : Fin n) :
    readBits (PEqualNP.Represents.oneEach i j) = fun t => decide (t = i.val ∨ t = n + j.val) := by
  funext t
  unfold readBits PEqualNP.Represents.oneEach
  by_cases h : t < n
  · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem?_getD,
      List.getElem?_ofFn]
    simp [h, Fin.ext_iff, show t ≠ n + j.val by omega]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    by_cases h' : t - n < n
    · simp [h', Fin.ext_iff, show t ≠ i.val by omega, show (t - n = j.val) ↔ t = n+j.val by omega]
    · simp [h', show t ≠ i.val by omega, show t ≠ n+j.val by omega]

theorem hotWeights {n d : ℕ} (w : Raw d) (i j : Fin n) :
    weights w (readBits (PEqualNP.Represents.oneEach i j)) = w i.val + w (n+j.val) := by
  rw [hotRead]
  unfold weights Finsupp.sum
  have he (t : ℕ) : (if decide (t = i.val ∨ t = n+j.val) then w t else 0) =
      (if i.val = t then w i.val else 0) + (if n+j.val = t then w (n+j.val) else 0) := by
    have hn : i.val ≠ n+j.val := by omega
    by_cases hi : t = i.val
    · subst t; simp [Ne.symm hn]
    · by_cases hj : t = n+j.val
      · subst t; simp [hn]
      · simp [hi, hj, Ne.symm hi, Ne.symm hj]
  simp_rw [he, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finsupp.mem_support_iff, ite_not]
  split <;> split <;> simp_all

def dot {k : ℕ} (u v : V k) : K := ∑ i, u i * v i

theorem dot_single {k : ℕ} (u : V k) (i : Fin k) :
    dot u (Pi.single i 1) = u i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem dot_comm {k : ℕ} (u v : V k) : dot u v = dot v u := by
  unfold dot
  simp_rw [mul_comm]

theorem dot_zero {k : ℕ} (u : V k) : dot u 0 = 0 := by simp [dot]

theorem labels_inj {k d : ℕ} (a : V k → M d) (b : V k → M d)
    (f : V d → K) (Q R : V k → K)
    (h : ∀ x y, dot x y + Q x + R y = invoke f (a x + b y)) :
    Function.Injective (fun x => (a x).1) := by
  intro x x' he
  have h' (y : V k) : dot x y + Q x + (a x').2 = dot x' y + Q x' + (a x).2 := by
    have p := h x y
    have q := h x' y
    simp only [invoke, Prod.fst_add, Prod.snd_add, he] at p q
    linear_combination p - q
  have hz := h' 0
  rw [dot_zero, dot_zero, zero_add, zero_add] at hz
  funext i
  have hi := h' (Pi.single i 1)
  rw [dot_single, dot_single] at hi
  linear_combination hi - hz

theorem label_count {d n : ℕ} (z : Fin n → M d) (hz : Function.Injective fun i => (z i).1)
    (pool : Finset (V d)) (hp : ∀ i, (z i).1 ≠ 0 → (z i).1 ∈ pool) :
    n ≤ pool.card + 1 := by
  classical
  have h := Finset.card_le_card_of_injOn (s := Finset.univ) (t := insert 0 pool)
    (fun i : Fin n => (z i).1) (by
      intro i _
      by_cases h : (z i).1 = 0
      · simp [h]
      · exact Finset.mem_insert_of_mem (hp i h)) hz.injOn
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (Finset.card_insert_le _ _)

theorem label_zeros {d n : ℕ} (z : Fin n → M d) (hz : Function.Injective fun i => (z i).1) :
    (Finset.univ.filter fun i => z i = 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  exact hz (congrArg Prod.fst ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))

theorem raw_counts {d n : ℕ} (w : Raw d)
    (hl : Function.Injective fun i : Fin n => (w i.val).1)
    (hr : Function.Injective fun i : Fin n => (w (n+i.val)).1) :
    ∃ l r : ℕ, (Finset.univ.filter (fun i : Fin n => w i.val = 0)).card = l ∧
      (Finset.univ.filter (fun i : Fin n => w (n+i.val) = 0)).card = r ∧
      l ≤ 1 ∧ r ≤ 1 ∧ 2*n ≤ w.support.card + l + r := by
  classical
  let L := Finset.univ.filter (fun i : Fin n => w i.val ≠ 0)
  let R := Finset.univ.filter (fun i : Fin n => w (n+i.val) ≠ 0)
  have h1 := label_zeros (fun i : Fin n => w i.val) hl
  have h2 := label_zeros (fun i : Fin n => w (n+i.val)) hr
  refine ⟨_, _, rfl, rfl, h1, h2, ?_⟩
  have hL : L.card + (Finset.univ.filter (fun i : Fin n => w i.val = 0)).card = n := by
    simpa [L] using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin n => w i.val ≠ 0)
  have hR : R.card + (Finset.univ.filter (fun i : Fin n => w (n+i.val) = 0)).card = n := by
    simpa [R] using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin n => w (n+i.val) ≠ 0)
  let a := L.image Fin.val
  let b := R.image (fun i : Fin n => n+i.val)
  have hab : Disjoint a b := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hy
    omega
  have hsub : a ∪ b ⊆ w.support := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hi).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hi).2
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hab] at h
  dsimp [a,b] at h
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_image_of_injective _
    (fun i j h => Fin.ext (Nat.add_left_cancel h))] at h
  omega

theorem pure_at_min {d n : ℕ} (w : Raw d) (R : Finset (V d)) (flag b k : ℕ)
    (hd : d ≤ k) (hc : w.support.card + R.card + flag ≤ b + d + 1)
    (hlim : b + k + 4 ≤ 3*n) (hw : covers R flag w)
    (hl : Function.Injective fun i : Fin n => (w i.val).1)
    (hr : Function.Injective fun i : Fin n => (w (n+i.val)).1) :
    ∀ i : Fin n, (w i.val).2 = 0 ∧ (w (n+i.val)).2 = 0 := by
  classical
  obtain ⟨l,r,hlc,hrc,hl1,hr1,hcount⟩ := raw_counts w hl hr
  have hpool := label_count (fun i : Fin n => w i.val) hl R (fun i => (hw i.val).1)
  have hf : flag = 0 := by omega
  have hzero (z : Fin n → M d) (hz : Function.Injective fun i => (z i).1)
      (hcov : ∀ i, covered R flag (z i)) (hcard : 0 < (Finset.univ.filter fun i => z i = 0).card)
      (i : Fin n) : (z i).2 = 0 := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
    have hj' := (Finset.mem_filter.mp hj).2
    by_cases h : (z i).1 = 0
    · have he : i = j := hz (by change (z i).1 = (z j).1; rw [h, hj']; rfl)
      rw [he, hj']; rfl
    · by_contra hn
      have := (hcov i).2 ⟨h, hn⟩
      omega
  exact fun i => ⟨hzero _ hl (fun j => hw j.val) (by omega) i,
    hzero _ hr (fun j => hw (n+j.val)) (by omega) i⟩

theorem factorization (Good : (d : ℕ) → (V d → K) → Prop)
    (hbase : Good 0 (fun _ => 0))
    (htrans : ∀ {d} {f : V d → K}, Good d f → ∀ v, Good d (translate f v))
    (hexp : ∀ {d} {f : V d → K}, Good d f → ∀ op, parity op = true → ∀ v, Good (d+2) (expand op f v))
    {k n : ℕ} (label : Fin n ≃ V k) (Q R : V k → K) (C : Circuit)
    (hF : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hC : PEqualNP.Represents.Represents (fun i j =>
      decide (dot (label i) (label j) + Q (label i) + R (label j) = 1)) C) :
    k ≤ 2 * C.gates.countP nl ∧
    (2*C.gates.countP nl ≤ k → 3*n ≤ C.gates.countP ar + k + 4) ∧
    (2*C.gates.countP nl ≤ k → C.gates.countP ar + k + 4 ≤ 3*n →
      ∃ (f : V k → K) (a b : V k ≃ V k), Good k f ∧
        ∀ x y, dot x y + Q x + R y = f (a x + b y)) := by
  classical
  obtain ⟨d,w,pool,flag,f,hm,hG,hcov,hd,hcnt⟩ :=
    representation Good hbase htrans hexp C.gates hF (n+n) C.output
  let a (x : V k) := w (label.symm x).val
  let b (y : V k) := w (n+(label.symm y).val)
  have h (x y : V k) : dot x y + Q x + R y = invoke f (a x + b y) := by
    have h := hm (PEqualNP.Represents.oneEach (label.symm x) (label.symm y))
      (by simp [PEqualNP.Represents.oneEach])
    change bit (C.eval _) = _ at h
    rw [hC] at h
    simpa only [bit_dec, Equiv.apply_symm_apply, hotWeights] using h
  have ha := labels_inj a b f Q R h
  have hb := labels_inj b a f R Q (fun x y => by
    rw [dot_comm x y, add_right_comm, add_comm (b x) (a y)]
    exact h y x)
  have hkd := Fintype.card_le_of_injective _ ha
  simp [V, ZMod.card] at hkd
  have hkd' : k ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hkd
  refine ⟨by omega, ?_, ?_⟩
  · intro ht
    have hal : Function.Injective fun i : Fin n => (w i.val).1 := by
      simpa [a, Function.comp_def] using ha.comp label.injective
    have hbr : Function.Injective fun i : Fin n => (w (n+i.val)).1 := by
      simpa [b, Function.comp_def] using hb.comp label.injective
    obtain ⟨l,r,_,_,hl1,hr1,hrc⟩ := raw_counts w hal hbr
    have hp := label_count (fun i : Fin n => w i.val) hal pool (fun i => (hcov i.val).1)
    omega
  · intro ht hbudget
    have he : d = k := by omega
    subst d
    have hal : Function.Injective fun i : Fin n => (w i.val).1 := by
      simpa [a, Function.comp_def] using ha.comp label.injective
    have hbr : Function.Injective fun i : Fin n => (w (n+i.val)).1 := by
      simpa [b, Function.comp_def] using hb.comp label.injective
    have hp := pure_at_min w pool flag _ k le_rfl hcnt hbudget hcov hal hbr
    refine ⟨f, Equiv.ofBijective _ (Finite.injective_iff_bijective.mp ha),
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hb), hG, fun x y => ?_⟩
    have h1 : (a x).2 = 0 := (hp (label.symm x)).1
    have h2 : (b y).2 = 0 := (hp (label.symm y)).2
    simpa [invoke, h1, h2] using h x y

def cmp (s t : K) : ℤ := if s = t then 1 else -1

def Bal {k : ℕ} (f : V k → K) := ∀ u : V k, u ≠ 0 → ∑ z, cmp (f z) (f (z+u)) = 0

def Quad {k : ℕ} (f : V k → K) := ∀ z u v : V k,
    f (z+u+v) - f (z+u) - f (z+v) + f z = f (u+v) - f u - f v + f 0

def Good (k : ℕ) (f : V k → K) := Bal f → Quad f

theorem cmp_add (s t c : K) : cmp (s+c) (t+c) = cmp s t := by simp [cmp]

theorem inv2 (x : K) : -x = x := by revert x; decide

theorem sum_pref {d : ℕ} (g : V (d+2) → ℤ) : ∑ z, g z =
    ∑ z : V d, (g (pref 0 0 z) + g (pref 0 1 z) + g (pref 1 0 z) + g (pref 1 1 z)) := by
  let split (n : ℕ) (g : V (n+1) → ℤ) : ∑ z, g z = ∑ z : V n, (g (Fin.cons 0 z) + g (Fin.cons 1 z)) := by
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => K)).sum_comp g, Fintype.sum_prod_type]
    change (∑ b : Fin 2, ∑ z : V n, g (Fin.cons b z)) = _
    rw [Fin.sum_univ_two, Finset.sum_add_distrib]
    rfl
  rw [split, split]
  apply Finset.sum_congr rfl
  intro z _
  unfold pref
  abel

theorem split_cmp : ∀ (op : Bool → Bool → Bool), parity op = true → ∀ a b : K,
    let L := fun i j => if op i j then a else b
    cmp (L false false) (L true false) + cmp (L false true) (L true true) +
      cmp (L true false) (L false false) + cmp (L true true) (L false true) =
      (if a = b then 4 else 0) := by decide

theorem expand_pref {d : ℕ} (f : V d → K) (v : M d) (op : Bool → Bool → Bool)
    (i j : K) (z : V d) : expand op f v (pref i j z) =
      if op (decide (i=1)) (decide (j=1)) then f (z+v.1) + v.2 else f z := by
  change invoke f ((z,0) + if op (decide (i=1)) (decide (j=1)) then v else 0) = _
  cases op (decide (i=1)) (decide (j=1)) <;> simp [invoke]

theorem good_trans {d : ℕ} {f : V d → K} (hg : Good d f) (v : M d) : Good d (translate f v) := by
  intro hb
  have hf : Bal f := by
    intro u hu
    have h := hb u hu
    calc
      _ = ∑ z, cmp (f (z+v.1)) (f (z+v.1+u)) := (Equiv.sum_comp (Equiv.addRight v.1)
        (fun z => cmp (f z) (f (z+u)))).symm
      _ = _ := by simpa [translate, cmp_add, add_right_comm _ u v.1] using h
  intro z u w
  have h1 := hg hf (z+v.1) u w
  have h2 := hg hf v.1 u w
  dsimp [translate]
  rw [show z+u+w+v.1 = z+v.1+u+w by abel, add_right_comm z u v.1, add_right_comm z w v.1,
    show u+w+v.1=v.1+u+w by abel, add_comm u v.1, add_comm w v.1, zero_add]
  linear_combination h1 - h2

theorem quad_pair : ∀ (g : K × K → K) (z u v : K × K),
    g (z+u+v) - g (z+u) - g (z+v) + g z = g (u+v) - g u - g v + g 0 := by
  decide

theorem good_expand {d : ℕ} {f : V d → K} (hg : Good d f)
    (op : Bool → Bool → Bool) (hp : parity op = true) (v : M d) : Good (d+2) (expand op f v) := by
  intro hb
  let u : V (d+2) := pref 1 0 0
  have hu : u ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  have h := hb u hu
  rw [sum_pref] at h
  have hv (z : V d) : f (z+v.1) + v.2 ≠ f z := by
    have hh : (∑ z : V d, if f (z+v.1)+v.2 = f z then (4 : ℤ) else 0) = 0 := by
      convert h using 1
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [u]
      simp only [pref_add, zero_add, add_zero, show (1:K)+1 = 0 by decide, expand_pref,
        zero_ne_one, decide_false, decide_true, eq_self]
      exact (split_cmp op hp _ _).symm
    have hh' := (Finset.sum_eq_zero_iff_of_nonneg (fun y (_ : y ∈ (Finset.univ : Finset (V d))) =>
      show (0 : ℤ) ≤ (if f (y+v.1)+v.2 = f y then 4 else 0) by split <;> decide)).mp hh z (Finset.mem_univ _)
    intro e
    simp [e] at hh'
  have plus_one : ∀ a b : K, a ≠ b → a = b+1 := by decide
  let g (i j : K) := bit (op (decide (i=1)) (decide (j=1)))
  have formula (i j : K) (z : V d) : expand op f v (pref i j z) = f z + g i j := by
    rw [expand_pref]
    dsimp [g, bit]
    split
    · exact plus_one _ _ (hv z)
    · simp
  have hf : Bal f := by
    intro w hw
    have hn : pref 0 0 w ≠ 0 := fun e => hw (congrArg rest e)
    have h' := hb _ hn
    rw [sum_pref] at h'
    simp only [pref_add, add_zero, formula, cmp_add] at h'
    simp only [Finset.sum_add_distrib] at h'
    omega
  have he (x : V (d+2)) : expand op f v x = f (rest x) + g (x 0) (x 1) :=
    parts x ▸ formula (x 0) (x 1) (rest x)
  intro z a b
  simp only [he]
  have h1 := hg hf (rest z) (rest a) (rest b)
  have h2 := quad_pair (fun p => g p.1 p.2) (z 0,z 1) (a 0,a 1) (b 0,b 1)
  change _ = _ at h2
  dsimp at h2
  have hrest (p q : V (d+2)) : rest (p+q) = rest p + rest q := rfl
  simp only [hrest, show rest (0 : V (d+2)) = 0 by rfl, Pi.add_apply, Pi.zero_apply]
  linear_combination h1 + h2

theorem dot_add_right {k : ℕ} (x a b : V k) : dot x (a+b) = dot x a + dot x b := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_add_left {k : ℕ} (x y a : V k) : dot (x+y) a = dot x a + dot y a := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem vs {k : ℕ} (v : V k) : v+v=0 := by ext i; apply two_self

theorem fromTable {k : ℕ} (Q R f : V k → K) (a b : V k ≃ V k)
    (h : ∀ x y, dot x y + Q x + R y = f (a x + b y)) : Bal f := by
  classical
  intro u hu
  let x := a.symm 0
  let x' := a.symm u
  have hx : a x = 0 := a.apply_symm_apply _
  have hx' : a x' = u := a.apply_symm_apply _
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ x' i := by
    by_contra! hn
    exact hu (hx'.symm.trans ((congrArg a (funext hn)).symm.trans hx))
  have he (y : V k) : cmp (f (b y)) (f (b y+u)) = cmp (dot x y + Q x) (dot x' y + Q x') := by
    have h1 := h x y
    have h2 := h x' y
    rw [hx, zero_add] at h1
    rw [hx', add_comm u] at h2
    rw [← h1, ← h2, cmp_add]
  rw [← Equiv.sum_comp b (fun z => cmp (f z) (f (z+u)))]
  simp only [he]
  let v : V k := Pi.single i 1
  have sign : ∀ s t a b : K, a ≠ b → cmp s t + cmp (s+a) (t+b) = 0 := by decide
  apply Finset.sum_involution (fun y _ => y+v)
  · intro y _
    rw [dot_add_right, dot_add_right]
    dsimp only [v]
    rw [dot_single, dot_single, add_right_comm _ (x i), add_right_comm _ (x' i)]
    exact sign _ _ _ _ hi
  · intro y _ _ hy
    have hz : v = 0 := add_eq_left.mp hy
    have h1 : v i = 1 := by simp [v]
    rw [hz] at h1
    exact zero_ne_one h1
  · simp
  · intro y _
    rw [add_assoc, vs, add_zero]

def pol {k : ℕ} (f : V k → K) (u v : V k) := f (u+v) - f u - f v + f 0

theorem pol_left {k : ℕ} {f : V k → K} (hf : Quad f) (x y z : V k) :
    pol f (x+y) z = pol f x z + pol f y z := by
  unfold pol
  linear_combination hf x y z

theorem right_of_quad {k : ℕ} (Q R f : V k → K) (a b : V k ≃ V k)
    (h : ∀ x y, dot x y + Q x + R y = f (a x + b y)) (hf : Quad f) :
    ∃ (A : V k ≃ₗ[K] V k) (e : K),
      (∀ x u, Q (x+u) + Q x + Q u + Q 0 = dot x (A u)) ∧
      ∀ x, R (A x) = Q x + e := by
  let a' := a.trans (Equiv.addRight (a 0))
  let b' := b.trans (Equiv.addRight (b 0))
  let z := a 0 + b 0
  have h₁ (x y : V k) : z + a' x + b' y = a x + b y := by
    change a 0 + b 0 + (a x + a 0) + (b y + b 0) = _
    have he : a 0 + b 0 + (a x + a 0) + (b y + b 0) =
        (a 0+a 0) + (b 0+b 0) + (a x+b y) := by abel
    simp [he, vs]
  have h₂ (x : V k) : z + a' x = a x + b 0 := by simpa [b',vs] using h₁ x 0
  have h₃ (y : V k) : z + b' y = a 0 + b y := by simpa [a',vs] using h₁ 0 y
  have hp (x y : V k) : pol f (a' x) (b' y) = dot x y := by
    have q := hf z (a' x) (b' y)
    rw [h₁, h₂, h₃] at q
    change _ + f (a 0 + b 0) = _ at q
    rw [← h, ← h, ← h, ← h, dot_zero, dot_comm 0 y, dot_zero, dot_zero] at q
    unfold pol
    linear_combination -q
  have lin (e l : V k ≃ V k) (he : ∀ x y, pol f (e x) (l y) = dot x y) :
      ∀ x y, e (x+y) = e x + e y := by
    intro x y
    obtain ⟨w, hw⟩ := e.surjective (e x + e y)
    have hw' : w = x+y := by
      funext i
      have h' := he w (Pi.single i 1)
      rw [hw, pol_left hf, he, he, dot_single, dot_single, dot_single] at h'
      exact h'.symm
    rwa [← hw']
  have la := lin a' b' hp
  have lb := lin b' a' (fun x y => by
    rw [dot_comm]
    convert hp y x using 1
    unfold pol
    rw [add_comm (b' x) (a' y)]
    abel)
  let E := a'.trans b'.symm
  have le (x y : V k) : E (x+y) = E x + E y := by
    apply b'.injective
    rw [lb]
    change b' (b'.symm _) = b' (b'.symm _) + b' (b'.symm _)
    simp [la]
  have ls (s : K) (x : V k) : E (s • x) = s • E x := by
    have hs : ∀ s : K, s = 0 ∨ s = 1 := by decide
    have he0 : E 0 = 0 := add_left_cancel (a := E 0) (by simpa using (le 0 0).symm)
    rcases hs s with rfl | rfl <;> simp [he0]
  let A : V k ≃ₗ[K] V k := { E with map_add' := le, map_smul' := ls }
  have he (x : V k) : b' (A x) = a' x := b'.apply_symm_apply _
  have qid (x : V k) : Q x + R 0 = f (z + a' x) := by simpa [h₂, dot_zero] using h x 0
  have rid (x : V k) : Q 0 + R (A x) = f (z + a' x) := by
    rw [← he, h₃, ← h, dot_comm 0, dot_zero, zero_add]
  refine ⟨A, R 0 - Q 0, ?_, fun x => by linear_combination rid x - qid x⟩
  intro x u
  have h' := hf z (a' x) (a' u)
  have hxu : z + a' x + a' u = z + a' (x+u) := by rw [la, add_assoc]
  change _ = pol f _ _ at h'
  rw [hxu, ← qid, ← qid, ← qid, ← he u, hp] at h'
  have h0 : Q 0 + R 0 = f z := by simpa [a',vs] using qid 0
  rw [← h0] at h'
  simp only [sub_eq_add_neg, inv2, neg_add_rev] at h'
  linear_combination h' - two_self (R 0) - two_self (R 0)

abbrev Sig (n : ℕ) := Fin n → Fin n → K

def valid (n : ℕ) (gs : List Gate) := (∀ g ∈ gs, g.inputs.length ≤ 2) ∧
    ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨.or,[]⟩).inputs, i < n+n+j

def grow (n : ℕ) (gs es : List Gate) (b t : ℕ) := gs <+: es ∧ valid n es ∧
    es.countP ar ≤ gs.countP ar + b ∧ es.countP nl ≤ gs.countP nl + t

def avail (n : ℕ) (gs : List Gate) (F : Sig n) := ∃ i, i < n+n+gs.length ∧
    ∀ x y, bit ((W gs (PEqualNP.Represents.oneEach x y)).getD i false) = F x y

theorem grow_refl {n gs} (hg : valid n gs) : grow n gs gs 0 0 := by
  exact ⟨List.prefix_rfl, hg, by simp, by simp⟩

theorem grow_trans {n D E F a b t u} (h : grow n D E a t) (h' : grow n E F b u) :
    grow n D F (a+b) (t+u) :=
  ⟨h.1.trans h'.1, h'.2.1, by have := h.2.2.1; have := h'.2.2.1; omega,
    by have := h.2.2.2; have := h'.2.2.2; omega⟩

theorem grow_le {n D E a b c d} (h : grow n D E a b) (hc : a ≤ c) (hd : b ≤ d) :
    grow n D E c d := ⟨h.1,h.2.1,by have := h.2.2.1; omega,by have := h.2.2.2; omega⟩

theorem lengthW (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [W]
  | cons g gs ih =>
    change (W gs (x ++ [_])).length = _
    rw [ih]; simp; omega

theorem prefixW (A B : List Gate) (x : List Bool) : ∃ T, W (A++B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨T ++ [g.op.eval (g.inputs.map (readBits (W (A++B) x)))], ?_⟩
    rw [← List.append_assoc]
    have he : W ((A++B)++[g]) x = W (A++B) x ++ [g.op.eval (g.inputs.map (readBits (W (A++B) x)))] := by simp [W, List.foldl_append]
    rw [he, hT, List.append_assoc]

theorem avail_mono {n A B b t F} (hg : grow n A B b t) (hF : avail n A F) : avail n B F := by
  obtain ⟨T,rfl⟩ := hg.1
  obtain ⟨i,hi,h⟩ := hF
  refine ⟨i, by simp; omega, fun x y => ?_⟩
  obtain ⟨U,he⟩ := prefixW A T (PEqualNP.Represents.oneEach x y)
  rw [he, List.getD_append _ _ _ _ (by simpa [lengthW, PEqualNP.Represents.oneEach] using hi), h]

theorem add_gate {n : ℕ} {gs : List Gate} (hg : valid n gs) (g : Gate)
    (hlen : g.inputs.length ≤ 2) (hback : ∀ i ∈ g.inputs, i < n+n+gs.length) :
    grow n gs (gs++[g]) (ar g).toNat (nl g).toNat := by
  refine ⟨⟨[g],rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [hg.1, hlen] using fun x (h : x ∈ gs ∨ x = g) =>
      h.elim (hg.1 x) (fun e => e ▸ hlen)
  · intro j hj
    by_cases h : j < gs.length
    · rw [List.getD_append _ _ _ _ h]
      exact hg.2 j h
    · have he : j = gs.length := by simp at hj; omega
      subst j
      simpa [List.getD_append_right] using hback
  · cases he : ar g <;> simp [List.countP_append, he]
  · cases he : nl g <;> simp [List.countP_append, he]

theorem out_gate {n : ℕ} (gs : List Gate) (g : Gate) :
    avail n (gs++[g]) (fun x y => bit (g.op.eval (g.inputs.map (readBits (W gs (PEqualNP.Represents.oneEach x y)))))) := by
  refine ⟨n+n+gs.length, by simp, fun x y => ?_⟩
  unfold W
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  change bit ((W gs (PEqualNP.Represents.oneEach x y) ++ [_]).getD _ _) = _
  have he : (W gs (PEqualNP.Represents.oneEach x y)).length = n+n+gs.length := by simp [lengthW, PEqualNP.Represents.oneEach]
  rw [List.getD_append_right _ _ _ _ he.le, he, Nat.sub_self]; rfl

theorem bool_ops : ∀ x y : Bool,
    bit (GateOp.and.eval [x,y]) = bit x * bit y ∧
    bit ((GateOp.mod 2).eval [x,y]) = bit x + bit y + 1 ∧
    bit (GateOp.not.eval [x]) = bit x + 1 := by decide

theorem invert {n gs F} (hg : valid n gs) (h : avail n gs F) :
    ∃ es, grow n gs es 0 0 ∧ avail n es (fun x y => F x y + 1) := by
  obtain ⟨i,hi,h⟩ := h
  let g : Gate := ⟨.not,[i]⟩
  refine ⟨_, add_gate hg g (by simp [g]) (by simpa [g] using hi), ?_⟩
  have ho := out_gate (n := n) gs g
  convert ho using 1
  funext x y
  exact ((bool_ops (readBits (W gs (PEqualNP.Represents.oneEach x y)) i) false).2.2.trans
    (congrArg (·+1) (h x y))).symm

theorem gate2 {n gs F G} (hg : valid n gs) (hF : avail n gs F) (hG : avail n gs G) (prod : Bool) :
    ∃ es, grow n gs es 1 prod.toNat ∧ avail n es
      (fun x y => if prod then F x y * G x y else F x y + G x y) := by
  obtain ⟨i,hi,h⟩ := hF
  obtain ⟨j,hj,h'⟩ := hG
  let g (op : GateOp) : Gate := ⟨op,[i,j]⟩
  have hback op : ∀ t ∈ (g op).inputs, t < n+n+gs.length := by simpa [g] using And.intro hi hj
  cases prod with
  | true =>
    refine ⟨_, add_gate hg (g .and) (by simp [g]) (hback _), ?_⟩
    have ho := out_gate (n := n) gs (g .and)
    convert ho using 1
    funext x y
    rw [← h x y, ← h' x y]
    exact (bool_ops _ _).1.symm
  | false =>
    let es := gs++[g (.mod 2)]
    have he := add_gate hg (g (.mod 2)) (by simp [g]) (hback _)
    have ho := out_gate (n := n) gs (g (.mod 2))
    obtain ⟨fs,hfs,hn⟩ := invert he.2.1 ho
    refine ⟨fs, grow_trans he hfs, ?_⟩
    convert hn using 1
    funext x y
    rw [← h x y, ← h' x y]
    change _ = bit ((GateOp.mod 2).eval [_,_]) + 1
    rw [(bool_ops _ _).2.1, add_assoc _ 1, two_self, add_zero]; rfl

theorem plusWire {n gs F G} (hg : valid n gs) (hF : avail n gs F) (hG : avail n gs G) :
    ∃ es, grow n gs es 1 0 ∧ avail n es (F+G) := gate2 hg hF hG false

theorem prodWire {n gs F G} (hg : valid n gs) (hF : avail n gs F) (hG : avail n gs G) :
    ∃ es, grow n gs es 1 1 ∧ avail n es (F*G) := gate2 hg hF hG true

def sumSig {α I : Type} {n : ℕ} (S : Finset α) (F : α → Sig n) (v : α → I → K) (i : I) : Sig n :=
  fun x y => ∑ a ∈ S, F a x y * v a i

def bump {α : Type} [DecidableEq α] {n : ℕ} (F : α → Sig n) (a : α) (g : Sig n) :=
  Function.update F a (F a + g)

theorem bump_eq {α I : Type} [DecidableEq α] {n : ℕ} (S : Finset α)
    (F : α → Sig n) (v : α → I → K) (a : α) (h : a ∈ S) (g : Sig n) (i : I) (x y) :
    sumSig S (bump F a g) v i x y = sumSig S F v i x y + g x y * v a i := by
  unfold sumSig
  rw [← Finset.sum_erase_add _ _ h, ← Finset.sum_erase_add _ (fun j => F j x y * v j i) h]
  have he : ∑ j ∈ S.erase a, bump F a g j x y * v j i = ∑ j ∈ S.erase a, F j x y * v j i := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [bump, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, bump, Function.update_self, Pi.add_apply, Pi.add_apply]
  ring

theorem compress {α I : Type} [DecidableEq α] {n : ℕ} (S roots : Finset α)
    (r : α → ℕ) (v : α → I → K) (hs : roots ⊆ S)
    (hp : ∀ x ∈ S, x ∉ roots → ∃ a ∈ S, ∃ b ∈ S,
      (a ∈ roots ∨ r a < r x) ∧ (b ∈ roots ∨ r b < r x) ∧ ∀ i, v x i = v a i + v b i)
    (D : List Gate) (hD : valid n D) (F : α → Sig n) (hav : ∀ x ∈ S, avail n D (F x)) :
    ∃ E G, grow n D E (2*(S.card-roots.card)) 0 ∧ (∀ x ∈ roots, avail n E (G x)) ∧
      ∀ i, sumSig S F v i = sumSig roots G v i := by
  classical
  by_cases he : S = roots
  · subst S; exact ⟨D,F,by simpa using grow_refl hD,hav,fun _ => rfl⟩
  have hne : (S \ roots).Nonempty := Finset.sdiff_nonempty.mpr (fun h => he (Finset.Subset.antisymm h hs))
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (S \ roots) r hne
  obtain ⟨hxS,hxr⟩ := Finset.mem_sdiff.mp hx
  have hs' : roots ⊆ S.erase x := fun i hi => Finset.mem_erase.mpr ⟨fun e => hxr (e ▸ hi), hs hi⟩
  have keep {a j} (hj : j ∈ S \ roots) (ha : a ∈ S) (hr : a ∈ roots ∨ r a < r j) : a ∈ S.erase x := by
    apply Finset.mem_erase.mpr
    refine ⟨?_, ha⟩
    rintro rfl
    rcases hr with h | h
    · exact hxr h
    · exact (not_lt_of_ge (hmax j hj)) h
  obtain ⟨a, ha, b, hb, hra, hrb, hv⟩ := hp x hxS hxr
  have ha' := keep hx ha hra
  have hb' := keep hx hb hrb
  obtain ⟨D₁, h₁, hwire⟩ := plusWire hD (hav a ha) (hav x hxS)
  let F₁ := bump F a (F x)
  have hav₁ (j) (hj : j ∈ S) : avail n D₁ (F₁ j) := by
    by_cases h : j=a
    · simpa [F₁,bump,h] using hwire
    · simpa [F₁,bump,h] using avail_mono h₁ (hav j hj)
  obtain ⟨D₂, h₂, hwire₂⟩ := plusWire h₁.2.1 (hav₁ b hb) (avail_mono h₁ (hav x hxS))
  let F₂ := bump F₁ b (F x)
  have hav₂ (j) (hj : j ∈ S.erase x) : avail n D₂ (F₂ j) := by
    by_cases h : j=b
    · simpa [F₂,bump,h] using hwire₂
    · simpa [F₂,bump,h] using avail_mono h₂ (hav₁ j (Finset.mem_erase.mp hj).2)
  have hp' (j) (hj : j ∈ S.erase x) (hr : j ∉ roots) := hp j (Finset.mem_erase.mp hj).2 hr
  obtain ⟨E,G,hG,havG,heq⟩ := compress (S.erase x) roots r v hs' (fun j hj hr => by
    obtain ⟨a,ha,b,hb,hra,hrb,hv⟩ := hp' j hj hr
    have ht := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hj).2,hr⟩
    exact ⟨a,keep ht ha hra,b,keep ht hb hrb,hra,hrb,hv⟩) D₂ h₂.2.1 F₂ hav₂
  have hcard := Finset.card_erase_add_one hxS
  have hcard' := Finset.card_le_card hs'
  refine ⟨E,G,grow_le (grow_trans (grow_trans h₁ h₂) hG) (by omega) (by decide), havG, fun i => ?_⟩
  rw [← heq]
  funext u t
  rw [show F₂ = bump F₁ b (F x) by rfl, bump_eq _ _ _ _ hb', show F₁ = bump F a (F x) by rfl,
    bump_eq _ _ _ _ ha']
  unfold sumSig
  rw [← Finset.sum_erase_add _ _ hxS, hv i]
  ring
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hxS

def unitV {k : ℕ} (i : Fin k) : V k := Pi.single i 1
def wt {k : ℕ} (v : V k) := (Finset.univ.filter fun i => v i = 1).card
def units (k : ℕ) := Finset.univ.image (@unitV k)
def nonzeroV (k : ℕ) := (Finset.univ : Finset (V k)).erase 0

theorem unit_inj {k : ℕ} : Function.Injective (@unitV k) := by
  intro i j h
  by_contra h'
  have := congrFun h i
  simp [unitV, Pi.single_eq_of_ne h'] at this

theorem unit_mem {k : ℕ} (i : Fin k) : unitV i ∈ units k := Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem basis_sub (k : ℕ) : units k ⊆ nonzeroV k := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
  intro h
  simpa [unitV] using congrFun h i

theorem remove_bit {k : ℕ} (x : V k) (hx : x ∈ nonzeroV k) (hr : x ∉ units k) :
    ∃ i, let y := x + unitV i
         y ∈ nonzeroV k ∧ wt y < wt x ∧ ∀ j, x j = y j + unitV i j := by
  have hn := (Finset.mem_erase.mp hx).1
  have z : ∀ u : K, u = 0 ∨ u = 1 := by decide
  obtain ⟨i,hi⟩ : ∃ i, x i = 1 := by
    by_contra! h
    exact hn (funext fun i => (z (x i)).resolve_right (h i))
  refine ⟨i, ?_, ?_, fun j => ?_⟩
  · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro he
    have h' := congrArg (· + unitV i) he
    rw [add_assoc, vs, add_zero, zero_add] at h'
    exact hr (h'.symm ▸ unit_mem i)
  · unfold wt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro j hj
      have hj := (Finset.mem_filter.mp hj).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases e : j=i
      · simp [e,unitV,hi,show (1:K)+1=0 by decide] at hj
      · simpa [unitV,Pi.single_eq_of_ne e] using hj
    · intro he
      have hi' : i ∈ (Finset.univ.filter (fun j => x j = 1)) := by simp [hi]
      rw [← he] at hi'
      have hbad := (Finset.mem_filter.mp hi').2
      simp [unitV,hi,show (1:K)+1=0 by decide] at hbad
  · change x j = x j + _ + _
    rw [add_assoc, two_self, add_zero]

def initSig {n k : ℕ} (a b : Fin n ≃ V k) (v : V k) : Sig n :=
  fun x y => bit (decide (a x = v)) + bit (decide (b y = v))

theorem initPool {n k : ℕ} (a b : Fin n ≃ V k) (S : Finset (V k)) :
    ∃ D, grow n [] D S.card 0 ∧ ∀ v ∈ S, avail n D (initSig a b v) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], grow_refl (by simp [valid]), by simp⟩
  | insert v S hv ih =>
    obtain ⟨D,hD,hav⟩ := ih
    have hl : avail n [] (fun x _ => bit (decide (a x = v))) := by
      refine ⟨(a.symm v).val, by simp; omega, fun x y => ?_⟩
      change bit (readBits (PEqualNP.Represents.oneEach x y) _) = _
      rw [hotRead]
      have hn : (a.symm v).val ≠ n+y.val := by omega
      simp [hn, ← Fin.ext_iff, @eq_comm _ (a.symm v) x, Equiv.eq_symm_apply]
    have hr : avail n [] (fun _ y => bit (decide (b y = v))) := by
      refine ⟨n+(b.symm v).val, by simp, fun x y => ?_⟩
      change bit (readBits (PEqualNP.Represents.oneEach x y) _) = _
      rw [hotRead]
      have hn : n+(b.symm v).val ≠ x.val := by omega
      simp [hn, ← Fin.ext_iff, @eq_comm _ (b.symm v) y, Equiv.eq_symm_apply]
    obtain ⟨E,hE,hw⟩ := plusWire hD.2.1 (avail_mono hD hl) (avail_mono hD hr)
    refine ⟨E, by simpa [hv] using grow_trans hD hE, fun u hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hw
    · exact avail_mono hE (hav u hu)

theorem initSum {n k : ℕ} (a b : Fin n ≃ V k) {I : Type} (v : V k → I → K) (h0 : ∀ i, v 0 i = 0) (i : I) :
    sumSig (nonzeroV k) (initSig a b) v i = fun x y => v (a x) i + v (b y) i := by
  funext x y
  unfold sumSig initSig
  simp_rw [add_mul, Finset.sum_add_distrib]
  have he (p : V k) : ∑ j ∈ nonzeroV k, bit (decide (p=j)) * v j i = v p i := by
    simp [bit, ite_mul, nonzeroV]
    rintro rfl
    exact (h0 i).symm
  rw [he, he]

theorem unitSum {n k : ℕ} (F : V k → Sig n) (i : Fin k) :
    sumSig (units k) F id i = F (unitV i) := by
  funext x y
  unfold sumSig units
  rw [Finset.sum_image unit_inj.injOn, Finset.sum_eq_single i]
  · simp [unitV]
  · intro j _ hj
    simp [unitV, Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

theorem cardNonzero (k : ℕ) : (nonzeroV k).card + 1 = 2^k := by
  simpa [nonzeroV,V,ZMod.card] using Finset.card_erase_add_one (Finset.mem_univ (0 : V k))

theorem cardUnits (k : ℕ) : (units k).card = k := by
  rw [units, Finset.card_image_of_injective _ unit_inj, Finset.card_univ, Fintype.card_fin]

def qsum : (s : ℕ) → V (2*s) → K
  | 0, _ => 0
  | s+1, v => v 0 * v 1 + qsum s (rest v)

theorem qCircuit {n : ℕ} (s : ℕ) (hs : 0 < s) (D : List Gate) (hD : valid n D)
    (v : Fin n → Fin n → V (2*s)) (hv : ∀ i, avail n D (fun x y => v x y i)) :
    ∃ E, grow n D E (2*s-1) s ∧ avail n E (fun x y => qsum s (v x y)) := by
  induction s generalizing D with
  | zero => omega
  | succ s ih =>
    obtain ⟨E,hE,hp⟩ := prodWire hD (hv 0) (hv 1)
    cases s with
    | zero => exact ⟨E,hE,by simpa [qsum, Pi.mul_def] using hp⟩
    | succ s =>
      obtain ⟨F,hF,hq⟩ := ih (by omega) E hE.2.1 (fun x y => rest (v x y)) (fun i => avail_mono hE (hv i.succ.succ))
      obtain ⟨G,hG,hout⟩ := plusWire hF.2.1 (avail_mono hF hp) hq
      exact ⟨G,grow_le (grow_trans (grow_trans hE hF) hG) (by omega) (by omega),hout⟩

theorem avail_bias {n D F} (hD : valid n D) (h : avail n D F) (b : K) :
    ∃ E, grow n D E 0 0 ∧ avail n E (fun x y => F x y + b) := by
  have z : ∀ x : K, x = 0 ∨ x = 1 := by decide
  rcases z b with rfl | rfl
  · exact ⟨D,grow_refl hD,by simpa using h⟩
  · exact invert hD h

theorem realize {n b t : ℕ} {F : Sig n} {D : List Gate} (hD : grow n [] D b t)
    (h : avail n D F) : ∃ C : Circuit, (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+n) C ∧
      PEqualNP.Represents.Represents (fun x y => decide (F x y = 1)) C ∧
      C.gates.countP nl ≤ t ∧ C.gates.countP ar ≤ b := by
  obtain ⟨i,_,hi⟩ := h
  refine ⟨⟨D,i⟩,hD.2.1.1,hD.2.1.2,?_,by simpa using hD.2.2.2,by simpa using hD.2.2.1⟩
  intro x y
  change (W D (PEqualNP.Represents.oneEach x y)).getD i false = decide (F x y = 1)
  rw [← hi x y]
  generalize (W D (PEqualNP.Represents.oneEach x y)).getD i false = q
  cases q <;> decide

theorem zero_one (a : K) : a = 0 ∨ a = 1 := by revert a; decide


def below {k : ℕ} (x y : V k) := ∀ i, x i = 1 → y i = 1

theorem flip_less {k : ℕ} (x : V k) (i : Fin k) (hi : x i = 1) :
    wt (x+unitV i) < wt x := by
  unfold wt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro j hj
    have hp := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases e : j=i
    · simpa [e] using hi
    · simpa [unitV,Pi.single_eq_of_ne e] using hp
  · intro e
    have h : i ∈ Finset.univ.filter (fun j => x j = 1) := by simp [hi]
    rw [← e] at h
    have hb := (Finset.mem_filter.mp h).2
    simp [unitV,hi,show (1:K)+1=0 by decide] at hb

theorem downward {k : ℕ} (x : V k) (i : Fin k) (hi : x i = 1) : below (x+unitV i) x := by
  intro j hj
  by_cases e : j=i
  · exact e ▸ hi
  · simpa [unitV,Pi.single_eq_of_ne e] using hj

theorem upward {k : ℕ} (x : V k) (i : Fin k) (hi : x i = 0) : below x (x+unitV i) := by
  intro j hj
  by_cases e : j=i
  · simp [e,unitV,hi]
  · simpa [unitV,Pi.single_eq_of_ne e] using hj

theorem flip_back {k : ℕ} (x : V k) (i : Fin k) (j : Fin k) :
    x j = (x + unitV i) j + unitV i j := by
  change x j = x j + _ + _
  rw [add_assoc,two_self,add_zero]

theorem bitWeight {k : ℕ} (i : Fin k) : wt (unitV i) = 1 := by
  have h : Finset.univ.filter (fun j => unitV i j = 1) = {i} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    by_cases h : j=i
    · simp [h,unitV]
    · simp [h,unitV]
  simp [wt,h]

theorem walk {k : ℕ} (g : V k → K) (hm : ∀ x y, below x y → g x = 1 → g y = 1)
    (r x : V k) (hr : g r = 1) (hx : g x = 1) (hne : x ≠ r) :
    ∃ i : Fin k, g (x+unitV i) = 1 ∧ wt ((x+unitV i)+r) < wt (x+r) := by
  have step (i : Fin k) (h : x i + r i = 1) : wt ((x+unitV i)+r) < wt (x+r) := by
    rw [add_right_comm x]
    exact flip_less (x+r) i h
  by_cases hb : below r x
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ r i := by by_contra! h; exact hne (funext h)
    have h₁ : r i = 0 := (zero_one _).resolve_right (fun h => hi ((hb i h).trans h.symm))
    have h₂ : x i = 1 := (zero_one _).resolve_left (fun h => hi (h.trans h₁.symm))
    refine ⟨i,hm _ _ (fun j hj => ?_) hr, step i (by simp [h₁,h₂])⟩
    have hn : j ≠ i := fun e => by subst j; simp [h₁] at hj
    simpa [unitV,Pi.single_eq_of_ne hn] using hb j hj
  · obtain ⟨i, hi, hi'⟩ : ∃ i, r i=1 ∧ x i ≠ 1 := by simpa [below] using hb
    have he := (zero_one (x i)).resolve_right hi'
    exact ⟨i,hm _ _ (upward x i he) hx,step i (by simp [hi,he])⟩

theorem biasedEncode {k n : ℕ} (a b : Fin n ≃ V k) (g : V k → K)
    (hm : ∀ x y, below x y → g x = 1 → g y = 1)
    (hsmall : ∀ x, wt x ≤ 1 → g x = 0) (hn : ∃ x, g x = 1) :
    ∃ D, grow n [] D ((nonzeroV k).card + 2*((nonzeroV k).card-k)) 0 ∧
      (∀ i : Fin k, avail n D (fun x y => a x i + b y i)) ∧
      avail n D (fun x y => g (a x) + g (b y)) := by
  classical
  let S := nonzeroV k
  let B := units k
  let positives := Finset.univ.filter (fun x => g x=1)
  have hpos : positives.Nonempty := hn.elim fun x hx => ⟨x,by simp [positives,hx]⟩
  obtain ⟨r,hr,hmin⟩ := Finset.exists_min_image positives wt hpos
  have hr' := (Finset.mem_filter.mp hr).2
  have gz : g 0 = 0 := hsmall 0 (by simp [wt])
  have inS {x : V k} (h : g x = 1) : x ∈ S := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    simp [gz] at h
  let U := insert r (S.filter fun x => g x = 0)
  have hUS : U ⊆ S := Finset.insert_subset (inS hr') (Finset.filter_subset _ _)
  have hBU : B ⊆ U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨basis_sub k (unit_mem i),hsmall _ (bitWeight i).le⟩)
  let v (x : V k) : Option (Fin k) → K := fun j => j.elim (g x) x
  obtain ⟨D,hD,hav⟩ := initPool a b S
  obtain ⟨E,G,hE,hG,hEq⟩ := compress S U (fun x => wt (x+r)) v hUS (fun x hx hxu => by
    have hxr : x ≠ r := fun e => hxu (e ▸ Finset.mem_insert_self _ _)
    have hxg : g x=1 := (zero_one _).resolve_left (fun h =>
      hxu (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,h⟩)))
    obtain ⟨i,hg,hw⟩ := walk g hm r x hr' hxg hxr
    have hunit := unit_mem i
    refine ⟨x+unitV i,inS hg,unitV i,basis_sub k hunit,Or.inr hw,Or.inl (hBU hunit),fun j => ?_⟩
    cases j with
    | none => change g x = g _ + g _; rw [hxg,hg,hsmall _ (bitWeight i).le,add_zero]
    | some j => exact flip_back x i j) D hD.2.1 _ hav
  have h0 (i : Option (Fin k)) : v 0 i=0 := by cases i <;> simp [v,gz]
  have eqh := hEq none
  rw [initSum a b v h0] at eqh
  have gu : sumSig U G v none = G r := by
    funext x y
    unfold sumSig
    rw [Finset.sum_eq_single r]
    · change G r x y * g r = _
      rw [hr',mul_one]
    · intro z hz hzr
      have hzz : g z = 0 := (Finset.mem_filter.mp ((Finset.mem_insert.mp hz).resolve_left hzr)).2
      change _ * g z = _
      rw [hzz,mul_zero]
    · simp [U]
  rw [gu] at eqh
  obtain ⟨T,J,hT,hJ,hEq'⟩ := compress U B wt id hBU (fun x hx hxr => by
    obtain ⟨i,hy,hw,he⟩ := remove_bit x (hUS hx) hxr
    have hz : g (x+unitV i) = 0 := by
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        apply (zero_one _).resolve_right
        intro hc
        exact hw.not_ge (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))
      · have hx0 := (Finset.mem_filter.mp hx).2
        apply (zero_one _).resolve_right
        intro hh
        have hxi : x i = 1 := by
          rcases zero_one (x i) with hzi | hzi
          · have hi := flip_less (x+unitV i) i (by simp [unitV,hzi])
            rw [add_assoc,vs,add_zero] at hi
            omega
          · exact hzi
        have he := hm _ _ (downward x i hxi) hh
        simp [hx0] at he
    exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy,hz⟩),_,hBU (unit_mem i),
      Or.inr hw,Or.inl (unit_mem i),he⟩) E hE.2.1 G hG
  have hcard₁ := Finset.card_le_card hUS
  have hcard₂ := Finset.card_le_card hBU
  have heB : B.card = k := cardUnits k
  refine ⟨T,grow_le (grow_trans (grow_trans hD hE) hT) (by change _ ≤ S.card+2*(S.card-k); omega) (by decide),
      fun i => ?_, ?_⟩
  · have p := hEq (some i)
    rw [initSum a b v h0] at p
    have p' := hEq' i
    rw [unitSum] at p'
    have final : (fun x y => a x i + b y i) = J (unitV i) := p.trans p'
    rw [final]; exact hJ _ (unit_mem i)
  · change avail n T (fun x y => v (a x) none + v (b y) none)
    rw [eqh]
    exact avail_mono hT (hG r (Finset.mem_insert_self _ _))

def evenIx {s : ℕ} (i : Fin s) : Fin (2*s) := ⟨2*i,by have := i.isLt; omega⟩
def oddIx {s : ℕ} (i : Fin s) : Fin (2*s) := ⟨2*i+1,by have := i.isLt; omega⟩

def unpair {s : ℕ} (v : V (2*s)) : V s × V s := (fun i => v (evenIx i),fun i => v (oddIx i))

def pair : (s : ℕ) → V s × V s → V (2*s)
  | 0, _ => 0
  | s+1, (x,y) => pref (x 0) (y 0) (pair s (Fin.tail x,Fin.tail y))

theorem even_succ {s : ℕ} (i : Fin s) : evenIx i.succ = (evenIx i).succ.succ := by
  apply Fin.ext; dsimp [evenIx]; omega

theorem odd_succ {s : ℕ} (i : Fin s) : oddIx i.succ = (oddIx i).succ.succ := by
  apply Fin.ext; dsimp [oddIx]; omega

theorem unpair_pair (s : ℕ) (z : V s × V s) : unpair (pair s z) = z := by
  induction s with
  | zero =>
    exact Prod.ext (funext (fun i => i.elim0)) (funext (fun i => i.elim0))
  | succ s ih =>
    obtain ⟨x,y⟩ := z
    have h := ih (Fin.tail x,Fin.tail y)
    apply Prod.ext
    · funext i
      refine Fin.cases rfl (fun j => ?_) i
      change pref (x 0) (y 0) (pair s (Fin.tail x,Fin.tail y)) (evenIx j.succ) = _
      rw [even_succ]
      exact congrFun (congrArg Prod.fst h) j
    · funext i
      refine Fin.cases rfl (fun j => ?_) i
      change pref (x 0) (y 0) (pair s (Fin.tail x,Fin.tail y)) (oddIx j.succ) = _
      rw [odd_succ]
      exact congrFun (congrArg Prod.snd h) j

theorem even_odd_ext {s : ℕ} {z w : V (2*s)} (he : ∀ i, z (evenIx i) = w (evenIx i))
    (ho : ∀ i, z (oddIx i) = w (oddIx i)) : z = w := by
  funext j
  let i : Fin s := ⟨j.val / 2, by have := j.isLt; omega⟩
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · have hj : evenIx i = j := Fin.ext (by dsimp [evenIx,i]; omega)
    exact hj ▸ he i
  · have hj : oddIx i = j := Fin.ext (by dsimp [oddIx,i]; omega)
    exact hj ▸ ho i

def pairEquiv (s : ℕ) : V s × V s ≃ V (2*s) :=
  { toFun := pair s
    invFun := unpair
    left_inv := unpair_pair s
    right_inv := fun z => even_odd_ext (congrFun (congrArg Prod.fst (unpair_pair s (unpair z))))
      (congrFun (congrArg Prod.snd (unpair_pair s (unpair z)))) }

theorem pair_add (s : ℕ) (a b : V s × V s) : pair s (a+b) = pair s a + pair s b := by
  apply (pairEquiv s).symm.injective
  change unpair (pair s (a+b)) = unpair (pair s a) + unpair (pair s b)
  rw [unpair_pair,unpair_pair,unpair_pair]

theorem pair_dot (s : ℕ) (a b : V s × V s) :
    dot (pair s a) (pair s b) = dot a.1 b.1 + dot a.2 b.2 := by
  induction s with
  | zero => simp [dot]
  | succ s ih =>
    obtain ⟨x,y⟩ := a
    obtain ⟨u,v⟩ := b
    have he := ih (Fin.tail x,Fin.tail y) (Fin.tail u,Fin.tail v)
    change dot (pref _ _ _) (pref _ _ _) = dot x u + dot y v
    have split (n : ℕ) (x y : V (n+1)) : dot x y = x 0 * y 0 + dot (Fin.tail x) (Fin.tail y) :=
      Fin.sum_univ_succ _
    rw [split,split (2*s),split s x u,split s y v]
    change _ + (_ + dot (pair s _) (pair s _)) = _
    rw [he]
    simp only [pref, Fin.tail_cons, Fin.cons_zero]
    abel

theorem pair_quad (s : ℕ) (x y : V s) : qsum s (pair s (x,y)) = dot x y := by
  induction s with
  | zero => simp [qsum,dot]
  | succ s ih =>
    change x 0*y 0 + qsum s (pair s (Fin.tail x,Fin.tail y)) = _
    rw [ih]
    exact (Fin.sum_univ_succ (fun i => x i*y i)).symm

theorem unpair_wt {s : ℕ} (z : V (2*s)) : wt (unpair z).1 ≤ wt z := by
  apply Finset.card_le_card_of_injOn evenIx
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    have h' := congrArg Fin.val h
    apply Fin.ext
    dsimp [evenIx] at h'
    omega

def entry {s : ℕ} (h : V s → K) (x y : V s × V s) : K :=
  dot x.1 y.1 + dot x.2 y.2 + dot x.1 x.2 + dot y.1 y.2 + h x.1 + h y.2

theorem entry_pair {s : ℕ} (h : V s → K) (x y : V s × V s) :
    entry h x y = dot (x.1+y.2) (x.2+y.1) + h x.1 + h y.2 := by
  rw [dot_add_left,dot_add_right,dot_add_right,dot_comm y.2 x.2,dot_comm y.2 y.1]
  unfold entry
  abel

theorem entry_swap {s : ℕ} (h : V s → K) (x y : V s × V s) :
    entry h x y = entry h y.swap x.swap := by
  rw [entry_pair,entry_pair]
  change _ = dot (y.2+x.1) (y.1+x.2) + h y.2 + h x.1
  rw [add_comm y.2 x.1,add_comm y.1 x.2,add_right_comm]

theorem sign_row {s : ℕ} (h : V s → K) (x : V s × V s) :
    ∑ y, cmp (entry h x y) 0 = (2:ℤ)^s := by
  classical
  rw [← Equiv.sum_comp (Equiv.prodComm (V s) (V s)) (fun y => cmp (entry h x y) 0),
    Fintype.sum_prod_type]
  have hz (d : V s) : ∑ c : V s, cmp (entry h x (c,d)) 0 = if d=x.1 then (2:ℤ)^s else 0 := by
    by_cases he : d=x.1
    · subst d
      simp [entry_pair,dot,two_self,cmp,V,ZMod.card]
    · simp only [he, ite_false]
      let w := x.1+d
      obtain ⟨i,hi⟩ : ∃ i, w i = 1 := by
        by_contra! hh
        have heq : w = 0 := funext fun i => (zero_one _).resolve_right (hh i)
        have z := congrArg (x.1 + ·) heq
        rw [show x.1+w = d by change x.1+(x.1+d) = d; rw [← add_assoc,vs,zero_add],add_zero] at z
        exact he z
      apply Finset.sum_involution (fun c _ => c+unitV i)
      · intro c _
        rw [entry_pair,entry_pair]
        change cmp (dot w (x.2+c) + h x.1 + h d) 0 +
          cmp (dot w (x.2+(c+unitV i)) + h x.1 + h d) 0 = 0
        rw [← add_assoc x.2, dot_add_right w (x.2+c) (unitV i), show dot w (unitV i) = w i from dot_single _ _,hi]
        have ht : ∀ a b c : K, cmp (a+b+c) 0 + cmp (a+1+b+c) 0=0 := by decide
        exact ht _ _ _
      · intro c _ _ hc
        have hh : unitV i = 0 := add_eq_left.mp hc
        have h' := congrFun hh i
        simp [unitV] at h'
      · simp
      · intro c _
        rw [add_assoc,vs,add_zero]
  change (∑ d : V s, ∑ c : V s, cmp (entry h x (c,d)) 0) = _
  simp [hz]

theorem sign_count {n : ℕ} (F : Fin n → K) (p : ℕ)
    (hf : ∑ j, cmp (F j) 0 = (p : ℤ)) :
    2*(Finset.univ.filter (fun j => decide (F j=1) = true)).card + p = n := by
  classical
  have pt (j : Fin n) : cmp (F j) 0 = 1 - 2*(if F j=1 then (1:ℤ) else 0) := by
    rcases zero_one (F j) with hj | hj <;> simp [hj,cmp]
  simp_rw [pt,Finset.sum_sub_distrib,← Finset.mul_sum] at hf
  rw [Finset.sum_boole] at hf
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at hf
  simp only [decide_eq_true_eq]
  omega

theorem regular {s n : ℕ} (label : Fin n ≃ V s × V s) (h : V s → K) (i : Fin n) :
    2*(Finset.univ.filter (fun j => decide (entry h (label i) (label j)=1) = true)).card + 2^s=n ∧
    2*(Finset.univ.filter (fun j => decide (entry h (label j) (label i)=1) = true)).card + 2^s=n := by
  constructor
  · apply sign_count
    rw [Equiv.sum_comp label (fun y => cmp (entry h (label i) y) 0),sign_row]
    simp
  · apply sign_count
    have h' := Equiv.sum_comp (label.trans (Equiv.prodComm _ _))
      (fun y => cmp (entry h (label i).swap y) 0)
    simp only [Equiv.trans_apply,Equiv.prodComm_apply,sign_row] at h'
    simpa only [entry_swap h (label _) (label i),Nat.cast_pow,Nat.cast_ofNat] using
      (show ∑ j, cmp (entry h (label i).swap (label j).swap) 0 = (2:ℤ)^s from h')

def rowQ {s : ℕ} (h : V s → K) (z : V (2*s)) := dot (unpair z).1 (unpair z).2 + h (unpair z).1
def colQ {s : ℕ} (h : V s → K) (z : V (2*s)) := dot (unpair z).1 (unpair z).2 + h (unpair z).2

theorem table_form {s : ℕ} (h : V s → K) (x y : V s × V s) :
    entry h x y = dot (pair s x) (pair s y) + rowQ h (pair s x) + colQ h (pair s y) := by
  rw [pair_dot]
  simp only [rowQ,colQ,unpair_pair,entry]
  abel

def high {s : ℕ} (h : V s → K) := ∃ x a b c : V s, h x + h (x+a) + h (x+b) + h (x+c) +
  h (x+a+b) + h (x+a+c) + h (x+b+c) + h (x+a+b+c) ≠ 0

theorem no_polar {s : ℕ} (h : V s → K) (hn : high h) (A : V (2*s) → V (2*s))
    (hp : ∀ x u, rowQ h (x+u) + rowQ h x + rowQ h u + rowQ h 0 = dot x (A u)) : False := by
  let j (x : V s) := pair s (x,0)
  have ja (a b : V s) : j (a+b) = j a + j b := by
    rw [← pair_add]
    change pair s (a+b,0) = pair s (a+b,0+0)
    rw [zero_add]
  have hj (x : V s) : rowQ h (j x) = h x := by simp [rowQ,j,unpair_pair,dot_zero]
  have h0 : rowQ h (0 : V (2*s)) = h 0 := by simp [rowQ,unpair,dot]; rfl
  have h1 (x u : V s) : h (x+u) - h x - h u + h 0 = dot (j x) (A (j u)) := by
    have hh := hp (j x) (j u)
    rw [← ja,hj,hj,hj,h0] at hh
    simpa [sub_eq_add_neg,inv2] using hh
  have h2 (x a b : V s) : h (x+a+b) - h (x+a) - h (x+b) + h x = dot (j a) (A (j b)) := by
    have hh := h1 (x+a) b
    rw [ja,dot_add_left] at hh
    linear_combination hh - h1 x b
  obtain ⟨x,a,b,c,hne⟩ := hn
  apply hne
  have hh : h (x+a+b+c) - h (x+a+b) - h (x+a+c) + h (x+a) - h (x+b+c) +
      h (x+b) + h (x+c) - h x = 0 := by linear_combination h2 (x+a) b c - h2 x b c
  simp only [sub_eq_add_neg,inv2] at hh
  linear_combination hh

theorem strict_lower {s n : ℕ} (label : Fin n ≃ V s × V s) (h : V s → K) (hh : high h)
    (C : Circuit) (hg : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hc : PEqualNP.Represents.Represents (fun i j => decide (entry h (label i) (label j) = 1)) C)
    (ht : C.gates.countP nl ≤ s) : C.gates.countP nl = s ∧ 3*n ≤ C.gates.countP ar + 2*s + 3 := by
  let name := label.trans (pairEquiv s)
  have hf : PEqualNP.Represents.Represents (fun i j =>
      decide (dot (name i) (name j) + rowQ h (name i) + colQ h (name j) = 1)) C := by
    intro i j
    refine (hc i j).trans ?_
    change decide (entry h _ _ = 1) = _
    rw [table_form]
    rfl
  obtain ⟨ht',_,hcase⟩ := factorization Good (by intro _ z u v; rfl) good_trans good_expand name
    (rowQ h) (colQ h) C hg hf
  refine ⟨by omega, ?_⟩
  by_contra! hn
  obtain ⟨f,a,b,hG,he⟩ := hcase (by omega) (by omega)
  obtain ⟨A,_,hP,_⟩ := right_of_quad _ _ f a b he (hG (fromTable _ _ f a b he))
  exact no_polar h hh A hP

theorem matching {s n : ℕ} (hs : 1 ≤ s) (label : Fin n ≃ V s × V s) (h : V s → K)
    (hm : ∀ x y, below x y → h x = 1 → h y = 1)
    (hz : ∀ x, wt x ≤ 1 → h x = 0) (hn : high h) :
    ∃ C : Circuit, (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+n) C ∧
      PEqualNP.Represents.Represents (fun i j => decide (entry h (label i) (label j) = 1)) C ∧
      C.gates.countP nl = s ∧ C.gates.countP ar + 2*s+3 = 3*n := by
  let a := label.trans (pairEquiv s)
  let b := (label.trans (Equiv.prodComm _ _)).trans (pairEquiv s)
  let g (z : V (2*s)) := h (unpair z).1
  have hg (x y : V (2*s)) (hxy : below x y) : g x = 1 → g y = 1 :=
    hm _ _ (fun j => hxy (evenIx j))
  have hsize (x : V (2*s)) (ha : wt x ≤ 1) : g x = 0 := hz _ ((unpair_wt x).trans ha)
  have hpos : ∃ x, g x = 1 := by
    by_contra! ht
    have hb (x : V s) : h x = 0 := (zero_one _).resolve_right (by simpa [g,unpair_pair] using ht (pair s (x,0)))
    obtain ⟨x,u,v,w,hd⟩ := hn
    simp [hb] at hd
  obtain ⟨D,hD,hv,hbias⟩ := biasedEncode a b g hg hsize hpos
  obtain ⟨E,hE,hw⟩ := qCircuit s hs D hD.2.1 (fun x y => a x+b y) hv
  obtain ⟨T,hT,hout⟩ := plusWire hE.2.1 hw (avail_mono hE hbias)
  have he (i j : Fin n) : entry h (label i) (label j) = qsum s (a i + b j) + (g (a i) + g (b j)) := by
    change _ = qsum s (pair s (label i) + pair s (label j).swap) +
      (h (unpair (pair s (label i))).1 + h (unpair (pair s (label j).swap)).1)
    rw [← pair_add,unpair_pair,unpair_pair,entry_pair]
    change _ = qsum s (pair s (_, _)) + _
    rw [pair_quad]
    change _ = dot ((label i).1+(label j).2) ((label i).2+(label j).1) + (h (label i).1 + h (label j).2)
    abel
  obtain ⟨C,hF,hback,hrep,ht,hb⟩ := realize (grow_trans (grow_trans hD hE) hT) hout
  have hc : PEqualNP.Represents.Represents (fun i j => decide (entry h (label i) (label j)=1)) C := by
    intro i j
    dsimp only
    rw [he]
    exact hrep i j
  obtain ⟨ht',hb'⟩ := strict_lower label h hn C hF hc (by simpa using ht)
  refine ⟨C,hF,hback,hc,ht',?_⟩
  have hc₁ := cardNonzero (2*s)
  have hc₂ := Finset.card_le_card (basis_sub (2*s))
  rw [cardUnits] at hc₂
  have hc₃ := Fintype.card_congr a
  simp [V,ZMod.card] at hc₃
  omega

end PEqualNP.Outside.L_meta_25833_aux

theorem PEqualNP.Outside.L_meta_25833 :
∀ s : ℕ, 3 ≤ s →
  let N := 4^s
  let V := Fin s → ZMod 2
  let dot := fun (u v : V) => ∑ j : Fin s, u j * v j
  ∀ (label : Fin N ≃ V × V) (h : V → ZMod 2),
    (∀ x y : V, (∀ j, x j = 1 → y j = 1) → h x = 1 → h y = 1) →
    (∀ x : V, ((Finset.univ : Finset (Fin s)).filter (fun j => x j = 1)).card ≤ 1 → h x = 0) →
    (∃ x a b c : V, h x + h (x+a) + h (x+b) + h (x+c) +
        h (x+a+b) + h (x+a+c) + h (x+b+c) + h (x+a+b+c) ≠ 0) →
    let H := fun (i j : Fin N) =>
      let x := label i
      let y := label j
      decide (dot x.1 y.1 + dot x.2 y.2 + dot x.1 x.2 + dot y.1 y.2 + h x.1 + h y.2 = 1)
    let b := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      C.gates.countP (fun g => g.inputs.length == 2)
    let t := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      C.gates.countP (fun g => (g.inputs.length == 2) &&
        xor (xor (g.op.eval [false,false]) (g.op.eval [false,true]))
            (xor (g.op.eval [true,false]) (g.op.eval [true,true])))
    let valid := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+N) C ∧ PEqualNP.Represents.Represents H C
    (∀ i : Fin N, 2*((Finset.univ : Finset (Fin N)).filter (fun j => H i j)).card + 2^s = N ∧
      2*((Finset.univ : Finset (Fin N)).filter (fun j => H j i)).card + 2^s = N) ∧
    (∀ C, valid C → t C ≤ s → t C = s ∧ 3*N ≤ b C + 2*s + 3) ∧
    ∃ C, valid C ∧ t C = s ∧ b C + 2*s + 3 = 3*N := by
  intro s hs N V dot label h hm hz hn H b t valid
  refine ⟨PEqualNP.Outside.L_meta_25833_aux.regular label h, ?_, ?_⟩
  · intro C hC ht
    exact PEqualNP.Outside.L_meta_25833_aux.strict_lower label h hn C hC.1 hC.2.2 ht
  · obtain ⟨C,hF,hback,hrep,ht,hb⟩ := PEqualNP.Outside.L_meta_25833_aux.matching (by omega) label h hm hz hn
    exact ⟨C,⟨hF,hback,hrep⟩,ht,hb⟩
