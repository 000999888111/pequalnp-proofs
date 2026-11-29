import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1947_aux

open scoped Classical

def Fits (b : Nat) (r : Int) (A B : Nat → Int) : Prop :=
  ∀ i ≤ b, ∀ j ≤ b, B i - A i - B j + A j ≤ r

def Slots (b : Nat) (l : Int) (A B : Nat → Int) : Prop :=
  ∀ c : Fin 3, ∃ t : Int, t % 3 = c.val ∧
    ∀ j ≤ b, 0 ≤ t + B j - A j ∧ t + B j - A j ≤ l

theorem slots_iff (b : Nat) (l : Int) (A B : Nat → Int) :
    Slots b l A B ↔ Fits b (l - 2) A B := by
  let S := Finset.range (b + 1)
  have hs : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S (fun j => B j - A j) hs
  have im : m ≤ b := by simpa [S, Nat.lt_succ_iff] using Finset.mem_range.mp hm
  have lo (j : Nat) (hj : j ≤ b) : B m - A m ≤ B j - A j :=
    hmin j (Finset.mem_range.mpr (by omega))
  constructor
  · intro h
    let q := A m - B m + 2
    let c : Fin 3 := ⟨(q % 3).toNat, by omega⟩
    obtain ⟨t, rt, ht⟩ := h c
    have cval : (c.val : Int) = q % 3 := by dsimp [c]; omega
    have low := (ht m im).1
    have same : t % 3 = (A m - B m + 2) % 3 := rt.trans cval
    intro i hi j hj
    have high := (ht i hi).2
    have mn := lo j hj
    omega
  · intro h c
    let base := A m - B m
    let t := base + ((c.val : Int) - base) % 3
    have hc := c.isLt
    refine ⟨t, ?_, ?_⟩
    · dsimp [t]; omega
    · intro j hj
      have mn := lo j hj
      have mx := h j hj m im
      dsimp [t, base]; constructor <;> omega

def Walk (b : Nat) (A : Nat → Int) : Prop :=
  ∀ i < b, A i ≤ A (i + 1) ∧ A (i + 1) ≤ A i + 1

theorem interpolate_gen {b s : Nat} (cum : Nat → Int) (h0 : cum 0 = 0)
    (hmono : ∀ k < s, cum k ≤ cum (k + 1)) {A B : Nat → Int}
    (ha : Walk b A) (hb : Walk b B) (h : Fits b (cum s) A B) :
    ∃ F : Nat → Nat → Int, F 0 = A ∧
      (∃ c : Int, ∀ j ≤ b, F s j = B j + c) ∧
      (∀ k, Walk b (F k)) ∧ ∀ k < s, Fits b (cum (k + 1) - cum k) (F k) (F (k + 1)) := by
  let S := Finset.range (b + 1)
  have hs : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, hm, mn⟩ := Finset.exists_min_image S (fun j => B j - A j) hs
  have im : m ≤ b := by simpa [S, Nat.lt_succ_iff] using Finset.mem_range.mp hm
  let c := A m - B m
  let F := fun (k j : Nat) => if k = 0 then A j else min (A j + cum k) (B j + c)
  have minform (k j : Nat) (hj : j ≤ b) : F k j = min (A j + cum k) (B j + c) := by
    by_cases hk : k = 0
    · subst k
      have v := mn j (Finset.mem_range.mpr (by omega))
      simp only [F, if_pos rfl, h0, add_zero]
      apply (min_eq_left ?_).symm
      dsimp [c]; omega
    · simp only [F, if_neg hk]
  refine ⟨F, by funext j; simp [F], ⟨c, ?_⟩, ?_, ?_⟩
  · intro j hj
    rw [minform s j hj]
    apply min_eq_right
    have v := h j hj m im
    dsimp [c]; omega
  · intro k i hi
    rw [minform k i (by omega), minform k (i + 1) (by omega)]
    obtain ⟨a1, a2⟩ := ha i hi
    obtain ⟨b1, b2⟩ := hb i hi
    constructor <;> omega
  · have step (k j : Nat) (hk : k < s) (hj : j ≤ b) :
        F k j ≤ F (k + 1) j ∧ F (k + 1) j ≤ F k j + (cum (k + 1) - cum k) := by
      rw [minform k j hj, minform (k + 1) j hj]
      have hle := hmono k hk
      constructor <;> omega
    intro k hk i hi j hj
    obtain ⟨_, a⟩ := step k i hk hi
    obtain ⟨z, _⟩ := step k j hk hj
    omega

abbrev Word := Nat → Fin 3
def Good (b : Nat) (A : Word) := ∀ i < b, A i ≠ A (i + 1)
def up (a b : Fin 3) : Nat := if (a.val + 1) % 3 = b.val then 1 else 0
noncomputable def height (A : Word) (j : Nat) : Int :=
  (((Finset.range j).filter (fun i => ((A i).val + 1) % 3 = (A (i + 1)).val)).card : Nat)
def color (v : Int) : Fin 3 := ⟨(v % 3).toNat, by omega⟩

@[simp] theorem color_val (v : Int) : ((color v).val : Int) = v % 3 := by
  dsimp [color]; omega
@[simp] theorem height_zero (A : Word) : height A 0 = 0 := by simp [height]
theorem height_succ (A : Word) (i : Nat) :
    height A (i + 1) = height A i + up (A i) (A (i + 1)) := by
  unfold height up
  rw [Finset.range_add_one]
  split_ifs with h <;> simp [h, Finset.filter_insert, Finset.mem_range]
theorem up_le (a b : Fin 3) : up a b ≤ 1 := by unfold up; split <;> decide
theorem height_walk (A : Word) (b : Nat) : Walk b (height A) := by
  intro i _
  rw [height_succ]
  have h := up_le (A i) (A (i + 1))
  omega
theorem advance : ∀ (a b : Fin 3), a ≠ b →
    ((a.val : Int) + 2 * (up a b : Int) - 1) % 3 = b.val := by decide
theorem paint_step (q t : Int) (h : t = q + 1 ∨ t = q - 1) :
    color q ≠ color t ∧ (up (color q) (color t) : Int) = if t = q + 1 then 1 else 0 := by
  have hq := color_val q
  have ht := color_val t
  constructor
  · intro eq
    have e := congrArg (fun k : Fin 3 => (k.val : Int)) eq
    simp only [color_val] at e
    omega
  · unfold up
    split_ifs <;> omega
theorem recover (A : Word) {b : Nat} (h : Good b A) {j : Nat} (hj : j ≤ b) :
    color ((A 0).val + 2 * height A j - j) = A j := by
  induction j with
  | zero => apply Fin.ext; simp [color]; omega
  | succ j ih =>
    have prev := congrArg (fun k : Fin 3 => (k.val : Int)) (ih (by omega))
    simp only [color_val] at prev
    have adv := advance _ _ (h j (by omega))
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [color_val, height_succ]
    push_cast
    omega
theorem up_shift : ∀ (a b c d : Fin 3), up (a + c) (b + c) = up a b ∧
    (a + c = b + c ↔ a = b) ∧ up (d + a) (d + b) = up a b := by decide
theorem height_shift (A : Word) (c : Fin 3) (j : Nat) :
    height (fun i => A i + c) j = height A j := by
  induction j with
  | zero => simp
  | succ i ih => rw [height_succ, height_succ A, ih, (up_shift (A i) (A (i + 1)) c c).1]
def fromWalk (P : Nat → Int) : Word := fun j => color (2 * (P j - P 0) - j)
theorem fromWalk_spec {b : Nat} {P : Nat → Int} (h : Walk b P) :
    Good b (fromWalk P) ∧ ∀ j ≤ b, height (fromWalk P) j = P j - P 0 := by
  have step (i : Nat) (hi : i < b) :
      fromWalk P i ≠ fromWalk P (i + 1) ∧
      (up (fromWalk P i) (fromWalk P (i + 1)) : Int) = P (i + 1) - P i := by
    obtain ⟨h1, h2⟩ := h i hi
    have z := paint_step (2 * (P i - P 0) - i) (2 * (P (i + 1) - P 0) - (i + 1 : Nat)) (by push_cast; omega)
    refine ⟨z.1, z.2.trans ?_⟩
    push_cast
    split <;> omega
  refine ⟨fun i hi => (step i hi).1, ?_⟩
  intro j hj
  induction j with
  | zero => simp
  | succ j ih => rw [height_succ, ih (by omega), (step j (by omega)).2]; ring

def Strip (b l : Nat) (A B : Word) : Prop :=
  ∃ f : Nat → Nat → Fin 3,
    (∀ j ≤ b, f 0 j = A j ∧ f l j = B j) ∧
    (∀ i < l, ∀ j ≤ b, f i j ≠ f (i + 1) j) ∧
    ∀ i ≤ l, ∀ j < b, f i j ≠ f i (j + 1)

def Admits (b l : Nat) (A B : Word) : Prop :=
  ∃ t : Int, ((A 0).val + 2 * t - l) % 3 = (B 0).val ∧
    ∀ j ≤ b, 0 ≤ t + height B j - height A j ∧ t + height B j - height A j ≤ l

theorem strip_of_admits {b l : Nat} {A B : Word} (ha : Good b A) (hb : Good b B)
    (e : Admits b l A B) : Strip b l A B := by
  obtain ⟨t, hm, ht⟩ := e
  let P (i j : Nat) := min (height A j + i) (t + height B j)
  let f (i j : Nat) := color ((A 0).val + 2 * P i j - i - j)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro j hj
    have bd := ht j hj
    have left : P 0 j = height A j := by simp [P, min_eq_left (by omega : height A j ≤ t + height B j)]
    have right : P l j = t + height B j := min_eq_right (by omega)
    constructor
    · dsimp [f]; rw [left]; simpa using recover A ha hj
    · dsimp [f]; rw [right, ← recover B hb hj]; apply Fin.ext
      apply Int.ofNat_inj.mp
      rw [color_val, color_val]
      omega
  · intro i hi j hj
    apply (paint_step _ _ ?_).1
    dsimp [P]; push_cast; omega
  · intro i hi j hj
    obtain ⟨al, au⟩ := height_walk A b j hj
    obtain ⟨bl, bu⟩ := height_walk B b j hj
    apply (paint_step _ _ ?_).1
    dsimp [P]; push_cast; omega

theorem fits_strip {b l : Nat} {A B : Word} (ha : Good b A) (hb : Good b B)
    (h : Fits b ((l : Int) - 2) (height A) (height B)) : Strip b l A B := by
  have slots := (slots_iff b l _ _).mpr h
  let c := color (2 * ((B 0).val - (A 0).val + l : Int))
  obtain ⟨t, tmod, ht⟩ := slots c
  have cm := color_val (2 * ((B 0).val - (A 0).val + l : Int))
  have cb := (B 0).isLt
  apply strip_of_admits ha hb
  refine ⟨t, ?_, ht⟩
  dsimp [c] at tmod
  omega

theorem good_shift {b : Nat} {A : Word} (h : Good b A) (c : Fin 3) :
    Good b (fun i => A i + c) :=
  fun i hi h' => h i hi ((add_left_inj c).mp h')

noncomputable def badShift (b l : Nat) (A B : Word) : Fin 3 :=
  let S := Finset.range (b + 1)
  let hs : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let m := (Finset.exists_min_image S (fun j => height B j - height A j) hs).choose
  let lo := height A m - height B m
  let c0 : Fin 3 := color ((A 0).val + 2 * lo - l) - B 0
  let c1 : Fin 3 := color ((A 0).val + 2 * (lo + 1) - l) - B 0
  0 - (c0 + c1)

theorem strip_of_fits_one {b l : Nat} {A B : Word} (ha : Good b A) (hb : Good b B)
    (h : Fits b ((l : Int) - 1) (height A) (height B)) {z : Fin 3}
    (hz : z ≠ badShift b l A B) : Strip b l A (fun v => B v + z) := by
  let S := Finset.range (b + 1)
  have hs : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hm := (Finset.exists_min_image S (fun j => height B j - height A j) hs).choose_spec
  set m := (Finset.exists_min_image S (fun j => height B j - height A j) hs).choose
  have im : m ≤ b := by simpa [S, Nat.lt_succ_iff] using Finset.mem_range.mp hm.1
  have lo_min : ∀ j ≤ b, height B m - height A m ≤ height B j - height A j :=
    fun j hj => hm.2 j (Finset.mem_range.mpr (by omega))
  let lo := height A m - height B m
  let r0 : Fin 3 := color ((A 0).val + 2 * lo - l)
  let r1 : Fin 3 := color ((A 0).val + 2 * (lo + 1) - l)
  have hr_ne : r0 ≠ r1 := by
    intro eq
    have e := congrArg (fun k : Fin 3 => (k.val : Int)) eq
    simp only [r0, r1, color_val] at e
    omega
  let c0 : Fin 3 := r0 - B 0
  let c1 : Fin 3 := r1 - B 0
  have hc_ne : c0 ≠ c1 := fun e => hr_ne (sub_left_inj.mp e)
  have hbad : badShift b l A B = -(c0 + c1) := by
    dsimp [badShift]
    exact zero_sub _
  have hz_or : z = c0 ∨ z = c1 := by
    rw [hbad] at hz
    have aux : ∀ a b c : Fin 3, a ≠ b → c ≠ -(a + b) → c = a ∨ c = b := by decide
    exact aux c0 c1 z hc_ne hz
  apply strip_of_admits ha (good_shift hb z)
  rcases hz_or with rfl | rfl
  · refine ⟨lo, ?_, ?_⟩
    · have hc0 : ((B 0 + (r0 - B 0)).val : Int) = r0.val := by
        rw [add_sub_cancel]
      rw [hc0]
      simp [r0]
    · intro j hj
      have mn := lo_min j hj
      have mx := h j hj m im
      rw [height_shift]
      dsimp [lo]
      omega
  · refine ⟨lo + 1, ?_, ?_⟩
    · have hc1 : ((B 0 + (r1 - B 0)).val : Int) = r1.val := by
        rw [add_sub_cancel]
      rw [hc1]
      simp [r1]
    · intro j hj
      have mn := lo_min j hj
      have mx := h j hj m im
      rw [height_shift]
      dsimp [lo]
      omega

theorem fits_any (A B : Word) (b : Nat) : Fits b b (height A) (height B) := by
  have diff (W : Word) (i j : Nat) (hij : i ≤ j) :
      0 ≤ height W j - height W i ∧ height W j - height W i ≤ (j - i : Int) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have step := height_walk W (j + 1) j (by omega)
      push_cast; omega
  intro i hi j hj
  by_cases ij : i ≤ j
  · have x := diff A i j ij; have y := diff B i j ij; omega
  · have x := diff A j i (by omega); have y := diff B j i (by omega); omega

abbrev endpt (s b l : Nat) := s * (b + l) + b
abbrev band (b l x : Nat) := x % (b + l) ≤ b
abbrev border (s b l x : Nat) := x ≤ b ∨ s * (b + l) ≤ x
abbrev bp (b l i u : Nat) := i * (b + l) + u
abbrev gp (b l i w : Nat) := i * (b + l) + b + w

theorem bp_div {b l i u : Nat} (hl : 0 < l) (hu : u ≤ b) : bp b l i u / (b + l) = i := by
  rw [bp, Nat.mul_comm i, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
theorem bp_mod {b l i u : Nat} (hl : 0 < l) (hu : u ≤ b) : bp b l i u % (b + l) = u :=
  Nat.mul_add_mod_of_lt (by omega)
theorem bp_band {b l i u : Nat} (hl : 0 < l) (hu : u ≤ b) : band b l (bp b l i u) :=
  (bp_mod hl hu).trans_le hu
theorem gp_zero (b l i : Nat) : gp b l i 0 = bp b l i b := by simp [gp, bp]
theorem gp_end (b l i : Nat) : gp b l i l = bp b l (i + 1) 0 := by simp [gp, bp, Nat.add_mul]; omega
theorem gp_div {b l i w : Nat} (hw : w < l) : gp b l i w / (b + l) = i := by
  rw [gp, Nat.add_assoc, Nat.mul_comm i, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
theorem gp_mod {b l i w : Nat} (hw : w < l) : gp b l i w % (b + l) = b + w := by
  rw [gp, Nat.add_assoc, Nat.mul_add_mod_of_lt (by omega)]
theorem gp_interior {b l i w : Nat} (hw : 0 < w) (he : w < l) : ¬band b l (gp b l i w) := by
  dsimp [band]; rw [gp_mod he]; omega
theorem bp_le {s b l i u : Nat} (hi : i ≤ s) (hu : u ≤ b) : bp b l i u ≤ endpt s b l :=
  Nat.add_le_add (Nat.mul_le_mul_right _ hi) hu
theorem gp_le {s b l i w : Nat} (hi : i < s) (hw : w ≤ l) : gp b l i w ≤ endpt s b l := by
  have a : gp b l i w ≤ gp b l i l := Nat.add_le_add_left hw _
  rw [gp_end] at a
  exact a.trans (bp_le (by omega) (Nat.zero_le _))
theorem bp_border {s b l i u : Nat} (hl : 0 < l) (hi : i ≤ s) (hu : u ≤ b) :
    border s b l (bp b l i u) ↔ i = 0 ∨ i = s := by
  constructor
  · rintro (h | h)
    · by_cases e : i = 0
      · exact Or.inl e
      · have one : 1 * (b + l) ≤ i * (b + l) := Nat.mul_le_mul_right _ (by omega)
        simp only [one_mul] at one; dsimp [bp] at h; omega
    · by_cases e : i = s
      · exact Or.inr e
      · have bound : (i + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at bound; dsimp [bp] at h; omega
  · rintro (rfl | rfl) <;> simp [border, bp, hu]
theorem gp_not_border {s b l i w : Nat} (hi : i < s) (hw : 0 < w) (he : w < l) :
    ¬border s b l (gp b l i w) := by
  have bound : (i + 1) * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul] at bound; dsimp [border, gp]; omega
theorem axis_point {s b l x : Nat} (hl : 0 < l) (hx : x ≤ endpt s b l) :
    (∃ i ≤ s, ∃ u ≤ b, x = bp b l i u) ∨ ∃ i < s, ∃ w, 0 < w ∧ w < l ∧ x = gp b l i w := by
  let i := x / (b + l)
  let u := x % (b + l)
  have e : i * (b + l) + u = x := Nat.div_add_mod' _ _
  have ur : u < b + l := Nat.mod_lt _ (by omega)
  have si : i ≤ s := by
    by_contra! n
    have li : (s + 1) * (b + l) ≤ i * (b + l) := Nat.mul_le_mul_right _ n
    rw [Nat.add_mul, one_mul] at li; dsimp [endpt] at hx; omega
  by_cases ub : u ≤ b
  · exact Or.inl ⟨i, si, u, ub, e.symm⟩
  · right
    have islt : i < s := by
      by_contra! ge
      have eq : i = s := by omega
      dsimp [endpt] at hx; rw [eq] at e; omega
    exact ⟨i, islt, u - b, by omega, by omega, by dsimp [gp]; omega⟩
theorem axis_edge {s b l x : Nat} (hl : 0 < l) (hx : x < endpt s b l) :
    (∃ i ≤ s, ∃ u < b, x = bp b l i u) ∨ ∃ i < s, ∃ w < l, x = gp b l i w := by
  rcases axis_point hl (Nat.le_of_lt hx) with ⟨i, hi, u, hu, rfl⟩ | ⟨i, hi, w, _, hw, rfl⟩
  · by_cases e : u = b
    · subst u
      have si : i < s := by
        by_contra! h
        have eq : i = s := by omega
        simp [eq, bp, endpt] at hx
      exact Or.inr ⟨i, si, 0, hl, (gp_zero ..).symm⟩
    · exact Or.inl ⟨i, hi, u, by omega, rfl⟩
  · exact Or.inr ⟨i, hi, w, hw, rfl⟩
theorem cross_interior {b l i w : Nat} (hl : 2 ≤ l) (hw : w < l) :
    ¬(band b l (gp b l i w) ∧ band b l (gp b l i (w + 1))) := by
  rintro ⟨ha, hb⟩
  by_cases e : w = 0
  · subst w; exact gp_interior (by decide) (by omega) hb
  · exact gp_interior (by omega) hw ha

abbrev Picture := Nat → Nat → Fin 3
abbrev Patches := Nat → Nat → Picture
abbrev mesh (b l x y : Nat) := band b l x ∨ band b l y
abbrev frame (s b l x y : Nat) := border s b l x ∨ border s b l y

def Legal (s b l : Nat) (T : Nat → Nat → Prop) (f : Picture) := ∀ x ≤ endpt s b l,
  ∀ y ≤ endpt s b l, T x y →
    (x < endpt s b l → T (x + 1) y → f x y ≠ f (x + 1) y) ∧
    (y < endpt s b l → T x (y + 1) → f x y ≠ f x (y + 1))
def Proper (w h : Nat) (f : Picture) :=
  (∀ u < w, ∀ v ≤ h, f u v ≠ f (u + 1) v) ∧ ∀ u ≤ w, ∀ v < h, f u v ≠ f u (v + 1)
def flipPic (f : Picture) : Picture := fun u v => f v u
theorem proper_flip {w h : Nat} {f : Picture} (p : Proper w h f) :
    Proper h w (flipPic f) := ⟨fun u hu v hv => p.2 v hv u hu, fun u hu v hv => p.1 v hv u hu⟩

def build (b l : Nat) (B H V : Patches) (x y : Nat) : Fin 3 :=
  let i := x / (b + l)
  let u := x % (b + l)
  let j := y / (b + l)
  let v := y % (b + l)
  if band b l x then
    if band b l y then B i j u v else V i j u (v - b)
  else if band b l y then H i j (u - b) v else 0

theorem build_box {s b l : Nat} (hl : 0 < l) (B H V : Patches)
    {i j u v : Nat} (_ : i ≤ s) (_ : j ≤ s) (hu : u ≤ b) (hv : v ≤ b) :
    build b l B H V (bp b l i u) (bp b l j v) = B i j u v := by
  simp only [build, if_pos (bp_band hl hu), if_pos (bp_band hl hv), bp_div hl hu,
    bp_div hl hv, bp_mod hl hu, bp_mod hl hv]

def HSeam (s b l : Nat) (B H : Patches) := ∀ i < s, ∀ j ≤ s, ∀ v ≤ b,
  H i j 0 v = B i j b v ∧ H i j l v = B (i + 1) j 0 v
def VSeam (s b l : Nat) (B V : Patches) := ∀ i ≤ s, ∀ j < s, ∀ u ≤ b,
  V i j u 0 = B i j u b ∧ V i j u l = B i (j + 1) u 0

theorem build_h {s b l : Nat} (hl : 0 < l) (B H V : Patches) (seam : HSeam s b l B H)
    {i j w v : Nat} (hi : i < s) (hj : j ≤ s) (hw : w ≤ l) (hv : v ≤ b) :
    build b l B H V (gp b l i w) (bp b l j v) = H i j w v := by
  by_cases z : w = 0
  · subst w; rw [gp_zero, build_box (s := s) hl _ _ _ (by omega) hj (le_refl b) hv]
    exact (seam i hi j hj v hv).1.symm
  by_cases e : w = l
  · subst w; rw [gp_end, build_box (s := s) hl _ _ _ (by omega) hj (by omega) hv]
    exact (seam i hi j hj v hv).2.symm
  have we : w < l := by omega
  simp only [build, if_neg (gp_interior (by omega) we), if_pos (bp_band hl hv),
    gp_div we, gp_mod we, bp_div hl hv, bp_mod hl hv, Nat.add_sub_cancel_left]

theorem build_v {s b l : Nat} (hl : 0 < l) (B H V : Patches) (seam : VSeam s b l B V)
    {i j u w : Nat} (hi : i ≤ s) (hj : j < s) (hu : u ≤ b) (hw : w ≤ l) :
    build b l B H V (bp b l i u) (gp b l j w) = V i j u w := by
  by_cases z : w = 0
  · subst w; rw [gp_zero, build_box (s := s) hl _ _ _ hi (by omega) hu (le_refl b)]
    exact (seam i hi j hj u hu).1.symm
  by_cases e : w = l
  · subst w; rw [gp_end, build_box (s := s) hl _ _ _ hi (by omega) hu (by omega)]
    exact (seam i hi j hj u hu).2.symm
  have we : w < l := by omega
  simp only [build, if_pos (bp_band hl hu), if_neg (gp_interior (by omega) we),
    gp_div we, gp_mod we, bp_div hl hu, bp_mod hl hu, Nat.add_sub_cancel_left]

def OnBox (s b l : Nat) (f : Picture) (B : Patches) := ∀ i ≤ s, ∀ j ≤ s, ∀ u ≤ b, ∀ v ≤ b,
  f (bp b l i u) (bp b l j v) = B i j u v
def OnH (s b l : Nat) (f : Picture) (H : Patches) := ∀ i < s, ∀ j ≤ s, ∀ w ≤ l, ∀ v ≤ b,
  f (gp b l i w) (bp b l j v) = H i j w v
def OnV (s b l : Nat) (f : Picture) (V : Patches) := ∀ i ≤ s, ∀ j < s, ∀ u ≤ b, ∀ w ≤ l,
  f (bp b l i u) (gp b l j w) = V i j u w

theorem horizontal {s b l : Nat} (hl : 2 ≤ l) {f : Picture} {B H V : Patches}
    (box : OnBox s b l f B) (hstrip : OnH s b l f H) (vstrip : OnV s b l f V)
    (bproper : ∀ i ≤ s, ∀ j ≤ s, Proper b b (B i j))
    (hproper : ∀ i < s, ∀ j ≤ s, Proper l b (H i j))
    (vproper : ∀ i ≤ s, ∀ j < s, Proper b l (V i j))
    {x y : Nat} (hx : x < endpt s b l) (hy : y ≤ endpt s b l) (m : mesh b l x y)
    (m' : mesh b l (x + 1) y) : f x y ≠ f (x + 1) y := by
  have pos : 0 < l := by omega
  rcases axis_point pos hy with ⟨j, hj, v, hv, rfl⟩ | ⟨j, hj, w, hw, he, rfl⟩
  · rcases axis_edge pos hx with ⟨i, hi, u, hu, rfl⟩ | ⟨i, hi, a, ha, rfl⟩
    · change f (bp b l i u) _ ≠ f (bp b l i (u + 1)) _
      rw [box i hi j hj u (by omega) v hv, box i hi j hj (u + 1) (by omega) v hv]
      exact (bproper i hi j hj).1 u hu v hv
    · change f (gp b l i a) _ ≠ f (gp b l i (a + 1)) _
      rw [hstrip i hi j hj a (by omega) v hv, hstrip i hi j hj (a + 1) (by omega) v hv]
      exact (hproper i hi j hj).1 a ha v hv
  · have no := gp_interior (i := j) (b := b) hw he
    have xb := m.resolve_right no
    have xb' := m'.resolve_right no
    rcases axis_edge pos hx with ⟨i, hi, u, hu, rfl⟩ | ⟨i, hi, u, hu, rfl⟩
    · change f (bp b l i u) _ ≠ f (bp b l i (u + 1)) _
      rw [vstrip i hi j hj u (by omega) w (by omega),
        vstrip i hi j hj (u + 1) (by omega) w (by omega)]
      exact (vproper i hi j hj).1 u hu w (by omega)
    · exact False.elim (cross_interior hl hu ⟨xb, xb'⟩)

theorem legal_of_patches {s b l : Nat} (hl : 2 ≤ l) {f : Picture} {B H V : Patches}
    (box : OnBox s b l f B) (hs : OnH s b l f H) (vs : OnV s b l f V)
    (pb : ∀ i ≤ s, ∀ j ≤ s, Proper b b (B i j))
    (ph : ∀ i < s, ∀ j ≤ s, Proper l b (H i j))
    (pv : ∀ i ≤ s, ∀ j < s, Proper b l (V i j)) : Legal s b l (mesh b l) f := by
  intro x hx y hy m
  refine ⟨fun e m' => horizontal hl box hs vs pb ph pv e hy m m', ?_⟩
  intro e m'
  let T (P : Patches) : Patches := fun i j => flipPic (P j i)
  apply horizontal (f := flipPic f) (B := T B) (H := T V) (V := T H) hl
    (fun i hi j hj u hu v hv => box j hj i hi v hv u hu)
    (fun i hi j hj w hw v hv => vs j hj i hi v hv w hw)
    (fun i hi j hj u hu w hw => hs j hj i hi w hw u hu)
    (fun i hi j hj => proper_flip (pb j hj i hi))
    (fun i hi j hj => proper_flip (pv j hj i hi))
    (fun i hi j hj => proper_flip (ph j hj i hi)) e hx m.symm m'.symm

def Agrees (s b l : Nat) (f B : Picture) := ∀ x ≤ endpt s b l, ∀ y ≤ endpt s b l,
    frame s b l x y → f x y = B x y
def outerIndex (s i : Nat) := i = 0 ∨ i = s
abbrev interior (s i : Nat) := 0 < i ∧ i < s
def atBox (b l : Nat) (f : Picture) : Patches := fun i j u v => f (bp b l i u) (bp b l j v)
def atH (b l : Nat) (f : Picture) : Patches := fun i j w v => f (gp b l i w) (bp b l j v)
def atV (b l : Nat) (f : Picture) : Patches := fun i j u w => f (bp b l i u) (gp b l j w)
def LFace (s b l : Nat) (f : Picture) (j : Nat) : Word := fun v => f b (bp b l j v)
def RFace (s b l : Nat) (f : Picture) (j : Nat) : Word := fun v => f (s * (b + l)) (bp b l j v)

theorem rect_of_legal {s b l : Nat} {T : Nat → Nat → Prop} {f : Picture} (h : Legal s b l T f)
    (ox oy w d : Nat) (hx : ox + w ≤ endpt s b l) (hy : oy + d ≤ endpt s b l)
    (inc : ∀ u ≤ w, ∀ v ≤ d, T (ox + u) (oy + v)) :
    Proper w d (fun u v => f (ox + u) (oy + v)) := by
  constructor
  · intro u hu v hv
    exact (h _ (by omega) _ (by omega) (inc u (by omega) v hv)).1 (by omega) (inc (u + 1) (by omega) v hv)
  · intro u hu v hv
    exact (h _ (by omega) _ (by omega) (inc u hu v (by omega))).2 (by omega) (inc u hu (v + 1) (by omega))

theorem frame_box {s b l : Nat} (hl : 0 < l) {f : Picture} (h : Legal s b l (frame s b l) f)
    {i j : Nat} (hi : i ≤ s) (hj : j ≤ s) (bd : outerIndex s i ∨ outerIndex s j) :
    Proper b b (atBox b l f i j) := by
  apply rect_of_legal h _ _ _ _ (bp_le hi (le_refl b)) (bp_le hj (le_refl b))
  intro u hu v hv
  exact bd.imp ((bp_border hl hi hu).mpr) ((bp_border hl hj hv).mpr)

theorem frame_h {s b l : Nat} (hl : 0 < l) {f : Picture} (h : Legal s b l (frame s b l) f)
    {i j : Nat} (hi : i < s) (hj : j ≤ s) (bd : outerIndex s j) :
    Proper l b (atH b l f i j) := by
  apply rect_of_legal h _ _ _ _ (gp_le hi (le_refl l)) (bp_le hj (le_refl b))
  intro _ _ _ hv
  exact Or.inr ((bp_border hl hj hv).mpr bd)

theorem flip_legal {s b l : Nat} {T : Nat → Nat → Prop} {f : Picture}
    (h : Legal s b l T f) (sym : ∀ x y, T x y → T y x) : Legal s b l T (flipPic f) := by
  intro x hx y hy t
  have a := h y hy x hx (sym _ _ t)
  exact ⟨fun hx' u => a.2 hx' (sym _ _ u), fun hy' u => a.1 hy' (sym _ _ u)⟩

theorem boundary_good {s b l : Nat} (hl : 0 < l) {f : Picture}
    (h : Legal s b l (frame s b l) f) {j : Nat} (hj : j ≤ s) :
    Good b (LFace s b l f j) ∧ Good b (RFace s b l f j) := by
  have left := frame_box hl h (i := 0) (Nat.zero_le s) hj (Or.inl (Or.inl rfl))
  have right := frame_box hl h (i := s) (le_refl s) hj (Or.inl (Or.inr rfl))
  constructor
  · simpa [Good, LFace, atBox, bp] using left.2 b (le_refl b)
  · simpa [Good, RFace, atBox, bp] using right.2 0 (Nat.zero_le b)

theorem agrees_of_patches {s b l : Nat} (hl : 0 < l) {f B : Picture}
    (boxes : ∀ i ≤ s, ∀ j ≤ s, outerIndex s i ∨ outerIndex s j → ∀ u ≤ b, ∀ v ≤ b,
      atBox b l f i j u v = atBox b l B i j u v)
    (horiz : ∀ i < s, ∀ j ≤ s, outerIndex s j → ∀ w ≤ l, ∀ v ≤ b,
      atH b l f i j w v = atH b l B i j w v)
    (vert : ∀ i ≤ s, ∀ j < s, outerIndex s i → ∀ u ≤ b, ∀ w ≤ l,
      atV b l f i j u w = atV b l B i j u w) : Agrees s b l f B := by
  intro x hx y hy h
  rcases axis_point hl hx with ⟨i, hi, u, hu, rfl⟩ | ⟨i, hi, u, hu, eu, rfl⟩ <;>
    rcases axis_point hl hy with ⟨j, hj, v, hv, rfl⟩ | ⟨j, hj, v, hv, ev, rfl⟩
  · exact boxes i hi j hj (h.imp ((bp_border hl hi hu).mp) ((bp_border hl hj hv).mp)) u hu v hv
  · exact vert i hi j hj ((bp_border hl hi hu).mp (h.resolve_right (gp_not_border hj hv ev))) u hu v (by omega)
  · exact horiz i hi j hj ((bp_border hl hj hv).mp (h.resolve_left (gp_not_border hi hu eu))) u (by omega) v hv
  · exact False.elim (h.elim (gp_not_border hi hu eu) (gp_not_border hj hv ev))

theorem outside_iff {s i : Nat} (hi : i ≤ s) : ¬outerIndex s i ↔ interior s i := by
  unfold outerIndex interior; omega

abbrev Words := Nat → Nat → Word
def transW (T : Words) : Words := fun i j => T j i
def transP (T : Patches) : Patches := fun i j => flipPic (T j i)
def ChainExt (s b l : Nat) (A B : Word) (W : Nat → Word) :=
  W 0 = A ∧ W s = B ∧ (∀ i ≤ s, Good b (W i)) ∧
  (∀ i, i + 1 < s → Fits b ((l : Int) - 1) (height (W i)) (height (W (i + 1)))) ∧
  Fits b ((l : Int) - 2) (height (W (s - 1))) (height (W s))
def PlanExt (s b l : Nat) (B : Picture) (Y : Words) := ∀ j, interior s j →
  ChainExt s b l (LFace s b l B j) (RFace s b l B j) (fun i => Y i j)

theorem make_chain_ext {s b l : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l) (hbl : b < s * (l - 1))
    {A B : Word} (a : Good b A) (z : Good b B) :
    ∃ W, ChainExt s b l A B W := by
  let cum : Nat → Int := fun k =>
    if k < s then (k : Int) * ((l : Int) - 1)
    else ((s : Int) - 1) * ((l : Int) - 1) + ((l : Int) - 2)
  have h0 : cum 0 = 0 := by simp [cum, show 0 < s by omega]
  have hmono : ∀ k < s, cum k ≤ cum (k + 1) := by
    intro k hk
    dsimp [cum]
    split_ifs with h1 h2
    · have : ((k : Int) + 1) * ((l : Int) - 1) - (k : Int) * ((l : Int) - 1) = (l : Int) - 1 := by ring
      push_cast; omega
    · have hk1 : k = s - 1 := by omega
      subst hk1
      have hss : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
      rw [hss]; omega
    all_goals omega
  have hfit : Fits b (cum s) (height A) (height B) := by
    intro i hi j hj
    have h1 := fits_any A B b i hi j hj
    have h2 : (b : Int) ≤ cum s := by
      dsimp [cum]
      rw [if_neg (lt_irrefl s)]
      have hl1 : ((l - 1 : Nat) : Int) = (l : Int) - 1 := by omega
      have hbl' : (b : Int) + 1 ≤ (s : Int) * ((l : Int) - 1) := by
        rw [← hl1]; exact_mod_cast hbl
      have : ((s : Int) - 1) * ((l : Int) - 1) + ((l : Int) - 2) = (s : Int) * ((l : Int) - 1) - 1 := by ring
      omega
    omega
  obtain ⟨P, first, ⟨c, last⟩, walk, steps⟩ := interpolate_gen cum h0 hmono
    (height_walk A b) (height_walk B b) hfit
  let W (i : Nat) : Word := if i = 0 then A else if i = s then B else fromWalk (P i)
  have left : W 0 = A := by simp [W]
  have right : W s = B := by simp [W, show s ≠ 0 by omega]
  have normalized (i j : Nat) (hj : j ≤ b) : height (W i) j = P i j - P i 0 := by
    by_cases e : i = 0
    · subst i; rw [left, first]; simp
    by_cases f : i = s
    · subst i; rw [right, last j hj, last 0 (by omega), height_zero]; ring
    · simp only [W, if_neg e, if_neg f]; exact (fromWalk_spec (walk i)).2 j hj
  refine ⟨W, left, right, ?_, ?_, ?_⟩
  · intro i _
    by_cases e : i = 0
    · simpa only [e, left] using a
    by_cases f : i = s
    · simpa only [f, right] using z
    simp only [W, if_neg e, if_neg f]; exact (fromWalk_spec (walk i)).1
  · intro i hi u hu v hv
    rw [normalized (i + 1) u hu, normalized (i + 1) v hv, normalized i u hu, normalized i v hv]
    have hit := steps i (by omega) u hu v hv
    have hdiff : cum (i + 1) - cum i = (l : Int) - 1 := by
      dsimp [cum]; rw [if_pos hi, if_pos (by omega)]; push_cast; ring
    omega
  · intro u hu v hv
    have hsm : s - 1 < s := by omega
    rw [normalized s u hu, normalized s v hv, normalized (s - 1) u hu, normalized (s - 1) v hv]
    have hit := steps (s - 1) hsm u hu v hv
    rw [show s - 1 + 1 = s by omega] at hit
    have hdiff : cum s - cum (s - 1) = (l : Int) - 2 := by
      dsimp [cum]; rw [if_neg (lt_irrefl s), if_pos hsm]
      have hss : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
      rw [hss]; ring
    omega

noncomputable def makeBox (s b l : Nat) (B : Picture) (X Y : Words) (z : Nat → Nat → Fin 3) : Patches :=
  fun i j u v => if outerIndex s i ∨ outerIndex s j then atBox b l B i j u v
    else X i j u + Y i j v + z i j

theorem plans_ext {s b l : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l) (hbl : b < s * (l - 1)) {B : Picture}
    (leg : Legal s b l (frame s b l) B) :
    (∃ Y, PlanExt s b l B Y) ∧ (∃ XT, PlanExt s b l (flipPic B) XT) := by
  have buildPlan (A : Picture) (ok : Legal s b l (frame s b l) A) : ∃ Y, PlanExt s b l A Y := by
    have one (j : Nat) (hj : interior s j) : ∃ W,
        ChainExt s b l (LFace s b l A j) (RFace s b l A j) W := by
      obtain ⟨a, b'⟩ := boundary_good (by omega) ok (le_of_lt hj.2)
      exact make_chain_ext hs hl hbl a b'
    let Y : Words := fun i j => if h : interior s j then (one j h).choose i else fun _ => 0
    refine ⟨Y, fun j hj => ?_⟩
    have e : (fun i => Y i j) = (one j hj).choose := by funext i; exact dif_pos hj
    rw [e]; exact (one j hj).choose_spec
  exact ⟨buildPlan B leg, buildPlan (flipPic B) (flip_legal leg (fun _ _ e => e.symm))⟩

theorem boxes_proper {s b l : Nat} (hl : 0 < l) {B : Picture} {X Y : Words} (z : Nat → Nat → Fin 3)
    (leg : Legal s b l (frame s b l) B) (px : PlanExt s b l (flipPic B) (transW X))
    (py : PlanExt s b l B Y) {i j : Nat} (hi : i ≤ s) (hj : j ≤ s) :
    Proper b b (makeBox s b l B X Y z i j) := by
  by_cases bd : outerIndex s i ∨ outerIndex s j
  · have eq : makeBox s b l B X Y z i j = atBox b l B i j := by
      funext u v; simp [makeBox, bd]
    rw [eq]; exact frame_box hl leg hi hj bd
  have xi := (px i ((outside_iff hi).mp (fun h => bd (Or.inl h)))).2.2.1 j hj
  have yj := (py j ((outside_iff hj).mp (fun h => bd (Or.inr h)))).2.2.1 i hi
  constructor
  · intro u hu v hv e
    apply xi u hu
    simpa [makeBox, bd, transW] using e
  · intro u hu v hv e
    apply yj v hv
    simpa [makeBox, bd] using e

def avoid2 (u v : Fin 3) : Fin 3 :=
  if 0 ≠ u ∧ 0 ≠ v then 0 else if 1 ≠ u ∧ 1 ≠ v then 1 else 2

theorem avoid2_ne (u v : Fin 3) : avoid2 u v ≠ u ∧ avoid2 u v ≠ v := by
  unfold avoid2
  fin_cases u <;> fin_cases v <;> decide

noncomputable def chooseZRow (badH : Nat → Fin 3 → Fin 3) (badV : Fin 3 → Fin 3) :
    Nat → Fin 3 → Fin 3
  | 0, _ => 0
  | i + 1, z_below => avoid2 (badH i (chooseZRow badH badV i z_below)) (badV z_below)

noncomputable def chooseZ (badH : Nat → Nat → Fin 3 → Fin 3) (badV : Nat → Nat → Fin 3 → Fin 3) :
    Nat → Nat → Fin 3
  | 0, _ => 0
  | i + 1, 0 => 0
  | i + 1, j + 1 =>
    avoid2 (badH i (j + 1) (chooseZ badH badV i (j + 1))) (badV (i + 1) j (chooseZ badH badV (i + 1) j))

theorem chooseZ_spec (badH badV : Nat → Nat → Fin 3 → Fin 3) (i j : Nat) :
    chooseZ badH badV (i + 1) (j + 1) ≠ badH i (j + 1) (chooseZ badH badV i (j + 1)) ∧
    chooseZ badH badV (i + 1) (j + 1) ≠ badV (i + 1) j (chooseZ badH badV (i + 1) j) := by
  simpa [chooseZ] using avoid2_ne _ _

theorem trans_boxes {s b l : Nat} (B : Picture) (X Y : Words) (z : Nat → Nat → Fin 3) :
    transP (makeBox s b l B X Y z) =
      makeBox s b l (flipPic B) (transW Y) (transW X) (fun j i => z i j) := by
  funext i j u v
  by_cases h : outerIndex s i ∨ outerIndex s j
  · simp [transP, flipPic, makeBox, h, h.symm, atBox]
  · have h' : ¬(outerIndex s j ∨ outerIndex s i) := fun hi => h hi.symm
    simp [transP, flipPic, transW, makeBox, h, h', add_comm]

theorem horiz_patches_of_z {s b l : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l) {B : Picture} {X Y : Words}
    (z : Nat → Nat → Fin 3) (leg : Legal s b l (frame s b l) B)
    (py : PlanExt s b l B Y) (pb : ∀ i ≤ s, ∀ j ≤ s, Proper b b (makeBox s b l B X Y z i j))
    (hz : ∀ i, i + 1 < s → ∀ j, interior s j →
      z (i + 1) j ≠ badShift b l (makeBox s b l B X Y z i j b) (fun v => X (i + 1) j 0 + Y (i + 1) j v)) :
    ∃ H : Patches, (∀ i < s, ∀ j ≤ s, Proper l b (H i j)) ∧
      HSeam s b l (makeBox s b l B X Y z) H ∧
      ∀ i < s, ∀ j ≤ s, outerIndex s j → H i j = atH b l B i j := by
  let bx := makeBox s b l B X Y z
  have one (i j : Nat) (hi : i < s) (hj : j ≤ s) : ∃ f : Picture,
      Proper l b f ∧ (∀ v ≤ b, f 0 v = bx i j b v ∧ f l v = bx (i + 1) j 0 v) ∧
      (outerIndex s j → f = atH b l B i j) := by
    by_cases bd : outerIndex s j
    · refine ⟨atH b l B i j, frame_h (by omega) leg hi hj bd, ?_, fun _ => rfl⟩
      intro v hv; simp [bx, makeBox, bd, atH, atBox, gp_end]
    · have ins := (outside_iff hj).mp bd
      have ha : Good b (bx i j b) := (pb i (by omega) j hj).2 b (le_refl b)
      have hb : Good b (bx (i + 1) j 0) := (pb (i + 1) (by omega) j hj).2 0 (Nat.zero_le b)
      have hhi : height (bx i j b) = fun v => height (Y i j) v := by
        funext v
        by_cases e : i = 0
        · subst i
          have eq : bx 0 j b = LFace s b l B j := by funext k; simp [bx, makeBox, outerIndex, atBox, bp, LFace]
          rw [eq]
          exact congrArg (fun w => height w v) ((py j ins).1.symm)
        · have ni : ¬outerIndex s i := fun t => t.elim e (by omega)
          have nj : ¬outerIndex s j := bd
          have eq : bx i j b = fun k => Y i j k + (X i j b + z i j) := by
            funext k; simp [bx, makeBox, ni, nj, add_comm, add_left_comm]
          rw [eq, height_shift]
      by_cases hlast : i + 1 = s
      · have hfit : Fits b ((l : Int) - 2) (height (bx i j b)) (height (bx (i + 1) j 0)) := by
          have eqr : bx (i + 1) j 0 = RFace s b l B j := by
            funext k; simp [bx, makeBox, hlast, outerIndex, atBox, bp, RFace]
          have fit0 := (py j ins).2.2.2.2
          rw [show s - 1 = i by omega] at fit0
          rw [hhi, eqr]
          change Fits b ((l : Int) - 2) (fun v => height ((fun i' => Y i' j) i) v) (height (RFace s b l B j))
          rw [← (py j ins).2.1]
          exact fit0
        obtain ⟨f, ends, h, v⟩ := fits_strip ha hb hfit
        exact ⟨f, ⟨h, v⟩, ends, fun h => (bd h).elim⟩
      · have hilt : i + 1 < s := by omega
        have ni1 : ¬outerIndex s (i + 1) := fun t => t.elim (by omega) (by omega)
        have hbase_good : Good b (fun v => X (i + 1) j 0 + Y (i + 1) j v) := by
          have eq2 : (fun v => X (i + 1) j 0 + Y (i + 1) j v) = fun v => bx (i + 1) j 0 v + (-z (i + 1) j) := by
            funext v; simp [bx, makeBox, ni1, bd, add_assoc]
          rw [eq2]; exact good_shift hb (-z (i + 1) j)
        have hfit : Fits b ((l : Int) - 1) (height (bx i j b))
            (height (fun v => X (i + 1) j 0 + Y (i + 1) j v)) := by
          have eqs : (fun v => X (i + 1) j 0 + Y (i + 1) j v) = fun v => Y (i + 1) j v + X (i + 1) j 0 := by
            funext v; rw [add_comm]
          rw [hhi, eqs, funext (height_shift (Y (i + 1) j) (X (i + 1) j 0))]
          exact (py j ins).2.2.2.1 i hilt
        have hs := strip_of_fits_one ha hbase_good hfit (hz i hilt j ins)
        have eqz : (fun v => (X (i + 1) j 0 + Y (i + 1) j v) + z (i + 1) j) = bx (i + 1) j 0 := by
          funext v; simp [bx, makeBox, ni1, bd]
        rw [eqz] at hs
        obtain ⟨f, ends, h, v⟩ := hs
        exact ⟨f, ⟨h, v⟩, ends, fun h => (bd h).elim⟩
  let H : Patches := fun i j => if ok : i < s ∧ j ≤ s then (one i j ok.1 ok.2).choose else fun _ _ => 0
  have spec (i j : Nat) (hi : i < s) (hj : j ≤ s) := (one i j hi hj).choose_spec
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i hi j hj; simpa [H, hi, hj] using (spec i j hi hj).1
  · intro i hi j hj v hv; simpa [H, hi, hj, bx] using (spec i j hi hj).2.1 v hv
  · intro i hi j hj bd; simpa [H, hi, hj] using (spec i j hi hj).2.2 bd

theorem frame_ext {s b l : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l) (hbl : b < s * (l - 1)) {B : Picture}
    (leg : Legal s b l (frame s b l) B) :
    ∃ f : Picture, Legal s b l (mesh b l) f ∧ Agrees s b l f B := by
  obtain ⟨⟨Y, py⟩, ⟨XT, pt⟩⟩ := plans_ext hs hl hbl leg
  let X := transW XT
  have px : PlanExt s b l (flipPic B) (transW X) := pt
  let bxAt (i j : Nat) (zij : Fin 3) : Word :=
    if outerIndex s i ∨ outerIndex s j then fun v => atBox b l B i j b v
    else fun v => X i j b + Y i j v + zij
  let bxTAt (j i : Nat) (zji : Fin 3) : Word :=
    if outerIndex s j ∨ outerIndex s i then fun v => atBox b l (flipPic B) j i b v
    else fun v => (transW Y) j i b + (transW X) j i v + zji
  let badH (i j : Nat) (zprev : Fin 3) : Fin 3 :=
    badShift b l (bxAt i j zprev) (fun v => X (i + 1) j 0 + Y (i + 1) j v)
  let badV (i j : Nat) (zprev : Fin 3) : Fin 3 :=
    badShift b l (bxTAt j i zprev) (fun v => (transW Y) (j + 1) i 0 + (transW X) (j + 1) i v)
  let z := chooseZ badH badV
  let bx := makeBox s b l B X Y z
  have pb : ∀ i ≤ s, ∀ j ≤ s, Proper b b (bx i j) :=
    fun _ hi _ hj => boxes_proper (by omega) z leg px py hi hj
  have hbx_eq : ∀ i j, makeBox s b l B X Y z i j b = bxAt i j (z i j) := by
    intro i j; funext v
    by_cases h : outerIndex s i ∨ outerIndex s j <;> simp [makeBox, bxAt, h]
  have hbxT_eq : ∀ j i, makeBox s b l (flipPic B) (transW Y) (transW X) (fun j' i' => z i' j') j i b =
      bxTAt j i (z i j) := by
    intro j i; funext v
    by_cases h : outerIndex s j ∨ outerIndex s i <;> simp [makeBox, bxTAt, h]
  have hzH : ∀ i, i + 1 < s → ∀ j, interior s j →
      z (i + 1) j ≠ badShift b l (bx i j b) (fun v => X (i + 1) j 0 + Y (i + 1) j v) := by
    intro i hi j hj
    dsimp only [bx]
    rw [hbx_eq i j]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have hz0 : z 0 (j' + 1) = 0 := by simp [z, chooseZ]
      simpa [z, badH, hz0] using (chooseZ_spec badH badV 0 j').1
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simpa [z, badH] using (chooseZ_spec badH badV (i' + 1) j').1
  have hzV : ∀ j, j + 1 < s → ∀ i, interior s i →
      z i (j + 1) ≠ badShift b l
        (makeBox s b l (flipPic B) (transW Y) (transW X) (fun j' i' => z i' j') j i b)
        (fun v => (transW Y) (j + 1) i 0 + (transW X) (j + 1) i v) := by
    intro j hj i hi
    rw [hbxT_eq j i]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have hz0 : z (i' + 1) 0 = 0 := by simp [z, chooseZ]
      simpa [z, badV, hz0] using (chooseZ_spec badH badV i' 0).2
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simpa [z, badV] using (chooseZ_spec badH badV i' (j' + 1)).2
  obtain ⟨H, ph, sh, oh⟩ := horiz_patches_of_z hs hl z leg py pb hzH
  have pbT : ∀ j ≤ s, ∀ i ≤ s, Proper b b
      (makeBox s b l (flipPic B) (transW Y) (transW X) (fun j' i' => z i' j') j i) := by
    intro j hj i hi
    rw [← trans_boxes]
    exact proper_flip (pb i hi j hj)
  obtain ⟨VT, pvt, svt, ovt⟩ := horiz_patches_of_z hs hl (fun j i => z i j)
    (flip_legal leg (fun _ _ e => e.symm)) pt pbT hzV
  let V : Patches := transP VT
  have pv : ∀ i ≤ s, ∀ j < s, Proper b l (V i j) := fun i hi j hj => proper_flip (pvt j hj i hi)
  have sv : VSeam s b l bx V := by
    intro i hi j hj u hu
    have e := svt j hj i hi u hu
    change VT j i 0 u = makeBox s b l (flipPic B) (transW Y) (transW X) (fun j i => z i j) j i b u ∧
      VT j i l u = makeBox s b l (flipPic B) (transW Y) (transW X) (fun j i => z i j) (j + 1) i 0 u at e
    rw [← trans_boxes] at e
    exact e
  have ov : ∀ i ≤ s, ∀ j < s, outerIndex s i → V i j = atV b l B i j := by
    intro i hi j hj bd
    have e := ovt j hj i hi bd
    funext u w
    simpa [V, transP, flipPic, atV, atH] using congrFun (congrFun e w) u
  let f := build b l bx H V
  have box : OnBox s b l f bx := fun _ hi _ hj _ hu _ hv => build_box (by omega) _ _ _ hi hj hu hv
  have hs' : OnH s b l f H := fun _ hi _ hj _ hw _ hv => build_h (by omega) _ _ _ sh hi hj hw hv
  have vs' : OnV s b l f V := fun _ hi _ hj _ hu _ hw => build_v (by omega) _ _ _ sv hi hj hu hw
  refine ⟨f, legal_of_patches hl box hs' vs' pb ph pv, ?_⟩
  apply agrees_of_patches (by omega)
  · intro i hi j hj bd u hu v hv
    dsimp only [atBox]
    rw [box i hi j hj u hu v hv]
    simp [bx, makeBox, bd]
    rfl
  · intro i hi j hj bd w hw v hv
    dsimp only [atH]
    rw [hs' i hi j hj w hw v hv, oh i hi j hj bd]
    rfl
  · intro i hi j hj bd u hu w hw
    dsimp only [atV]
    rw [vs' i hi j hj u hu w hw, ov i hi j hj bd]
    rfl

theorem frame_iff_one_hole (s b l : Nat) (hs : 2 ≤ s) (_hb : 0 < b) (hl : 2 ≤ l) :
    let l' := s * (b + l) - b
    2 ≤ l' ∧ 1 * (b + l') + b = endpt s b l ∧
    ∀ x ≤ endpt s b l, ∀ y ≤ endpt s b l, frame s b l x y ↔ mesh b l' x y := by
  intro l'
  have hsp : 2 * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right _ hs
  have hsum : b + l' = s * (b + l) := by dsimp [l']; omega
  refine ⟨by dsimp [l']; omega, by simp [endpt, hsum], ?_⟩
  have hband : ∀ x ≤ endpt s b l, border s b l x ↔ band b l' x := by
    intro x hx
    dsimp [border, band, endpt] at hx ⊢
    rw [hsum]
    by_cases hlt : x < s * (b + l)
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have hge : s * (b + l) ≤ x := by omega
      have hsub : x - s * (b + l) < s * (b + l) := by omega
      have hmod : x % (s * (b + l)) = x - s * (b + l) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod]; omega
  intro x hx y hy
  exact or_congr (hband x hx) (hband y hy)

end PEqualNP.Outside.L_lib_1947_aux

namespace PEqualNP.Outside.L_lib_1947.dp

open PEqualNP.Outside.L_lib_1947_aux

def cMod (n : Nat) : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩

def colZ (z : Int) : Fin 3 := ⟨(z % 3).toNat, by omega⟩

theorem colZ_eq_cMod {z : Int} (hz : 0 ≤ z) : colZ z = cMod z.toNat := by
  ext; dsimp [colZ, cMod]; omega

theorem colZ_eq_of_emod3 {z : Int} {c : Fin 3} (h : z % 3 = c.val) : colZ z = c := by
  ext; have := c.isLt; dsimp [colZ]; omega

theorem colZ_ne_of_step {x y w : Int} (h : Int.natAbs (y - x - 6 * w) = 1) : colZ x ≠ colZ y := by
  intro e
  have ev := congrArg Fin.val e
  dsimp [colZ] at ev
  omega

theorem colZ_ne_of_unit {x y : Int} (h : Int.natAbs (y - x) = 1) : colZ x ≠ colZ y := by
  simpa using colZ_ne_of_step (w := 0) (by simpa using h)

def stepC (a b : Fin 3) : Int := if b = a + 1 then 1 else -1

theorem stepC_abs {a b : Fin 3} (h : a ≠ b) : Int.natAbs (stepC a b) = 1 := by
  decide +revert

theorem stepC_mod2 {a b : Fin 3} (h : a ≠ b) : stepC a b % 2 = 1 := by
  decide +revert

theorem stepC_add_mod3 {a b : Fin 3} (h : a ≠ b) : ((a.val : Int) + stepC a b) % 3 = b.val := by
  decide +revert

theorem stepC_four_cycle {a b c d : Fin 3} (hab : a ≠ b) (hbd : b ≠ d) (hac : a ≠ c) (hcd : c ≠ d) :
    stepC a b + stepC b d = stepC a c + stepC c d := by
  decide +revert

theorem step3_emod {a : Int} {x y : Fin 3} (ha : a % 3 = x.val) (hne : x ≠ y) :
    (a + stepC x y) % 3 = y.val := by
  have hx := x.isLt
  have h := stepC_add_mod3 hne
  rw [Int.add_emod, ha, ← Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (x.val : Int) < 3), ← Int.add_emod]
  exact h

theorem step2_emod {a k : Int} {x y : Fin 3} (ha : a % 2 = k % 2) (hne : x ≠ y) :
    (a + stepC x y) % 2 = (k + 1) % 2 := by
  have h := stepC_mod2 hne
  omega

def GapPath (M : Nat) (allow : Nat → Fin 3 → Bool) : Nat → Fin M → Fin M → Prop
  | 0, a, b => a = b ∧ allow 0 (cMod a.val) = true
  | k + 1, a, b => ∃ c : Fin M, GapPath M allow k a c ∧
      Int.natAbs ((b.val : Int) - (c.val : Int)) = 1 ∧ allow (k + 1) (cMod b.val) = true

def GapOK (M len : Nat) (allow : Nat → Fin 3 → Bool) (a b : Fin M) : Prop :=
  ∃ w : Nat → Fin M, w 0 = a ∧ w len = b ∧
    (∀ t ≤ len, allow t (cMod (w t).val) = true) ∧
    ∀ t < len, Int.natAbs (((w (t + 1)).val : Int) - (w t).val) = 1

theorem gapPath_iff_gapOK (M len : Nat) (allow : Nat → Fin 3 → Bool) (a b : Fin M) :
    GapPath M allow len a b ↔ GapOK M len allow a b := by
  constructor
  · intro h
    induction len generalizing b with
    | zero =>
      rcases h with ⟨rfl, ha⟩
      exact ⟨fun _ => a, rfl, rfl, fun t ht => by simp [Nat.le_zero.mp ht, ha], fun _ ht => by omega⟩
    | succ k ih =>
      rcases h with ⟨c, hc, hstep, hal⟩
      obtain ⟨w, hw0, hwk, hwa, hws⟩ := ih c hc
      refine ⟨fun t => if t = k + 1 then b else w t, ?_, ?_, ?_, ?_⟩
      · simp [hw0]
      · simp
      · intro t ht
        by_cases e : t = k + 1
        · subst e; simp [hal]
        · simp [e]; exact hwa t (by omega)
      · intro t ht
        by_cases e : t = k
        · subst e
          dsimp only
          rw [if_pos rfl, if_neg (by omega), hwk]
          exact hstep
        · have e1 : t + 1 ≠ k + 1 := by omega
          have e2 : t ≠ k + 1 := by omega
          dsimp only
          rw [if_neg e1, if_neg e2]
          exact hws t (by omega)
  · rintro ⟨w, hw0, hwk, hwa, hws⟩
    induction len generalizing b with
    | zero =>
      subst hwk
      exact ⟨hw0.symm, by have h0 := hwa 0 (le_refl 0); rwa [hw0] at h0⟩
    | succ k ih =>
      have hk := ih (w k) rfl (fun t ht => hwa t (by omega)) (fun t ht => hws t (by omega))
      refine ⟨w k, hk, ?_, ?_⟩
      · rw [← hwk]; exact hws k (Nat.lt_succ_self k)
      · rw [← hwk]; exact hwa (k + 1) (le_refl (k + 1))

def BandPath (M len : Nat) (allow0 allow1 : Nat → Fin 3 → Bool) (a0 b0 : Fin M) :
    Nat → Fin M → Fin M → Prop
  | 0, x, y => x = a0 ∧ y = b0 ∧ allow0 0 (cMod a0.val) = true ∧ allow1 0 (cMod b0.val) = true ∧
      Int.natAbs ((a0.val : Int) - b0.val) ≤ len
  | k + 1, x, y => Int.natAbs ((x.val : Int) - y.val) ≤ len ∧
      allow0 (k + 1) (cMod x.val) = true ∧ allow1 (k + 1) (cMod y.val) = true ∧
      ∃ px py : Fin M, BandPath M len allow0 allow1 a0 b0 k px py ∧
        Int.natAbs ((x.val : Int) - px.val) = 1 ∧ Int.natAbs ((y.val : Int) - py.val) = 1

def BandOK (M b len : Nat) (allow0 allow1 : Nat → Fin 3 → Bool) (a0 b0 a1 b1 : Fin M) : Prop :=
  ∃ u v : Nat → Fin M, u 0 = a0 ∧ u b = a1 ∧ v 0 = b0 ∧ v b = b1 ∧
    (∀ t ≤ b, allow0 t (cMod (u t).val) = true ∧ allow1 t (cMod (v t).val) = true ∧
      Int.natAbs (((u t).val : Int) - (v t).val) ≤ len) ∧
    ∀ t < b, Int.natAbs (((u (t + 1)).val : Int) - (u t).val) = 1 ∧
      Int.natAbs (((v (t + 1)).val : Int) - (v t).val) = 1

theorem bandPath_iff_bandOK (M b len : Nat) (allow0 allow1 : Nat → Fin 3 → Bool)
    (a0 b0 a1 b1 : Fin M) :
    BandPath M len allow0 allow1 a0 b0 b a1 b1 ↔
      BandOK M b len allow0 allow1 a0 b0 a1 b1 := by
  constructor
  · intro h
    induction b generalizing a1 b1 with
    | zero =>
      rcases h with ⟨rfl, rfl, h0, h1, hd⟩
      refine ⟨fun _ => a1, fun _ => b1, rfl, rfl, rfl, rfl, ?_, fun _ ht => by omega⟩
      intro t ht; simp [Nat.le_zero.mp ht, h0, h1, hd]
    | succ k ih =>
      rcases h with ⟨hd, ha0, ha1, px, py, hp, hsx, hsy⟩
      obtain ⟨u, v, hu0, huk, hv0, hvk, hal, hst⟩ := ih px py hp
      refine ⟨fun t => if t = k + 1 then a1 else u t,
        fun t => if t = k + 1 then b1 else v t, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hu0]
      · simp
      · simp [hv0]
      · simp
      · intro t ht
        by_cases e : t = k + 1
        · subst e; simp [ha0, ha1, hd]
        · simp [e]; exact hal t (by omega)
      · intro t ht
        by_cases e : t = k
        · subst e
          dsimp only
          rw [if_pos rfl, if_neg (by omega), if_pos rfl, if_neg (by omega), huk, hvk]
          exact ⟨hsx, hsy⟩
        · have e1 : t + 1 ≠ k + 1 := by omega
          have e2 : t ≠ k + 1 := by omega
          dsimp only
          rw [if_neg e1, if_neg e2, if_neg e1, if_neg e2]
          exact hst t (by omega)
  · rintro ⟨u, v, hu0, huk, hv0, hvk, hal, hst⟩
    induction b generalizing a1 b1 with
    | zero =>
      subst huk; subst hvk
      have h0 := hal 0 (le_refl 0)
      rw [hu0, hv0] at h0
      exact ⟨hu0, hv0, h0.1, h0.2.1, h0.2.2⟩
    | succ k ih =>
      have hk := ih (u k) (v k) rfl rfl (fun t ht => hal t (by omega)) (fun t ht => hst t (by omega))
      have hk1 := hal (k + 1) (le_refl (k + 1))
      have hs := hst k (Nat.lt_succ_self k)
      rw [huk, hvk] at hk1 hs
      exact ⟨hk1.2.2, hk1.1, hk1.2.1, u k, v k, hk, hs.1, hs.2⟩

def liftB {D : Nat} (A : Fin (D + 1) → Fin 3 → Bool) : Nat → Fin 3 → Bool :=
  fun t => if h : t < D + 1 then A ⟨t, h⟩ else fun _ => false

def slice (A : Nat → Fin 3 → Bool) (start : Nat) : Nat → Fin 3 → Bool :=
  fun t => A (start + t)

structure DPState (s D : Nat) where
  hL : Fin (s + 1) → Fin 2 → Fin (10 * D + 6)
  hC : Fin (s + 1) → Fin 2 → Fin (10 * D + 6)
  m : Fin (s + 1) → Fin (2 * D + 1)

def VColOK (s b l D x0 : Nat) (h : Fin (s + 1) → Fin 2 → Fin (10 * D + 6)) : Prop :=
  (∀ j : Fin (s + 1), ∀ c : Fin 2, (h j c).val % 2 = (x0 + j.val * (b + l) + c.val * b) % 2) ∧
  (∀ j : Fin (s + 1), Int.natAbs (((h j 1).val : Int) - (h j 0).val) ≤ b) ∧
  (∀ j : Fin s, Int.natAbs (((h j.succ 0).val : Int) - (h j.castSucc 1).val) ≤ l)

def HBoxOK (s b D : Nat) (h1 h2 : Fin (s + 1) → Fin 2 → Fin (10 * D + 6)) : Prop :=
  ∀ j : Fin (s + 1), ∀ c : Fin 2, Int.natAbs (((h2 j c).val : Int) - (h1 j c).val) ≤ b

def InitOK (s b l : Nat) (B T L : Fin (s * (b + l) + b + 1) → Fin 3 → Bool)
    (st : DPState s (s * (b + l) + b)) : Prop :=
  let D := s * (b + l) + b
  (∀ j : Fin (s + 1), (st.m j).val = D) ∧
  VColOK s b l D 0 st.hL ∧
  VColOK s b l D b st.hC ∧
  HBoxOK s b D st.hL st.hC ∧
  (∀ j : Fin s, GapOK (10 * D + 6) l (slice (liftB L) (j.val * (b + l) + b))
    (st.hL j.castSucc 1) (st.hL j.succ 0)) ∧
  BandOK (10 * D + 6) b D (slice (liftB B) 0) (slice (liftB T) 0)
    (st.hL 0 0) (st.hL ⟨s, Nat.lt_succ_self s⟩ 1) (st.hC 0 0) (st.hC ⟨s, Nat.lt_succ_self s⟩ 1)

def StepAOK (s b l : Nat) (B T : Fin (s * (b + l) + b + 1) → Fin 3 → Bool)
    (i : Fin s) (st mid : DPState s (s * (b + l) + b)) : Prop :=
  let D := s * (b + l) + b
  mid.hL = st.hL ∧
  (mid.m 0).val = D ∧
  VColOK s b l D ((i.val + 1) * (b + l)) mid.hC ∧
  (∀ j : Fin (s + 1), ∀ c : Fin 2,
    Int.natAbs (((mid.hC j c).val : Int) - 6 * (((mid.m j).val : Int) - (st.m j).val) - (st.hC j c).val) ≤ l) ∧
  GapOK (10 * D + 6) l (slice (liftB B) (i.val * (b + l) + b)) (st.hC 0 0) (mid.hC 0 0) ∧
  ∃ cT1 : Fin (10 * D + 6),
    (cT1.val : Int) = ((mid.hC ⟨s, Nat.lt_succ_self s⟩ 1).val : Int) -
      6 * (((mid.m ⟨s, Nat.lt_succ_self s⟩).val : Int) - (st.m ⟨s, Nat.lt_succ_self s⟩).val) ∧
    GapOK (10 * D + 6) l (slice (liftB T) (i.val * (b + l) + b))
      (st.hC ⟨s, Nat.lt_succ_self s⟩ 1) cT1

def StepBOK (s b l : Nat) (B T : Fin (s * (b + l) + b + 1) → Fin 3 → Bool)
    (i : Fin s) (mid st' : DPState s (s * (b + l) + b)) : Prop :=
  let D := s * (b + l) + b
  st'.hL = mid.hL ∧
  st'.m = mid.m ∧
  VColOK s b l D ((i.val + 1) * (b + l) + b) st'.hC ∧
  HBoxOK s b D mid.hC st'.hC ∧
  BandOK (10 * D + 6) b D (slice (liftB B) ((i.val + 1) * (b + l))) (slice (liftB T) ((i.val + 1) * (b + l)))
    (mid.hC 0 0) (mid.hC ⟨s, Nat.lt_succ_self s⟩ 1) (st'.hC 0 0) (st'.hC ⟨s, Nat.lt_succ_self s⟩ 1)

def FinalOK (s b l : Nat) (L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool)
    (st : DPState s (s * (b + l) + b)) : Prop :=
  let D := s * (b + l) + b
  (∀ j : Fin s, GapOK (10 * D + 6) l (slice (liftB R) (j.val * (b + l) + b))
    (st.hC j.castSucc 1) (st.hC j.succ 0)) ∧
  ∀ j : Fin (s + 1), ∃ cR0 cR1 : Fin (10 * D + 6),
    (cR0.val : Int) = ((st.hC j 0).val : Int) - 6 * (((st.m j).val : Int) - D) ∧
    (cR1.val : Int) = ((st.hC j 1).val : Int) - 6 * (((st.m j).val : Int) - D) ∧
    BandOK (10 * D + 6) b D (slice (liftB L) (j.val * (b + l))) (slice (liftB R) (j.val * (b + l)))
      (st.hL j 0) cR0 (st.hL j 1) cR1

def DPValid (s b l : Nat) (B T L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool) : Prop :=
  let D := s * (b + l) + b
  ∃ (st : Fin (s + 1) → DPState s D) (mid : Fin s → DPState s D),
    InitOK s b l B T L (st 0) ∧
    (∀ i : Fin s, StepAOK s b l B T i (st i.castSucc) (mid i) ∧ StepBOK s b l B T i (mid i) (st i.succ)) ∧
    FinalOK s b l L R (st ⟨s, Nat.lt_succ_self s⟩)

def hBase (D : Nat) (f : Nat → Nat → Fin 3) : Nat → Int
  | 0 => 6 * D + ((4 * (f 0 0).val) % 6 : Nat)
  | x + 1 => hBase D f x + stepC (f x 0) (f (x + 1) 0)

def hVFun (D : Nat) (f : Nat → Nat → Fin 3) (x : Nat) : Nat → Int
  | 0 => hBase D f x
  | y + 1 => hVFun D f x y + stepC (f x y) (f x (y + 1))

def hHFun (D : Nat) (f : Nat → Nat → Fin 3) (x0 y : Nat) : Nat → Int
  | 0 => hVFun D f x0 y
  | t + 1 => hHFun D f x0 y t + stepC (f (x0 + t) y) (f (x0 + t + 1) y)

def hRowFun (D : Nat) (f : Nat → Nat → Fin 3) (y : Nat) : Nat → Int
  | 0 => hVFun D f 0 y
  | x + 1 => hRowFun D f y x + stepC (f x y) (f (x + 1) y)

theorem mesh_zero_y {b l x : Nat} : mesh b l x 0 := by
  right; simp [Nat.zero_mod]

theorem mesh_zero_x {b l y : Nat} : mesh b l 0 y := by
  left; simp [Nat.zero_mod]

theorem mesh_le_b_y {b l x y : Nat} (hl : 0 < l) (hy : y ≤ b) : mesh b l x y := by
  right
  dsimp [band]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hy

theorem mod_mul_add {p k u : Nat} (hu : u < p) : (k * p + u) % p = u := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]

theorem mod_mul_add_le {b l k u : Nat} (hl : 0 < l) (hu : u ≤ b) : (k * (b + l) + u) % (b + l) ≤ b := by
  rw [mod_mul_add (by omega)]; exact hu

theorem hBase_zero_bounds (D : Nat) (f : Nat → Nat → Fin 3) :
    6 * (D : Int) ≤ hBase D f 0 ∧ hBase D f 0 ≤ 6 * D + 4 := by
  have := (f 0 0).isLt
  rcases (by omega : (f 0 0).val = 0 ∨ (f 0 0).val = 1 ∨ (f 0 0).val = 2) with h | h | h <;>
    simp [hBase, h] <;> omega

theorem hBase_props {s b l : Nat} (_hb : 0 < b) (_hl : 2 ≤ l) {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) {x : Nat} (hx : x ≤ endpt s b l) :
    hBase (endpt s b l) f x % 3 = (f x 0).val ∧
    hBase (endpt s b l) f x % 2 = (x : Int) % 2 ∧
    Int.natAbs (hBase (endpt s b l) f x - hBase (endpt s b l) f 0) ≤ x := by
  induction x with
  | zero =>
    have := (f 0 0).isLt
    rcases (by omega : (f 0 0).val = 0 ∨ (f 0 0).val = 1 ∨ (f 0 0).val = 2) with h | h | h <;>
      simp [hBase, h] <;> constructor <;> omega
  | succ k ih =>
    obtain ⟨ih3, ih2, ihd⟩ := ih (by omega)
    have hne : f k 0 ≠ f (k + 1) 0 :=
      (hleg k (by omega) 0 (by omega) mesh_zero_y).1 (by omega) mesh_zero_y
    have ha := stepC_abs hne
    have heq : hBase (endpt s b l) f (k + 1) = hBase (endpt s b l) f k + stepC (f k 0) (f (k + 1) 0) := rfl
    rw [heq]
    refine ⟨step3_emod ih3 hne, ?_, by omega⟩
    simpa [Nat.cast_add] using step2_emod ih2 hne

theorem hVFun_props {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hb : 0 < b) (hl : 2 ≤ l)
    {x y : Nat} (hx : x ≤ endpt s b l) (hxm : x % (b + l) ≤ b) (hy : y ≤ endpt s b l) :
    hVFun (endpt s b l) f x y % 3 = (f x y).val ∧
    hVFun (endpt s b l) f x y % 2 = ((x : Int) + y) % 2 ∧
    Int.natAbs (hVFun (endpt s b l) f x y - hVFun (endpt s b l) f x 0) ≤ y ∧
    Int.natAbs (hVFun (endpt s b l) f x y - hBase (endpt s b l) f 0) ≤ x + y := by
  induction y with
  | zero =>
    obtain ⟨h3, h2, hd⟩ := hBase_props hb hl hleg hx
    exact ⟨h3, by simp [hVFun, h2], by simp [hVFun], hd⟩
  | succ k ih =>
    obtain ⟨ih3, ih2, ihd, ih0⟩ := ih (by omega)
    have hne : f x k ≠ f x (k + 1) :=
      (hleg x hx k (by omega) (Or.inl hxm)).2 (by omega) (Or.inl hxm)
    have ha := stepC_abs hne
    have heq : hVFun (endpt s b l) f x (k + 1) = hVFun (endpt s b l) f x k + stepC (f x k) (f x (k + 1)) := rfl
    rw [heq]
    refine ⟨step3_emod ih3 hne, ?_, by omega, by omega⟩
    simpa [Nat.cast_add, add_assoc] using step2_emod ih2 hne

theorem hVFun_horiz {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hl : 0 < l) {x y : Nat} (hx : x < endpt s b l) (hy : y ≤ endpt s b l)
    (hstep : (x % (b + l) ≤ b ∧ (x + 1) % (b + l) ≤ b) ∨ y ≤ b) :
    hVFun (endpt s b l) f (x + 1) y - hVFun (endpt s b l) f x y = stepC (f x y) (f (x + 1) y) := by
  induction y with
  | zero => simp [hVFun, hBase]
  | succ k ih =>
    have hk : (x % (b + l) ≤ b ∧ (x + 1) % (b + l) ≤ b) ∨ k ≤ b :=
      hstep.elim Or.inl (fun h => Or.inr (by omega))
    have ih' := ih (by omega) hk
    have hmx : ∀ y', y' ≤ k + 1 → mesh b l x y' ∧ mesh b l (x + 1) y' := by
      intro y' hy'
      rcases hstep with ⟨h1, h2⟩ | h3
      · exact ⟨Or.inl h1, Or.inl h2⟩
      · exact ⟨mesh_le_b_y hl (by omega), mesh_le_b_y hl (by omega)⟩
    have h00 := hmx k (by omega)
    have h11 := hmx (k + 1) (le_refl _)
    have hne1 : f x k ≠ f (x + 1) k := (hleg x (by omega) k (by omega) h00.1).1 hx h00.2
    have hne2 : f (x + 1) k ≠ f (x + 1) (k + 1) := (hleg (x + 1) (by omega) k (by omega) h00.2).2 (by omega) h11.2
    have hne3 : f x k ≠ f x (k + 1) := (hleg x (by omega) k (by omega) h00.1).2 (by omega) h11.1
    have hne4 : f x (k + 1) ≠ f (x + 1) (k + 1) := (hleg x (by omega) (k + 1) hy h11.1).1 hx h11.2
    have h4 := stepC_four_cycle hne1 hne2 hne3 hne4
    dsimp [hVFun]
    omega

theorem hVFun_vert_diff {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) {x y1 y2 : Nat}
    (hx : x ≤ endpt s b l) (hxm : x % (b + l) ≤ b) (hy : y1 ≤ y2) (hy2 : y2 ≤ endpt s b l) :
    Int.natAbs (hVFun (endpt s b l) f x y2 - hVFun (endpt s b l) f x y1) ≤ y2 - y1 := by
  induction y2, hy using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hne : f x k ≠ f x (k + 1) :=
      (hleg x hx k (by omega) (Or.inl hxm)).2 (by omega) (Or.inl hxm)
    have ha := stepC_abs hne
    have ih' := ih (by omega)
    dsimp [hVFun]
    omega

theorem hVFun_horiz_diff {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hl : 2 ≤ l) {i u1 u2 y : Nat}
    (hi : i ≤ s) (hu : u1 ≤ u2) (hu2 : u2 ≤ b) (hy : y ≤ endpt s b l) :
    Int.natAbs (hVFun (endpt s b l) f (i * (b + l) + u2) y -
      hVFun (endpt s b l) f (i * (b + l) + u1) y) ≤ u2 - u1 := by
  induction u2, hu using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have ih' := ih (by omega)
    have hxlt : i * (b + l) + k < endpt s b l := by
      dsimp [endpt]; nlinarith
    have hm1 : (i * (b + l) + k) % (b + l) ≤ b := mod_mul_add_le (by omega) (by omega)
    have hm2 : (i * (b + l) + (k + 1)) % (b + l) ≤ b := by
      rw [show i * (b + l) + (k + 1) = i * (b + l) + (k + 1) from rfl]
      exact mod_mul_add_le (by omega) hu2
    have hd := hVFun_horiz hleg (by omega) hxlt hy (Or.inl ⟨hm1, hm2⟩)
    have hne : f (i * (b + l) + k) y ≠ f (i * (b + l) + k + 1) y :=
      (hleg _ (by omega) y hy (Or.inl hm1)).1 hxlt (Or.inl hm2)
    have ha := stepC_abs hne
    rw [show i * (b + l) + (k + 1) = i * (b + l) + k + 1 by omega]
    omega

theorem hHFun_props {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hb : 0 < b) (hl : 2 ≤ l)
    {x0 y t : Nat} (hx : x0 + t ≤ endpt s b l) (hxm : x0 % (b + l) ≤ b)
    (hy : y ≤ endpt s b l) (hym : y % (b + l) ≤ b) :
    hHFun (endpt s b l) f x0 y t % 3 = (f (x0 + t) y).val ∧
    hHFun (endpt s b l) f x0 y t % 2 = ((x0 : Int) + t + y) % 2 ∧
    Int.natAbs (hHFun (endpt s b l) f x0 y t - hVFun (endpt s b l) f x0 y) ≤ t ∧
    Int.natAbs (hHFun (endpt s b l) f x0 y t - hBase (endpt s b l) f 0) ≤ x0 + t + y := by
  induction t with
  | zero =>
    obtain ⟨h3, h2, _, h0⟩ := hVFun_props hleg hb hl hx hxm hy
    exact ⟨h3, by simp [hHFun]; exact h2, by simp [hHFun], h0⟩
  | succ k ih =>
    obtain ⟨ih3, ih2, ihd, ih0⟩ := ih (by omega)
    have hne : f (x0 + k) y ≠ f (x0 + k + 1) y :=
      (hleg (x0 + k) (by omega) y hy (Or.inr hym)).1 (by omega) (Or.inr hym)
    have ha := stepC_abs hne
    have heq : hHFun (endpt s b l) f x0 y (k + 1) =
        hHFun (endpt s b l) f x0 y k + stepC (f (x0 + k) y) (f (x0 + k + 1) y) := rfl
    rw [heq, show x0 + (k + 1) = x0 + k + 1 by omega]
    refine ⟨step3_emod ih3 hne, ?_, by omega, by omega⟩
    rw [show ((x0 : Int) + ((k + 1 : Nat) : Int) + y) = ((x0 : Int) + k + y) + 1 by push_cast; ring]
    exact step2_emod ih2 hne

theorem hHFun_eq_hVFun_of_le_b {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hl : 0 < l) {x0 y t : Nat}
    (hx : x0 + t ≤ endpt s b l) (hy : y ≤ b) (hyD : y ≤ endpt s b l) :
    hHFun (endpt s b l) f x0 y t = hVFun (endpt s b l) f (x0 + t) y := by
  induction t with
  | zero => simp [hHFun]
  | succ k ih =>
    have ih' := ih (by omega)
    have hh := hVFun_horiz hleg hl (show x0 + k < endpt s b l by omega) hyD (Or.inr hy)
    dsimp [hHFun]
    rw [ih', show x0 + (k + 1) = x0 + k + 1 by omega]
    omega

theorem hHFun_vert {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) {x0 y t : Nat}
    (hx : x0 + t ≤ endpt s b l) (_hxm : x0 % (b + l) ≤ b)
    (hy : y < endpt s b l) (hym1 : y % (b + l) ≤ b) (hym2 : (y + 1) % (b + l) ≤ b) :
    hHFun (endpt s b l) f x0 (y + 1) t - hHFun (endpt s b l) f x0 y t =
      stepC (f (x0 + t) y) (f (x0 + t) (y + 1)) := by
  induction t with
  | zero => simp [hHFun, hVFun]
  | succ k ih =>
    have ih' := ih (by omega)
    have hne1 : f (x0 + k) y ≠ f (x0 + k + 1) y :=
      (hleg _ (by omega) y (by omega) (Or.inr hym1)).1 (by omega) (Or.inr hym1)
    have hne2 : f (x0 + k + 1) y ≠ f (x0 + k + 1) (y + 1) :=
      (hleg _ (by omega) y (by omega) (Or.inr hym1)).2 hy (Or.inr hym2)
    have hne3 : f (x0 + k) y ≠ f (x0 + k) (y + 1) :=
      (hleg _ (by omega) y (by omega) (Or.inr hym1)).2 hy (Or.inr hym2)
    have hne4 : f (x0 + k) (y + 1) ≠ f (x0 + k + 1) (y + 1) :=
      (hleg _ (by omega) (y + 1) hy (Or.inr hym2)).1 (by omega) (Or.inr hym2)
    have h4 := stepC_four_cycle hne1 hne2 hne3 hne4
    dsimp [hHFun]
    rw [show x0 + (k + 1) = x0 + k + 1 by omega]
    omega

theorem hRowFun_props {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hb : 0 < b) (hl : 2 ≤ l)
    {x y : Nat} (hx : x ≤ endpt s b l) (hy : y ≤ endpt s b l) (hym : y % (b + l) ≤ b) :
    hRowFun (endpt s b l) f y x % 3 = (f x y).val ∧
    hRowFun (endpt s b l) f y x % 2 = ((x : Int) + y) % 2 ∧
    Int.natAbs (hRowFun (endpt s b l) f y x - hVFun (endpt s b l) f 0 y) ≤ x := by
  induction x with
  | zero =>
    obtain ⟨h3, h2, _, _⟩ := hVFun_props hleg hb hl (Nat.zero_le _) (by simp) hy
    exact ⟨h3, by simp [hRowFun, h2], by simp [hRowFun]⟩
  | succ k ih =>
    obtain ⟨ih3, ih2, ihd⟩ := ih (by omega)
    have hne : f k y ≠ f (k + 1) y :=
      (hleg k (by omega) y hy (Or.inr hym)).1 (by omega) (Or.inr hym)
    have ha := stepC_abs hne
    have heq : hRowFun (endpt s b l) f y (k + 1) = hRowFun (endpt s b l) f y k + stepC (f k y) (f (k + 1) y) := rfl
    rw [heq]
    refine ⟨step3_emod ih3 hne, ?_, by omega⟩
    rw [show (((k + 1 : Nat) : Int) + y) = ((k : Int) + y) + 1 by push_cast; ring]
    exact step2_emod ih2 hne

theorem hHFun_sub_hRowFun {D : Nat} {f : Nat → Nat → Fin 3} (x0 y t : Nat) :
    hHFun D f x0 y t - hRowFun D f y (x0 + t) = hVFun D f x0 y - hRowFun D f y x0 := by
  induction t with
  | zero => simp [hHFun]
  | succ k ih =>
    dsimp [hHFun]
    rw [show x0 + (k + 1) = x0 + k + 1 by omega]
    dsimp [hRowFun]
    omega

theorem gapOK_of_int {M len : Nat} {allow : Nat → Fin 3 → Bool} {a b : Fin M}
    (g : Nat → Int)
    (hrng : ∀ t ≤ len, 0 ≤ g t ∧ g t < M)
    (ha : (a.val : Int) = g 0) (hb : (b.val : Int) = g len)
    (hal : ∀ t ≤ len, allow t (colZ (g t)) = true)
    (hst : ∀ t < len, Int.natAbs (g (t + 1) - g t) = 1) :
    GapOK M len allow a b := by
  let w : Nat → Fin M := fun t => if h : t ≤ len then ⟨(g t).toNat, by have := hrng t h; omega⟩ else a
  have hgv : ∀ t (ht : t ≤ len), ((w t).val : Int) = g t := by
    intro t ht; simp only [w, dif_pos ht]; have := hrng t ht; omega
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext; have := hgv 0 (Nat.zero_le _); omega
  · apply Fin.ext; have := hgv len (le_refl _); omega
  · intro t ht
    have heq : cMod (w t).val = colZ (g t) := by
      have hg := (hrng t ht).1
      rw [colZ_eq_cMod hg]
      apply congrArg cMod
      have := hgv t ht
      omega
    rw [heq]; exact hal t ht
  · intro t ht
    have h1 := hgv (t + 1) (by omega)
    have h0 := hgv t (by omega)
    have hs := hst t ht
    omega

theorem bandOK_of_int {M b len : Nat} {allow0 allow1 : Nat → Fin 3 → Bool}
    {a0 b0 a1 b1 : Fin M} (g0 g1 : Nat → Int)
    (hr0 : ∀ t ≤ b, 0 ≤ g0 t ∧ g0 t < M) (hr1 : ∀ t ≤ b, 0 ≤ g1 t ∧ g1 t < M)
    (ha0 : (a0.val : Int) = g0 0) (ha1 : (a1.val : Int) = g0 b)
    (hb0 : (b0.val : Int) = g1 0) (hb1 : (b1.val : Int) = g1 b)
    (hal0 : ∀ t ≤ b, allow0 t (colZ (g0 t)) = true)
    (hal1 : ∀ t ≤ b, allow1 t (colZ (g1 t)) = true)
    (hdist : ∀ t ≤ b, Int.natAbs (g0 t - g1 t) ≤ len)
    (hst0 : ∀ t < b, Int.natAbs (g0 (t + 1) - g0 t) = 1)
    (hst1 : ∀ t < b, Int.natAbs (g1 (t + 1) - g1 t) = 1) :
    BandOK M b len allow0 allow1 a0 b0 a1 b1 := by
  let u : Nat → Fin M := fun t => if h : t ≤ b then ⟨(g0 t).toNat, by have := hr0 t h; omega⟩ else a0
  let v : Nat → Fin M := fun t => if h : t ≤ b then ⟨(g1 t).toNat, by have := hr1 t h; omega⟩ else b0
  have huv : ∀ t (ht : t ≤ b), ((u t).val : Int) = g0 t := by
    intro t ht; simp only [u, dif_pos ht]; have := hr0 t ht; omega
  have hvv : ∀ t (ht : t ≤ b), ((v t).val : Int) = g1 t := by
    intro t ht; simp only [v, dif_pos ht]; have := hr1 t ht; omega
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext; have := huv 0 (Nat.zero_le _); omega
  · apply Fin.ext; have := huv b (le_refl _); omega
  · apply Fin.ext; have := hvv 0 (Nat.zero_le _); omega
  · apply Fin.ext; have := hvv b (le_refl _); omega
  · intro t ht
    have hcu : cMod (u t).val = colZ (g0 t) := by
      rw [colZ_eq_cMod (hr0 t ht).1]; apply congrArg cMod; have := huv t ht; omega
    have hcv : cMod (v t).val = colZ (g1 t) := by
      rw [colZ_eq_cMod (hr1 t ht).1]; apply congrArg cMod; have := hvv t ht; omega
    have hu := huv t ht; have hv := hvv t ht; have hd := hdist t ht
    rw [hcu, hcv]
    exact ⟨hal0 t ht, hal1 t ht, by omega⟩
  · intro t ht
    have hu1 := huv (t + 1) (by omega); have hu0 := huv t (by omega)
    have hv1 := hvv (t + 1) (by omega); have hv0 := hvv t (by omega)
    have h0 := hst0 t ht; have h1 := hst1 t ht
    exact ⟨by omega, by omega⟩

def wCut (b l D : Nat) (f : Nat → Nat → Fin 3) (i j : Nat) : Int :=
  (hVFun D f ((i + 1) * (b + l)) (j * (b + l)) - hHFun D f (i * (b + l) + b) (j * (b + l)) l) / 6

def mSum (b l D : Nat) (f : Nat → Nat → Fin 3) : Nat → Nat → Int
  | 0, _ => 0
  | i + 1, j => mSum b l D f i j + wCut b l D f i j

theorem wCut_spec {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hb : 0 < b) (hl : 2 ≤ l)
    {i j v : Nat} (hi : i < s) (hj : j ≤ s) (hv : v ≤ b) :
    hVFun (endpt s b l) f ((i + 1) * (b + l)) (j * (b + l) + v) -
      hHFun (endpt s b l) f (i * (b + l) + b) (j * (b + l) + v) l = 6 * wCut b l (endpt s b l) f i j := by
  let D := endpt s b l
  let p := b + l
  have hx1 : (i + 1) * p ≤ D := by dsimp [D, p, endpt]; nlinarith
  have hx0 : i * p + b + l ≤ D := by dsimp [D, p, endpt]; rw [show i * p + b + l = (i + 1) * p by dsimp [p]; ring]; exact hx1
  have hm1 : ((i + 1) * p) % p ≤ b := mod_mul_add_le (by omega) (Nat.zero_le b)
  have hm0 : (i * p + b) % p ≤ b := mod_mul_add_le (by omega) (le_refl b)
  induction v with
  | zero =>
    have hy : j * p ≤ D := by dsimp [D, p, endpt]; nlinarith
    have hym : (j * p) % p ≤ b := mod_mul_add_le (by omega) (Nat.zero_le b)
    obtain ⟨hv3, hv2, _, _⟩ := hVFun_props hleg hb hl hx1 hm1 hy
    obtain ⟨hh3, hh2, _, _⟩ := hHFun_props hleg hb hl hx0 hm0 hy hym
    have hxp : i * p + b + l = (i + 1) * p := by dsimp [p]; ring
    rw [hxp] at hh3
    have hxpZ : ((i * p + b : Nat) : Int) + (l : Int) = (((i + 1) * p : Nat) : Int) := by
      exact_mod_cast hxp
    have hxpZ2 : (i : Int) * p + b + l = (((i + 1) * p : Nat) : Int) := by
      push_cast at hxpZ; exact hxpZ
    dsimp [wCut, D, p] at *
    omega
  | succ k ih =>
    have ih' := ih (by omega)
    have hy : j * p + k < D := by dsimp [D, p, endpt]; nlinarith
    have hym1 : (j * p + k) % p ≤ b := mod_mul_add_le (by omega) (by omega)
    have hym2 : (j * p + (k + 1)) % p ≤ b := mod_mul_add_le (by omega) hv
    have hvstep : hVFun D f ((i + 1) * p) (j * p + (k + 1)) - hVFun D f ((i + 1) * p) (j * p + k) =
        stepC (f ((i + 1) * p) (j * p + k)) (f ((i + 1) * p) (j * p + k + 1)) := by
      simp [hVFun, show j * p + (k + 1) = j * p + k + 1 by omega]
    have hhstep := hHFun_vert hleg hx0 hm0 hy hym1 hym2
    rw [show i * p + b + l = (i + 1) * p by dsimp [p]; ring] at hhstep
    dsimp only [D, p] at ih' hvstep hhstep ⊢
    have heqk : j * (b + l) + (k + 1) = j * (b + l) + k + 1 := by omega
    try rw [heqk] at hvstep
    try rw [heqk] at hhstep
    try rw [heqk]
    omega

theorem wCut_zero_j {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hl : 2 ≤ l) {i : Nat} (hi : i < s) :
    wCut b l (endpt s b l) f i 0 = 0 := by
  have hx : i * (b + l) + b + l ≤ endpt s b l := by
    dsimp [endpt]
    rw [show i * (b + l) + b + l = (i + 1) * (b + l) by ring]
    nlinarith
  have heq := hHFun_eq_hVFun_of_le_b hleg (by omega) hx (Nat.zero_le b) (Nat.zero_le _)
  rw [show i * (b + l) + b + l = (i + 1) * (b + l) by ring] at heq
  dsimp [wCut]; simp [heq]

theorem mSum_zero_j {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hl : 2 ≤ l) {i : Nat} (hi : i ≤ s) :
    mSum b l (endpt s b l) f i 0 = 0 := by
  induction i with
  | zero => rfl
  | succ k ih =>
    dsimp [mSum]
    rw [ih (by omega), wCut_zero_j hleg hl (by omega)]
    ring

theorem mSum_spec {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hb : 0 < b) (hl : 2 ≤ l)
    {i j u v : Nat} (hi : i ≤ s) (hj : j ≤ s) (hu : u ≤ b) (hv : v ≤ b) :
    hVFun (endpt s b l) f (i * (b + l) + u) (j * (b + l) + v) -
      hRowFun (endpt s b l) f (j * (b + l) + v) (i * (b + l) + u) =
        6 * mSum b l (endpt s b l) f i j := by
  let D := endpt s b l
  let p := b + l
  let y := j * p + v
  have hy : y ≤ D := by dsimp [y, D, p, endpt]; nlinarith
  have hym : y % p ≤ b := mod_mul_add_le (by omega) hv
  have u_inv : ∀ k ≤ s, ∀ t ≤ b,
      hVFun D f (k * p + t) y - hRowFun D f y (k * p + t) =
        hVFun D f (k * p) y - hRowFun D f y (k * p) := by
    intro k hk t ht
    induction t with
    | zero => simp
    | succ r ih =>
      have ihr := ih (by omega)
      have hxlt : k * p + r < D := by dsimp [D, p, endpt]; nlinarith
      have hm1 : (k * p + r) % p ≤ b := mod_mul_add_le (by omega) (by omega)
      have hm2 : (k * p + (r + 1)) % p ≤ b := mod_mul_add_le (by omega) ht
      have hh := hVFun_horiz hleg (by omega) hxlt hy (Or.inl ⟨hm1, hm2⟩)
      have hadd : k * p + (r + 1) = k * p + r + 1 := by omega
      have hv1 : hVFun D f (k * p + (r + 1)) y = hVFun D f (k * p + r) y + stepC (f (k * p + r) y) (f (k * p + r + 1) y) := by
        rw [hadd]; linarith
      have hr1 : hRowFun D f y (k * p + (r + 1)) = hRowFun D f y (k * p + r) + stepC (f (k * p + r) y) (f (k * p + r + 1) y) := by
        rw [hadd]; rfl
      rw [hv1, hr1]; linarith
  rw [u_inv i hi u hu]
  induction i with
  | zero => simp [mSum, hRowFun]
  | succ k ih =>
    have ihk := ih (by omega)
    have hkb := u_inv k (by omega) b (le_refl b)
    have hsub := hHFun_sub_hRowFun (D := D) (f := f) (k * p + b) y l
    have hcut : hVFun D f ((k + 1) * p) y - hHFun D f (k * p + b) y l = 6 * wCut b l D f k j := by
      simpa [D, p, y] using wCut_spec hleg hb hl (show k < s by omega) hj hv
    have hxp : k * p + b + l = (k + 1) * p := by dsimp [p]; ring
    rw [hxp] at hsub
    have hm1 : mSum b l (endpt s b l) f (k + 1) j = mSum b l (endpt s b l) f k j + wCut b l (endpt s b l) f k j := rfl
    rw [hm1]
    dsimp only [D] at hcut ihk hkb hsub ⊢
    linarith

theorem mSum_bound {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {i j : Nat} (hi : i ≤ s) (hj : j ≤ s) :
    Int.natAbs (mSum b l (endpt s b l) f i j) ≤ endpt s b l := by
  let D := endpt s b l
  let p := b + l
  have hD4 : 4 ≤ D := by dsimp [D, p, endpt]; nlinarith
  have hms : hVFun D f (i * p) (j * p) - hRowFun D f (j * p) (i * p) = 6 * mSum b l D f i j := by
    simpa [D, p] using mSum_spec hleg hb hl hi hj (Nat.zero_le b) (Nat.zero_le b)
  have hsum : i * p + j * p ≤ 2 * D := by dsimp [D, p, endpt]; nlinarith
  have hx : i * p ≤ D := by dsimp [D, p, endpt]; nlinarith
  have hy : j * p ≤ D := by dsimp [D, p, endpt]; nlinarith
  have hxm : (i * p) % p ≤ b := mod_mul_add_le (by omega) (Nat.zero_le b)
  have hym : (j * p) % p ≤ b := mod_mul_add_le (by omega) (Nat.zero_le b)
  have hv0 := (hVFun_props hleg hb hl hx hxm hy).2.2.2
  have hv0y := (hVFun_props hleg hb hl (Nat.zero_le D) (by simp) hy).2.2.2
  have hrow := (hRowFun_props hleg hb hl hx hy hym).2.2
  dsimp only [D] at hms hsum
  omega

theorem hVFun_range {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {x y : Nat} (hx : x ≤ endpt s b l) (hxm : x % (b + l) ≤ b) (hy : y ≤ endpt s b l) :
    0 ≤ hVFun (endpt s b l) f x y ∧ hVFun (endpt s b l) f x y < 10 * endpt s b l + 6 := by
  have hD4 : 4 ≤ endpt s b l := by dsimp [endpt]; nlinarith
  have h0 := (hVFun_props hleg hb hl hx hxm hy).2.2.2
  have hbase_le := hBase_zero_bounds (endpt s b l) f
  omega

theorem hHFun_range {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {x0 y t : Nat} (hx : x0 + t ≤ endpt s b l) (hxm : x0 % (b + l) ≤ b)
    (hy : y ≤ endpt s b l) (hym : y % (b + l) ≤ b) :
    0 ≤ hHFun (endpt s b l) f x0 y t ∧ hHFun (endpt s b l) f x0 y t < 10 * endpt s b l + 6 := by
  have hD4 : 4 ≤ endpt s b l := by dsimp [endpt]; nlinarith
  have h0 := (hHFun_props hleg hb hl hx hxm hy hym).2.2.2
  have hbase_le := hBase_zero_bounds (endpt s b l) f
  omega

theorem hRowFun_range {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {x y : Nat} (hx : x ≤ endpt s b l) (hy : y ≤ endpt s b l) (hym : y % (b + l) ≤ b) :
    0 ≤ hRowFun (endpt s b l) f y x ∧ hRowFun (endpt s b l) f y x < 10 * endpt s b l + 6 := by
  have hD4 : 4 ≤ endpt s b l := by dsimp [endpt]; nlinarith
  have h0 := (hVFun_props hleg hb hl (Nat.zero_le (endpt s b l)) (by simp) hy).2.2.2
  have hd := (hRowFun_props hleg hb hl hx hy hym).2.2
  have hbase_le := hBase_zero_bounds (endpt s b l) f
  omega

theorem vcolOK_of_hVFun {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hb : 0 < b) (hl : 2 ≤ l)
    {x0 : Nat} (hx0 : x0 ≤ endpt s b l) (hxm : x0 % (b + l) ≤ b)
    (h : Fin (s + 1) → Fin 2 → Fin (10 * endpt s b l + 6))
    (hh : ∀ j : Fin (s + 1), ∀ c : Fin 2, ((h j c).val : Int) = hVFun (endpt s b l) f x0 (j.val * (b + l) + c.val * b)) :
    VColOK s b l (endpt s b l) x0 h := by
  let D := endpt s b l
  let p := b + l
  refine ⟨?_, ?_, ?_⟩
  · intro j c
    have hy : j.val * p + c.val * b ≤ D := by
      have hj := j.isLt; have hc := c.isLt; dsimp [D, p, endpt]; nlinarith
    have h2 := (hVFun_props hleg hb hl hx0 hxm hy).2.1
    have hv := hh j c
    dsimp [p] at hv h2
    have h2z : ((h j c).val : Int) % 2 = (((x0 + j.val * (b + l) + c.val * b : Nat) : Int) % 2) := by
      rw [hv, h2]; congr 1; push_cast; ring
    omega
  · intro j
    have hy : j.val * p + b ≤ D := by have hj := j.isLt; dsimp [D, p, endpt]; nlinarith
    have hd := hVFun_vert_diff hleg hx0 hxm (Nat.le_add_right (j.val * p) b) hy
    have hv0 := hh j 0
    have hv1 := hh j 1
    simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero, Fin.val_one, Nat.one_mul] at hv0 hv1
    dsimp [p] at hd; omega
  · intro j
    have hy : j.succ.val * p ≤ D := by have hj := j.isLt; dsimp [D, p, endpt]; nlinarith
    have hp : j.succ.val * p = j.castSucc.val * p + p := by
      simp only [Fin.coe_castSucc, Fin.val_succ, Nat.add_one_mul]
    have hle : j.castSucc.val * p + b ≤ j.succ.val * p := by rw [hp]; dsimp [p]; omega
    have hd := hVFun_vert_diff hleg hx0 hxm hle hy
    have hv0 := hh j.castSucc 1
    have hv1 := hh j.succ 0
    simp only [Fin.val_one, Nat.one_mul, Fin.val_zero, Nat.zero_mul, Nat.add_zero] at hv0 hv1
    have hdiff : j.succ.val * p - (j.castSucc.val * p + b) ≤ l := by
      simp only [Fin.coe_castSucc, Fin.val_succ, Nat.add_one_mul, p]; omega
    have hd' : Int.natAbs (hVFun D f x0 (j.succ.val * p) - hVFun D f x0 (j.castSucc.val * p + b)) ≤ l :=
      le_trans hd hdiff
    dsimp only [D, p] at hd'
    omega

theorem hboxOK_of_hVFun {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hl : 2 ≤ l) {i : Nat} (hi : i ≤ s)
    (h1 h2 : Fin (s + 1) → Fin 2 → Fin (10 * endpt s b l + 6))
    (hh1 : ∀ j : Fin (s + 1), ∀ c : Fin 2, ((h1 j c).val : Int) = hVFun (endpt s b l) f (i * (b + l)) (j.val * (b + l) + c.val * b))
    (hh2 : ∀ j : Fin (s + 1), ∀ c : Fin 2, ((h2 j c).val : Int) = hVFun (endpt s b l) f (i * (b + l) + b) (j.val * (b + l) + c.val * b)) :
    HBoxOK s b (endpt s b l) h1 h2 := by
  intro j c
  have hy : j.val * (b + l) + c.val * b ≤ endpt s b l := by
    have hj := j.isLt; have hc := c.isLt; dsimp [endpt]; nlinarith
  have hd := hVFun_horiz_diff hleg hl hi (Nat.zero_le b) (le_refl b) hy
  have hv1 := hh1 j c; have hv2 := hh2 j c
  simp only [Nat.add_zero, Nat.sub_zero] at hd; omega

theorem mkBT_of_mesh {s b l : Nat} (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f)
    (hbnd : ∀ j : Fin (endpt s b l + 1), B j (f j.val 0) = true ∧ T j (f j.val (endpt s b l)) = true ∧
      L j (f 0 j.val) = true ∧ R j (f (endpt s b l) j.val) = true)
    (i : Nat) (hi : i ≤ s) (a0 b0 a1 b1 : Fin (10 * endpt s b l + 6))
    (ha0 : (a0.val : Int) = hVFun (endpt s b l) f (i * (b + l)) 0)
    (hb0 : (b0.val : Int) = hVFun (endpt s b l) f (i * (b + l)) (endpt s b l))
    (ha1 : (a1.val : Int) = hVFun (endpt s b l) f (i * (b + l) + b) 0)
    (hb1 : (b1.val : Int) = hVFun (endpt s b l) f (i * (b + l) + b) (endpt s b l)) :
    BandOK (10 * endpt s b l + 6) b (endpt s b l) (slice (liftB B) (i * (b + l)))
      (slice (liftB T) (i * (b + l))) a0 b0 a1 b1 := by
  let p := b + l; let D := endpt s b l
  refine bandOK_of_int (fun t => hVFun D f (i * p + t) 0) (fun t => hVFun D f (i * p + t) D)
    ?_ ?_ ha0 ha1 hb0 hb1 ?_ ?_ ?_ ?_ ?_
  · intro t ht; exact hVFun_range hleg hs hb hl (by dsimp [D, p, endpt]; nlinarith) (mod_mul_add_le (by omega) ht) (Nat.zero_le D)
  · intro t ht; exact hVFun_range hleg hs hb hl (by dsimp [D, p, endpt]; nlinarith) (mod_mul_add_le (by omega) ht) (le_refl D)
  · intro t ht
    have hxt : i * p + t < D + 1 := by dsimp [D, p, endpt]; nlinarith
    have hx : i * p + t ≤ D := by omega
    have h3 := (hVFun_props hleg hb hl hx (mod_mul_add_le (by omega) ht) (Nat.zero_le D)).1
    have hc := colZ_eq_of_emod3 h3
    dsimp only [D, p] at hc ⊢
    dsimp [slice, liftB]; rw [dif_pos (by dsimp [endpt] at hxt ⊢; omega), hc]
    exact (hbnd ⟨i * p + t, hxt⟩).1
  · intro t ht
    have hxt : i * p + t < D + 1 := by dsimp [D, p, endpt]; nlinarith
    have hx : i * p + t ≤ D := by omega
    have h3 := (hVFun_props hleg hb hl hx (mod_mul_add_le (by omega) ht) (le_refl D)).1
    have hc := colZ_eq_of_emod3 h3
    dsimp only [D, p] at hc ⊢
    dsimp [slice, liftB]; rw [dif_pos (by dsimp [endpt] at hxt ⊢; omega), hc]
    exact (hbnd ⟨i * p + t, hxt⟩).2.1
  · intro t ht
    have hx : i * p + t ≤ D := by dsimp [D, p, endpt]; nlinarith
    have hxm := mod_mul_add_le (k := i) (b := b) (l := l) (by omega) ht
    dsimp only [D, p] at hx hxm ⊢
    have hv := hVFun_vert_diff hleg hx hxm (Nat.zero_le _) (le_refl _)
    omega
  · intro t ht
    have hxlt : i * p + t < D := by dsimp [D, p, endpt]; nlinarith
    have hm1 : (i * p + t) % p ≤ b := mod_mul_add_le (by omega) (by omega)
    have hm2 : (i * p + (t + 1)) % p ≤ b := mod_mul_add_le (by omega) (by omega)
    have hd := hVFun_horiz hleg (by omega) hxlt (Nat.zero_le D) (Or.inl ⟨hm1, hm2⟩)
    have hne := (hleg (i * p + t) (by omega) 0 (Nat.zero_le D) (Or.inl hm1)).1 hxlt (Or.inl hm2)
    have ha := stepC_abs hne
    dsimp only [D, p] at hd ha ⊢
    rw [show i * (b + l) + (t + 1) = i * (b + l) + t + 1 by omega]; omega
  · intro t ht
    have hxlt : i * p + t < D := by dsimp [D, p, endpt]; nlinarith
    have hm1 : (i * p + t) % p ≤ b := mod_mul_add_le (by omega) (by omega)
    have hm2 : (i * p + (t + 1)) % p ≤ b := mod_mul_add_le (by omega) (by omega)
    have hd := hVFun_horiz hleg (by omega) hxlt (le_refl D) (Or.inl ⟨hm1, hm2⟩)
    have hne := (hleg (i * p + t) (by omega) D (le_refl D) (Or.inl hm1)).1 hxlt (Or.inl hm2)
    have ha := stepC_abs hne
    dsimp only [D, p] at hd ha ⊢
    rw [show i * (b + l) + (t + 1) = i * (b + l) + t + 1 by omega]; omega

def mkStV (s b l : Nat) (f : Nat → Nat → Fin 3) (x : Nat) (mRow : Nat) :
    DPState s (endpt s b l) :=
  let D := endpt s b l
  let p := b + l
  { hL := fun j c => ⟨(hVFun D f 0 (j.val * p + c.val * b)).toNat % (10 * D + 6), Nat.mod_lt _ (by omega)⟩
    hC := fun j c => ⟨(hVFun D f x (j.val * p + c.val * b)).toNat % (10 * D + 6), Nat.mod_lt _ (by omega)⟩
    m := fun j => ⟨(mSum b l D f mRow j.val + D).toNat % (2 * D + 1), Nat.mod_lt _ (by omega)⟩ }

theorem mkStV_hL {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (x mRow : Nat) (j : Fin (s + 1)) (c : Fin 2) :
    (((mkStV s b l f x mRow).hL j c).val : Int) = hVFun (endpt s b l) f 0 (j.val * (b + l) + c.val * b) := by
  have hy : j.val * (b + l) + c.val * b ≤ endpt s b l := by have := j.isLt; have := c.isLt; dsimp [endpt]; nlinarith
  have hr := hVFun_range hleg hs hb hl (Nat.zero_le _) (by simp) hy
  simp only [mkStV]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem mkStV_hC {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {x : Nat} (hx : x ≤ endpt s b l) (hxm : x % (b + l) ≤ b) (mRow : Nat) (j : Fin (s + 1)) (c : Fin 2) :
    (((mkStV s b l f x mRow).hC j c).val : Int) = hVFun (endpt s b l) f x (j.val * (b + l) + c.val * b) := by
  have hy : j.val * (b + l) + c.val * b ≤ endpt s b l := by have := j.isLt; have := c.isLt; dsimp [endpt]; nlinarith
  have hr := hVFun_range hleg hs hb hl hx hxm hy
  simp only [mkStV]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem mkStV_m {s b l : Nat} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f) (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (x : Nat) {mRow : Nat} (hm : mRow ≤ s) (j : Fin (s + 1)) :
    (((mkStV s b l f x mRow).m j).val : Int) = mSum b l (endpt s b l) f mRow j.val + endpt s b l := by
  have hmb := mSum_bound hleg hs hb hl hm (Nat.le_of_lt_succ j.isLt)
  simp only [mkStV]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem init_of_mesh {s b l : Nat} (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f)
    (hbnd : ∀ j : Fin (endpt s b l + 1), B j (f j.val 0) = true ∧ T j (f j.val (endpt s b l)) = true ∧
      L j (f 0 j.val) = true ∧ R j (f (endpt s b l) j.val) = true) :
    InitOK s b l B T L (mkStV s b l f b 0) := by
  let D := endpt s b l; let p := b + l
  have hxb : b ≤ D := by dsimp [D, p, endpt]; nlinarith
  have hxmb : b % p ≤ b := by rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; have hm := mkStV_m hleg hs hb hl b (Nat.zero_le s) j
    have hm0 : mSum b l (endpt s b l) f 0 j.val = 0 := rfl
    rw [hm0] at hm; dsimp [D, endpt] at hm ⊢
    exact_mod_cast (by simpa using hm : (((mkStV s b l f b 0).m j).val : Int) = ((s * (b + l) + b : Nat) : Int))
  · exact vcolOK_of_hVFun hleg hb hl (Nat.zero_le D) (by simp) _ (mkStV_hL hleg hs hb hl b 0)
  · exact vcolOK_of_hVFun hleg hb hl hxb hxmb _ (mkStV_hC hleg hs hb hl hxb hxmb 0)
  · refine hboxOK_of_hVFun hleg hl (Nat.zero_le s) _ _ (fun j c => by simpa using mkStV_hL hleg hs hb hl b 0 j c)
      (fun j c => by simpa using mkStV_hC hleg hs hb hl hxb hxmb 0 j c)
  · intro j
    refine gapOK_of_int (fun t => hVFun D f 0 (j.val * p + b + t)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; exact hVFun_range hleg hs hb hl (Nat.zero_le D) (by simp) (by have := j.isLt; dsimp [D, p, endpt]; nlinarith)
    · rw [mkStV_hL hleg hs hb hl b 0 j.castSucc 1]; simp only [Fin.coe_castSucc, Fin.val_one, Nat.one_mul]; dsimp [D, p]
    · rw [mkStV_hL hleg hs hb hl b 0 j.succ 0]
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_mul, Nat.add_zero, Nat.add_one_mul]
      dsimp only [D, p]; congr 1; ring
    · intro t ht
      have hyt : j.val * p + b + t < D + 1 := by have := j.isLt; dsimp [D, p, endpt]; nlinarith
      have hy : j.val * p + b + t ≤ D := by omega
      have h3 := (hVFun_props hleg hb hl (Nat.zero_le D) (by simp) hy).1
      have hc := colZ_eq_of_emod3 h3
      dsimp only [D, p]
      dsimp only [D, p, endpt] at hyt
      dsimp [slice, liftB]; rw [dif_pos hyt, hc]
      exact (hbnd ⟨j.val * p + b + t, hyt⟩).2.2.1
    · intro t ht
      have hy : j.val * p + b + t < D := by have := j.isLt; dsimp [D, p, endpt]; nlinarith
      have ha := stepC_abs ((hleg 0 (Nat.zero_le D) _ (by omega) mesh_zero_x).2 hy mesh_zero_x)
      simp [hVFun, show j.val * p + b + (t + 1) = j.val * p + b + t + 1 by omega, ha]
  · simpa using mkBT_of_mesh hs hb hl hleg hbnd 0 (Nat.zero_le s) _ _ _ _
      (by simpa [Fin.val_zero] using mkStV_hL hleg hs hb hl b 0 0 0)
      (by simpa [Fin.val_one, D, p, endpt] using mkStV_hL hleg hs hb hl b 0 ⟨s, Nat.lt_succ_self s⟩ 1)
      (by simpa [Fin.val_zero] using mkStV_hC hleg hs hb hl hxb hxmb 0 0 0)
      (by simpa [Fin.val_one, D, p, endpt] using mkStV_hC hleg hs hb hl hxb hxmb 0 ⟨s, Nat.lt_succ_self s⟩ 1)

theorem stepA_of_mesh {s b l : Nat} (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f)
    (hbnd : ∀ j : Fin (endpt s b l + 1), B j (f j.val 0) = true ∧ T j (f j.val (endpt s b l)) = true ∧
      L j (f 0 j.val) = true ∧ R j (f (endpt s b l) j.val) = true)
    (i : Fin s) :
    StepAOK s b l B T i (mkStV s b l f (i.val * (b + l) + b) i.val)
      (mkStV s b l f ((i.val + 1) * (b + l)) (i.val + 1)) := by
  let D := endpt s b l; let p := b + l
  have hi := i.isLt
  have hx0 : i.val * p + b ≤ D := by dsimp [D, p, endpt]; nlinarith
  have hx1 : (i.val + 1) * p ≤ D := by dsimp [D, p, endpt]; nlinarith
  have hm0 : (i.val * p + b) % p ≤ b := mod_mul_add_le (by omega) (le_refl b)
  have hm1 : ((i.val + 1) * p) % p ≤ b := mod_mul_add_le (by omega) (Nat.zero_le b)
  have heq_m : mSum b l D f (i.val + 1) s - mSum b l D f i.val s = wCut b l D f i.val s := by simp [mSum]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have hm := mkStV_m hleg hs hb hl ((i.val + 1) * p) hi 0
    have hm0 := mSum_zero_j hleg hl (show i.val + 1 ≤ s by omega)
    simp only [Fin.val_zero] at hm
    rw [show (i.val).succ = i.val + 1 from rfl, hm0] at hm
    dsimp only [D, endpt] at hm ⊢
    exact_mod_cast (by simpa using hm : (((mkStV s b l f ((i.val + 1) * p) (i.val + 1)).m 0).val : Int) = ((s * (b + l) + b : Nat) : Int))
  · exact vcolOK_of_hVFun hleg hb hl hx1 hm1 _ (mkStV_hC hleg hs hb hl hx1 hm1 (i.val + 1))
  · intro j c
    have hj := j.isLt; have hc := c.isLt
    rw [mkStV_hC hleg hs hb hl hx1 hm1 (i.val + 1) j c, mkStV_hC hleg hs hb hl hx0 hm0 i.val j c,
      mkStV_m hleg hs hb hl ((i.val + 1) * p) hi j, mkStV_m hleg hs hb hl (i.val * p + b) (by omega) j]
    have hwc := wCut_spec hleg hb hl hi (Nat.le_of_lt_succ hj) (show c.val * b ≤ b by nlinarith)
    have hhh := (hHFun_props hleg hb hl (x0 := i.val * p + b) (y := j.val * p + c.val * b) (t := l)
      (by rw [show i.val * p + b + l = (i.val + 1) * p by dsimp [p]; ring]; exact hx1)
      hm0 (by dsimp [D, p, endpt]; nlinarith) (mod_mul_add_le (by omega) (by nlinarith))).2.2.1
    have hms : mSum b l D f (i.val + 1) j.val - mSum b l D f i.val j.val = wCut b l D f i.val j.val := by simp [mSum]
    dsimp [D, p] at hms hwc hhh ⊢
    omega
  · refine gapOK_of_int (fun t => hHFun D f (i.val * p + b) 0 t) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      exact hHFun_range hleg hs hb hl (Nat.le_trans (by dsimp [p]; rw [Nat.add_one_mul]; omega) hx1)
        hm0 (Nat.zero_le D) (by simp)
    · rw [mkStV_hC hleg hs hb hl hx0 hm0 i.val 0 0]; simp [Fin.val_zero, hHFun, D, p]
    · rw [mkStV_hC hleg hs hb hl hx1 hm1 (i.val + 1) 0 0, Fin.val_zero, Nat.zero_mul, Nat.add_zero]
      have heq := hHFun_eq_hVFun_of_le_b hleg (by omega) (x0 := i.val * p + b) (y := 0) (t := l)
        (by rw [show i.val * p + b + l = (i.val + 1) * p by dsimp [p]; ring]; exact hx1) (Nat.zero_le b) (Nat.zero_le D)
      rw [show i.val * p + b + l = (i.val + 1) * p by dsimp [p]; ring] at heq
      dsimp only [D, p] at heq ⊢
      simp only [Nat.add_zero, Fin.val_zero, Nat.zero_mul]
      exact heq.symm
    · intro t ht
      have hxt : i.val * p + b + t < D + 1 := by dsimp [D, p, endpt]; nlinarith
      have hx : i.val * p + b + t ≤ D := by omega
      have h3 := (hHFun_props hleg hb hl hx hm0 (Nat.zero_le D) (by simp)).1
      have hc := colZ_eq_of_emod3 h3
      dsimp only [D, p]
      dsimp only [D, p, endpt] at hxt
      dsimp [slice, liftB]; rw [dif_pos hxt, hc]
      exact (hbnd ⟨i.val * p + b + t, hxt⟩).1
    · intro t ht
      have hxt : i.val * p + b + t < D := by dsimp [D, p, endpt]; nlinarith
      have ha := stepC_abs ((hleg _ (by omega) 0 (Nat.zero_le D) mesh_zero_y).1 hxt mesh_zero_y)
      simp [hHFun, ha]
  · have hrT := hHFun_range hleg hs hb hl (x0 := i.val * p + b) (y := D) (t := l)
      (by rw [show i.val * p + b + l = (i.val + 1) * p by dsimp [p]; ring]; exact hx1)
      hm0 (le_refl D) (by dsimp [D, p, endpt]; exact mod_mul_add_le (by omega) (le_refl b))
    dsimp only [D, p, endpt] at hrT
    let cT1 : Fin (10 * D + 6) := ⟨(hHFun D f (i.val * p + b) D l).toNat, by dsimp [D, p, endpt]; omega⟩
    refine ⟨cT1, ?_, ?_⟩
    · rw [mkStV_hC hleg hs hb hl hx1 hm1 (i.val + 1) ⟨s, Nat.lt_succ_self s⟩ 1,
        mkStV_m hleg hs hb hl ((i.val + 1) * p) hi ⟨s, Nat.lt_succ_self s⟩,
        mkStV_m hleg hs hb hl (i.val * p + b) (by omega) ⟨s, Nat.lt_succ_self s⟩]
      have hwc := wCut_spec hleg hb hl hi (le_refl s) (le_refl b)
      simp only [Fin.val_mk, Fin.val_one, Nat.one_mul] at hwc ⊢
      dsimp [cT1, D, p, endpt] at hwc heq_m ⊢
      omega
    · refine gapOK_of_int (fun t => hHFun D f (i.val * p + b) D t) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        exact hHFun_range hleg hs hb hl (Nat.le_trans (by dsimp [p]; rw [Nat.add_one_mul]; omega) hx1)
          hm0 (le_refl D) (by dsimp [D, p, endpt]; exact mod_mul_add_le (by omega) (le_refl b))
      · rw [mkStV_hC hleg hs hb hl hx0 hm0 i.val ⟨s, Nat.lt_succ_self s⟩ 1]; simp [Fin.val_one, D, p, endpt, hHFun]
      · dsimp [cT1, D, p, endpt]; omega
      · intro t ht
        have hxt : i.val * p + b + t < D + 1 := by dsimp [D, p, endpt]; nlinarith
        have hx : i.val * p + b + t ≤ D := by omega
        have hDm : D % p ≤ b := by dsimp [D, p, endpt]; exact mod_mul_add_le (by omega) (le_refl b)
        have h3 := (hHFun_props hleg hb hl hx hm0 (le_refl D) hDm).1
        have hc := colZ_eq_of_emod3 h3
        dsimp only [D, p]
        dsimp only [D, p, endpt] at hxt
        dsimp [slice, liftB]; rw [dif_pos hxt, hc]
        exact (hbnd ⟨i.val * p + b + t, hxt⟩).2.1
      · intro t ht
        have hxt : i.val * p + b + t < D := by dsimp [D, p, endpt]; nlinarith
        have hDm : D % p ≤ b := by dsimp [D, p, endpt]; exact mod_mul_add_le (by omega) (le_refl b)
        have ha := stepC_abs ((hleg _ (by omega) D (le_refl D) (Or.inr hDm)).1 hxt (Or.inr hDm))
        simp [hHFun, ha]

theorem stepB_of_mesh {s b l : Nat} (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f)
    (hbnd : ∀ j : Fin (endpt s b l + 1), B j (f j.val 0) = true ∧ T j (f j.val (endpt s b l)) = true ∧
      L j (f 0 j.val) = true ∧ R j (f (endpt s b l) j.val) = true)
    (i : Fin s) :
    StepBOK s b l B T i (mkStV s b l f ((i.val + 1) * (b + l)) (i.val + 1))
      (mkStV s b l f ((i.val + 1) * (b + l) + b) (i.val + 1)) := by
  let D := endpt s b l; let p := b + l; have hi := i.isLt
  have hx1 : (i.val + 1) * p ≤ D := by dsimp [D, p, endpt]; nlinarith
  have hx2 : (i.val + 1) * p + b ≤ D := by dsimp [D, p, endpt]; nlinarith
  have hm1 : ((i.val + 1) * p) % p ≤ b := mod_mul_add_le (by omega) (Nat.zero_le b)
  have hm2 : ((i.val + 1) * p + b) % p ≤ b := mod_mul_add_le (by omega) (le_refl b)
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · exact vcolOK_of_hVFun hleg hb hl hx2 hm2 _ (mkStV_hC hleg hs hb hl hx2 hm2 (i.val + 1))
  · exact hboxOK_of_hVFun hleg hl hi _ _ (mkStV_hC hleg hs hb hl hx1 hm1 (i.val + 1))
      (mkStV_hC hleg hs hb hl hx2 hm2 (i.val + 1))
  · refine mkBT_of_mesh hs hb hl hleg hbnd (i.val + 1) hi _ _ _ _ ?_ ?_ ?_ ?_
    · rw [mkStV_hC hleg hs hb hl hx1 hm1 (i.val + 1) 0 0]; simp [Fin.val_zero, D, p]
    · rw [mkStV_hC hleg hs hb hl hx1 hm1 (i.val + 1) ⟨s, Nat.lt_succ_self s⟩ 1]; simp [Fin.val_one, D, p, endpt]
    · rw [mkStV_hC hleg hs hb hl hx2 hm2 (i.val + 1) 0 0]; simp [Fin.val_zero, D, p]
    · rw [mkStV_hC hleg hs hb hl hx2 hm2 (i.val + 1) ⟨s, Nat.lt_succ_self s⟩ 1]; simp [Fin.val_one, D, p, endpt]

theorem final_of_mesh {s b l : Nat} (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f)
    (hbnd : ∀ j : Fin (endpt s b l + 1), B j (f j.val 0) = true ∧ T j (f j.val (endpt s b l)) = true ∧
      L j (f 0 j.val) = true ∧ R j (f (endpt s b l) j.val) = true) :
    FinalOK s b l L R (mkStV s b l f (endpt s b l) s) := by
  let D := endpt s b l; let p := b + l
  have hmD : D % p ≤ b := by dsimp [D, p, endpt]; exact mod_mul_add_le (by omega) (le_refl b)
  refine ⟨?_, ?_⟩
  · intro j
    refine gapOK_of_int (fun t => hVFun D f D (j.val * p + b + t)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; exact hVFun_range hleg hs hb hl (le_refl D) hmD (by have := j.isLt; dsimp [D, p, endpt]; nlinarith)
    · rw [mkStV_hC hleg hs hb hl (le_refl D) hmD s j.castSucc 1]; simp only [Fin.coe_castSucc, Fin.val_one, Nat.one_mul, Nat.add_zero, D, p]
    · rw [mkStV_hC hleg hs hb hl (le_refl D) hmD s j.succ 0]
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_mul, Nat.add_zero, Nat.add_one_mul, D, p]
      congr 1; ring
    · intro t ht
      have hyt : j.val * p + b + t < D + 1 := by have := j.isLt; dsimp [D, p, endpt]; nlinarith
      have hy : j.val * p + b + t ≤ D := by omega
      have h3 := (hVFun_props hleg hb hl (le_refl D) hmD hy).1
      have hc := colZ_eq_of_emod3 h3
      dsimp only [D, p]
      dsimp only [D, p, endpt] at hyt
      dsimp [slice, liftB]; rw [dif_pos hyt, hc]
      exact (hbnd ⟨j.val * p + b + t, hyt⟩).2.2.2
    · intro t ht
      have hy : j.val * p + b + t < D := by have := j.isLt; dsimp [D, p, endpt]; nlinarith
      have ha := stepC_abs ((hleg D (le_refl D) _ (by omega) (Or.inl hmD)).2 hy (Or.inl hmD))
      simp [hVFun, show j.val * p + b + (t + 1) = j.val * p + b + t + 1 by omega, ha]
  · intro j
    have hj := j.isLt
    have hy0 : j.val * p ≤ D := by dsimp [D, p, endpt]; nlinarith
    have hyb : j.val * p + b ≤ D := by dsimp [D, p, endpt]; nlinarith
    have hr0 := hRowFun_range hleg hs hb hl (le_refl D) hy0 (mod_mul_add_le (k := j.val) (by omega) (Nat.zero_le b))
    have hrb := hRowFun_range hleg hs hb hl (le_refl D) hyb (mod_mul_add_le (k := j.val) (by omega) (le_refl b))
    dsimp only [D, p, endpt] at hr0 hrb
    let cR0 : Fin (10 * D + 6) := ⟨(hRowFun D f (j.val * p) D).toNat, by dsimp [D, p, endpt]; omega⟩
    let cR1 : Fin (10 * D + 6) := ⟨(hRowFun D f (j.val * p + b) D).toNat, by dsimp [D, p, endpt]; omega⟩
    refine ⟨cR0, cR1, ?_, ?_, ?_⟩
    · rw [mkStV_hC hleg hs hb hl (le_refl D) hmD s j 0, mkStV_m hleg hs hb hl D (le_refl s) j]
      have hms := mSum_spec hleg hb hl (le_refl s) (Nat.le_of_lt_succ hj) (le_refl b) (Nat.zero_le b)
      simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] at hms ⊢
      dsimp [cR0, D, p, endpt] at hms ⊢; omega
    · rw [mkStV_hC hleg hs hb hl (le_refl D) hmD s j 1, mkStV_m hleg hs hb hl D (le_refl s) j]
      have hms := mSum_spec hleg hb hl (le_refl s) (Nat.le_of_lt_succ hj) (le_refl b) (le_refl b)
      simp only [Fin.val_one, Nat.one_mul] at hms ⊢
      dsimp [cR1, D, p, endpt] at hms ⊢; omega
    · refine bandOK_of_int (fun t => hVFun D f 0 (j.val * p + t)) (fun t => hRowFun D f (j.val * p + t) D)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro t ht; exact hVFun_range hleg hs hb hl (Nat.zero_le D) (by simp) (by dsimp [D, p, endpt]; nlinarith)
      · intro t ht; exact hRowFun_range hleg hs hb hl (le_refl D) (by dsimp [D, p, endpt]; nlinarith) (mod_mul_add_le (k := j.val) (by omega) ht)
      · rw [mkStV_hL hleg hs hb hl D s j 0]; simp [Fin.val_zero, D, p]
      · rw [mkStV_hL hleg hs hb hl D s j 1]; simp [Fin.val_one, D, p]
      · dsimp [cR0, D, p, endpt]; omega
      · dsimp [cR1, D, p, endpt]; omega
      · intro t ht
        have hyt : j.val * p + t < D + 1 := by dsimp [D, p, endpt]; nlinarith
        have hy : j.val * p + t ≤ D := by omega
        have h3 := (hVFun_props hleg hb hl (Nat.zero_le D) (by simp) hy).1
        have hc := colZ_eq_of_emod3 h3
        dsimp only [D, p]
        dsimp only [D, p, endpt] at hyt
        dsimp [slice, liftB]; rw [dif_pos hyt, hc]
        exact (hbnd ⟨j.val * p + t, hyt⟩).2.2.1
      · intro t ht
        have hyt : j.val * p + t < D + 1 := by dsimp [D, p, endpt]; nlinarith
        have hy : j.val * p + t ≤ D := by omega
        have h3 := (hRowFun_props hleg hb hl (le_refl D) hy (mod_mul_add_le (k := j.val) (by omega) ht)).1
        have hc := colZ_eq_of_emod3 h3
        dsimp only [D, p]
        dsimp only [D, p, endpt] at hyt
        dsimp [slice, liftB]; rw [dif_pos hyt, hc]
        exact (hbnd ⟨j.val * p + t, hyt⟩).2.2.2
      · intro t ht
        have hd := (hRowFun_props hleg hb hl (le_refl D) (by dsimp [D, p, endpt]; nlinarith) (mod_mul_add_le (k := j.val) (by omega) ht)).2.2
        dsimp [D, p, endpt] at hd ⊢; omega
      · intro t ht
        have hy : j.val * p + t < D := by dsimp [D, p, endpt]; nlinarith
        have ha := stepC_abs ((hleg 0 (Nat.zero_le D) _ (by omega) mesh_zero_x).2 hy mesh_zero_x)
        simp [hVFun, show j.val * p + (t + 1) = j.val * p + t + 1 by omega, ha]
      · intro t ht
        have hy : j.val * p + t < D := by dsimp [D, p, endpt]; nlinarith
        have hyt1 : j.val * p + (t + 1) ≤ D := by omega
        have hm1 : (j.val * p + t) % p ≤ b := mod_mul_add_le (by omega) (by omega)
        have hm2 : (j.val * p + (t + 1)) % p ≤ b := mod_mul_add_le (by omega) (by omega)
        rw [show j.val * p + (t + 1) = j.val * p + t + 1 by omega] at hm2 hyt1 ⊢
        have step_row : ∀ x ≤ D, hRowFun D f (j.val * p + t + 1) x - hRowFun D f (j.val * p + t) x =
            stepC (f x (j.val * p + t)) (f x (j.val * p + t + 1)) := by
          intro x hx
          induction x with
          | zero => simp [hRowFun, hVFun]
          | succ k ih =>
            have ih' := ih (by omega)
            have h1 := (hleg k (by omega) _ (by omega) (Or.inr hm1)).1 (by omega) (Or.inr hm1)
            have h2 := (hleg (k + 1) hx _ (by omega) (Or.inr hm1)).2 hy (Or.inr hm2)
            have h3 := (hleg k (by omega) _ (by omega) (Or.inr hm1)).2 hy (Or.inr hm2)
            have h4 := (hleg k (by omega) _ hyt1 (Or.inr hm2)).1 (by omega) (Or.inr hm2)
            have h4c := stepC_four_cycle h1 h2 h3 h4
            dsimp [hRowFun]; omega
        have hsr := step_row D (le_refl D)
        have ha := stepC_abs ((hleg D (le_refl D) _ (by omega) (Or.inr hm1)).2 hy (Or.inr hm2))
        omega

theorem dp_of_mesh {s b l : Nat} (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool} {f : Nat → Nat → Fin 3}
    (hleg : Legal s b l (mesh b l) f)
    (hbnd : ∀ j : Fin (endpt s b l + 1), B j (f j.val 0) = true ∧ T j (f j.val (endpt s b l)) = true ∧
      L j (f 0 j.val) = true ∧ R j (f (endpt s b l) j.val) = true) :
    DPValid s b l B T L R := by
  let p := b + l; let D := endpt s b l
  let st : Fin (s + 1) → DPState s D := fun i => mkStV s b l f (i.val * p + b) i.val
  let mid : Fin s → DPState s D := fun i => mkStV s b l f ((i.val + 1) * p) (i.val + 1)
  refine ⟨st, mid, ?_, ?_, ?_⟩
  · simpa [st, p] using init_of_mesh hs hb hl hleg hbnd
  · intro i
    refine ⟨stepA_of_mesh hs hb hl hleg hbnd i, ?_⟩
    simpa [st, mid, Fin.val_succ, p] using stepB_of_mesh hs hb hl hleg hbnd i
  · simpa [st, D, p, endpt] using final_of_mesh hs hb hl hleg hbnd

theorem min_mod2 {a b r : Int} (ha : a % 2 = r) (hb : b % 2 = r) : (min a b) % 2 = r := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem min_lip {a b a' b' : Int} (ha : Int.natAbs (a' - a) ≤ 1) (hb : Int.natAbs (b' - b) ≤ 1) :
    Int.natAbs (min a' b' - min a b) ≤ 1 := by
  rcases min_choice a' b' with h1 | h1 <;> rcases min_choice a b with h2 | h2 <;> rw [h1, h2] <;> omega

theorem walk_lip_le {u : Nat → Int} {len : Nat}
    (hst : ∀ t < len, Int.natAbs (u (t + 1) - u t) = 1)
    {t1 t2 : Nat} (h1 : t1 ≤ len) (h2 : t2 ≤ len) :
    Int.natAbs (u t1 - u t2) ≤ Int.natAbs ((t1 : Int) - t2) := by
  have hle : ∀ a b, a ≤ b → b ≤ len → Int.natAbs (u b - u a) ≤ b - a := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have ih' := ih (by omega)
      have hs := hst k (by omega)
      omega
  by_cases h : t1 ≤ t2
  · have := hle t1 t2 h h2; omega
  · have := hle t2 t1 (by omega) h1; omega

theorem walk_parity {u : Nat → Int} {len : Nat}
    (hst : ∀ t < len, Int.natAbs (u (t + 1) - u t) = 1)
    {t : Nat} (ht : t ≤ len) :
    u t % 2 = (u 0 + t) % 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hs := hst k (by omega)
    push_cast; omega

theorem walk_ends_le {u : Nat → Int} {len : Nat}
    (hst : ∀ t < len, Int.natAbs (u (t + 1) - u t) = 1)
    {t : Nat} (ht : t ≤ len) :
    u t ≤ u 0 + t ∧ u t ≤ u len + (len - t) := by
  have h0 := walk_lip_le hst ht (Nat.zero_le len)
  have h1 := walk_lip_le hst ht (le_refl len)
  omega

structure DPWitness (s b l : Nat) (B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool) where
  st : Fin (s + 1) → DPState s (endpt s b l)
  mid : Fin s → DPState s (endpt s b l)
  init : InitOK s b l B T L (st 0)
  stepA : ∀ i : Fin s, StepAOK s b l B T i (st i.castSucc) (mid i)
  stepB : ∀ i : Fin s, StepBOK s b l B T i (mid i) (st i.succ)
  final : FinalOK s b l L R (st ⟨s, Nat.lt_succ_self s⟩)

def colL {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j c : Nat) : Int :=
  if h : i ≤ s ∧ j ≤ s ∧ c < 2 then
    if h0 : i = 0 then ((W.st 0).hL ⟨j, Nat.lt_succ_of_le h.2.1⟩ ⟨c, h.2.2⟩).val
    else ((W.mid ⟨i - 1, by omega⟩).hC ⟨j, Nat.lt_succ_of_le h.2.1⟩ ⟨c, h.2.2⟩).val
  else 0

def colR {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j c : Nat) : Int :=
  if h : i ≤ s ∧ j ≤ s ∧ c < 2 then
    ((W.st ⟨i, Nat.lt_succ_of_le h.1⟩).hC ⟨j, Nat.lt_succ_of_le h.2.1⟩ ⟨c, h.2.2⟩).val
  else 0

def mVal {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j : Nat) : Int :=
  if h : i ≤ s ∧ j ≤ s then
    ((W.st ⟨i, Nat.lt_succ_of_le h.1⟩).m ⟨j, Nat.lt_succ_of_le h.2⟩).val - (endpt s b l : Int)
  else 0

def wVal {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j : Nat) : Int :=
  mVal W (i + 1) j - mVal W i j

theorem colL_zero {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {j c : Nat} (hj : j ≤ s) (hc : c < 2) :
    colL W 0 j c = ((W.st 0).hL ⟨j, Nat.lt_succ_of_le hj⟩ ⟨c, hc⟩).val := by
  dsimp [colL]; rw [dif_pos ⟨Nat.zero_le s, hj, hc⟩]

theorem colL_succ {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {k j c : Nat} (hk : k < s) (hj : j ≤ s) (hc : c < 2) :
    colL W (k + 1) j c = ((W.mid ⟨k, hk⟩).hC ⟨j, Nat.lt_succ_of_le hj⟩ ⟨c, hc⟩).val := by
  dsimp [colL]; rw [dif_pos ⟨hk, hj, hc⟩]

theorem colR_eq {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    colR W i j c = ((W.st ⟨i, Nat.lt_succ_of_le hi⟩).hC ⟨j, Nat.lt_succ_of_le hj⟩ ⟨c, hc⟩).val := by
  dsimp [colR]; rw [dif_pos ⟨hi, hj, hc⟩]

theorem mVal_eq {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j ≤ s) :
    mVal W i j = ((W.st ⟨i, Nat.lt_succ_of_le hi⟩).m ⟨j, Nat.lt_succ_of_le hj⟩).val - (endpt s b l : Int) := by
  dsimp [mVal]; rw [dif_pos ⟨hi, hj⟩]

theorem mVal_zero_i {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {j : Nat} (hj : j ≤ s) : mVal W 0 j = 0 := by
  rw [mVal_eq W (Nat.zero_le s) hj]
  have hm : ((W.st 0).m ⟨j, Nat.lt_succ_of_le hj⟩).val = endpt s b l := W.init.1 ⟨j, Nat.lt_succ_of_le hj⟩
  have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le s)⟩ : Fin (s + 1)) = 0 := rfl
  rw [h0, hm]; ring

theorem mVal_succ {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i < s) (hj : j ≤ s) :
    mVal W (i + 1) j = ((W.mid ⟨i, hi⟩).m ⟨j, Nat.lt_succ_of_le hj⟩).val - (endpt s b l : Int) := by
  rw [mVal_eq W hi hj]
  have hm := (W.stepB ⟨i, hi⟩).2.1
  have heq : (⟨i + 1, Nat.lt_succ_of_le hi⟩ : Fin (s + 1)) = (⟨i, hi⟩ : Fin s).succ := rfl
  rw [heq, hm]

theorem wVal_zero_j {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i : Nat} (hi : i < s) : wVal W i 0 = 0 := by
  have hm_zero : ∀ k ≤ s, mVal W k 0 = 0 := by
    intro k hk
    cases k with
    | zero => exact mVal_zero_i W (Nat.zero_le s)
    | succ r =>
      rw [mVal_succ W hk (Nat.zero_le s)]
      have hm := (W.stepA ⟨r, hk⟩).2.1
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le s)⟩ : Fin (s + 1)) = 0 := rfl
      rw [h0, hm]; dsimp [endpt]; ring
  dsimp [wVal]; rw [hm_zero (i + 1) hi, hm_zero i (Nat.le_of_lt hi)]; ring

theorem colL_parity {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    colL W i j c % 2 = ((i * (b + l) + j * (b + l) + c * b : Nat) : Int) % 2 := by
  cases i with
  | zero =>
    rw [colL_zero W hj hc]
    have hp := W.init.2.1.1 ⟨j, Nat.lt_succ_of_le hj⟩ ⟨c, hc⟩
    simp only [Nat.zero_mul, Nat.zero_add] at hp ⊢
    omega
  | succ k =>
    rw [colL_succ W hi hj hc]
    have hp := (W.stepA ⟨k, hi⟩).2.2.1.1 ⟨j, Nat.lt_succ_of_le hj⟩ ⟨c, hc⟩
    simp only [Fin.val_mk] at hp
    omega

theorem colR_parity {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    colR W i j c % 2 = ((i * (b + l) + b + j * (b + l) + c * b : Nat) : Int) % 2 := by
  rw [colR_eq W hi hj hc]
  cases i with
  | zero =>
    have hp := W.init.2.2.1.1 ⟨j, Nat.lt_succ_of_le hj⟩ ⟨c, hc⟩
    have h0 : (⟨0, Nat.lt_succ_of_le hi⟩ : Fin (s + 1)) = 0 := rfl
    rw [h0]; simp only [Nat.zero_mul, Nat.zero_add, Fin.val_mk] at hp ⊢; omega
  | succ k =>
    have hp := (W.stepB ⟨k, hi⟩).2.2.1.1 ⟨j, Nat.lt_succ_of_le hj⟩ ⟨c, hc⟩
    have heq : (⟨k + 1, Nat.lt_succ_of_le hi⟩ : Fin (s + 1)) = (⟨k, hi⟩ : Fin s).succ := rfl
    rw [heq]; simp only [Fin.val_mk] at hp; omega

theorem st_hL_const {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i : Nat} (hi : i ≤ s) :
    (W.st ⟨i, Nat.lt_succ_of_le hi⟩).hL = (W.st 0).hL := by
  induction i with
  | zero => rfl
  | succ k ih =>
    have heq : (⟨k + 1, Nat.lt_succ_of_le hi⟩ : Fin (s + 1)) = (⟨k, hi⟩ : Fin s).succ := rfl
    rw [heq, (W.stepB ⟨k, hi⟩).1, (W.stepA ⟨k, hi⟩).1]
    exact ih (by omega)

theorem hbox_diff {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    Int.natAbs (colR W i j c - colL W i j c) ≤ b := by
  rw [colR_eq W hi hj hc]
  cases i with
  | zero =>
    rw [colL_zero W hj hc]
    exact W.init.2.2.2.1 ⟨j, Nat.lt_succ_of_le hj⟩ ⟨c, hc⟩
  | succ k =>
    rw [colL_succ W hi hj hc]
    have heq : (⟨k + 1, Nat.lt_succ_of_le hi⟩ : Fin (s + 1)) = (⟨k, hi⟩ : Fin s).succ := rfl
    rw [heq]
    exact (W.stepB ⟨k, hi⟩).2.2.2.1 ⟨j, Nat.lt_succ_of_le hj⟩ ⟨c, hc⟩

theorem vcol_box {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j ≤ s) :
    Int.natAbs (colL W i j 1 - colL W i j 0) ≤ b ∧
    Int.natAbs (colR W i j 1 - colR W i j 0) ≤ b := by
  rw [colR_eq W hi hj (by omega), colR_eq W hi hj (by omega)]
  cases i with
  | zero =>
    rw [colL_zero W hj (by omega), colL_zero W hj (by omega)]
    exact ⟨W.init.2.1.2.1 ⟨j, Nat.lt_succ_of_le hj⟩, W.init.2.2.1.2.1 ⟨j, Nat.lt_succ_of_le hj⟩⟩
  | succ k =>
    rw [colL_succ W hi hj (by omega), colL_succ W hi hj (by omega)]
    have heq : (⟨k + 1, Nat.lt_succ_of_le hi⟩ : Fin (s + 1)) = (⟨k, hi⟩ : Fin s).succ := rfl
    rw [heq]
    exact ⟨(W.stepA ⟨k, hi⟩).2.2.1.2.1 ⟨j, Nat.lt_succ_of_le hj⟩,
      (W.stepB ⟨k, hi⟩).2.2.1.2.1 ⟨j, Nat.lt_succ_of_le hj⟩⟩

theorem vcol_gap {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j < s) :
    Int.natAbs (colL W i (j + 1) 0 - colL W i j 1) ≤ l ∧
    Int.natAbs (colR W i (j + 1) 0 - colR W i j 1) ≤ l := by
  rw [colR_eq W hi hj (by omega), colR_eq W hi (by omega) (by omega)]
  have heqj : (⟨j + 1, Nat.lt_succ_of_le hj⟩ : Fin (s + 1)) = (⟨j, hj⟩ : Fin s).succ := rfl
  cases i with
  | zero =>
    rw [colL_zero W hj (by omega), colL_zero W (by omega) (by omega), heqj]
    exact ⟨W.init.2.1.2.2 ⟨j, hj⟩, W.init.2.2.1.2.2 ⟨j, hj⟩⟩
  | succ k =>
    rw [colL_succ W hi hj (by omega), colL_succ W hi (by omega) (by omega), heqj]
    have heqi : (⟨k + 1, Nat.lt_succ_of_le hi⟩ : Fin (s + 1)) = (⟨k, hi⟩ : Fin s).succ := rfl
    rw [heqi]
    exact ⟨(W.stepA ⟨k, hi⟩).2.2.1.2.2 ⟨j, hj⟩,
      (W.stepB ⟨k, hi⟩).2.2.1.2.2 ⟨j, hj⟩⟩

theorem hgap_diff {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i < s) (hj : j ≤ s) (hc : c < 2) :
    Int.natAbs ((colL W (i + 1) j c - 6 * wVal W i j) - colR W i j c) ≤ l := by
  rw [colL_succ W hi hj hc, colR_eq W (Nat.le_of_lt hi) hj hc]
  dsimp [wVal]
  rw [mVal_succ W hi hj, mVal_eq W (Nat.le_of_lt hi) hj]
  have hst := (W.stepA ⟨i, hi⟩).2.2.2.1 ⟨j, Nat.lt_succ_of_le hj⟩ ⟨c, hc⟩
  simpa using hst

structure GapWitness (len : Nat) (allow : Nat → Fin 3 → Bool) (a b : Int) where
  g : Nat → Int
  g0 : g 0 = a
  glen : g len = b
  hal : ∀ t ≤ len, allow t (colZ (g t)) = true
  hst : ∀ t < len, Int.natAbs (g (t + 1) - g t) = 1

noncomputable def gapWitness_of_ok {M len : Nat} {allow : Nat → Fin 3 → Bool} {a b : Fin M}
    (h : GapOK M len allow a b) : GapWitness len allow a.val b.val :=
  let w := h.choose
  have hw := h.choose_spec
  { g := fun t => (w t).val
    g0 := congrArg (fun x : Fin M => (x.val : Int)) hw.1
    glen := congrArg (fun x : Fin M => (x.val : Int)) hw.2.1
    hal := fun t ht => by
      have hc : colZ ((w t).val : Int) = cMod (w t).val := by
        rw [colZ_eq_cMod (Int.natCast_nonneg _)]; rfl
      rw [hc]; exact hw.2.2.1 t ht
    hst := hw.2.2.2 }

structure BandWitness (b len : Nat) (allow0 allow1 : Nat → Fin 3 → Bool) (a0 b0 a1 b1 : Int) where
  u : Nat → Int
  v : Nat → Int
  u0 : u 0 = a0
  ub : u b = a1
  v0 : v 0 = b0
  vb : v b = b1
  hal0 : ∀ t ≤ b, allow0 t (colZ (u t)) = true
  hal1 : ∀ t ≤ b, allow1 t (colZ (v t)) = true
  hdist : ∀ t ≤ b, Int.natAbs (u t - v t) ≤ len
  hst0 : ∀ t < b, Int.natAbs (u (t + 1) - u t) = 1
  hst1 : ∀ t < b, Int.natAbs (v (t + 1) - v t) = 1

noncomputable def bandWitness_of_ok {M b len : Nat} {allow0 allow1 : Nat → Fin 3 → Bool}
    {a0 b0 a1 b1 : Fin M} (h : BandOK M b len allow0 allow1 a0 b0 a1 b1) :
    BandWitness b len allow0 allow1 a0.val b0.val a1.val b1.val :=
  let uv := h.choose
  have huv := h.choose_spec
  let v := huv.choose
  have hv := huv.choose_spec
  { u := fun t => (uv t).val
    v := fun t => (v t).val
    u0 := congrArg (fun x : Fin M => (x.val : Int)) hv.1
    ub := congrArg (fun x : Fin M => (x.val : Int)) hv.2.1
    v0 := congrArg (fun x : Fin M => (x.val : Int)) hv.2.2.1
    vb := congrArg (fun x : Fin M => (x.val : Int)) hv.2.2.2.1
    hal0 := fun t ht => by
      have hc : colZ ((uv t).val : Int) = cMod (uv t).val := by
        rw [colZ_eq_cMod (Int.natCast_nonneg _)]; rfl
      rw [hc]; exact (hv.2.2.2.2.1 t ht).1
    hal1 := fun t ht => by
      have hc : colZ ((v t).val : Int) = cMod (v t).val := by
        rw [colZ_eq_cMod (Int.natCast_nonneg _)]; rfl
      rw [hc]; exact (hv.2.2.2.2.1 t ht).2.1
    hdist := fun t ht => (hv.2.2.2.2.1 t ht).2.2
    hst0 := fun t ht => (hv.2.2.2.2.2 t ht).1
    hst1 := fun t ht => (hv.2.2.2.2.2 t ht).2 }

noncomputable def btBand {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i : Nat) (hi : i ≤ s) :
    BandWitness b (endpt s b l) (slice (liftB B) (i * (b + l))) (slice (liftB T) (i * (b + l)))
      (colL W i 0 0) (colL W i s 1) (colR W i 0 0) (colR W i s 1) :=
  if h0 : i = 0 then
    have hbw := bandWitness_of_ok W.init.2.2.2.2.2
    { u := hbw.u, v := hbw.v
      u0 := hbw.u0.trans (by subst h0; rw [colL_zero W (Nat.zero_le s) (by omega)]; rfl)
      ub := hbw.ub.trans (by subst h0; rw [colR_eq W (Nat.zero_le s) (Nat.zero_le s) (by omega)]; rfl)
      v0 := hbw.v0.trans (by subst h0; rw [colL_zero W (le_refl s) (by omega)]; rfl)
      vb := hbw.vb.trans (by subst h0; rw [colR_eq W (Nat.zero_le s) (le_refl s) (by omega)]; rfl)
      hal0 := fun t ht => by subst h0; simpa using hbw.hal0 t ht
      hal1 := fun t ht => by subst h0; simpa using hbw.hal1 t ht
      hdist := hbw.hdist, hst0 := hbw.hst0, hst1 := hbw.hst1 }
  else
    let k := i - 1
    have hk : k < s := by omega
    have hbw := bandWitness_of_ok (W.stepB ⟨k, hk⟩).2.2.2.2
    have his : i = k + 1 := by omega
    { u := hbw.u, v := hbw.v
      u0 := hbw.u0.trans (by rw [his, colL_succ W hk (Nat.zero_le s) (by omega)]; rfl)
      ub := hbw.ub.trans (by
        rw [colR_eq W hi (Nat.zero_le s) (by omega)]
        have heq : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (s + 1)) = (⟨k, hk⟩ : Fin s).succ := Fin.ext his
        rw [heq]; rfl)
      v0 := hbw.v0.trans (by rw [his, colL_succ W hk (le_refl s) (by omega)]; rfl)
      vb := hbw.vb.trans (by
        rw [colR_eq W hi (le_refl s) (by omega)]
        have heq : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (s + 1)) = (⟨k, hk⟩ : Fin s).succ := Fin.ext his
        rw [heq]; rfl)
      hal0 := fun t ht => by rw [his]; exact hbw.hal0 t ht
      hal1 := fun t ht => by rw [his]; exact hbw.hal1 t ht
      hdist := hbw.hdist, hst0 := hbw.hst0, hst1 := hbw.hst1 }

noncomputable def lrBand {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (j : Nat) (hj : j ≤ s) :
    BandWitness b (endpt s b l) (slice (liftB L) (j * (b + l))) (slice (liftB R) (j * (b + l)))
      (colL W 0 j 0) (colR W s j 0 - 6 * mVal W s j) (colL W 0 j 1) (colR W s j 1 - 6 * mVal W s j) :=
  have hspec := (W.final.2 ⟨j, Nat.lt_succ_of_le hj⟩).choose_spec
  have hspec1 := hspec.choose_spec
  have hbw := bandWitness_of_ok hspec1.2.2
  { u := hbw.u, v := hbw.v
    u0 := hbw.u0.trans (by rw [colL_zero W hj (by omega), ← st_hL_const W (le_refl s)]; rfl)
    ub := hbw.ub.trans (by rw [colL_zero W hj (by omega), ← st_hL_const W (le_refl s)]; rfl)
    v0 := hbw.v0.trans (by
      have h0 := hspec1.1
      rw [colR_eq W (le_refl s) hj (by omega), mVal_eq W (le_refl s) hj]
      exact h0)
    vb := hbw.vb.trans (by
      have h1 := hspec1.2.1
      rw [colR_eq W (le_refl s) hj (by omega), mVal_eq W (le_refl s) hj]
      exact h1)
    hal0 := hbw.hal0, hal1 := hbw.hal1, hdist := hbw.hdist, hst0 := hbw.hst0, hst1 := hbw.hst1 }

noncomputable def bGapW {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i : Nat) (hi : i < s) :
    GapWitness l (slice (liftB B) (i * (b + l) + b)) (colR W i 0 0) (colL W (i + 1) 0 0) :=
  have hgw := gapWitness_of_ok (W.stepA ⟨i, hi⟩).2.2.2.2.1
  { g := hgw.g
    g0 := hgw.g0.trans (by rw [colR_eq W (Nat.le_of_lt hi) (Nat.zero_le s) (by omega)]; rfl)
    glen := hgw.glen.trans (by rw [colL_succ W hi (Nat.zero_le s) (by omega)]; rfl)
    hal := hgw.hal, hst := hgw.hst }

noncomputable def tGapW {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i : Nat) (hi : i < s) :
    GapWitness l (slice (liftB T) (i * (b + l) + b)) (colR W i s 1) (colL W (i + 1) s 1 - 6 * wVal W i s) :=
  have hsp := (W.stepA ⟨i, hi⟩).2.2.2.2.2.choose_spec
  have hgw := gapWitness_of_ok hsp.2
  { g := hgw.g
    g0 := hgw.g0.trans (by rw [colR_eq W (Nat.le_of_lt hi) (le_refl s) (by omega)]; rfl)
    glen := hgw.glen.trans (by
      have h1 := hsp.1
      rw [colL_succ W hi (le_refl s) (by omega)]
      dsimp [wVal]
      rw [mVal_succ W hi (le_refl s), mVal_eq W (Nat.le_of_lt hi) (le_refl s)]
      simpa using h1)
    hal := hgw.hal, hst := hgw.hst }

noncomputable def lGapW {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (j : Nat) (hj : j < s) :
    GapWitness l (slice (liftB L) (j * (b + l) + b)) (colL W 0 j 1) (colL W 0 (j + 1) 0) :=
  have hgw := gapWitness_of_ok (W.init.2.2.2.2.1 ⟨j, hj⟩)
  { g := hgw.g
    g0 := hgw.g0.trans (by rw [colL_zero W (Nat.le_of_lt hj) (by omega)]; rfl)
    glen := hgw.glen.trans (by rw [colL_zero W hj (by omega)]; rfl)
    hal := hgw.hal, hst := hgw.hst }

noncomputable def rGapW {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (j : Nat) (hj : j < s) :
    GapWitness l (slice (liftB R) (j * (b + l) + b)) (colR W s j 1) (colR W s (j + 1) 0) :=
  have hgw := gapWitness_of_ok (W.final.1 ⟨j, hj⟩)
  { g := hgw.g
    g0 := hgw.g0.trans (by rw [colR_eq W (le_refl s) (Nat.le_of_lt hj) (by omega)]; rfl)
    glen := hgw.glen.trans (by rw [colR_eq W (le_refl s) hj (by omega)]; rfl)
    hal := hgw.hal, hst := hgw.hst }

theorem colL_row_L {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    Int.natAbs ((colL W i j c - 6 * mVal W i j) - (lrBand W j hj).u (c * b)) ≤ i * (b + l) := by
  induction i with
  | zero =>
    rw [mVal_zero_i W hj]
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · rw [Nat.zero_mul, (lrBand W j hj).u0]; simp
    · rw [Nat.one_mul, (lrBand W j hj).ub]; simp
  | succ k ih =>
    have ihk := ih (by omega)
    have hbx := hbox_diff W (i := k) (by omega) hj hc
    have hgp := hgap_diff W (i := k) (by omega) hj hc
    dsimp [wVal] at hgp
    have hid : (colL W (k + 1) j c - 6 * mVal W (k + 1) j) - (lrBand W j hj).u (c * b) =
        ((colL W (k + 1) j c - 6 * (mVal W (k + 1) j - mVal W k j)) - colR W k j c) +
        (colR W k j c - colL W k j c) +
        ((colL W k j c - 6 * mVal W k j) - (lrBand W j hj).u (c * b)) := by ring
    rw [hid, Nat.add_one_mul]
    omega

theorem colR_row_L {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    Int.natAbs ((colR W i j c - 6 * mVal W i j) - (lrBand W j hj).u (c * b)) ≤ i * (b + l) + b := by
  have h1 := colL_row_L W hi hj hc
  have h2 := hbox_diff W hi hj hc
  omega

theorem colR_row_R {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    Int.natAbs ((colR W i j c - 6 * mVal W i j) - (lrBand W j hj).v (c * b)) ≤ (s - i) * (b + l) := by
  have aux : ∀ d k, k + d = s →
      Int.natAbs ((colR W k j c - 6 * mVal W k j) - (lrBand W j hj).v (c * b)) ≤ d * (b + l) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      obtain rfl : k = s := by omega
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · rw [Nat.zero_mul, (lrBand W j hj).v0]; simp
      · rw [Nat.one_mul, (lrBand W j hj).vb]; simp
    | succ r ih =>
      intro k hk
      have ihk := ih (k + 1) (by omega)
      have hgp := hgap_diff W (show k < s by omega) hj hc
      have hbx := hbox_diff W (show k + 1 ≤ s by omega) hj hc
      dsimp [wVal] at hgp
      rw [Nat.add_one_mul]
      omega
  exact aux (s - i) i (by omega)

theorem colL_row_R {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    Int.natAbs ((colL W i j c - 6 * mVal W i j) - (lrBand W j hj).v (c * b)) ≤ (s - i) * (b + l) + b := by
  have h1 := colR_row_R W hi hj hc
  have h2 := hbox_diff W hi hj hc
  omega

theorem colL_col_B {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    Int.natAbs (colL W i j c - (btBand W i hi).u 0) ≤ j * (b + l) + c * b := by
  induction j generalizing c with
  | zero =>
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · rw [(btBand W i hi).u0]; simp
    · have hvb := (vcol_box W hi hj).1
      rw [(btBand W i hi).u0]; simpa using hvb
  | succ k ih =>
    have ihk := ih (by omega) (c := 1) (by omega)
    have hvg := (vcol_gap W hi hj).1
    have hvb := (vcol_box W hi (by omega : k + 1 ≤ s)).1
    rw [Nat.add_one_mul]
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> omega

theorem colR_col_B {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    Int.natAbs (colR W i j c - (btBand W i hi).u b) ≤ j * (b + l) + c * b := by
  induction j generalizing c with
  | zero =>
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · rw [(btBand W i hi).ub]; simp
    · have hvb := (vcol_box W hi hj).2
      rw [(btBand W i hi).ub]; simpa using hvb
  | succ k ih =>
    have ihk := ih (by omega) (c := 1) (by omega)
    have hvg := (vcol_gap W hi hj).2
    have hvb := (vcol_box W hi (by omega : k + 1 ≤ s)).2
    rw [Nat.add_one_mul]
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> omega

theorem colL_col_T {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    Int.natAbs ((btBand W i hi).v 0 - colL W i j c) ≤ endpt s b l - (j * (b + l) + c * b) := by
  have aux : ∀ d k, k + d = s → ∀ c', c' < 2 →
      Int.natAbs ((btBand W i hi).v 0 - colL W i k c') ≤ d * (b + l) + (1 - c') * b := by
    intro d
    induction d with
    | zero =>
      intro k hk c' hc'
      have hks : k = s := by omega
      rw [hks]
      rcases (by omega : c' = 0 ∨ c' = 1) with rfl | rfl
      · have hvb := (vcol_box W hi (le_refl s)).1
        rw [(btBand W i hi).v0]; simpa using hvb
      · rw [(btBand W i hi).v0]; simp
    | succ r ih =>
      intro k hk c' hc'
      have ih0 := ih (k + 1) (by omega) 0 (by omega)
      have hvg := (vcol_gap W hi (show k < s by omega)).1
      have hvb := (vcol_box W hi (show k ≤ s by omega)).1
      rw [Nat.add_one_mul]
      rcases (by omega : c' = 0 ∨ c' = 1) with rfl | rfl <;> omega
  have ha := aux (s - j) j (by omega) c hc
  have hle : (s - j) * (b + l) + (1 - c) * b = endpt s b l - (j * (b + l) + c * b) := by
    dsimp [endpt]
    have hjd : s = j + (s - j) := by omega
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · rw [hjd, Nat.add_mul]; simp; omega
    · rw [hjd, Nat.add_mul]; simp; omega
  rw [← hle]; exact ha

theorem colR_col_T {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j c : Nat} (hi : i ≤ s) (hj : j ≤ s) (hc : c < 2) :
    Int.natAbs ((btBand W i hi).v b - colR W i j c) ≤ endpt s b l - (j * (b + l) + c * b) := by
  have aux : ∀ d k, k + d = s → ∀ c', c' < 2 →
      Int.natAbs ((btBand W i hi).v b - colR W i k c') ≤ d * (b + l) + (1 - c') * b := by
    intro d
    induction d with
    | zero =>
      intro k hk c' hc'
      have hks : k = s := by omega
      rw [hks]
      rcases (by omega : c' = 0 ∨ c' = 1) with rfl | rfl
      · have hvb := (vcol_box W hi (le_refl s)).2
        rw [(btBand W i hi).vb]; simpa using hvb
      · rw [(btBand W i hi).vb]; simp
    | succ r ih =>
      intro k hk c' hc'
      have ih0 := ih (k + 1) (by omega) 0 (by omega)
      have hvg := (vcol_gap W hi (show k < s by omega)).2
      have hvb := (vcol_box W hi (show k ≤ s by omega)).2
      rw [Nat.add_one_mul]
      rcases (by omega : c' = 0 ∨ c' = 1) with rfl | rfl <;> omega
  have ha := aux (s - j) j (by omega) c hc
  have hle : (s - j) * (b + l) + (1 - c) * b = endpt s b l - (j * (b + l) + c * b) := by
    dsimp [endpt]
    have hjd : s = j + (s - j) := by omega
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · rw [hjd, Nat.add_mul]; simp; omega
    · rw [hjd, Nat.add_mul]; simp; omega
  rw [← hle]; exact ha

theorem colZ_add_6 (z k : Int) : colZ (z + 6 * k) = colZ z := by
  ext; dsimp [colZ]; omega

noncomputable def psiC {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j u v : Nat) : Int :=
  min (min (colL W i j 0 + u + v) (colR W i j 0 + ((b : Int) - u) + v))
      (min (colL W i j 1 + u + ((b : Int) - v)) (colR W i j 1 + ((b : Int) - u) + ((b : Int) - v)))

noncomputable def psiH {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j w v : Nat) : Int :=
  min (min (colR W i j 0 + w + v) (colL W (i + 1) j 0 - 6 * wVal W i j + ((l : Int) - w) + v))
      (min (colR W i j 1 + w + ((b : Int) - v)) (colL W (i + 1) j 1 - 6 * wVal W i j + ((l : Int) - w) + ((b : Int) - v)))

noncomputable def psiV {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j u w : Nat) : Int :=
  min (min (colL W i j 1 + u + w) (colR W i j 1 + ((b : Int) - u) + w))
      (min (colL W i (j + 1) 0 + u + ((l : Int) - w)) (colR W i (j + 1) 0 + ((b : Int) - u) + ((l : Int) - w)))

noncomputable def rowWave {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j : Nat) (hj : j ≤ s) (v x : Nat) : Int :=
  min ((lrBand W j hj).u v + 6 * mVal W i j + x)
      ((lrBand W j hj).v v + 6 * mVal W i j + ((endpt s b l : Int) - x))

noncomputable def colWave {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j : Nat) (hi : i ≤ s) (u y : Nat) : Int :=
  min ((btBand W i hi).u u + y)
      ((btBand W i hi).v u + ((endpt s b l : Int) - y))

noncomputable def phiC {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j : Nat) (hi : i ≤ s) (hj : j ≤ s) (u v : Nat) : Int :=
  min (psiC W i j u v) (min (rowWave W i j hj v (i * (b + l) + u)) (colWave W i j hi u (j * (b + l) + v)))

noncomputable def phiH {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j : Nat) (hi : i < s) (hj : j ≤ s) (w v : Nat) : Int :=
  let base := min (psiH W i j w v) (rowWave W i j hj v (i * (b + l) + b + w))
  if h0 : j = 0 then min base ((bGapW W i hi).g w + v)
  else if hsj : j = s then min base ((tGapW W i hi).g w + ((b : Int) - v))
  else base

noncomputable def phiV {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j : Nat) (hi : i ≤ s) (hj : j < s) (u w : Nat) : Int :=
  let base := min (psiV W i j u w) (colWave W i j hi u (j * (b + l) + b + w))
  if h0 : i = 0 then min base ((lGapW W j hj).g w + u)
  else if hsi : i = s then min base ((rGapW W j hj).g w + ((b : Int) - u))
  else base

theorem psiC_mod2 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j ≤ s) (u v : Nat) :
    psiC W i j u v % 2 = (((i * (b + l) + u) + (j * (b + l) + v) : Nat) : Int) % 2 := by
  have hL0 := colL_parity W hi hj (by omega : 0 < 2)
  have hL1 := colL_parity W hi hj (by omega : 1 < 2)
  have hR0 := colR_parity W hi hj (by omega : 0 < 2)
  have hR1 := colR_parity W hi hj (by omega : 1 < 2)
  dsimp [psiC]
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hL0 hL1 hR0 hR1 ⊢
  push_cast at hL0 hL1 hR0 hR1 ⊢
  refine min_mod2 (min_mod2 ?_ ?_) (min_mod2 ?_ ?_) <;> omega

theorem psiH_mod2 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i < s) (hj : j ≤ s) (w v : Nat) :
    psiH W i j w v % 2 = (((i * (b + l) + b + w) + (j * (b + l) + v) : Nat) : Int) % 2 := by
  have hR0 := colR_parity W (Nat.le_of_lt hi) hj (by omega : 0 < 2)
  have hR1 := colR_parity W (Nat.le_of_lt hi) hj (by omega : 1 < 2)
  have hL0 := colL_parity W (show i + 1 ≤ s by omega) hj (by omega : 0 < 2)
  have hL1 := colL_parity W (show i + 1 ≤ s by omega) hj (by omega : 1 < 2)
  dsimp [psiH]
  simp only [Nat.add_one_mul, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hR0 hR1 hL0 hL1 ⊢
  push_cast at hR0 hR1 hL0 hL1 ⊢
  refine min_mod2 (min_mod2 ?_ ?_) (min_mod2 ?_ ?_) <;> omega

theorem psiV_mod2 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j < s) (u w : Nat) :
    psiV W i j u w % 2 = (((i * (b + l) + u) + (j * (b + l) + b + w) : Nat) : Int) % 2 := by
  have hL1 := colL_parity W hi (Nat.le_of_lt hj) (by omega : 1 < 2)
  have hR1 := colR_parity W hi (Nat.le_of_lt hj) (by omega : 1 < 2)
  have hL0 := colL_parity W hi (show j + 1 ≤ s by omega) (by omega : 0 < 2)
  have hR0 := colR_parity W hi (show j + 1 ≤ s by omega) (by omega : 0 < 2)
  dsimp [psiV]
  simp only [Nat.add_one_mul, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hL1 hR1 hL0 hR0 ⊢
  push_cast at hL1 hR1 hL0 hR0 ⊢
  refine min_mod2 (min_mod2 ?_ ?_) (min_mod2 ?_ ?_) <;> omega

theorem rowWave_mod2 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j : Nat) (hj : j ≤ s) {v : Nat} (hv : v ≤ b) (x : Nat) :
    rowWave W i j hj v x % 2 = ((x + (j * (b + l) + v) : Nat) : Int) % 2 := by
  have hu := walk_parity (lrBand W j hj).hst0 hv
  have hv' := walk_parity (lrBand W j hj).hst1 hv
  have hu0 := (lrBand W j hj).u0
  have hv0 := (lrBand W j hj).v0
  have hL0 := colL_parity W (Nat.zero_le s) hj (by omega : 0 < 2)
  have hR0 := colR_parity W (le_refl s) hj (by omega : 0 < 2)
  dsimp [rowWave, endpt]
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add] at hL0 hR0 hu hv' ⊢
  push_cast at hL0 hR0 hu hv' ⊢
  refine min_mod2 ?_ ?_ <;> omega

theorem colWave_mod2 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (i j : Nat) (hi : i ≤ s) {u : Nat} (hu : u ≤ b) (y : Nat) :
    colWave W i j hi u y % 2 = (((i * (b + l) + u) + y : Nat) : Int) % 2 := by
  have hu' := walk_parity (btBand W i hi).hst0 hu
  have hv' := walk_parity (btBand W i hi).hst1 hu
  have hu0 := (btBand W i hi).u0
  have hv0 := (btBand W i hi).v0
  have hL0 := colL_parity W hi (Nat.zero_le s) (by omega : 0 < 2)
  have hL1 := colL_parity W hi (le_refl s) (by omega : 1 < 2)
  dsimp [colWave, endpt]
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hL0 hL1 hu' hv' ⊢
  push_cast at hL0 hL1 hu' hv' ⊢
  refine min_mod2 ?_ ?_ <;> omega

theorem phiC_mod2 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j ≤ s) {u v : Nat} (hu : u ≤ b) (hv : v ≤ b) :
    phiC W i j hi hj u v % 2 = (((i * (b + l) + u) + (j * (b + l) + v) : Nat) : Int) % 2 := by
  dsimp [phiC]
  exact min_mod2 (psiC_mod2 W hi hj u v)
    (min_mod2 (rowWave_mod2 W i j hj hv _) (colWave_mod2 W i j hi hu _))

theorem phiH_mod2 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i < s) (hj : j ≤ s) {w v : Nat} (hv : v ≤ b) (hw : w ≤ l) :
    phiH W i j hi hj w v % 2 = (((i * (b + l) + b + w) + (j * (b + l) + v) : Nat) : Int) % 2 := by
  dsimp [phiH]
  have hbase : min (psiH W i j w v) (rowWave W i j hj v (i * (b + l) + b + w)) % 2 =
      (((i * (b + l) + b + w) + (j * (b + l) + v) : Nat) : Int) % 2 :=
    min_mod2 (psiH_mod2 W hi hj w v) (rowWave_mod2 W i j hj hv _)
  split_ifs with h0 hsj
  · refine min_mod2 hbase ?_
    have hg := walk_parity (bGapW W i hi).hst hw
    have hg0 := (bGapW W i hi).g0
    have hR0 := colR_parity W (Nat.le_of_lt hi) (Nat.zero_le s) (by omega : 0 < 2)
    subst h0
    simp only [Nat.zero_mul, Nat.add_zero] at hR0 hg ⊢
    push_cast at hR0 hg ⊢; omega
  · refine min_mod2 hbase ?_
    have hg := walk_parity (tGapW W i hi).hst hw
    have hg0 := (tGapW W i hi).g0
    have hR1 := colR_parity W (Nat.le_of_lt hi) (le_refl s) (by omega : 1 < 2)
    subst hsj
    simp only [Nat.one_mul] at hR1 hg ⊢
    push_cast at hR1 hg ⊢; omega
  · exact hbase

theorem phiV_mod2 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j < s) {u w : Nat} (hu : u ≤ b) (hw : w ≤ l) :
    phiV W i j hi hj u w % 2 = (((i * (b + l) + u) + (j * (b + l) + b + w) : Nat) : Int) % 2 := by
  dsimp [phiV]
  have hbase : min (psiV W i j u w) (colWave W i j hi u (j * (b + l) + b + w)) % 2 =
      (((i * (b + l) + u) + (j * (b + l) + b + w) : Nat) : Int) % 2 :=
    min_mod2 (psiV_mod2 W hi hj u w) (colWave_mod2 W i j hi hu _)
  split_ifs with h0 hsi
  · refine min_mod2 hbase ?_
    have hg := walk_parity (lGapW W j hj).hst hw
    have hg0 := (lGapW W j hj).g0
    have hL1 := colL_parity W (Nat.zero_le s) (Nat.le_of_lt hj) (by omega : 1 < 2)
    subst h0
    simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add] at hL1 hg ⊢
    push_cast at hL1 hg ⊢; omega
  · refine min_mod2 hbase ?_
    have hg := walk_parity (rGapW W j hj).hst hw
    have hg0 := (rGapW W j hj).g0
    have hR1 := colR_parity W (le_refl s) (Nat.le_of_lt hj) (by omega : 1 < 2)
    subst hsi
    simp only [Nat.one_mul] at hR1 hg ⊢
    push_cast at hR1 hg ⊢; omega
  · exact hbase

theorem phiC_step_u {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j ≤ s) {u v : Nat} (hu : u < b) (hv : v ≤ b) :
    Int.natAbs (phiC W i j hi hj (u + 1) v - phiC W i j hi hj u v) = 1 := by
  have hm1 := phiC_mod2 W hi hj (by omega : u + 1 ≤ b) hv
  have hm0 := phiC_mod2 W hi hj (by omega : u ≤ b) hv
  have hu0 := (btBand W i hi).hst0 u hu
  have hu1 := (btBand W i hi).hst1 u hu
  have hlip : Int.natAbs (phiC W i j hi hj (u + 1) v - phiC W i j hi hj u v) ≤ 1 := by
    dsimp [phiC, psiC, rowWave, colWave]
    repeat (first | apply min_lip | omega)
  omega

theorem phiC_step_v {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j ≤ s) {u v : Nat} (hu : u ≤ b) (hv : v < b) :
    Int.natAbs (phiC W i j hi hj u (v + 1) - phiC W i j hi hj u v) = 1 := by
  have hm1 := phiC_mod2 W hi hj hu (by omega : v + 1 ≤ b)
  have hm0 := phiC_mod2 W hi hj hu (by omega : v ≤ b)
  have hv0 := (lrBand W j hj).hst0 v hv
  have hv1 := (lrBand W j hj).hst1 v hv
  have hlip : Int.natAbs (phiC W i j hi hj u (v + 1) - phiC W i j hi hj u v) ≤ 1 := by
    dsimp [phiC, psiC, rowWave, colWave]
    repeat (first | apply min_lip | omega)
  omega

theorem phiH_step_w {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i < s) (hj : j ≤ s) {w v : Nat} (hw : w < l) (hv : v ≤ b) :
    Int.natAbs (phiH W i j hi hj (w + 1) v - phiH W i j hi hj w v) = 1 := by
  have hm1 := phiH_mod2 W hi hj hv (by omega : w + 1 ≤ l)
  have hm0 := phiH_mod2 W hi hj hv (by omega : w ≤ l)
  have hlip : Int.natAbs (phiH W i j hi hj (w + 1) v - phiH W i j hi hj w v) ≤ 1 := by
    dsimp [phiH, psiH, rowWave]
    split_ifs with h0 hsj
    · have hg := (bGapW W i hi).hst w hw
      repeat (first | apply min_lip | omega)
    · have hg := (tGapW W i hi).hst w hw
      repeat (first | apply min_lip | omega)
    · repeat (first | apply min_lip | omega)
  omega

theorem phiH_step_v {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i < s) (hj : j ≤ s) {w v : Nat} (hw : w ≤ l) (hv : v < b) :
    Int.natAbs (phiH W i j hi hj w (v + 1) - phiH W i j hi hj w v) = 1 := by
  have hm1 := phiH_mod2 W hi hj (by omega : v + 1 ≤ b) hw
  have hm0 := phiH_mod2 W hi hj (by omega : v ≤ b) hw
  have hv0 := (lrBand W j hj).hst0 v hv
  have hv1 := (lrBand W j hj).hst1 v hv
  have hlip : Int.natAbs (phiH W i j hi hj w (v + 1) - phiH W i j hi hj w v) ≤ 1 := by
    dsimp [phiH, psiH, rowWave]
    split_ifs <;> repeat (first | apply min_lip | omega)
  omega

theorem phiV_step_u {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j < s) {u w : Nat} (hu : u < b) (hw : w ≤ l) :
    Int.natAbs (phiV W i j hi hj (u + 1) w - phiV W i j hi hj u w) = 1 := by
  have hm1 := phiV_mod2 W hi hj (by omega : u + 1 ≤ b) hw
  have hm0 := phiV_mod2 W hi hj (by omega : u ≤ b) hw
  have hu0 := (btBand W i hi).hst0 u hu
  have hu1 := (btBand W i hi).hst1 u hu
  have hlip : Int.natAbs (phiV W i j hi hj (u + 1) w - phiV W i j hi hj u w) ≤ 1 := by
    dsimp [phiV, psiV, colWave]
    split_ifs <;> repeat (first | apply min_lip | omega)
  omega

theorem phiV_step_w {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j < s) {u w : Nat} (hu : u ≤ b) (hw : w < l) :
    Int.natAbs (phiV W i j hi hj u (w + 1) - phiV W i j hi hj u w) = 1 := by
  have hm1 := phiV_mod2 W hi hj hu (by omega : w + 1 ≤ l)
  have hm0 := phiV_mod2 W hi hj hu (by omega : w ≤ l)
  have hlip : Int.natAbs (phiV W i j hi hj u (w + 1) - phiV W i j hi hj u w) ≤ 1 := by
    dsimp [phiV, psiV, colWave]
    split_ifs with h0 hsi
    · have hg := (lGapW W j hj).hst w hw
      repeat (first | apply min_lip | omega)
    · have hg := (rGapW W j hj).hst w hw
      repeat (first | apply min_lip | omega)
    · repeat (first | apply min_lip | omega)
  omega

theorem natAbs_bounds {x : Int} {n : Nat} (h : Int.natAbs x ≤ n) :
    -(n : Int) ≤ x ∧ x ≤ (n : Int) := by omega

theorem natAbs_sub_bounds {x : Int} {a b : Nat} (hle : b ≤ a) (h : Int.natAbs x ≤ a - b) :
    -((a : Int) - b) ≤ x ∧ x ≤ (a : Int) - b := by omega

theorem phiC_b_eq_phiH_0 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i < s) (hj : j ≤ s) {v : Nat} (hv : v ≤ b) :
    phiC W i j (Nat.le_of_lt hi) hj b v = phiH W i j hi hj 0 v := by
  have hb0 := hbox_diff W (Nat.le_of_lt hi) hj (by omega : 0 < 2)
  have hb1 := hbox_diff W (Nat.le_of_lt hi) hj (by omega : 1 < 2)
  have hg0 := hgap_diff W hi hj (by omega : 0 < 2)
  have hg1 := hgap_diff W hi hj (by omega : 1 < 2)
  have hmul : s * (b + l) = j * (b + l) + (s - j) * (b + l) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hj]
  have hle : j * (b + l) + 1 * b ≤ endpt s b l := by dsimp [endpt]; rw [hmul]; omega
  have hcb := natAbs_bounds (colR_col_B W (Nat.le_of_lt hi) hj (by omega : 0 < 2))
  have hct := natAbs_sub_bounds hle (colR_col_T W (Nat.le_of_lt hi) hj (by omega : 1 < 2))
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hcb hct
  push_cast at hcb hct
  have hmC : psiC W i j b v = min (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v)) := by
    dsimp [psiC]; apply le_antisymm
    · exact le_min (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by omega)))
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by omega)))
    · have hl := min_le_left (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v))
      have hr := min_le_right (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v))
      exact le_min (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
  have hmH : psiH W i j 0 v = min (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v)) := by
    dsimp [psiH]; apply le_antisymm
    · exact le_min (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by omega)))
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by omega)))
    · have hl := min_le_left (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v))
      have hr := min_le_right (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v))
      exact le_min (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
  have hcw : min (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v)) ≤
      colWave W i j (Nat.le_of_lt hi) b (j * (b + l) + v) := by
    dsimp [colWave]; push_cast
    have hl := min_le_left (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v))
    have hr := min_le_right (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v))
    exact le_min (by omega) (by omega)
  dsimp [phiC, phiH]
  rw [hmC, hmH, ← min_assoc, min_eq_left (by have := min_le_left (min (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v))) (rowWave W i j hj v (i * (b + l) + b)); exact le_trans this hcw)]
  split_ifs with h0 hsj
  · symm; apply min_eq_left
    have hg := (bGapW W i hi).g0
    have hl := min_le_left (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v))
    have hmin := min_le_left (min (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v)))
      (rowWave W i j hj v (i * (b + l) + b + 0))
    subst h0; omega
  · symm; apply min_eq_left
    have hg := (tGapW W i hi).g0
    have hr := min_le_right (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v))
    have hmin := min_le_left (min (colR W i j 0 + v) (colR W i j 1 + ((b : Int) - v)))
      (rowWave W i j hj v (i * (b + l) + b + 0))
    subst hsj; omega
  · rfl

theorem phiH_l_eq_phiC_0 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i < s) (hj : j ≤ s) {v : Nat} (hv : v ≤ b) :
    phiH W i j hi hj l v + 6 * wVal W i j = phiC W (i + 1) j (show i + 1 ≤ s by omega) hj 0 v := by
  have hb0 := hbox_diff W (show i + 1 ≤ s by omega) hj (by omega : 0 < 2)
  have hb1 := hbox_diff W (show i + 1 ≤ s by omega) hj (by omega : 1 < 2)
  have hg0 := hgap_diff W hi hj (by omega : 0 < 2)
  have hg1 := hgap_diff W hi hj (by omega : 1 < 2)
  have hmul : s * (b + l) = j * (b + l) + (s - j) * (b + l) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hj]
  have hle : j * (b + l) + 1 * b ≤ endpt s b l := by dsimp [endpt]; rw [hmul]; omega
  have hcb := natAbs_bounds (colL_col_B W (show i + 1 ≤ s by omega) hj (by omega : 0 < 2))
  have hct := natAbs_sub_bounds hle (colL_col_T W (show i + 1 ≤ s by omega) hj (by omega : 1 < 2))
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hcb hct
  push_cast at hcb hct
  have hmH : psiH W i j l v + 6 * wVal W i j =
      min (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v)) := by
    dsimp [psiH]; apply le_antisymm
    · have h1 := min_le_left (min (colR W i j 0 + l + v) (colL W (i + 1) j 0 - 6 * wVal W i j + ((l : Int) - l) + v))
        (min (colR W i j 1 + l + ((b : Int) - v)) (colL W (i + 1) j 1 - 6 * wVal W i j + ((l : Int) - l) + ((b : Int) - v)))
      have h2 := min_le_right (colR W i j 0 + l + v) (colL W (i + 1) j 0 - 6 * wVal W i j + ((l : Int) - l) + v)
      have h3 := min_le_right (min (colR W i j 0 + l + v) (colL W (i + 1) j 0 - 6 * wVal W i j + ((l : Int) - l) + v))
        (min (colR W i j 1 + l + ((b : Int) - v)) (colL W (i + 1) j 1 - 6 * wVal W i j + ((l : Int) - l) + ((b : Int) - v)))
      have h4 := min_le_right (colR W i j 1 + l + ((b : Int) - v)) (colL W (i + 1) j 1 - 6 * wVal W i j + ((l : Int) - l) + ((b : Int) - v))
      exact le_min (by omega) (by omega)
    · have hl := min_le_left (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v))
      have hr := min_le_right (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v))
      have hc0 : min (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v)) - 6 * wVal W i j ≤
          min (colR W i j 0 + l + v) (colL W (i + 1) j 0 - 6 * wVal W i j + ((l : Int) - l) + v) :=
        le_min (by omega) (by omega)
      have hc1 : min (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v)) - 6 * wVal W i j ≤
          min (colR W i j 1 + l + ((b : Int) - v)) (colL W (i + 1) j 1 - 6 * wVal W i j + ((l : Int) - l) + ((b : Int) - v)) :=
        le_min (by omega) (by omega)
      have := le_min hc0 hc1; omega
  have hmC : psiC W (i + 1) j 0 v = min (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v)) := by
    dsimp [psiC]; apply le_antisymm
    · exact le_min (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by omega)))
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by omega)))
    · have hl := min_le_left (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v))
      have hr := min_le_right (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v))
      exact le_min (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
  have hrw : rowWave W i j hj v (i * (b + l) + b + l) + 6 * wVal W i j =
      rowWave W (i + 1) j hj v ((i + 1) * (b + l) + 0) := by
    have hx : i * (b + l) + b + l = (i + 1) * (b + l) + 0 := by rw [Nat.add_one_mul]; omega
    rw [hx]; dsimp [rowWave, wVal]; rw [← min_add_add_right]; congr 1 <;> ring
  have hcw : min (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v)) ≤
      colWave W (i + 1) j (show i + 1 ≤ s by omega) 0 (j * (b + l) + v) := by
    dsimp [colWave]; push_cast
    have hl := min_le_left (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v))
    have hr := min_le_right (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v))
    exact le_min (by omega) (by omega)
  have hC : phiC W (i + 1) j (show i + 1 ≤ s by omega) hj 0 v =
      min (min (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v)))
        (rowWave W (i + 1) j hj v ((i + 1) * (b + l) + 0)) := by
    dsimp [phiC]; rw [hmC, ← min_assoc]
    have hmin := min_le_left (min (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v)))
      (rowWave W (i + 1) j hj v ((i + 1) * (b + l) + 0))
    exact min_eq_left (le_trans hmin hcw)
  dsimp [phiH]; rw [hC]
  split_ifs with h0 hsj
  · rw [← min_add_add_right, ← min_add_add_right, hmH, hrw]
    apply min_eq_left
    have hg := (bGapW W i hi).glen
    have hw := wVal_zero_j W hi
    have hl := min_le_left (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v))
    have hmin := min_le_left (min (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v)))
      (rowWave W (i + 1) j hj v ((i + 1) * (b + l) + 0))
    subst h0; omega
  · rw [← min_add_add_right, ← min_add_add_right, hmH, hrw]
    apply min_eq_left
    have hg := (tGapW W i hi).glen
    have hr := min_le_right (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v))
    have hmin := min_le_left (min (colL W (i + 1) j 0 + v) (colL W (i + 1) j 1 + ((b : Int) - v)))
      (rowWave W (i + 1) j hj v ((i + 1) * (b + l) + 0))
    subst hsj; omega
  · rw [← min_add_add_right, hmH, hrw]

theorem phiC_b_eq_phiV_0 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j < s) {u : Nat} (hu : u ≤ b) :
    phiC W i j hi (Nat.le_of_lt hj) u b = phiV W i j hi hj u 0 := by
  have hvb := vcol_box W hi (Nat.le_of_lt hj)
  have hvg := vcol_gap W hi hj
  have hrl := natAbs_bounds (colL_row_L W hi (Nat.le_of_lt hj) (by omega : 1 < 2))
  have hrr := natAbs_bounds (colR_row_R W hi (Nat.le_of_lt hj) (by omega : 1 < 2))
  have hmul : s * (b + l) = i * (b + l) + (s - i) * (b + l) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hi]
  have hs' : ((s - i : Nat) : Int) = (s : Int) - i := by omega
  simp only [Nat.one_mul] at hrl hrr
  push_cast at hrl hrr
  rw [hs'] at hrr
  have hmC : psiC W i j u b = min (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u)) := by
    dsimp [psiC]; apply le_antisymm
    · exact le_min (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by omega)))
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by omega)))
    · have hl := min_le_left (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u))
      have hr := min_le_right (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u))
      exact le_min (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
  have hmV : psiV W i j u 0 = min (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u)) := by
    dsimp [psiV]; apply le_antisymm
    · exact le_min (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by omega)))
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by omega)))
    · have hl := min_le_left (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u))
      have hr := min_le_right (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u))
      exact le_min (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
  have hrw : min (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u)) ≤
      rowWave W i j (Nat.le_of_lt hj) b (i * (b + l) + u) := by
    dsimp [rowWave]; push_cast
    have hl := min_le_left (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u))
    have hr := min_le_right (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u))
    exact le_min (by omega) (by nlinarith)
  dsimp [phiC, phiV]
  rw [hmC, hmV, ← min_assoc, min_eq_left hrw]
  split_ifs with h0 hsi
  · symm; apply min_eq_left
    have hg := (lGapW W j hj).g0
    have hl := min_le_left (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u))
    have hmin := min_le_left (min (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u)))
      (colWave W i j hi u (j * (b + l) + b + 0))
    subst h0; omega
  · symm; apply min_eq_left
    have hg := (rGapW W j hj).g0
    have hr := min_le_right (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u))
    have hmin := min_le_left (min (colL W i j 1 + u) (colR W i j 1 + ((b : Int) - u)))
      (colWave W i j hi u (j * (b + l) + b + 0))
    subst hsi; omega
  · rfl

theorem phiV_l_eq_phiC_0 {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j : Nat} (hi : i ≤ s) (hj : j < s) {u : Nat} (hu : u ≤ b) :
    phiV W i j hi hj u l = phiC W i (j + 1) hi (show j + 1 ≤ s by omega) u 0 := by
  have hvb := vcol_box W hi (show j + 1 ≤ s by omega)
  have hvg := vcol_gap W hi hj
  have hrl := natAbs_bounds (colL_row_L W hi (show j + 1 ≤ s by omega) (by omega : 0 < 2))
  have hrr := natAbs_bounds (colR_row_R W hi (show j + 1 ≤ s by omega) (by omega : 0 < 2))
  have hs' : ((s - i : Nat) : Int) = (s : Int) - i := by omega
  simp only [Nat.zero_mul] at hrl hrr
  push_cast at hrl hrr
  rw [hs'] at hrr
  have hmV : psiV W i j u l = min (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u)) := by
    dsimp [psiV]; apply le_antisymm
    · exact le_min (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by omega)))
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by omega)))
    · have hl := min_le_left (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u))
      have hr := min_le_right (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u))
      exact le_min (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
  have hmC : psiC W i (j + 1) u 0 = min (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u)) := by
    dsimp [psiC]; apply le_antisymm
    · exact le_min (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by omega)))
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by omega)))
    · have hl := min_le_left (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u))
      have hr := min_le_right (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u))
      exact le_min (le_min (by omega) (by omega)) (le_min (by omega) (by omega))
  have hrw : min (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u)) ≤
      rowWave W i (j + 1) (show j + 1 ≤ s by omega) 0 (i * (b + l) + u) := by
    dsimp [rowWave]; push_cast
    have hl := min_le_left (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u))
    have hr := min_le_right (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u))
    exact le_min (by omega) (by nlinarith)
  have hy : j * (b + l) + b + l = (j + 1) * (b + l) + 0 := by rw [Nat.add_one_mul]; omega
  dsimp [phiV, phiC]
  rw [hmV, hmC, hy, ← min_assoc, min_eq_left hrw]
  split_ifs with h0 hsi
  · apply min_eq_left
    have hg := (lGapW W j hj).glen
    have hl := min_le_left (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u))
    have hmin := min_le_left (min (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u)))
      (colWave W i (j + 1) hi u ((j + 1) * (b + l) + 0))
    subst h0; omega
  · apply min_eq_left
    have hg := (rGapW W j hj).glen
    have hr := min_le_right (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u))
    have hmin := min_le_left (min (colL W i (j + 1) 0 + u) (colR W i (j + 1) 0 + ((b : Int) - u)))
      (colWave W i (j + 1) hi u ((j + 1) * (b + l) + 0))
    subst hsi; omega
  · rfl

theorem mVal_zero_j {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i : Nat} (hi : i ≤ s) : mVal W i 0 = 0 := by
  cases i with
  | zero => exact mVal_zero_i W (Nat.zero_le s)
  | succ r =>
    rw [mVal_succ W hi (Nat.zero_le s)]
    have hm := (W.stepA ⟨r, hi⟩).2.1
    have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le s)⟩ : Fin (s + 1)) = 0 := rfl
    rw [h0, hm]; dsimp [endpt]; ring

theorem phiC_B {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i u : Nat} (hi : i ≤ s) (hu : u ≤ b) :
    phiC W i 0 hi (Nat.zero_le s) u 0 = (btBand W i hi).u u := by
  have he := walk_ends_le (btBand W i hi).hst0 hu
  have hu0 := (btBand W i hi).u0
  have hub := (btBand W i hi).ub
  have hlu := (lrBand W 0 (Nat.zero_le s)).u0
  have hlv := (lrBand W 0 (Nat.zero_le s)).v0
  have hvb := vcol_box W hi (Nat.zero_le s)
  have hrl := natAbs_bounds (colL_row_L W hi (Nat.zero_le s) (by omega : 0 < 2))
  have hrr := natAbs_bounds (colR_row_R W hi (Nat.zero_le s) (by omega : 0 < 2))
  have hmi := mVal_zero_j W hi
  have hms := mVal_zero_j W (le_refl s)
  have hd := natAbs_bounds ((btBand W i hi).hdist u hu)
  have hs' : ((s - i : Nat) : Int) = (s : Int) - i := by omega
  simp only [Nat.zero_mul, Nat.add_zero] at hrl hrr
  push_cast at hrl hrr hd
  rw [hs'] at hrr
  dsimp [phiC, psiC, rowWave, colWave]; push_cast
  apply le_antisymm
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by simp)))
  · refine le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min (le_min ?_ ?_) (le_min ?_ ?_))
    · omega
    · omega
    · omega
    · omega
    · omega
    · nlinarith
    · simp
    · omega

theorem phiH_B {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i w : Nat} (hi : i < s) (hw : w ≤ l) :
    phiH W i 0 hi (Nat.zero_le s) w 0 = (bGapW W i hi).g w := by
  have he := walk_ends_le (bGapW W i hi).hst hw
  have hg0 := (bGapW W i hi).g0
  have hgl := (bGapW W i hi).glen
  have hlu := (lrBand W 0 (Nat.zero_le s)).u0
  have hlv := (lrBand W 0 (Nat.zero_le s)).v0
  have hvb0 := vcol_box W (Nat.le_of_lt hi) (Nat.zero_le s)
  have hvb1 := vcol_box W (show i + 1 ≤ s by omega) (Nat.zero_le s)
  have hrl := natAbs_bounds (colR_row_L W (Nat.le_of_lt hi) (Nat.zero_le s) (by omega : 0 < 2))
  have hrr := natAbs_bounds (colL_row_R W (show i + 1 ≤ s by omega) (Nat.zero_le s) (by omega : 0 < 2))
  have hw0 := wVal_zero_j W hi
  have hmi := mVal_zero_j W (Nat.le_of_lt hi)
  have hmi1 := mVal_zero_j W (show i + 1 ≤ s by omega)
  have hs' : ((s - (i + 1) : Nat) : Int) = (s : Int) - i - 1 := by omega
  simp only [Nat.zero_mul, Nat.add_zero] at hrl hrr
  push_cast at hrl hrr
  rw [hs'] at hrr
  dsimp [phiH, psiH, rowWave]; push_cast
  apply le_antisymm
  · exact le_trans (min_le_right _ _) (by simp)
  · refine le_min (le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min ?_ ?_)) (by simp)
    · omega
    · omega
    · omega
    · omega
    · omega
    · nlinarith

theorem phiC_T {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i u : Nat} (hi : i ≤ s) (hu : u ≤ b) :
    phiC W i s hi (le_refl s) u b = (btBand W i hi).v u := by
  have he := walk_ends_le (btBand W i hi).hst1 hu
  have hv0 := (btBand W i hi).v0
  have hvb' := (btBand W i hi).vb
  have hlu := (lrBand W s (le_refl s)).ub
  have hlv := (lrBand W s (le_refl s)).vb
  have hvb := vcol_box W hi (le_refl s)
  have hrl := natAbs_bounds (colL_row_L W hi (le_refl s) (by omega : 1 < 2))
  have hrr := natAbs_bounds (colR_row_R W hi (le_refl s) (by omega : 1 < 2))
  have hd := natAbs_bounds ((btBand W i hi).hdist u hu)
  have hs' : ((s - i : Nat) : Int) = (s : Int) - i := by omega
  simp only [Nat.one_mul] at hrl hrr
  push_cast at hrl hrr hd
  rw [hs'] at hrr
  dsimp [phiC, psiC, rowWave, colWave]; push_cast
  apply le_antisymm
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by omega)))
  · refine le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min (le_min ?_ ?_) (le_min ?_ ?_))
    · omega
    · omega
    · omega
    · omega
    · omega
    · nlinarith
    · omega
    · omega

theorem phiH_T {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i w : Nat} (hi : i < s) (hw : w ≤ l) :
    phiH W i s hi (le_refl s) w b = (tGapW W i hi).g w := by
  have he := walk_ends_le (tGapW W i hi).hst hw
  have hg0 := (tGapW W i hi).g0
  have hgl := (tGapW W i hi).glen
  have hlu := (lrBand W s (le_refl s)).ub
  have hlv := (lrBand W s (le_refl s)).vb
  have hvb0 := vcol_box W (Nat.le_of_lt hi) (le_refl s)
  have hvb1 := vcol_box W (show i + 1 ≤ s by omega) (le_refl s)
  have hrl := natAbs_bounds (colR_row_L W (Nat.le_of_lt hi) (le_refl s) (by omega : 1 < 2))
  have hrr := natAbs_bounds (colL_row_R W (show i + 1 ≤ s by omega) (le_refl s) (by omega : 1 < 2))
  have hs' : ((s - (i + 1) : Nat) : Int) = (s : Int) - i - 1 := by omega
  simp only [Nat.one_mul] at hrl hrr
  push_cast at hrl hrr
  rw [hs'] at hrr
  have hwv : mVal W i s + wVal W i s = mVal W (i + 1) s := by dsimp [wVal]; ring
  dsimp [phiH, psiH, rowWave]; push_cast
  split_ifs with h0 hsj
  · omega
  · apply le_antisymm
    · exact le_trans (min_le_right _ _) (by omega)
    · refine le_min (le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min ?_ ?_)) (by omega)
      · omega
      · omega
      · omega
      · omega
      · omega
      · nlinarith
  · exact False.elim (hsj rfl)

theorem phiC_L {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {j v : Nat} (hj : j ≤ s) (hv : v ≤ b) :
    phiC W 0 j (Nat.zero_le s) hj 0 v = (lrBand W j hj).u v := by
  have he := walk_ends_le (lrBand W j hj).hst0 hv
  have hu0 := (lrBand W j hj).u0
  have hub := (lrBand W j hj).ub
  have hbu := (btBand W 0 (Nat.zero_le s)).u0
  have hbv := (btBand W 0 (Nat.zero_le s)).v0
  have hbx0 := hbox_diff W (Nat.zero_le s) hj (by omega : 0 < 2)
  have hbx1 := hbox_diff W (Nat.zero_le s) hj (by omega : 1 < 2)
  have hmul : s * (b + l) = j * (b + l) + (s - j) * (b + l) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hj]
  have hle : j * (b + l) + 1 * b ≤ endpt s b l := by dsimp [endpt]; rw [hmul]; omega
  have hcb := natAbs_bounds (colL_col_B W (Nat.zero_le s) hj (by omega : 0 < 2))
  have hct := natAbs_sub_bounds hle (colL_col_T W (Nat.zero_le s) hj (by omega : 1 < 2))
  have hm0 := mVal_zero_i W hj
  have hd := natAbs_bounds ((lrBand W j hj).hdist v hv)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hcb hct
  push_cast at hcb hct hd
  dsimp [phiC, psiC, rowWave, colWave]; push_cast
  apply le_antisymm
  · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (by rw [hm0]; simp)))
  · refine le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min (le_min ?_ ?_) (le_min ?_ ?_))
    · omega
    · omega
    · omega
    · omega
    · rw [hm0]; simp
    · omega
    · omega
    · omega

theorem phiV_L {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {j w : Nat} (hj : j < s) (hw : w ≤ l) :
    phiV W 0 j (Nat.zero_le s) hj 0 w = (lGapW W j hj).g w := by
  have he := walk_ends_le (lGapW W j hj).hst hw
  have hg0 := (lGapW W j hj).g0
  have hgl := (lGapW W j hj).glen
  have hbu := (btBand W 0 (Nat.zero_le s)).u0
  have hbv := (btBand W 0 (Nat.zero_le s)).v0
  have hbx0 := hbox_diff W (Nat.zero_le s) (Nat.le_of_lt hj) (by omega : 1 < 2)
  have hbx1 := hbox_diff W (Nat.zero_le s) (show j + 1 ≤ s by omega) (by omega : 0 < 2)
  have hmul : s * (b + l) = (j + 1) * (b + l) + (s - (j + 1)) * (b + l) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hj]
  have hle : (j + 1) * (b + l) + 0 * b ≤ endpt s b l := by dsimp [endpt]; rw [hmul]; omega
  have hcb := natAbs_bounds (colL_col_B W (Nat.zero_le s) (Nat.le_of_lt hj) (by omega : 1 < 2))
  have hct := natAbs_sub_bounds hle (colL_col_T W (Nat.zero_le s) (show j + 1 ≤ s by omega) (by omega : 0 < 2))
  simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero] at hcb hct
  rw [Nat.add_one_mul] at hct
  push_cast at hcb hct
  dsimp [phiV, psiV, colWave]; push_cast
  apply le_antisymm
  · exact le_trans (min_le_right _ _) (by simp)
  · refine le_min (le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min ?_ ?_)) (by simp)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

theorem phiC_R {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {j v : Nat} (hj : j ≤ s) (hv : v ≤ b) :
    phiC W s j (le_refl s) hj b v = (lrBand W j hj).v v + 6 * mVal W s j := by
  have he := walk_ends_le (lrBand W j hj).hst1 hv
  have hv0 := (lrBand W j hj).v0
  have hvb' := (lrBand W j hj).vb
  have hbu := (btBand W s (le_refl s)).ub
  have hbv := (btBand W s (le_refl s)).vb
  have hbx0 := hbox_diff W (le_refl s) hj (by omega : 0 < 2)
  have hbx1 := hbox_diff W (le_refl s) hj (by omega : 1 < 2)
  have hmul : s * (b + l) = j * (b + l) + (s - j) * (b + l) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hj]
  have hle : j * (b + l) + 1 * b ≤ endpt s b l := by dsimp [endpt]; rw [hmul]; omega
  have hcb := natAbs_bounds (colR_col_B W (le_refl s) hj (by omega : 0 < 2))
  have hct := natAbs_sub_bounds hle (colR_col_T W (le_refl s) hj (by omega : 1 < 2))
  have hd := natAbs_bounds ((lrBand W j hj).hdist v hv)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hcb hct
  push_cast at hcb hct hd
  dsimp [phiC, psiC, rowWave, colWave]; push_cast
  apply le_antisymm
  · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (by omega)))
  · refine le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min (le_min ?_ ?_) (le_min ?_ ?_))
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

theorem phiV_R {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (hs : 1 ≤ s) {j w : Nat} (hj : j < s) (hw : w ≤ l) :
    phiV W s j (le_refl s) hj b w = (rGapW W j hj).g w := by
  have he := walk_ends_le (rGapW W j hj).hst hw
  have hg0 := (rGapW W j hj).g0
  have hgl := (rGapW W j hj).glen
  have hbu := (btBand W s (le_refl s)).ub
  have hbv := (btBand W s (le_refl s)).vb
  have hbx0 := hbox_diff W (le_refl s) (Nat.le_of_lt hj) (by omega : 1 < 2)
  have hbx1 := hbox_diff W (le_refl s) (show j + 1 ≤ s by omega) (by omega : 0 < 2)
  have hmul : s * (b + l) = (j + 1) * (b + l) + (s - (j + 1)) * (b + l) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hj]
  have hle : (j + 1) * (b + l) + 0 * b ≤ endpt s b l := by dsimp [endpt]; rw [hmul]; omega
  have hcb := natAbs_bounds (colR_col_B W (le_refl s) (Nat.le_of_lt hj) (by omega : 1 < 2))
  have hct := natAbs_sub_bounds hle (colR_col_T W (le_refl s) (show j + 1 ≤ s by omega) (by omega : 0 < 2))
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hcb hct
  rw [Nat.add_one_mul] at hct
  push_cast at hcb hct
  dsimp [phiV, psiV, colWave]; push_cast
  split_ifs with h0 hsi
  · omega
  · apply le_antisymm
    · exact le_trans (min_le_right _ _) (by omega)
    · refine le_min (le_min (le_min (le_min ?_ ?_) (le_min ?_ ?_)) (le_min ?_ ?_)) (by omega)
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · exact False.elim (hsi rfl)

noncomputable def Phi {s b l : Nat} {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) (x y : Nat) : Int :=
  if hi : x / (b + l) ≤ s then
    if hj : y / (b + l) ≤ s then
      if hu : x % (b + l) ≤ b then
        if hv : y % (b + l) ≤ b then phiC W (x / (b + l)) (y / (b + l)) hi hj (x % (b + l)) (y % (b + l))
        else if hj' : y / (b + l) < s then phiV W (x / (b + l)) (y / (b + l)) hi hj' (x % (b + l)) (y % (b + l) - b)
        else 0
      else if hi' : x / (b + l) < s then
        if hv : y % (b + l) ≤ b then phiH W (x / (b + l)) (y / (b + l)) hi' hj (x % (b + l) - b) (y % (b + l))
        else 0
      else 0
    else 0
  else 0

theorem div_mod_of_lt {k r p : Nat} (hr : r < p) : (k * p + r) / p = k ∧ (k * p + r) % p = r := by
  have hp : 0 < p := by omega
  have h1 : (k * p + r) % p = r := by
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  have h2 : (k * p + r) / p = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]
  exact ⟨h2, h1⟩

theorem Phi_C {s b l : Nat} (hl : 2 ≤ l) {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j u v : Nat} (hi : i ≤ s) (hj : j ≤ s) (hu : u ≤ b) (hv : v ≤ b) :
    Phi W (i * (b + l) + u) (j * (b + l) + v) = phiC W i j hi hj u v := by
  have d1 := div_mod_of_lt (k := i) (by omega : u < b + l)
  have d2 := div_mod_of_lt (k := j) (by omega : v < b + l)
  dsimp only [Phi]
  simp only [d1.1, d1.2, d2.1, d2.2, dif_pos hi, dif_pos hj, dif_pos hu, dif_pos hv]

theorem Phi_H {s b l : Nat} (hl : 2 ≤ l) {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j w v : Nat} (hi : i < s) (hj : j ≤ s) (hw : w < l) (hv : v ≤ b) :
    Phi W (i * (b + l) + b + w) (j * (b + l) + v) = phiH W i j hi hj w v := by
  rw [Nat.add_assoc]
  have d1 := div_mod_of_lt (k := i) (by omega : b + w < b + l)
  have d2 := div_mod_of_lt (k := j) (by omega : v < b + l)
  dsimp only [Phi]
  simp only [d1.1, d1.2, d2.1, d2.2, dif_pos (Nat.le_of_lt hi), dif_pos hi, dif_pos hj, dif_pos hv]
  by_cases hw0 : w = 0
  · subst hw0
    simp only [Nat.add_zero, dif_pos (le_refl b)]
    exact phiC_b_eq_phiH_0 W hi hj hv
  · have hnb : ¬ (b + w ≤ b) := by omega
    simp only [dif_neg hnb, Nat.add_sub_cancel_left]

theorem Phi_V {s b l : Nat} (hl : 2 ≤ l) {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool}
    (W : DPWitness s b l B T L R) {i j u w : Nat} (hi : i ≤ s) (hj : j < s) (hu : u ≤ b) (hw : w < l) :
    Phi W (i * (b + l) + u) (j * (b + l) + b + w) = phiV W i j hi hj u w := by
  rw [Nat.add_assoc (j * (b + l)) b w]
  have d1 := div_mod_of_lt (k := i) (by omega : u < b + l)
  have d2 := div_mod_of_lt (k := j) (by omega : b + w < b + l)
  dsimp only [Phi]
  simp only [d1.1, d1.2, d2.1, d2.2, dif_pos hi, dif_pos (Nat.le_of_lt hj), dif_pos hj, dif_pos hu]
  by_cases hw0 : w = 0
  · subst hw0
    simp only [Nat.add_zero, dif_pos (le_refl b)]
    exact phiC_b_eq_phiV_0 W hi hj hu
  · have hnb : ¬ (b + w ≤ b) := by omega
    simp only [dif_neg hnb, Nat.add_sub_cancel_left]

theorem coord_decomp {s b l x : Nat} (hb : 0 < b) (hl : 2 ≤ l) (hx : x ≤ endpt s b l) :
    x / (b + l) ≤ s ∧ x % (b + l) < b + l ∧ (x / (b + l) = s → x % (b + l) ≤ b) ∧
    (x / (b + l)) * (b + l) + x % (b + l) = x := by
  have hp : 0 < b + l := by omega
  have hlt := Nat.mod_lt x hp
  have hdiv : x / (b + l) ≤ s := by
    by_contra h
    have hge : s + 1 ≤ x / (b + l) := by omega
    have hmul : (s + 1) * (b + l) ≤ (x / (b + l)) * (b + l) := Nat.mul_le_mul_right _ hge
    have hx' : (x / (b + l)) * (b + l) ≤ x := by
      have := Nat.div_add_mod x (b + l); rw [Nat.mul_comm]; omega
    dsimp [endpt] at hx
    rw [Nat.add_one_mul] at hmul; omega
  have heq : (x / (b + l)) * (b + l) + x % (b + l) = x := by
    have := Nat.div_add_mod x (b + l); rw [Nat.mul_comm] at this; exact this
  refine ⟨hdiv, hlt, ?_, heq⟩
  intro hsx; rw [hsx] at heq; dsimp [endpt] at hx; omega

theorem slice_liftB_eq {D : Nat} (A : Fin (D + 1) → Fin 3 → Bool) {s0 t : Nat}
    (k : Fin (D + 1)) (hk : s0 + t = k.val) :
    slice (liftB A) s0 t = A k := by
  dsimp [slice, liftB]
  have hlt : s0 + t < D + 1 := by rw [hk]; exact k.isLt
  rw [dif_pos hlt]
  congr 1; exact Fin.ext hk

theorem mesh_of_dp {s b l : Nat} (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    {B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool} (hdp : DPValid s b l B T L R) :
    ∃ f : Nat → Nat → Fin 3, Legal s b l (mesh b l) f ∧
      ∀ k : Fin (endpt s b l + 1), B k (f k.val 0) = true ∧ T k (f k.val (endpt s b l)) = true ∧
        L k (f 0 k.val) = true ∧ R k (f (endpt s b l) k.val) = true := by
  rcases hdp with ⟨st, mid, hi, hsa, hf⟩
  let W : DPWitness s b l B T L R := ⟨st, mid, hi, fun i => (hsa i).1, fun i => (hsa i).2, hf⟩
  let f : Nat → Nat → Fin 3 := fun x y => colZ (Phi W x y)
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hm
    constructor
    · intro hlt hm1
      rcases axis_edge (by omega) hlt with ⟨i, hi', u, hu, hxe⟩ | ⟨i, hi', w, hw, hxe⟩
      · have hxe1 : x + 1 = bp b l i (u + 1) := by rw [hxe]; dsimp [bp]; omega
        rcases axis_point (by omega) hy with ⟨j, hj', v, hv, hye⟩ | ⟨j, hj', wy, _, hwy, hye⟩
        · dsimp [f]; rw [hxe1, hxe, hye]
          rw [Phi_C hl W hi' hj' (by omega) hv, Phi_C hl W hi' hj' (by omega) hv]
          exact colZ_ne_of_unit (phiC_step_u W hi' hj' hu hv)
        · dsimp [f]; rw [hxe1, hxe, hye]
          rw [Phi_V hl W hi' hj' (by omega) hwy, Phi_V hl W hi' hj' (by omega) hwy]
          exact colZ_ne_of_unit (phiV_step_u W hi' hj' hu (by omega))
      · have hxe1 : gp b l i w + 1 = gp b l i (w + 1) := by dsimp [gp]; omega
        rcases axis_point (by omega) hy with ⟨j, hj', v, hv, hye⟩ | ⟨j, hj', wy, hwy0, hwy, hye⟩
        · dsimp [f]; rw [hxe, hye, Phi_H hl W hi' hj' hw hv]
          by_cases hw1 : w + 1 < l
          · rw [hxe1, Phi_H hl W hi' hj' hw1 hv]
            exact colZ_ne_of_unit (phiH_step_w W hi' hj' hw hv)
          · have hwl : w + 1 = l := by omega
            have hxe2 : gp b l i (w + 1) = bp b l (i + 1) 0 := by rw [hwl, gp_end]
            rw [hxe1, hxe2, Phi_C hl W (show i + 1 ≤ s by omega) hj' (Nat.zero_le b) hv]
            have heq : phiH W i j hi' hj' l v = phiH W i j hi' hj' (w + 1) v :=
              congrArg (fun t => phiH W i j hi' hj' t v) hwl.symm
            rw [← phiH_l_eq_phiC_0 W hi' hj' hv, heq]
            exact colZ_ne_of_step (w := wVal W i j) (by
              have hs' := phiH_step_w W hi' hj' hw hv; omega)
        · exfalso
          have hgi : ¬ band b l y := by rw [hye]; exact gp_interior hwy0 hwy
          have hx1 : band b l (gp b l i w) := by rw [← hxe]; exact hm.resolve_right hgi
          have hx2 : band b l (gp b l i (w + 1)) := by rw [← hxe1, ← hxe]; exact hm1.resolve_right hgi
          exact cross_interior hl hw ⟨hx1, hx2⟩
    · intro hlt hm1
      rcases axis_edge (by omega) hlt with ⟨j, hj', v, hv, hye⟩ | ⟨j, hj', w, hw, hye⟩
      · have hye1 : y + 1 = bp b l j (v + 1) := by rw [hye]; dsimp [bp]; omega
        rcases axis_point (by omega) hx with ⟨i, hi', u, hu, hxe⟩ | ⟨i, hi', wx, _, hwx, hxe⟩
        · dsimp [f]; rw [hye1, hxe, hye]
          rw [Phi_C hl W hi' hj' hu (by omega), Phi_C hl W hi' hj' hu (by omega)]
          exact colZ_ne_of_unit (phiC_step_v W hi' hj' hu hv)
        · dsimp [f]; rw [hye1, hxe, hye]
          rw [Phi_H hl W hi' hj' hwx (by omega), Phi_H hl W hi' hj' hwx (by omega)]
          exact colZ_ne_of_unit (phiH_step_v W hi' hj' (by omega) hv)
      · have hye1 : gp b l j w + 1 = gp b l j (w + 1) := by dsimp [gp]; omega
        rcases axis_point (by omega) hx with ⟨i, hi', u, hu, hxe⟩ | ⟨i, hi', wx, hwx0, hwx, hxe⟩
        · dsimp [f]; rw [hxe, hye, Phi_V hl W hi' hj' hu hw]
          by_cases hw1 : w + 1 < l
          · rw [hye1, Phi_V hl W hi' hj' hu hw1]
            exact colZ_ne_of_unit (phiV_step_w W hi' hj' hu hw)
          · have hwl : w + 1 = l := by omega
            have hye2 : gp b l j (w + 1) = bp b l (j + 1) 0 := by rw [hwl, gp_end]
            rw [hye1, hye2, Phi_C hl W hi' (show j + 1 ≤ s by omega) hu (Nat.zero_le b)]
            have heq : phiV W i j hi' hj' u l = phiV W i j hi' hj' u (w + 1) :=
              congrArg (fun t => phiV W i j hi' hj' u t) hwl.symm
            rw [← phiV_l_eq_phiC_0 W hi' hj' hu, heq]
            exact colZ_ne_of_unit (phiV_step_w W hi' hj' hu hw)
        · exfalso
          have hgi : ¬ band b l x := by rw [hxe]; exact gp_interior hwx0 hwx
          have hy1 : band b l (gp b l j w) := by rw [← hye]; exact hm.resolve_left hgi
          have hy2 : band b l (gp b l j (w + 1)) := by rw [← hye1, ← hye]; exact hm1.resolve_left hgi
          exact cross_interior hl hw ⟨hy1, hy2⟩
  · intro k
    have hk : k.val ≤ endpt s b l := Nat.le_of_lt_succ k.isLt
    rcases axis_point (by omega) hk with ⟨i, hi', u, hu, hke⟩ | ⟨i, hi', w, _, hw, hke⟩
    · have h0 : (0 : Nat) = bp b l 0 0 := by simp [bp]
      have hD : endpt s b l = bp b l s b := by rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [f]; rw [hke, h0, Phi_C hl W hi' (Nat.zero_le s) hu (Nat.zero_le b), phiC_B W hi' hu]
        have hal := (btBand W i hi').hal0 u hu
        rwa [slice_liftB_eq B k hke.symm] at hal
      · dsimp [f]; rw [hke, hD, Phi_C hl W hi' (le_refl s) hu (le_refl b), phiC_T W hi' hu]
        have hal := (btBand W i hi').hal1 u hu
        rwa [slice_liftB_eq T k hke.symm] at hal
      · dsimp [f]; rw [hke, h0, Phi_C hl W (Nat.zero_le s) hi' (Nat.zero_le b) hu, phiC_L W hi' hu]
        have hal := (lrBand W i hi').hal0 u hu
        rwa [slice_liftB_eq L k hke.symm] at hal
      · dsimp [f]; rw [hke, hD, Phi_C hl W (le_refl s) hi' (le_refl b) hu, phiC_R W hi' hu, colZ_add_6]
        have hal := (lrBand W i hi').hal1 u hu
        rwa [slice_liftB_eq R k hke.symm] at hal
    · have h0 : (0 : Nat) = bp b l 0 0 := by simp [bp]
      have hD : endpt s b l = bp b l s b := by rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [f]; rw [hke, h0, Phi_H hl W hi' (Nat.zero_le s) hw (Nat.zero_le b), phiH_B W hi' (by omega)]
        have hal := (bGapW W i hi').hal w (by omega)
        rwa [slice_liftB_eq B k hke.symm] at hal
      · dsimp [f]; rw [hke, hD, Phi_H hl W hi' (le_refl s) hw (le_refl b), phiH_T W hi' (by omega)]
        have hal := (tGapW W i hi').hal w (by omega)
        rwa [slice_liftB_eq T k hke.symm] at hal
      · dsimp [f]; rw [hke, h0, Phi_V hl W (Nat.zero_le s) hi' (Nat.zero_le b) hw, phiV_L W hi' (by omega)]
        have hal := (lGapW W i hi').hal w (by omega)
        rwa [slice_liftB_eq L k hke.symm] at hal
      · dsimp [f]; rw [hke, hD, Phi_V hl W (le_refl s) hi' (le_refl b) hw, phiV_R W hs hi' (by omega)]
        have hal := (rGapW W i hi').hal w (by omega)
        rwa [slice_liftB_eq R k hke.symm] at hal

theorem mesh_iff_dp {s b l : Nat} (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (B T L R : Fin (endpt s b l + 1) → Fin 3 → Bool) :
    DPValid s b l B T L R ↔
      ∃ f : Nat → Nat → Fin 3, Legal s b l (mesh b l) f ∧
        ∀ k : Fin (endpt s b l + 1), B k (f k.val 0) = true ∧ T k (f k.val (endpt s b l)) = true ∧
          L k (f 0 k.val) = true ∧ R k (f (endpt s b l) k.val) = true :=
  ⟨mesh_of_dp hs hb hl, fun ⟨_, hleg, hbnd⟩ => dp_of_mesh hs hb hl hleg hbnd⟩

end PEqualNP.Outside.L_lib_1947.dp

namespace PEqualNP.Outside.L_lib_1947.circ

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def GoodGate (bound : Nat) (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 ∧ ∀ i ∈ g.inputs, i < bound

def GoodList (n : Nat) : List Gate → Prop
  | [] => True
  | g :: gs => GoodGate n g ∧ GoodList (n + 1) gs

theorem getD_append_lt {α : Type*} (a b : List α) (d : α) {i : Nat} (hi : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

theorem getD_append_ge {α : Type*} (a b : List α) (d : α) {i : Nat} (hi : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  simp [List.getD, List.getElem?_append_right hi]

theorem foldl_stepWire_len (w : List Bool) (gs : List Gate) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [List.foldl, stepWire, ih, Nat.add_assoc, Nat.add_comm 1]

theorem foldl_stepWire_prefix (w : List Bool) (gs : List Gate) {i : Nat} (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [List.foldl, ih (stepWire w g) hlt]
    exact getD_append_lt w _ false hi

theorem goodList_append {n : Nat} {g1 g2 : List Gate}
    (h1 : GoodList n g1) (h2 : GoodList (n + g1.length) g2) :
    GoodList n (g1 ++ g2) := by
  induction g1 generalizing n with
  | nil => simpa using h2
  | cons g gs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1] using h2

theorem goodList_to_mono {n : Nat} {gs : List Gate} (h : GoodList n gs) (out : Nat) :
    Monotone2 ⟨gs, out⟩ ∧ NestedCover.ReadsBack n ⟨gs, out⟩ := by
  constructor
  · intro g hg
    induction gs generalizing n with
    | nil => cases hg
    | cons g0 gs0 ih =>
      rcases List.mem_cons.mp hg with heq | hmem
      · rw [heq]; exact ⟨by rcases h.1.1 with h1 | h1 <;> simp [h1], h.1.2.1⟩
      · exact ih h.2 hmem
  · intro j hj i hi
    induction gs generalizing n j with
    | nil => simp at hj
    | cons g0 gs0 ih =>
      cases j with
      | zero => simpa using h.1.2.2 i (by simpa [NestedCover.gateAt] using hi)
      | succ k =>
        have hk : k < gs0.length := by simpa using hj
        have hs := ih (n := n + 1) h.2 k hk (by simpa [NestedCover.gateAt] using hi)
        omega

def WireOK (x : List Bool) (gs : List Gate) (w : Nat) (P : Prop) : Prop :=
  w < x.length + gs.length ∧ ((gs.foldl stepWire x).getD w false = true ↔ P)

theorem wireOK_ext {x : List Bool} {gs gs' : List Gate} {w : Nat} {P : Prop}
    (h : WireOK x gs w P) : WireOK x (gs ++ gs') w P := by
  have hw := h.1
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  rw [List.foldl_append, foldl_stepWire_prefix _ _ (by rw [foldl_stepWire_len]; exact h.1)]
  exact h.2

theorem wireOK_iff {x : List Bool} {gs : List Gate} {w : Nat} {P Q : Prop}
    (h : WireOK x gs w P) (he : P ↔ Q) : WireOK x gs w Q :=
  ⟨h.1, h.2.trans he⟩

def addBin (n : Nat) (op : GateOp) (a b : Nat) (gs : List Gate) : Nat × List Gate :=
  (n + gs.length, gs ++ [⟨op, [a, b]⟩])

theorem addBin_good {n : Nat} (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    {a b : Nat} {gs : List Gate} (hg : GoodList n gs) (ha : a < n + gs.length) (hb : b < n + gs.length) :
    GoodList n (addBin n op a b gs).2 := by
  refine goodList_append hg ⟨⟨hop, by simp, ?_⟩, trivial⟩
  intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption

theorem addBin_and_wire {x : List Bool} {a b : Nat} {gs : List Gate} {P Q : Prop}
    (ha : WireOK x gs a P) (hb : WireOK x gs b Q) :
    let res := addBin x.length GateOp.and a b gs
    WireOK x res.2 res.1 (P ∧ Q) := by
  dsimp [addBin, WireOK]
  refine ⟨by simp, ?_⟩
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
  have hlen : (gs.foldl stepWire x).length = x.length + gs.length := foldl_stepWire_len x gs
  rw [getD_append_ge _ _ false (by rw [hlen]), hlen, Nat.sub_self]
  have hg0 : ∀ v : Bool, [v].getD 0 false = v := fun _ => rfl
  simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
    id_eq, Bool.and_true]
  rw [hg0, Bool.and_eq_true, ha.2, hb.2]

theorem addBin_or_wire {x : List Bool} {a b : Nat} {gs : List Gate} {P Q : Prop}
    (ha : WireOK x gs a P) (hb : WireOK x gs b Q) :
    let res := addBin x.length GateOp.or a b gs
    WireOK x res.2 res.1 (P ∨ Q) := by
  dsimp [addBin, WireOK]
  refine ⟨by simp, ?_⟩
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, stepWire]
  have hlen : (gs.foldl stepWire x).length = x.length + gs.length := foldl_stepWire_len x gs
  rw [getD_append_ge _ _ false (by rw [hlen]), hlen, Nat.sub_self]
  have hg0 : ∀ v : Bool, [v].getD 0 false = v := fun _ => rfl
  simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil,
    id_eq, Bool.or_false]
  rw [hg0, Bool.or_eq_true, ha.2, hb.2]

theorem len_product {α β : Type} (xs : List α) (ys : List β) :
    (List.product xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [List.product]
  | cons _ _ ih => simp [List.product, List.length_append, ih, Nat.add_one_mul, Nat.add_comm]

def foldBin (n : Nat) (op : GateOp) (acc : Nat) : List Nat → List Gate → Nat × List Gate
  | [], gs => (acc, gs)
  | w :: ws, gs =>
    let r := addBin n op acc w gs
    foldBin n op r.1 ws r.2

theorem foldBin_len (n : Nat) (op : GateOp) (acc : Nat) (ws : List Nat) (gs : List Gate) :
    (foldBin n op acc ws gs).2.length = gs.length + ws.length := by
  induction ws generalizing acc gs with
  | nil => simp [foldBin]
  | cons w ws ih => simp [foldBin, addBin, ih, Nat.add_assoc, Nat.add_comm 1]

theorem foldBin_fst_lt (n : Nat) (op : GateOp) (acc : Nat) (ws : List Nat) (gs : List Gate)
    (ha : acc < n + gs.length) :
    (foldBin n op acc ws gs).1 < n + (foldBin n op acc ws gs).2.length := by
  induction ws generalizing acc gs with
  | nil => simpa [foldBin] using ha
  | cons w ws ih =>
    dsimp [foldBin]
    exact ih (addBin n op acc w gs).1 (addBin n op acc w gs).2 (by dsimp [addBin]; simp)

theorem foldBin_ext (n : Nat) (op : GateOp) (acc : Nat) (ws : List Nat) (gs : List Gate) :
    ∃ sfx, (foldBin n op acc ws gs).2 = gs ++ sfx := by
  induction ws generalizing acc gs with
  | nil => exact ⟨[], by simp [foldBin]⟩
  | cons w ws ih =>
    obtain ⟨sfx, hs⟩ := ih (addBin n op acc w gs).1 (addBin n op acc w gs).2
    refine ⟨[⟨op, [acc, w]⟩] ++ sfx, ?_⟩
    simpa [foldBin, addBin, List.append_assoc] using hs

theorem foldBin_good {n : Nat} (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (acc : Nat) (ws : List Nat) (gs : List Gate) (hg : GoodList n gs)
    (ha : acc < n + gs.length) (hw : ∀ w ∈ ws, w < n + gs.length) :
    GoodList n (foldBin n op acc ws gs).2 := by
  induction ws generalizing acc gs with
  | nil => exact hg
  | cons w ws ih =>
    have hw0 := hw w List.mem_cons_self
    have hg1 := addBin_good op hop hg ha hw0
    have hlt1 : (addBin n op acc w gs).1 < n + (addBin n op acc w gs).2.length := by
      dsimp [addBin]; simp
    refine ih _ _ hg1 hlt1 fun u hu => ?_
    have := hw u (List.mem_cons_of_mem w hu)
    dsimp [addBin]; simp; omega

theorem foldBin_and_aux {x : List Bool} (acc : Nat) (ws : List Nat) (gs : List Gate)
    {Q : Prop} {P : Nat → Prop} (ha : WireOK x gs acc Q)
    (hw : ∀ w ∈ ws, WireOK x gs w (P w)) :
    WireOK x (foldBin x.length GateOp.and acc ws gs).2 (foldBin x.length GateOp.and acc ws gs).1
      (Q ∧ ∀ w ∈ ws, P w) := by
  induction ws generalizing acc gs Q with
  | nil => simpa [foldBin] using ha
  | cons w ws ih =>
    have hw0 := hw w List.mem_cons_self
    have hr := addBin_and_wire ha hw0
    have hw' : ∀ u ∈ ws, WireOK x (addBin x.length GateOp.and acc w gs).2 u (P u) := fun u hu =>
      wireOK_ext (hw u (List.mem_cons_of_mem w hu))
    have hih := ih _ _ hr hw'
    exact wireOK_iff hih (by simp [and_assoc])

theorem foldBin_or_aux {x : List Bool} (acc : Nat) (ws : List Nat) (gs : List Gate)
    {Q : Prop} {P : Nat → Prop} (ha : WireOK x gs acc Q)
    (hw : ∀ w ∈ ws, WireOK x gs w (P w)) :
    WireOK x (foldBin x.length GateOp.or acc ws gs).2 (foldBin x.length GateOp.or acc ws gs).1
      (Q ∨ ∃ w ∈ ws, P w) := by
  induction ws generalizing acc gs Q with
  | nil => simpa [foldBin] using ha
  | cons w ws ih =>
    have hw0 := hw w List.mem_cons_self
    have hr := addBin_or_wire ha hw0
    have hw' : ∀ u ∈ ws, WireOK x (addBin x.length GateOp.or acc w gs).2 u (P u) := fun u hu =>
      wireOK_ext (hw u (List.mem_cons_of_mem w hu))
    have hih := ih _ _ hr hw'
    exact wireOK_iff hih (by simp [or_assoc])

theorem foldBin_and_wire {x : List Bool} (cTrue : Nat) (ws : List Nat) (gs : List Gate)
    {P : Nat → Prop} (ht : WireOK x gs cTrue True) (hw : ∀ w ∈ ws, WireOK x gs w (P w)) :
    WireOK x (foldBin x.length GateOp.and cTrue ws gs).2 (foldBin x.length GateOp.and cTrue ws gs).1
      (∀ w ∈ ws, P w) :=
  wireOK_iff (foldBin_and_aux cTrue ws gs ht hw) (by simp)

theorem foldBin_or_wire {x : List Bool} (cFalse : Nat) (ws : List Nat) (gs : List Gate)
    {P : Nat → Prop} (hf : WireOK x gs cFalse False) (hw : ∀ w ∈ ws, WireOK x gs w (P w)) :
    WireOK x (foldBin x.length GateOp.or cFalse ws gs).2 (foldBin x.length GateOp.or cFalse ws gs).1
      (∃ w ∈ ws, P w) :=
  wireOK_iff (foldBin_or_aux cFalse ws gs hf hw) (by simp)

def wireOfBool (cFalse cTrue : Nat) (b : Bool) : Nat := if b then cTrue else cFalse

theorem wireOfBool_ok {x : List Bool} {gs : List Gate} {cFalse cTrue : Nat}
    (hf : WireOK x gs cFalse False) (ht : WireOK x gs cTrue True) (b : Bool) :
    WireOK x gs (wireOfBool cFalse cTrue b) (b = true) := by
  cases b <;> simpa [wireOfBool] using ‹_›

theorem wireOfBool_lt {n cFalse cTrue : Nat} (hf : cFalse < n) (ht : cTrue < n) (b : Bool) :
    wireOfBool cFalse cTrue b < n := by
  cases b <;> simp [wireOfBool, hf, ht]

theorem foldBin_or_map_aux {α : Type} {x : List Bool} (acc : Nat) (f : α → Nat) (xs : List α)
    (gs : List Gate) {Q : Prop} {P : α → Prop} (ha : WireOK x gs acc Q)
    (hw : ∀ a ∈ xs, WireOK x gs (f a) (P a)) :
    WireOK x (foldBin x.length GateOp.or acc (xs.map f) gs).2
      (foldBin x.length GateOp.or acc (xs.map f) gs).1 (Q ∨ ∃ a ∈ xs, P a) := by
  induction xs generalizing acc gs Q with
  | nil => simpa [foldBin] using ha
  | cons a xs ih =>
    have ha0 := hw a List.mem_cons_self
    have hr := addBin_or_wire ha ha0
    have hw' : ∀ b ∈ xs, WireOK x (addBin x.length GateOp.or acc (f a) gs).2 (f b) (P b) :=
      fun b hb => wireOK_ext (hw b (List.mem_cons_of_mem a hb))
    exact wireOK_iff (ih _ _ hr hw') (by simp [or_assoc])

theorem foldBin_or_map {α : Type} {x : List Bool} (cFalse : Nat) (f : α → Nat) (xs : List α)
    (gs : List Gate) {P : α → Prop} (hf : WireOK x gs cFalse False)
    (hw : ∀ a ∈ xs, WireOK x gs (f a) (P a)) :
    WireOK x (foldBin x.length GateOp.or cFalse (xs.map f) gs).2
      (foldBin x.length GateOp.or cFalse (xs.map f) gs).1 (∃ a ∈ xs, P a) :=
  wireOK_iff (foldBin_or_map_aux cFalse f xs gs hf hw) (by simp)

theorem foldBin_and_map_aux {α : Type} {x : List Bool} (acc : Nat) (f : α → Nat) (xs : List α)
    (gs : List Gate) {Q : Prop} {P : α → Prop} (ha : WireOK x gs acc Q)
    (hw : ∀ a ∈ xs, WireOK x gs (f a) (P a)) :
    WireOK x (foldBin x.length GateOp.and acc (xs.map f) gs).2
      (foldBin x.length GateOp.and acc (xs.map f) gs).1 (Q ∧ ∀ a ∈ xs, P a) := by
  induction xs generalizing acc gs Q with
  | nil => simpa [foldBin] using ha
  | cons a xs ih =>
    have ha0 := hw a List.mem_cons_self
    have hr := addBin_and_wire ha ha0
    have hw' : ∀ b ∈ xs, WireOK x (addBin x.length GateOp.and acc (f a) gs).2 (f b) (P b) :=
      fun b hb => wireOK_ext (hw b (List.mem_cons_of_mem a hb))
    exact wireOK_iff (ih _ _ hr hw') (by simp [and_assoc])

theorem foldBin_and_map {α : Type} {x : List Bool} (cTrue : Nat) (f : α → Nat) (xs : List α)
    (gs : List Gate) {P : α → Prop} (ht : WireOK x gs cTrue True)
    (hw : ∀ a ∈ xs, WireOK x gs (f a) (P a)) :
    WireOK x (foldBin x.length GateOp.and cTrue (xs.map f) gs).2
      (foldBin x.length GateOp.and cTrue (xs.map f) gs).1 (∀ a ∈ xs, P a) :=
  wireOK_iff (foldBin_and_map_aux cTrue f xs gs ht hw) (by simp)

def ofDigits (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + B * ofDigits B ds

def toDigits (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => (n % B) :: toDigits B k (n / B)

theorem ofDigits_lt {B : Nat} (ds : List Nat) (h : ∀ d ∈ ds, d < B) :
    ofDigits B ds < B ^ ds.length := by
  induction ds with
  | nil => simp [ofDigits]
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    have hds := ih fun x hx => h x (List.mem_cons_of_mem d hx)
    simp only [ofDigits, List.length_cons, pow_succ']
    nlinarith

theorem toDigits_len (B k n : Nat) : (toDigits B k n).length = k := by
  induction k generalizing n with
  | zero => simp [toDigits]
  | succ k ih => simp [toDigits, ih]

theorem toDigits_lt {B : Nat} (hB : 0 < B) (k n : Nat) : ∀ d ∈ toDigits B k n, d < B := by
  induction k generalizing n with
  | zero => simp [toDigits]
  | succ k ih =>
    intro d hd; simp [toDigits] at hd
    rcases hd with rfl | hmem
    · exact Nat.mod_lt n hB
    · exact ih (n / B) d hmem

theorem toDigits_ofDigits {B : Nat} (ds : List Nat) (h : ∀ d ∈ ds, d < B) :
    toDigits B ds.length (ofDigits B ds) = ds := by
  induction ds with
  | nil => simp [toDigits]
  | cons d ds ih =>
    have hd := h d List.mem_cons_self
    have hds := ih fun x hx => h x (List.mem_cons_of_mem d hx)
    simp only [ofDigits, List.length_cons, toDigits]
    have hB : 0 < B := by omega
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd, Nat.zero_add, hds]

theorem ofDigits_toDigits {B k n : Nat} (hn : n < B ^ k) :
    ofDigits B (toDigits B k n) = n := by
  induction k generalizing n with
  | zero => simp at hn; simp [hn, toDigits, ofDigits]
  | succ k ih =>
    have hB : 0 < B := by
      by_contra h0
      have hB0 : B = 0 := by omega
      subst hB0; simp [Nat.zero_pow (Nat.succ_pos k)] at hn
    rw [pow_succ'] at hn
    have hdiv : n / B < B ^ k := Nat.div_lt_of_lt_mul hn
    simp only [toDigits, ofDigits, ih hdiv]
    rw [Nat.add_comm]; exact Nat.div_add_mod n B

open PEqualNP.Outside.L_lib_1947.dp

def encStList {s D : Nat} (st : DPState s D) : List Nat :=
  List.ofFn (fun j : Fin (s + 1) => (st.hL j 0).val) ++
  List.ofFn (fun j : Fin (s + 1) => (st.hL j 1).val) ++
  List.ofFn (fun j : Fin (s + 1) => (st.hC j 0).val) ++
  List.ofFn (fun j : Fin (s + 1) => (st.hC j 1).val) ++
  List.ofFn (fun j : Fin (s + 1) => (st.m j).val)

theorem encStList_len {s D : Nat} (st : DPState s D) :
    (encStList st).length = 5 * (s + 1) := by
  dsimp [encStList]
  simp only [List.length_append, List.length_ofFn]
  omega

theorem encStList_lt {s D : Nat} (st : DPState s D) :
    ∀ d ∈ encStList st, d < 11 * (D + 1) := by
  intro d hd
  dsimp [encStList] at hd
  simp only [List.mem_append, List.mem_ofFn] at hd
  rcases hd with (((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩ <;> omega

def encSt (s D : Nat) (st : DPState s D) : Fin ((11 * (D + 1)) ^ (5 * (s + 1))) :=
  ⟨ofDigits (11 * (D + 1)) (encStList st), by
    rw [← encStList_len st]
    exact ofDigits_lt (encStList st) (encStList_lt st)⟩

def validIdx (s D : Nat) (idx : Fin ((11 * (D + 1)) ^ (5 * (s + 1)))) : Bool :=
  let ds := toDigits (11 * (D + 1)) (5 * (s + 1)) idx.val
  (List.finRange (s + 1)).all fun j : Fin (s + 1) =>
    decide (ds.getD j.val 0 < 10 * D + 6) &&
    decide (ds.getD (s + 1 + j.val) 0 < 10 * D + 6) &&
    decide (ds.getD (2 * (s + 1) + j.val) 0 < 10 * D + 6) &&
    decide (ds.getD (3 * (s + 1) + j.val) 0 < 10 * D + 6) &&
    decide (ds.getD (4 * (s + 1) + j.val) 0 < 2 * D + 1)

def decSt (s D : Nat) (idx : Fin ((11 * (D + 1)) ^ (5 * (s + 1)))) : DPState s D :=
  let ds := toDigits (11 * (D + 1)) (5 * (s + 1)) idx.val
  { hL := fun j c => if c.val = 0
      then ⟨min (ds.getD j.val 0) (10 * D + 5), by omega⟩
      else ⟨min (ds.getD (s + 1 + j.val) 0) (10 * D + 5), by omega⟩
    hC := fun j c => if c.val = 0
      then ⟨min (ds.getD (2 * (s + 1) + j.val) 0) (10 * D + 5), by omega⟩
      else ⟨min (ds.getD (3 * (s + 1) + j.val) 0) (10 * D + 5), by omega⟩
    m := fun j => ⟨min (ds.getD (4 * (s + 1) + j.val) 0) (2 * D), by omega⟩ }

theorem getD_encStList {s D : Nat} (st : DPState s D) (j : Fin (s + 1)) :
    (encStList st).getD j.val 0 = (st.hL j 0).val ∧
    (encStList st).getD (s + 1 + j.val) 0 = (st.hL j 1).val ∧
    (encStList st).getD (2 * (s + 1) + j.val) 0 = (st.hC j 0).val ∧
    (encStList st).getD (3 * (s + 1) + j.val) 0 = (st.hC j 1).val ∧
    (encStList st).getD (4 * (s + 1) + j.val) 0 = (st.m j).val := by
  have hj := j.isLt
  have l1 : (List.ofFn (fun j : Fin (s + 1) => (st.hL j 0).val)).length = s + 1 := List.length_ofFn
  have l2 : (List.ofFn (fun j : Fin (s + 1) => (st.hL j 1).val)).length = s + 1 := List.length_ofFn
  have l3 : (List.ofFn (fun j : Fin (s + 1) => (st.hC j 0).val)).length = s + 1 := List.length_ofFn
  have l4 : (List.ofFn (fun j : Fin (s + 1) => (st.hC j 1).val)).length = s + 1 := List.length_ofFn
  have g0 : ∀ (f : Fin (s + 1) → Nat), (List.ofFn f).getD j.val 0 = f j := fun f => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [hj]
  dsimp [encStList]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.append_assoc]
    rw [getD_append_lt _ _ 0 (by rw [l1]; omega), g0]
  · simp only [List.append_assoc]
    rw [getD_append_ge _ _ 0 (by rw [l1]; omega), l1, Nat.add_sub_cancel_left]
    rw [getD_append_lt _ _ 0 (by rw [l2]; omega), g0]
  · simp only [List.append_assoc]
    rw [getD_append_ge _ _ 0 (by rw [l1]; omega), l1]
    rw [getD_append_ge _ _ 0 (by rw [l2]; omega), l2]
    rw [getD_append_lt _ _ 0 (by rw [l3]; omega), show 2 * (s + 1) + j.val - (s + 1) - (s + 1) = j.val by omega, g0]
  · simp only [List.append_assoc]
    rw [getD_append_ge _ _ 0 (by rw [l1]; omega), l1]
    rw [getD_append_ge _ _ 0 (by rw [l2]; omega), l2]
    rw [getD_append_ge _ _ 0 (by rw [l3]; omega), l3]
    rw [getD_append_lt _ _ 0 (by rw [l4]; omega), show 3 * (s + 1) + j.val - (s + 1) - (s + 1) - (s + 1) = j.val by omega, g0]
  · simp only [List.append_assoc]
    rw [getD_append_ge _ _ 0 (by rw [l1]; omega), l1]
    rw [getD_append_ge _ _ 0 (by rw [l2]; omega), l2]
    rw [getD_append_ge _ _ 0 (by rw [l3]; omega), l3]
    rw [getD_append_ge _ _ 0 (by rw [l4]; omega), l4]
    rw [show 4 * (s + 1) + j.val - (s + 1) - (s + 1) - (s + 1) - (s + 1) = j.val by omega, g0]

theorem dpState_ext {s D : Nat} {a b : DPState s D}
    (hL : ∀ j c, a.hL j c = b.hL j c) (hC : ∀ j c, a.hC j c = b.hC j c) (hm : ∀ j, a.m j = b.m j) :
    a = b := by
  cases a; cases b; congr 1
  · exact funext fun j => funext fun c => hL j c
  · exact funext fun j => funext fun c => hC j c
  · exact funext hm

theorem decSt_encSt (s D : Nat) (st : DPState s D) :
    validIdx s D (encSt s D st) = true ∧ decSt s D (encSt s D st) = st := by
  have hdig : toDigits (11 * (D + 1)) (5 * (s + 1)) (encSt s D st).val = encStList st := by
    dsimp [encSt]; rw [← encStList_len st]; exact toDigits_ofDigits _ (encStList_lt st)
  constructor
  · dsimp [validIdx]; rw [hdig, List.all_eq_true]
    intro j _
    have hg := getD_encStList st j
    simp only [Bool.and_eq_true, decide_eq_true_eq, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2]
    exact ⟨⟨⟨⟨(st.hL j 0).isLt, (st.hL j 1).isLt⟩, (st.hC j 0).isLt⟩, (st.hC j 1).isLt⟩, (st.m j).isLt⟩
  · apply dpState_ext
    · intro j c; have hg := getD_encStList st j
      have h0 := (st.hL j 0).isLt; have h1 := (st.hL j 1).isLt
      fin_cases c <;> apply Fin.ext <;> dsimp [decSt] <;> rw [hdig]
      · simp only [Fin.val_zero, ite_true, Fin.val_mk, hg.1]; omega
      · simp only [Fin.val_one, Nat.one_ne_zero, ite_false, Fin.val_mk, hg.2.1]; omega
    · intro j c; have hg := getD_encStList st j
      have h0 := (st.hC j 0).isLt; have h1 := (st.hC j 1).isLt
      fin_cases c <;> apply Fin.ext <;> dsimp [decSt] <;> rw [hdig]
      · simp only [Fin.val_zero, ite_true, Fin.val_mk, hg.2.2.1]; omega
      · simp only [Fin.val_one, Nat.one_ne_zero, ite_false, Fin.val_mk, hg.2.2.2.1]; omega
    · intro j; have hg := getD_encStList st j
      have hm := (st.m j).isLt
      apply Fin.ext; dsimp [decSt]; rw [hdig]; simp only [Fin.val_mk, hg.2.2.2.2]; omega

theorem encSt_decSt (s D : Nat) (idx : Fin ((11 * (D + 1)) ^ (5 * (s + 1))))
    (hv : validIdx s D idx = true) : encSt s D (decSt s D idx) = idx := by
  dsimp [validIdx] at hv
  rw [List.all_eq_true] at hv
  have hlen : (toDigits (11 * (D + 1)) (5 * (s + 1)) idx.val).length = 5 * (s + 1) := toDigits_len _ _ _
  have heq : encStList (decSt s D idx) = toDigits (11 * (D + 1)) (5 * (s + 1)) idx.val := by
    apply List.ext_getElem (by rw [encStList_len, hlen])
    intro q hq1 hq2
    have hq : q < 5 * (s + 1) := by rwa [encStList_len] at hq1
    have hget : ∀ ds : List Nat, (h : q < ds.length) → ds[q]'h = ds.getD q 0 := fun ds h => by
      simp [List.getD, h]
    rw [hget _ hq1, hget _ hq2]
    have hq_div : q % (s + 1) < s + 1 := Nat.mod_lt q (Nat.succ_pos s)
    let j : Fin (s + 1) := ⟨q % (s + 1), hq_div⟩
    have hvj := hv j (List.mem_finRange j)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvj
    have hg := getD_encStList (decSt s D idx) j
    have hq_k : q / (s + 1) < 5 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos s)).mpr (by omega)
    have hdecomp : q = (q / (s + 1)) * (s + 1) + j.val := by
      have := Nat.div_add_mod q (s + 1); rw [Nat.mul_comm] at this; exact this.symm
    have hlt5 : ∀ m : Nat, m < 5 → m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by decide
    rcases hlt5 (q / (s + 1)) hq_k with h | h | h | h | h
    · have hq' : q = j.val := by rw [hdecomp, h]; omega
      rw [hq', hg.1]; dsimp [decSt]; exact Nat.min_eq_left (by omega)
    · have hq' : q = s + 1 + j.val := by rw [hdecomp, h]; omega
      rw [hq', hg.2.1]; dsimp [decSt]; exact Nat.min_eq_left (by omega)
    · have hq' : q = 2 * (s + 1) + j.val := by rw [hdecomp, h]
      rw [hq', hg.2.2.1]; dsimp [decSt]; exact Nat.min_eq_left (by omega)
    · have hq' : q = 3 * (s + 1) + j.val := by rw [hdecomp, h]
      rw [hq', hg.2.2.2.1]; dsimp [decSt]; exact Nat.min_eq_left (by omega)
    · have hq' : q = 4 * (s + 1) + j.val := by rw [hdecomp, h]
      rw [hq', hg.2.2.2.2]; dsimp [decSt]; exact Nat.min_eq_left (by omega)
  apply Fin.ext
  dsimp [encSt]
  rw [heq, ofDigits_toDigits idx.isLt]

def mapBuild {α : Type} [DecidableEq α] (fn : α → List Gate → Nat × List Gate) :
    List α → List Gate → (α → Nat) × List Gate
  | [], gs => (fun _ => 0, gs)
  | k :: ks, gs =>
    let r1 := fn k gs
    let r2 := mapBuild fn ks r1.2
    (fun x => if x = k then r1.1 else r2.1 x, r2.2)

theorem mapBuild_ext {α : Type} [DecidableEq α] (fn : α → List Gate → Nat × List Gate)
    (hext : ∀ k gs, ∃ sfx, (fn k gs).2 = gs ++ sfx) (ks : List α) (gs : List Gate) :
    ∃ sfx, (mapBuild fn ks gs).2 = gs ++ sfx := by
  induction ks generalizing gs with
  | nil => exact ⟨[], by simp [mapBuild]⟩
  | cons k ks ih =>
    obtain ⟨s1, hs1⟩ := hext k gs
    obtain ⟨s2, hs2⟩ := ih (fn k gs).2
    refine ⟨s1 ++ s2, ?_⟩
    simpa [mapBuild, hs1, List.append_assoc] using hs2

theorem mapBuild_len {α : Type} [DecidableEq α] (fn : α → List Gate → Nat × List Gate) (B : Nat)
    (hlen : ∀ k gs, (fn k gs).2.length ≤ gs.length + B) (ks : List α) (gs : List Gate) :
    (mapBuild fn ks gs).2.length ≤ gs.length + ks.length * B := by
  induction ks generalizing gs with
  | nil => simp [mapBuild]
  | cons k ks ih =>
    have h1 := hlen k gs
    have h2 := ih (fn k gs).2
    simp only [mapBuild, List.length_cons, Nat.add_one_mul]
    omega

theorem mapBuild_good {α : Type} [DecidableEq α] (n : Nat) (fn : α → List Gate → Nat × List Gate)
    (hgood : ∀ k gs, GoodList n gs → GoodList n (fn k gs).2)
    (ks : List α) (gs : List Gate) (hg : GoodList n gs) :
    GoodList n (mapBuild fn ks gs).2 := by
  induction ks generalizing gs with
  | nil => exact hg
  | cons k ks ih => exact ih _ (hgood k gs hg)

theorem mapBuild_wire {α : Type} [DecidableEq α] {x : List Bool}
    (fn : α → List Gate → Nat × List Gate) (P : α → Prop) (gs0 : List Gate)
    (hext : ∀ k gs, ∃ sfx, (fn k gs).2 = gs ++ sfx)
    (hwire : ∀ k gs, (∃ sfx, gs = gs0 ++ sfx) → WireOK x (fn k gs).2 (fn k gs).1 (P k))
    (ks : List α) (gs : List Gate) (hpre : ∃ sfx, gs = gs0 ++ sfx) :
    ∀ k ∈ ks, WireOK x (mapBuild fn ks gs).2 ((mapBuild fn ks gs).1 k) (P k) := by
  induction ks generalizing gs with
  | nil => intro k hk; cases hk
  | cons k0 ks ih =>
    intro k hk
    have h1 := hwire k0 gs hpre
    obtain ⟨s1, hs1⟩ := hext k0 gs
    obtain ⟨s0, hs0⟩ := hpre
    have hpre1 : ∃ sfx, (fn k0 gs).2 = gs0 ++ sfx := ⟨s0 ++ s1, by rw [hs1, hs0, List.append_assoc]⟩
    obtain ⟨s2, hs2⟩ := mapBuild_ext fn hext ks (fn k0 gs).2
    dsimp [mapBuild]
    by_cases e : k = k0
    · subst e; simp only [if_pos rfl]
      rw [hs2]; exact wireOK_ext h1
    · simp only [if_neg e]
      exact ih (fn k0 gs).2 hpre1 k ((List.mem_cons.mp hk).resolve_left e)

def gapStep (n cFalse M : Nat) (wAllow : Fin 3 → Nat) (prev : Fin M × Fin M → Nat)
    (p : Fin M × Fin M) (gs : List Gate) : Nat × List Gate :=
  let preds := (List.finRange M).filter fun c => decide (Int.natAbs ((p.2.val : Int) - (c.val : Int)) = 1)
  let r1 := foldBin n GateOp.or cFalse (preds.map fun c => prev (p.1, c)) gs
  addBin n GateOp.and r1.1 (wAllow (cMod p.2.val)) r1.2

def buildGapTable (n cFalse M : Nat) (wAllow : Nat → Fin 3 → Nat) :
    Nat → List Gate → (Fin M × Fin M → Nat) × List Gate
  | 0, gs => (fun p => if p.1 = p.2 then wAllow 0 (cMod p.1.val) else cFalse, gs)
  | k + 1, gs =>
    let r := buildGapTable n cFalse M wAllow k gs
    mapBuild (gapStep n cFalse M (wAllow (k + 1)) r.1) (List.product (List.finRange M) (List.finRange M)) r.2

theorem mapBuild_lt {α : Type} [DecidableEq α] (n : Nat) (fn : α → List Gate → Nat × List Gate)
    (hext : ∀ k gs, ∃ sfx, (fn k gs).2 = gs ++ sfx)
    (hlt : ∀ k gs, (fn k gs).1 < n + (fn k gs).2.length)
    (ks : List α) (gs : List Gate) :
    ∀ k ∈ ks, (mapBuild fn ks gs).1 k < n + (mapBuild fn ks gs).2.length := by
  induction ks generalizing gs with
  | nil => intro k hk; cases hk
  | cons k0 ks ih =>
    intro k hk
    obtain ⟨s2, hs2⟩ := mapBuild_ext fn hext ks (fn k0 gs).2
    dsimp [mapBuild]
    by_cases e : k = k0
    · rw [if_pos e, hs2, List.length_append]
      have := hlt k0 gs; omega
    · rw [if_neg e]
      exact ih (fn k0 gs).2 k ((List.mem_cons.mp hk).resolve_left e)

theorem gapStep_ext (n cFalse M : Nat) (wAllow : Fin 3 → Nat) (prev : Fin M × Fin M → Nat)
    (p : Fin M × Fin M) (gs : List Gate) :
    ∃ sfx, (gapStep n cFalse M wAllow prev p gs).2 = gs ++ sfx := by
  dsimp [gapStep]
  let preds := (List.finRange M).filter fun c => decide (Int.natAbs ((p.2.val : Int) - c.val) = 1)
  let r1 := foldBin n GateOp.or cFalse (preds.map fun c => prev (p.1, c)) gs
  obtain ⟨s1, hs1⟩ := foldBin_ext n GateOp.or cFalse (preds.map fun c => prev (p.1, c)) gs
  refine ⟨s1 ++ [⟨GateOp.and, [r1.1, wAllow (cMod p.2.val)]⟩], ?_⟩
  change (addBin n GateOp.and r1.1 (wAllow (cMod p.2.val)) r1.2).2 = gs ++ (s1 ++ [⟨GateOp.and, [r1.1, wAllow (cMod p.2.val)]⟩])
  dsimp [addBin]; rw [hs1, List.append_assoc]

theorem gapStep_len (n cFalse M : Nat) (wAllow : Fin 3 → Nat) (prev : Fin M × Fin M → Nat)
    (p : Fin M × Fin M) (gs : List Gate) :
    (gapStep n cFalse M wAllow prev p gs).2.length ≤ gs.length + (M + 1) := by
  dsimp [gapStep, addBin]
  rw [List.length_append, List.length_singleton, foldBin_len, List.length_map]
  have h1 : ((List.finRange M).filter fun c => decide (Int.natAbs ((p.2.val : Int) - c.val) = 1)).length ≤ M :=
    (List.length_filter_le _ _).trans (by simp)
  omega

theorem gapStep_fst_lt (n cFalse M : Nat) (wAllow : Fin 3 → Nat) (prev : Fin M × Fin M → Nat)
    (p : Fin M × Fin M) (gs : List Gate) :
    (gapStep n cFalse M wAllow prev p gs).1 < n + (gapStep n cFalse M wAllow prev p gs).2.length := by
  dsimp [gapStep, addBin]; simp

theorem gapStep_good (n cFalse M : Nat) (wAllow : Fin 3 → Nat) (prev : Fin M × Fin M → Nat)
    (hcF : cFalse < n) (hwA : ∀ c, wAllow c < n)
    (p : Fin M × Fin M) (gs : List Gate) (hg : GoodList n gs) (hpv : ∀ q, prev q < n + gs.length) :
    GoodList n (gapStep n cFalse M wAllow prev p gs).2 := by
  dsimp [gapStep]
  let ws := List.map (fun c => prev (p.1, c))
    ((List.finRange M).filter fun c => decide (Int.natAbs ((p.2.val : Int) - c.val) = 1))
  have hf1 := foldBin_good GateOp.or (Or.inr rfl) cFalse ws gs hg (by omega)
    (fun w hw => by rw [List.mem_map] at hw; rcases hw with ⟨c, _, rfl⟩; exact hpv _)
  have hlt1 := foldBin_fst_lt n GateOp.or cFalse ws gs (by omega)
  refine addBin_good GateOp.and (Or.inl rfl) hf1 hlt1 ?_
  have := foldBin_len n GateOp.or cFalse ws gs
  have hwa := hwA (cMod p.2.val); omega

theorem gapStep_wire {x : List Bool} {cFalse M k : Nat} {allow : Nat → Fin 3 → Bool}
    {wAllow : Fin 3 → Nat} {prev : Fin M × Fin M → Nat} (gs0 : List Gate)
    (hcF : WireOK x gs0 cFalse False)
    (hwA : ∀ c, WireOK x gs0 (wAllow c) (allow (k + 1) c = true))
    (hpv : ∀ q, WireOK x gs0 (prev q) (GapPath M allow k q.1 q.2))
    (p : Fin M × Fin M) (gs : List Gate) (hpre : ∃ sfx, gs = gs0 ++ sfx) :
    WireOK x (gapStep x.length cFalse M wAllow prev p gs).2
      (gapStep x.length cFalse M wAllow prev p gs).1 (GapPath M allow (k + 1) p.1 p.2) := by
  obtain ⟨sfx, rfl⟩ := hpre
  dsimp [gapStep]
  have hf := foldBin_or_map cFalse (fun c => prev (p.1, c))
    ((List.finRange M).filter fun c => decide (Int.natAbs ((p.2.val : Int) - c.val) = 1))
    (gs0 ++ sfx) (wireOK_ext hcF) (fun c _ => wireOK_ext (hpv (p.1, c)))
  obtain ⟨s1, hs1⟩ := foldBin_ext x.length GateOp.or cFalse
    (List.map (fun c => prev (p.1, c)) ((List.finRange M).filter fun c => decide (Int.natAbs ((p.2.val : Int) - c.val) = 1)))
    (gs0 ++ sfx)
  have ha : WireOK x (foldBin x.length GateOp.or cFalse
      (List.map (fun c => prev (p.1, c)) ((List.finRange M).filter fun c => decide (Int.natAbs ((p.2.val : Int) - c.val) = 1)))
      (gs0 ++ sfx)).2 (wAllow (cMod p.2.val)) (allow (k + 1) (cMod p.2.val) = true) := by
    rw [hs1, List.append_assoc]; exact wireOK_ext (hwA (cMod p.2.val))
  have hr := addBin_and_wire hf ha
  refine wireOK_iff hr ?_
  simp only [GapPath, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨c, hc1, hc2⟩, h3⟩; exact ⟨c, hc2, hc1, h3⟩
  · rintro ⟨c, hc1, hc2, h3⟩; exact ⟨⟨c, hc2, hc1⟩, h3⟩

theorem buildGapTable_ext (n cFalse M : Nat) (wAllow : Nat → Fin 3 → Nat) (k : Nat) (gs : List Gate) :
    ∃ sfx, (buildGapTable n cFalse M wAllow k gs).2 = gs ++ sfx := by
  induction k generalizing gs with
  | zero => exact ⟨[], by simp [buildGapTable]⟩
  | succ k ih =>
    obtain ⟨s1, hs1⟩ := ih gs
    obtain ⟨s2, hs2⟩ := mapBuild_ext (gapStep n cFalse M (wAllow (k + 1)) (buildGapTable n cFalse M wAllow k gs).1)
      (gapStep_ext n cFalse M (wAllow (k + 1)) _)
      (List.product (List.finRange M) (List.finRange M)) (buildGapTable n cFalse M wAllow k gs).2
    exact ⟨s1 ++ s2, by simpa [buildGapTable, hs1, List.append_assoc] using hs2⟩

theorem buildGapTable_len (n cFalse M : Nat) (wAllow : Nat → Fin 3 → Nat) (k : Nat) (gs : List Gate) :
    (buildGapTable n cFalse M wAllow k gs).2.length ≤ gs.length + k * (M * M * (M + 1)) := by
  induction k generalizing gs with
  | zero => simp [buildGapTable]
  | succ k ih =>
    have h1 := ih gs
    have h2 := mapBuild_len (gapStep n cFalse M (wAllow (k + 1)) (buildGapTable n cFalse M wAllow k gs).1)
      (M + 1) (gapStep_len n cFalse M (wAllow (k + 1)) _)
      (List.product (List.finRange M) (List.finRange M)) (buildGapTable n cFalse M wAllow k gs).2
    have hl : (List.product (List.finRange M) (List.finRange M)).length = M * M := by
      simp [len_product]
    rw [hl] at h2
    dsimp [buildGapTable]; rw [Nat.add_one_mul]; omega

theorem buildGapTable_good_lt (n cFalse M : Nat) (wAllow : Nat → Fin 3 → Nat)
    (hcF : cFalse < n) (hwA : ∀ t c, wAllow t c < n) (k : Nat) (gs : List Gate) (hg : GoodList n gs) :
    GoodList n (buildGapTable n cFalse M wAllow k gs).2 ∧
    ∀ q, (buildGapTable n cFalse M wAllow k gs).1 q < n + (buildGapTable n cFalse M wAllow k gs).2.length := by
  induction k with
  | zero =>
    refine ⟨hg, fun q => ?_⟩
    dsimp [buildGapTable]; split_ifs
    · exact Nat.lt_of_lt_of_le (hwA 0 _) (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le hcF (Nat.le_add_right _ _)
  | succ k ih =>
    obtain ⟨hg0, hlt0⟩ := ih
    dsimp [buildGapTable]
    have hgood : ∀ p gs', GoodList n gs' →
        (∃ sfx, gs' = (buildGapTable n cFalse M wAllow k gs).2 ++ sfx) →
        GoodList n (gapStep n cFalse M (wAllow (k + 1)) (buildGapTable n cFalse M wAllow k gs).1 p gs').2 := by
      intro p gs' hgg ⟨sfx, hsfx⟩
      refine gapStep_good n cFalse M (wAllow (k + 1)) _ hcF (hwA (k + 1)) p gs' hgg fun q => ?_
      rw [hsfx, List.length_append]; exact Nat.lt_of_lt_of_le (hlt0 q) (by omega)
    have haux : ∀ ks gs', GoodList n gs' →
        (∃ sfx, gs' = (buildGapTable n cFalse M wAllow k gs).2 ++ sfx) →
        GoodList n (mapBuild (gapStep n cFalse M (wAllow (k + 1))
          (buildGapTable n cFalse M wAllow k gs).1) ks gs').2 := by
      intro ks
      induction ks with
      | nil => intro gs' hgg _; exact hgg
      | cons p ks' ihks =>
        intro gs' hgg hpre
        obtain ⟨sfx, hsfx⟩ := hpre
        obtain ⟨s1, hs1⟩ := gapStep_ext n cFalse M (wAllow (k + 1))
          (buildGapTable n cFalse M wAllow k gs).1 p gs'
        exact ihks _ (hgood p gs' hgg ⟨sfx, hsfx⟩) ⟨sfx ++ s1, by rw [hs1, hsfx, List.append_assoc]⟩
    refine ⟨haux _ _ hg0 ⟨[], by simp⟩, fun q => ?_⟩
    exact mapBuild_lt n _ (gapStep_ext n cFalse M (wAllow (k + 1)) _)
      (gapStep_fst_lt n cFalse M (wAllow (k + 1)) _)
      (List.product (List.finRange M) (List.finRange M))
      (buildGapTable n cFalse M wAllow k gs).2 q
      (List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩)

theorem buildGapTable_wire {x : List Bool} {cFalse M : Nat} {allow : Nat → Fin 3 → Bool}
    {wAllow : Nat → Fin 3 → Nat} (gs0 : List Gate)
    (hcF : WireOK x gs0 cFalse False)
    (hwA : ∀ t c, WireOK x gs0 (wAllow t c) (allow t c = true))
    (k : Nat) :
    ∀ q, WireOK x (buildGapTable x.length cFalse M wAllow k gs0).2
      ((buildGapTable x.length cFalse M wAllow k gs0).1 q) (GapPath M allow k q.1 q.2) := by
  induction k with
  | zero =>
    intro q; dsimp [buildGapTable]
    by_cases e : q.1 = q.2
    · simp only [if_pos e]; exact wireOK_iff (hwA 0 (cMod q.1.val)) (by simp [GapPath, e])
    · simp only [if_neg e]; exact wireOK_iff hcF (by simp [GapPath, e])
  | succ k ih =>
    intro q
    obtain ⟨sk, hsk⟩ := buildGapTable_ext x.length cFalse M wAllow k gs0
    let gsk := (buildGapTable x.length cFalse M wAllow k gs0).2
    have hpre : ∃ sfx, gsk = gsk ++ sfx := ⟨[], by simp⟩
    have hcFk : WireOK x gsk cFalse False := by dsimp [gsk]; rw [hsk]; exact wireOK_ext hcF
    have hwAk : ∀ c, WireOK x gsk (wAllow (k + 1) c) (allow (k + 1) c = true) := fun c => by
      dsimp [gsk]; rw [hsk]; exact wireOK_ext (hwA (k + 1) c)
    have hw := mapBuild_wire (gapStep x.length cFalse M (wAllow (k + 1)) (buildGapTable x.length cFalse M wAllow k gs0).1)
      (fun p : Fin M × Fin M => GapPath M allow (k + 1) p.1 p.2) gsk
      (gapStep_ext x.length cFalse M (wAllow (k + 1)) _)
      (fun p gs' hpre' => gapStep_wire gsk hcFk hwAk ih p gs' hpre')
      (List.product (List.finRange M) (List.finRange M)) gsk hpre
    exact hw q (List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩)

abbrev Quad (M : Nat) := Fin M × Fin M × Fin M × Fin M

def all4 (M : Nat) : List (Quad M) :=
  List.product (List.finRange M) (List.product (List.finRange M) (List.product (List.finRange M) (List.finRange M)))

theorem all4_len (M : Nat) : (all4 M).length = M * M * M * M := by
  simp [all4, len_product, Nat.mul_assoc]

theorem mem_all4 {M : Nat} (q : Quad M) : q ∈ all4 M := by
  rcases q with ⟨a, b, c, d⟩
  simp [all4, List.mem_product]

def bandInitStep (n cFalse M len : Nat) (w0 w1 : Fin 3 → Nat) (q : Quad M) (gs : List Gate) :
    Nat × List Gate :=
  if q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2 ∧ Int.natAbs ((q.1.val : Int) - q.2.1.val) ≤ len then
    addBin n GateOp.and (w0 (cMod q.1.val)) (w1 (cMod q.2.1.val)) gs
  else (cFalse, gs)

def bandStep (n cFalse M len : Nat) (w0 w1 : Fin 3 → Nat) (prev : Quad M → Nat)
    (q : Quad M) (gs : List Gate) : Nat × List Gate :=
  if Int.natAbs ((q.2.2.1.val : Int) - q.2.2.2.val) ≤ len then
    let preds := (List.product (List.finRange M) (List.finRange M)).filter fun p =>
      decide (Int.natAbs ((q.2.2.1.val : Int) - p.1.val) = 1) &&
      decide (Int.natAbs ((q.2.2.2.val : Int) - p.2.val) = 1)
    let r1 := foldBin n GateOp.or cFalse (preds.map fun p => prev (q.1, q.2.1, p.1, p.2)) gs
    let r2 := addBin n GateOp.and (w0 (cMod q.2.2.1.val)) (w1 (cMod q.2.2.2.val)) r1.2
    addBin n GateOp.and r2.1 r1.1 r2.2
  else (cFalse, gs)

def buildBandTable (n cFalse M len : Nat) (w0 w1 : Nat → Fin 3 → Nat) :
    Nat → List Gate → (Quad M → Nat) × List Gate
  | 0, gs => mapBuild (bandInitStep n cFalse M len (w0 0) (w1 0)) (all4 M) gs
  | k + 1, gs =>
    let r := buildBandTable n cFalse M len w0 w1 k gs
    mapBuild (bandStep n cFalse M len (w0 (k + 1)) (w1 (k + 1)) r.1) (all4 M) r.2

theorem bandInitStep_ext (n cFalse M len : Nat) (w0 w1 : Fin 3 → Nat) (q : Quad M) (gs : List Gate) :
    ∃ sfx, (bandInitStep n cFalse M len w0 w1 q gs).2 = gs ++ sfx := by
  dsimp [bandInitStep]; split_ifs
  · exact ⟨[⟨GateOp.and, [w0 (cMod q.1.val), w1 (cMod q.2.1.val)]⟩], rfl⟩
  · exact ⟨[], by simp⟩

theorem bandInitStep_len (n cFalse M len : Nat) (w0 w1 : Fin 3 → Nat) (q : Quad M) (gs : List Gate) :
    (bandInitStep n cFalse M len w0 w1 q gs).2.length ≤ gs.length + 1 := by
  dsimp [bandInitStep, addBin]; split_ifs <;> simp

theorem bandInitStep_fst_lt (n cFalse M len : Nat) (w0 w1 : Fin 3 → Nat) (hcF : cFalse < n)
    (q : Quad M) (gs : List Gate) :
    (bandInitStep n cFalse M len w0 w1 q gs).1 < n + (bandInitStep n cFalse M len w0 w1 q gs).2.length := by
  dsimp [bandInitStep, addBin]; split_ifs <;> simp <;> omega

theorem bandInitStep_good (n cFalse M len : Nat) (w0 w1 : Fin 3 → Nat)
    (hw0 : ∀ c, w0 c < n) (hw1 : ∀ c, w1 c < n) (q : Quad M) (gs : List Gate) (hg : GoodList n gs) :
    GoodList n (bandInitStep n cFalse M len w0 w1 q gs).2 := by
  dsimp [bandInitStep]; split_ifs
  · exact addBin_good GateOp.and (Or.inl rfl) hg (Nat.lt_of_lt_of_le (hw0 _) (Nat.le_add_right _ _))
      (Nat.lt_of_lt_of_le (hw1 _) (Nat.le_add_right _ _))
  · exact hg

theorem bandInitStep_wire {x : List Bool} {cFalse M len : Nat} {allow0 allow1 : Nat → Fin 3 → Bool}
    {w0 w1 : Fin 3 → Nat} (gs0 : List Gate)
    (hcF : WireOK x gs0 cFalse False)
    (hw0 : ∀ c, WireOK x gs0 (w0 c) (allow0 0 c = true))
    (hw1 : ∀ c, WireOK x gs0 (w1 c) (allow1 0 c = true))
    (q : Quad M) (gs : List Gate) (hpre : ∃ sfx, gs = gs0 ++ sfx) :
    WireOK x (bandInitStep x.length cFalse M len w0 w1 q gs).2
      (bandInitStep x.length cFalse M len w0 w1 q gs).1
      (BandPath M len allow0 allow1 q.1 q.2.1 0 q.2.2.1 q.2.2.2) := by
  obtain ⟨sfx, rfl⟩ := hpre
  dsimp [bandInitStep]; split_ifs with h
  · have hr := addBin_and_wire (wireOK_ext (gs' := sfx) (hw0 (cMod q.1.val))) (wireOK_ext (gs' := sfx) (hw1 (cMod q.2.1.val)))
    refine wireOK_iff hr ?_
    simp [BandPath, h.1.symm, h.2.1.symm, h.2.2]
  · refine wireOK_iff (wireOK_ext (gs' := sfx) hcF) ?_
    simp only [BandPath]; constructor
    · intro hf; cases hf
    · rintro ⟨e1, e2, _, _, hd⟩; exact h ⟨e1.symm, e2.symm, hd⟩

theorem bandStep_ext (n cFalse M len : Nat) (w0 w1 : Fin 3 → Nat) (prev : Quad M → Nat)
    (q : Quad M) (gs : List Gate) :
    ∃ sfx, (bandStep n cFalse M len w0 w1 prev q gs).2 = gs ++ sfx := by
  dsimp [bandStep]; split_ifs
  · let preds := (List.product (List.finRange M) (List.finRange M)).filter fun p =>
      decide (Int.natAbs ((q.2.2.1.val : Int) - p.1.val) = 1) &&
      decide (Int.natAbs ((q.2.2.2.val : Int) - p.2.val) = 1)
    let r1 := foldBin n GateOp.or cFalse (preds.map fun p => prev (q.1, q.2.1, p.1, p.2)) gs
    let r2 := addBin n GateOp.and (w0 (cMod q.2.2.1.val)) (w1 (cMod q.2.2.2.val)) r1.2
    obtain ⟨s1, hs1⟩ := foldBin_ext n GateOp.or cFalse (preds.map fun p => prev (q.1, q.2.1, p.1, p.2)) gs
    refine ⟨s1 ++ [⟨GateOp.and, [w0 (cMod q.2.2.1.val), w1 (cMod q.2.2.2.val)]⟩,
      ⟨GateOp.and, [r2.1, r1.1]⟩], ?_⟩
    change (addBin n GateOp.and r2.1 r1.1 r2.2).2 = _
    dsimp [addBin, r2]; rw [hs1]; simp [List.append_assoc]
  · exact ⟨[], by simp⟩

theorem bandStep_len (n cFalse M len : Nat) (w0 w1 : Fin 3 → Nat) (prev : Quad M → Nat)
    (q : Quad M) (gs : List Gate) :
    (bandStep n cFalse M len w0 w1 prev q gs).2.length ≤ gs.length + (M * M + 2) := by
  dsimp [bandStep]; split_ifs
  · dsimp [addBin]
    rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton, foldBin_len, List.length_map]
    have h1 : ((List.product (List.finRange M) (List.finRange M)).filter fun p : Fin M × Fin M =>
        decide (Int.natAbs ((q.2.2.1.val : Int) - p.1.val) = 1) &&
        decide (Int.natAbs ((q.2.2.2.val : Int) - p.2.val) = 1)).length ≤ M * M := by
      have hl := List.length_filter_le (fun p : Fin M × Fin M =>
        decide (Int.natAbs ((q.2.2.1.val : Int) - p.1.val) = 1) &&
        decide (Int.natAbs ((q.2.2.2.val : Int) - p.2.val) = 1)) (List.product (List.finRange M) (List.finRange M))
      rw [len_product, List.length_finRange] at hl; exact hl
    omega
  · simp

theorem bandStep_fst_lt (n cFalse M len : Nat) (w0 w1 : Fin 3 → Nat) (prev : Quad M → Nat)
    (hcF : cFalse < n) (q : Quad M) (gs : List Gate) :
    (bandStep n cFalse M len w0 w1 prev q gs).1 < n + (bandStep n cFalse M len w0 w1 prev q gs).2.length := by
  dsimp [bandStep, addBin]; split_ifs <;> simp <;> omega

theorem bandStep_good (n cFalse M len : Nat) (w0 w1 : Fin 3 → Nat) (prev : Quad M → Nat)
    (hcF : cFalse < n) (hw0 : ∀ c, w0 c < n) (hw1 : ∀ c, w1 c < n)
    (q : Quad M) (gs : List Gate) (hg : GoodList n gs) (hpv : ∀ q', prev q' < n + gs.length) :
    GoodList n (bandStep n cFalse M len w0 w1 prev q gs).2 := by
  dsimp [bandStep]; split_ifs
  · let ws := List.map (fun p : Fin M × Fin M => prev (q.1, q.2.1, p.1, p.2))
      ((List.product (List.finRange M) (List.finRange M)).filter fun p =>
        decide (Int.natAbs ((q.2.2.1.val : Int) - p.1.val) = 1) &&
        decide (Int.natAbs ((q.2.2.2.val : Int) - p.2.val) = 1))
    have hf1 := foldBin_good GateOp.or (Or.inr rfl) cFalse ws gs hg (by omega)
      (fun w hw => by rw [List.mem_map] at hw; rcases hw with ⟨p, _, rfl⟩; exact hpv _)
    have hlt1 := foldBin_fst_lt n GateOp.or cFalse ws gs (by omega)
    have hg2 := addBin_good (a := w0 (cMod q.2.2.1.val)) (b := w1 (cMod q.2.2.2.val))
      GateOp.and (Or.inl rfl) hf1
      (by have := hw0 (cMod q.2.2.1.val); omega) (by have := hw1 (cMod q.2.2.2.val); omega)
    exact addBin_good GateOp.and (Or.inl rfl) hg2
      (by dsimp [addBin]; simp)
      (by dsimp [addBin]; rw [List.length_append, List.length_singleton]; exact Nat.lt_of_lt_of_le hlt1 (Nat.le_succ _))
  · exact hg

theorem bandStep_wire {x : List Bool} {cFalse M len k : Nat} {allow0 allow1 : Nat → Fin 3 → Bool}
    {w0 w1 : Fin 3 → Nat} {prev : Quad M → Nat} (gs0 : List Gate)
    (hcF : WireOK x gs0 cFalse False)
    (hw0 : ∀ c, WireOK x gs0 (w0 c) (allow0 (k + 1) c = true))
    (hw1 : ∀ c, WireOK x gs0 (w1 c) (allow1 (k + 1) c = true))
    (hpv : ∀ q', WireOK x gs0 (prev q') (BandPath M len allow0 allow1 q'.1 q'.2.1 k q'.2.2.1 q'.2.2.2))
    (q : Quad M) (gs : List Gate) (hpre : ∃ sfx, gs = gs0 ++ sfx) :
    WireOK x (bandStep x.length cFalse M len w0 w1 prev q gs).2
      (bandStep x.length cFalse M len w0 w1 prev q gs).1
      (BandPath M len allow0 allow1 q.1 q.2.1 (k + 1) q.2.2.1 q.2.2.2) := by
  obtain ⟨sfx, rfl⟩ := hpre
  dsimp [bandStep]; split_ifs with hd
  · let preds := (List.product (List.finRange M) (List.finRange M)).filter fun p =>
      decide (Int.natAbs ((q.2.2.1.val : Int) - p.1.val) = 1) &&
      decide (Int.natAbs ((q.2.2.2.val : Int) - p.2.val) = 1)
    let ws := preds.map fun p => prev (q.1, q.2.1, p.1, p.2)
    have hf1 := foldBin_or_map cFalse (fun p : Fin M × Fin M => prev (q.1, q.2.1, p.1, p.2)) preds
      (gs0 ++ sfx) (wireOK_ext hcF) (fun p _ => wireOK_ext (hpv _))
    obtain ⟨s1, hs1⟩ := foldBin_ext x.length GateOp.or cFalse ws (gs0 ++ sfx)
    have h0' : WireOK x (foldBin x.length GateOp.or cFalse ws (gs0 ++ sfx)).2
        (w0 (cMod q.2.2.1.val)) (allow0 (k + 1) (cMod q.2.2.1.val) = true) := by
      rw [hs1, List.append_assoc]; exact wireOK_ext (hw0 _)
    have h1' : WireOK x (foldBin x.length GateOp.or cFalse ws (gs0 ++ sfx)).2
        (w1 (cMod q.2.2.2.val)) (allow1 (k + 1) (cMod q.2.2.2.val) = true) := by
      rw [hs1, List.append_assoc]; exact wireOK_ext (hw1 _)
    have hr2 := addBin_and_wire h0' h1'
    have hr3 := addBin_and_wire hr2 (wireOK_ext hf1)
    refine wireOK_iff hr3 ?_
    simp only [BandPath, hd, true_and, preds, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨ha0, ha1⟩, ⟨⟨px, py⟩, ⟨_, hsx, hsy⟩, hp⟩⟩; exact ⟨ha0, ha1, px, py, hp, hsx, hsy⟩
    · rintro ⟨ha0, ha1, px, py, hp, hsx, hsy⟩
      exact ⟨⟨ha0, ha1⟩, ⟨(px, py), ⟨List.mem_product.mpr ⟨List.mem_finRange px, List.mem_finRange py⟩, hsx, hsy⟩, hp⟩⟩
  · refine wireOK_iff (wireOK_ext hcF) ?_
    simp only [BandPath]; constructor
    · intro hf; cases hf
    · rintro ⟨hbad, _⟩; exact hd hbad

theorem buildBandTable_ext (n cFalse M len : Nat) (w0 w1 : Nat → Fin 3 → Nat)
    (k : Nat) (gs : List Gate) :
    ∃ sfx, (buildBandTable n cFalse M len w0 w1 k gs).2 = gs ++ sfx := by
  induction k generalizing gs with
  | zero => exact mapBuild_ext _ (bandInitStep_ext n cFalse M len (w0 0) (w1 0)) (all4 M) gs
  | succ k ih =>
    obtain ⟨s1, hs1⟩ := ih gs
    obtain ⟨s2, hs2⟩ := mapBuild_ext _ (bandStep_ext n cFalse M len (w0 (k + 1)) (w1 (k + 1)) _)
      (all4 M) (buildBandTable n cFalse M len w0 w1 k gs).2
    exact ⟨s1 ++ s2, by simpa [buildBandTable, hs1, List.append_assoc] using hs2⟩

theorem buildBandTable_len (n cFalse M len : Nat) (w0 w1 : Nat → Fin 3 → Nat)
    (k : Nat) (gs : List Gate) :
    (buildBandTable n cFalse M len w0 w1 k gs).2.length ≤
      gs.length + (k + 1) * (M * M * M * M * (M * M + 2)) := by
  induction k generalizing gs with
  | zero =>
    have h := mapBuild_len (bandInitStep n cFalse M len (w0 0) (w1 0)) 1
      (bandInitStep_len n cFalse M len (w0 0) (w1 0)) (all4 M) gs
    rw [all4_len] at h
    have hm : M * M * M * M * 1 ≤ M * M * M * M * (M * M + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp [buildBandTable]; omega
  | succ k ih =>
    have h1 := ih gs
    have h2 := mapBuild_len (bandStep n cFalse M len (w0 (k + 1)) (w1 (k + 1))
      (buildBandTable n cFalse M len w0 w1 k gs).1) (M * M + 2)
      (bandStep_len n cFalse M len (w0 (k + 1)) (w1 (k + 1)) _)
      (all4 M) (buildBandTable n cFalse M len w0 w1 k gs).2
    rw [all4_len] at h2
    dsimp [buildBandTable]; rw [Nat.add_one_mul (k + 1)]; omega

theorem buildBandTable_good_lt (n cFalse M len : Nat) (w0 w1 : Nat → Fin 3 → Nat)
    (hcF : cFalse < n) (hw0 : ∀ t c, w0 t c < n) (hw1 : ∀ t c, w1 t c < n)
    (k : Nat) (gs : List Gate) (hg : GoodList n gs) :
    GoodList n (buildBandTable n cFalse M len w0 w1 k gs).2 ∧
    ∀ q, (buildBandTable n cFalse M len w0 w1 k gs).1 q <
      n + (buildBandTable n cFalse M len w0 w1 k gs).2.length := by
  induction k with
  | zero =>
    dsimp [buildBandTable]
    refine ⟨mapBuild_good n _ (fun q gs' hgg => bandInitStep_good n cFalse M len (w0 0) (w1 0) (hw0 0) (hw1 0) q gs' hgg) (all4 M) gs hg, fun q => ?_⟩
    exact mapBuild_lt n _ (bandInitStep_ext n cFalse M len (w0 0) (w1 0))
      (bandInitStep_fst_lt n cFalse M len (w0 0) (w1 0) hcF) (all4 M) gs q (mem_all4 q)
  | succ k ih =>
    obtain ⟨hg0, hlt0⟩ := ih
    dsimp [buildBandTable]
    have hgood : ∀ q gs', GoodList n gs' →
        (∃ sfx, gs' = (buildBandTable n cFalse M len w0 w1 k gs).2 ++ sfx) →
        GoodList n (bandStep n cFalse M len (w0 (k + 1)) (w1 (k + 1))
          (buildBandTable n cFalse M len w0 w1 k gs).1 q gs').2 := by
      intro q gs' hgg ⟨sfx, hsfx⟩
      refine bandStep_good n cFalse M len (w0 (k + 1)) (w1 (k + 1)) _ hcF (hw0 (k + 1)) (hw1 (k + 1)) q gs' hgg fun q' => ?_
      rw [hsfx, List.length_append]; exact Nat.lt_of_lt_of_le (hlt0 q') (by omega)
    have haux : ∀ ks gs', GoodList n gs' →
        (∃ sfx, gs' = (buildBandTable n cFalse M len w0 w1 k gs).2 ++ sfx) →
        GoodList n (mapBuild (bandStep n cFalse M len (w0 (k + 1)) (w1 (k + 1))
          (buildBandTable n cFalse M len w0 w1 k gs).1) ks gs').2 := by
      intro ks
      induction ks with
      | nil => intro gs' hgg _; exact hgg
      | cons q ks' ihks =>
        intro gs' hgg hpre
        obtain ⟨sfx, hsfx⟩ := hpre
        obtain ⟨s1, hs1⟩ := bandStep_ext n cFalse M len (w0 (k + 1)) (w1 (k + 1))
          (buildBandTable n cFalse M len w0 w1 k gs).1 q gs'
        exact ihks _ (hgood q gs' hgg ⟨sfx, hsfx⟩) ⟨sfx ++ s1, by rw [hs1, hsfx, List.append_assoc]⟩
    refine ⟨haux _ _ hg0 ⟨[], by simp⟩, fun q => ?_⟩
    exact mapBuild_lt n _ (bandStep_ext n cFalse M len (w0 (k + 1)) (w1 (k + 1)) _)
      (bandStep_fst_lt n cFalse M len (w0 (k + 1)) (w1 (k + 1)) _ hcF)
      (all4 M) (buildBandTable n cFalse M len w0 w1 k gs).2 q (mem_all4 q)

theorem buildBandTable_wire {x : List Bool} {cFalse M len : Nat} {allow0 allow1 : Nat → Fin 3 → Bool}
    {w0 w1 : Nat → Fin 3 → Nat} (gs0 : List Gate)
    (hcF : WireOK x gs0 cFalse False)
    (hw0 : ∀ t c, WireOK x gs0 (w0 t c) (allow0 t c = true))
    (hw1 : ∀ t c, WireOK x gs0 (w1 t c) (allow1 t c = true))
    (k : Nat) :
    ∀ q, WireOK x (buildBandTable x.length cFalse M len w0 w1 k gs0).2
      ((buildBandTable x.length cFalse M len w0 w1 k gs0).1 q)
      (BandPath M len allow0 allow1 q.1 q.2.1 k q.2.2.1 q.2.2.2) := by
  induction k with
  | zero =>
    intro q
    exact mapBuild_wire _ (fun q' : Quad M => BandPath M len allow0 allow1 q'.1 q'.2.1 0 q'.2.2.1 q'.2.2.2)
      gs0 (bandInitStep_ext x.length cFalse M len (w0 0) (w1 0))
      (fun q' gs' hpre => bandInitStep_wire gs0 hcF (hw0 0) (hw1 0) q' gs' hpre)
      (all4 M) gs0 ⟨[], by simp⟩ q (mem_all4 q)
  | succ k ih =>
    intro q
    obtain ⟨sk, hsk⟩ := buildBandTable_ext x.length cFalse M len w0 w1 k gs0
    let gsk := (buildBandTable x.length cFalse M len w0 w1 k gs0).2
    have hpre : ∃ sfx, gsk = gsk ++ sfx := ⟨[], by simp⟩
    have hcFk : WireOK x gsk cFalse False := by dsimp [gsk]; rw [hsk]; exact wireOK_ext hcF
    have hw0k : ∀ c, WireOK x gsk (w0 (k + 1) c) (allow0 (k + 1) c = true) := fun c => by
      dsimp [gsk]; rw [hsk]; exact wireOK_ext (hw0 (k + 1) c)
    have hw1k : ∀ c, WireOK x gsk (w1 (k + 1) c) (allow1 (k + 1) c = true) := fun c => by
      dsimp [gsk]; rw [hsk]; exact wireOK_ext (hw1 (k + 1) c)
    exact mapBuild_wire _ (fun q' : Quad M => BandPath M len allow0 allow1 q'.1 q'.2.1 (k + 1) q'.2.2.1 q'.2.2.2)
      gsk (bandStep_ext x.length cFalse M len (w0 (k + 1)) (w1 (k + 1)) _)
      (fun q' gs' hpre' => bandStep_wire gsk hcFk hw0k hw1k ih q' gs' hpre')
      (all4 M) gsk hpre q (mem_all4 q)

def buildVec {α : Type} (dflt : α) (step : Nat → List Gate → α × List Gate) :
    Nat → List Gate → (Nat → α) × List Gate
  | 0, gs => (fun _ => dflt, gs)
  | k + 1, gs =>
    let r1 := buildVec dflt step k gs
    let r2 := step k r1.2
    (fun i => if i = k then r2.1 else r1.1 i, r2.2)

theorem buildVec_ext {α : Type} (dflt : α) (step : Nat → List Gate → α × List Gate)
    (hext : ∀ i gs, ∃ sfx, (step i gs).2 = gs ++ sfx) (k : Nat) (gs : List Gate) :
    ∃ sfx, (buildVec dflt step k gs).2 = gs ++ sfx := by
  induction k generalizing gs with
  | zero => exact ⟨[], by simp [buildVec]⟩
  | succ k ih =>
    obtain ⟨s1, hs1⟩ := ih gs
    obtain ⟨s2, hs2⟩ := hext k (buildVec dflt step k gs).2
    exact ⟨s1 ++ s2, by simpa [buildVec, hs1, List.append_assoc] using hs2⟩

theorem buildVec_len {α : Type} (dflt : α) (step : Nat → List Gate → α × List Gate) (B : Nat)
    (hlen : ∀ i gs, (step i gs).2.length ≤ gs.length + B) (k : Nat) (gs : List Gate) :
    (buildVec dflt step k gs).2.length ≤ gs.length + k * B := by
  induction k generalizing gs with
  | zero => simp [buildVec]
  | succ k ih =>
    have h1 := ih gs
    have h2 := hlen k (buildVec dflt step k gs).2
    dsimp [buildVec]; rw [Nat.add_one_mul]; omega

theorem buildVec_good {α : Type} (n : Nat) (dflt : α) (step : Nat → List Gate → α × List Gate)
    (hgood : ∀ i gs, GoodList n gs → GoodList n (step i gs).2)
    (k : Nat) (gs : List Gate) (hg : GoodList n gs) :
    GoodList n (buildVec dflt step k gs).2 := by
  induction k with
  | zero => exact hg
  | succ k ih => exact hgood k _ ih

theorem buildVec_spec {α : Type} (dflt : α) (step : Nat → List Gate → α × List Gate)
    (P : Nat → List Gate → α → Prop)
    (hext : ∀ i gs, ∃ sfx, (step i gs).2 = gs ++ sfx)
    (hmono : ∀ i gs sfx a, P i gs a → P i (gs ++ sfx) a)
    (hstep : ∀ i gs, P i (step i gs).2 (step i gs).1)
    (k : Nat) (gs : List Gate) :
    ∀ i < k, P i (buildVec dflt step k gs).2 ((buildVec dflt step k gs).1 i) := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    obtain ⟨s2, hs2⟩ := hext k (buildVec dflt step k gs).2
    dsimp [buildVec]
    by_cases e : i = k
    · subst e; simp only [if_pos rfl]; exact hstep i _
    · simp only [if_neg e]; rw [hs2]; exact hmono i _ s2 _ (ih i (by omega))

def wSlice (cFalse offset D start t : Nat) (c : Fin 3) : Nat :=
  if start + t < D + 1 then offset + (start + t) * 3 + c.val else cFalse

theorem wSlice_lt (cFalse offset D start t : Nat) (c : Fin 3)
    (hcF : cFalse < 12 * (D + 1) + 2) (hof : offset + 3 * (D + 1) ≤ 12 * (D + 1)) :
    wSlice cFalse offset D start t c < 12 * (D + 1) + 2 := by
  dsimp [wSlice]; split_ifs with h
  · have := c.isLt; omega
  · exact hcF

def word (D : Nat) (A : Fin (D + 1) → Fin 3 → Bool) : List Bool :=
  (List.ofFn (fun j : Fin (D + 1) => List.ofFn (A j))).flatten

theorem word_len (D : Nat) (A : Fin (D + 1) → Fin 3 → Bool) :
    (word D A).length = 3 * (D + 1) := by
  dsimp [word]
  have h1 : ∀ l : List (List Bool), (∀ x ∈ l, x.length = 3) → l.flatten.length = 3 * l.length := by
    intro l hl; induction l with
    | nil => simp
    | cons x xs ih =>
      simp [hl x List.mem_cons_self, ih fun y hy => hl y (List.mem_cons_of_mem x hy), Nat.mul_add, Nat.add_comm]
  rw [h1 _ (fun x hx => by simp only [List.mem_ofFn] at hx; rcases hx with ⟨j, hj⟩; rw [← hj]; simp), List.length_ofFn]

theorem word_getD (D : Nat) (A : Fin (D + 1) → Fin 3 → Bool) (k : Fin (D + 1)) (c : Fin 3) :
    (word D A).getD (k.val * 3 + c.val) false = A k c := by
  dsimp [word]
  have hidx : ∀ (n : Nat) (f : Fin n → Fin 3 → Bool) (j : Fin n) (c : Fin 3),
      (List.ofFn (fun a => List.ofFn (f a))).flatten.getD (j.val * 3 + c.val) false = f j c := by
    intro n; induction n with
    | zero => intro f j; exact Fin.elim0 j
    | succ n ih =>
      intro f j c
      rw [List.ofFn_succ, List.flatten_cons]
      have hl : (List.ofFn (f 0)).length = 3 := List.length_ofFn
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add]
        rw [getD_append_lt _ _ false (by rw [hl]; exact c.isLt), List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [c.isLt]
      | succ j' =>
        simp only [Fin.val_succ, Nat.add_one_mul]
        rw [getD_append_ge _ _ false (by rw [hl]; omega), hl, show (j'.val * 3 + 3) + c.val - 3 = j'.val * 3 + c.val by omega]
        exact ih (fun a => f a.succ) j' c
  exact hidx (D + 1) A k c

def inputX (D : Nat) (B T L R : Fin (D + 1) → Fin 3 → Bool) : List Bool :=
  word D B ++ word D T ++ word D L ++ word D R ++ [false, true]

theorem inputX_len (D : Nat) (B T L R : Fin (D + 1) → Fin 3 → Bool) :
    (inputX D B T L R).length = 12 * (D + 1) + 2 := by
  dsimp [inputX]
  simp only [List.length_append, word_len, List.length_cons, List.length_nil]
  omega

theorem cFalse_ok (D : Nat) (B T L R : Fin (D + 1) → Fin 3 → Bool) (gs : List Gate) :
    WireOK (inputX D B T L R) gs (12 * (D + 1)) False := by
  refine ⟨by rw [inputX_len]; omega, ?_⟩
  rw [foldl_stepWire_prefix _ _ (by rw [inputX_len]; omega)]
  dsimp [inputX]; simp only [List.append_assoc]
  rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
  rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
  rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
  rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
  rw [show 12 * (D + 1) - 3 * (D + 1) - 3 * (D + 1) - 3 * (D + 1) - 3 * (D + 1) = 0 by omega]
  simp [List.getD]

theorem cTrue_ok (D : Nat) (B T L R : Fin (D + 1) → Fin 3 → Bool) (gs : List Gate) :
    WireOK (inputX D B T L R) gs (12 * (D + 1) + 1) True := by
  refine ⟨by rw [inputX_len]; omega, ?_⟩
  rw [foldl_stepWire_prefix _ _ (by rw [inputX_len]; omega)]
  dsimp [inputX]; simp only [List.append_assoc]
  rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
  rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
  rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
  rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
  rw [show 12 * (D + 1) + 1 - 3 * (D + 1) - 3 * (D + 1) - 3 * (D + 1) - 3 * (D + 1) = 1 by omega]
  simp [List.getD]

theorem wSlice_ok (D : Nat) (B T L R : Fin (D + 1) → Fin 3 → Bool) (gs : List Gate)
    (start t : Nat) (c : Fin 3) :
    WireOK (inputX D B T L R) gs (wSlice (12 * (D + 1)) 0 D start t c) (slice (liftB B) start t c = true) ∧
    WireOK (inputX D B T L R) gs (wSlice (12 * (D + 1)) (3 * (D + 1)) D start t c) (slice (liftB T) start t c = true) ∧
    WireOK (inputX D B T L R) gs (wSlice (12 * (D + 1)) (6 * (D + 1)) D start t c) (slice (liftB L) start t c = true) ∧
    WireOK (inputX D B T L R) gs (wSlice (12 * (D + 1)) (9 * (D + 1)) D start t c) (slice (liftB R) start t c = true) := by
  have hc := c.isLt
  have hcf := cFalse_ok D B T L R gs
  dsimp [wSlice, slice, liftB]
  by_cases h : start + t < D + 1
  · simp only [if_pos h, dif_pos h, Nat.zero_add]
    have hlt1 : (start + t) * 3 + c.val < 3 * (D + 1) := by omega
    have getX : ∀ w : Nat, w < 12 * (D + 1) + 2 →
        (gs.foldl stepWire (inputX D B T L R)).getD w false = (inputX D B T L R).getD w false :=
      fun w hw => foldl_stepWire_prefix _ _ (by rw [inputX_len]; exact hw)
    refine ⟨⟨by rw [inputX_len]; omega, ?_⟩, ⟨by rw [inputX_len]; omega, ?_⟩,
            ⟨by rw [inputX_len]; omega, ?_⟩, ⟨by rw [inputX_len]; omega, ?_⟩⟩
    · rw [getX _ (by omega)]; dsimp [inputX]; simp only [List.append_assoc]
      rw [getD_append_lt _ _ false (by rw [word_len]; exact hlt1)]
      exact iff_of_eq (congrArg (· = true) (word_getD D B ⟨start + t, h⟩ c))
    · rw [getX _ (by omega)]; dsimp [inputX]; simp only [List.append_assoc]
      rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
      rw [getD_append_lt _ _ false (by rw [word_len]; omega)]
      rw [show 3 * (D + 1) + (start + t) * 3 + c.val - 3 * (D + 1) = (start + t) * 3 + c.val by omega]
      exact iff_of_eq (congrArg (· = true) (word_getD D T ⟨start + t, h⟩ c))
    · rw [getX _ (by omega)]; dsimp [inputX]; simp only [List.append_assoc]
      rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
      rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
      rw [getD_append_lt _ _ false (by rw [word_len]; omega)]
      rw [show 6 * (D + 1) + (start + t) * 3 + c.val - 3 * (D + 1) - 3 * (D + 1) = (start + t) * 3 + c.val by omega]
      exact iff_of_eq (congrArg (· = true) (word_getD D L ⟨start + t, h⟩ c))
    · rw [getX _ (by omega)]; dsimp [inputX]; simp only [List.append_assoc]
      rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
      rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
      rw [getD_append_ge _ _ false (by rw [word_len]; omega), word_len]
      rw [getD_append_lt _ _ false (by rw [word_len]; omega)]
      rw [show 9 * (D + 1) + (start + t) * 3 + c.val - 3 * (D + 1) - 3 * (D + 1) - 3 * (D + 1) = (start + t) * 3 + c.val by omega]
      exact iff_of_eq (congrArg (· = true) (word_getD D R ⟨start + t, h⟩ c))
  · simp only [if_neg h, dif_neg h]
    exact ⟨wireOK_iff hcf (by simp), wireOK_iff hcf (by simp), wireOK_iff hcf (by simp), wireOK_iff hcf (by simp)⟩

structure AllTables (s M : Nat) where
  gapB : Nat → Fin M × Fin M → Nat
  gapT : Nat → Fin M × Fin M → Nat
  gapL : Nat → Fin M × Fin M → Nat
  gapR : Nat → Fin M × Fin M → Nat
  bandBT : Nat → Quad M → Nat
  bandLR : Nat → Quad M → Nat

def buildAllTables (s b l : Nat) : AllTables s (10 * (s * (b + l) + b) + 6) × List Gate :=
  let D := s * (b + l) + b
  let M := 10 * D + 6
  let n := 12 * (D + 1) + 2
  let cFalse := 12 * (D + 1)
  let r1 := buildVec (fun _ => cFalse) (fun i gs => buildGapTable n cFalse M (wSlice cFalse 0 D (i * (b + l) + b)) l gs) s []
  let r2 := buildVec (fun _ => cFalse) (fun i gs => buildGapTable n cFalse M (wSlice cFalse (3 * (D + 1)) D (i * (b + l) + b)) l gs) s r1.2
  let r3 := buildVec (fun _ => cFalse) (fun j gs => buildGapTable n cFalse M (wSlice cFalse (6 * (D + 1)) D (j * (b + l) + b)) l gs) s r2.2
  let r4 := buildVec (fun _ => cFalse) (fun j gs => buildGapTable n cFalse M (wSlice cFalse (9 * (D + 1)) D (j * (b + l) + b)) l gs) s r3.2
  let r5 := buildVec (fun _ => cFalse) (fun i gs => buildBandTable n cFalse M D (wSlice cFalse 0 D (i * (b + l))) (wSlice cFalse (3 * (D + 1)) D (i * (b + l))) b gs) (s + 1) r4.2
  let r6 := buildVec (fun _ => cFalse) (fun j gs => buildBandTable n cFalse M D (wSlice cFalse (6 * (D + 1)) D (j * (b + l))) (wSlice cFalse (9 * (D + 1)) D (j * (b + l))) b gs) (s + 1) r5.2
  ({ gapB := r1.1, gapT := r2.1, gapL := r3.1, gapR := r4.1, bandBT := r5.1, bandLR := r6.1 }, r6.2)

def vcolBool (s b l D x0 : Nat) (h : Fin (s + 1) → Fin 2 → Fin (10 * D + 6)) : Bool :=
  (List.finRange (s + 1)).all (fun j => (List.finRange 2).all (fun c =>
    decide ((h j c).val % 2 = (x0 + j.val * (b + l) + c.val * b) % 2))) &&
  (List.finRange (s + 1)).all (fun j => decide (Int.natAbs (((h j 1).val : Int) - (h j 0).val) ≤ b)) &&
  (List.finRange s).all (fun j => decide (Int.natAbs (((h j.succ 0).val : Int) - (h j.castSucc 1).val) ≤ l))

theorem vcolBool_iff (s b l D x0 : Nat) (h : Fin (s + 1) → Fin 2 → Fin (10 * D + 6)) :
    vcolBool s b l D x0 h = true ↔ VColOK s b l D x0 h := by
  simp [vcolBool, VColOK, and_assoc]

def hboxBool (s b D : Nat) (h1 h2 : Fin (s + 1) → Fin 2 → Fin (10 * D + 6)) : Bool :=
  (List.finRange (s + 1)).all (fun j => (List.finRange 2).all (fun c =>
    decide (Int.natAbs (((h2 j c).val : Int) - (h1 j c).val) ≤ b)))

theorem hboxBool_iff (s b D : Nat) (h1 h2 : Fin (s + 1) → Fin 2 → Fin (10 * D + 6)) :
    hboxBool s b D h1 h2 = true ↔ HBoxOK s b D h1 h2 := by
  simp [hboxBool, HBoxOK]

def initPureBool (s b l : Nat) (st : DPState s (s * (b + l) + b)) : Bool :=
  let D := s * (b + l) + b
  (List.finRange (s + 1)).all (fun j => decide ((st.m j).val = D)) &&
  vcolBool s b l D 0 st.hL && vcolBool s b l D b st.hC && hboxBool s b D st.hL st.hC

def stepAPureBool (s b l : Nat) (i : Fin s) (st mid : DPState s (s * (b + l) + b)) : Bool :=
  let D := s * (b + l) + b
  (List.finRange (s + 1)).all (fun j => (List.finRange 2).all (fun c => decide (mid.hL j c = st.hL j c))) &&
  decide ((mid.m 0).val = D) &&
  vcolBool s b l D ((i.val + 1) * (b + l)) mid.hC &&
  (List.finRange (s + 1)).all (fun j => (List.finRange 2).all (fun c =>
    decide (Int.natAbs (((mid.hC j c).val : Int) - 6 * (((mid.m j).val : Int) - (st.m j).val) - (st.hC j c).val) ≤ l))) &&
  let z := ((mid.hC ⟨s, Nat.lt_succ_self s⟩ 1).val : Int) - 6 * (((mid.m ⟨s, Nat.lt_succ_self s⟩).val : Int) - (st.m ⟨s, Nat.lt_succ_self s⟩).val)
  decide (0 ≤ z) && decide (z < 10 * D + 6)

def stepBPureBool (s b l : Nat) (i : Fin s) (mid st' : DPState s (s * (b + l) + b)) : Bool :=
  let D := s * (b + l) + b
  (List.finRange (s + 1)).all (fun j => (List.finRange 2).all (fun c => decide (st'.hL j c = mid.hL j c))) &&
  (List.finRange (s + 1)).all (fun j => decide (st'.m j = mid.m j)) &&
  vcolBool s b l D ((i.val + 1) * (b + l) + b) st'.hC && hboxBool s b D mid.hC st'.hC

def finalPureBool (s b l : Nat) (st : DPState s (s * (b + l) + b)) : Bool :=
  let D := s * (b + l) + b
  (List.finRange (s + 1)).all fun j =>
    let z0 := ((st.hC j 0).val : Int) - 6 * (((st.m j).val : Int) - D)
    let z1 := ((st.hC j 1).val : Int) - 6 * (((st.m j).val : Int) - D)
    decide (0 ≤ z0) && decide (z0 < 10 * D + 6) && decide (0 ≤ z1) && decide (z1 < 10 * D + 6)

theorem buildAllTables_len (s b l : Nat) :
    let D := s * (b + l) + b
    let M := 10 * D + 6
    (buildAllTables s b l).2.length ≤
      4 * s * (l * (M * M * (M + 1))) + 2 * (s + 1) * ((b + 1) * (M * M * M * M * (M * M + 2))) := by
  dsimp only [buildAllTables]
  set D := s * (b + l) + b; set M := 10 * D + 6; set n := 12 * (D + 1) + 2; set cF := 12 * (D + 1)
  set r1 := buildVec (fun _ => cF) (fun i gs => buildGapTable n cF M (wSlice cF 0 D (i * (b + l) + b)) l gs) s []
  set r2 := buildVec (fun _ => cF) (fun i gs => buildGapTable n cF M (wSlice cF (3 * (D + 1)) D (i * (b + l) + b)) l gs) s r1.2
  set r3 := buildVec (fun _ => cF) (fun j gs => buildGapTable n cF M (wSlice cF (6 * (D + 1)) D (j * (b + l) + b)) l gs) s r2.2
  set r4 := buildVec (fun _ => cF) (fun j gs => buildGapTable n cF M (wSlice cF (9 * (D + 1)) D (j * (b + l) + b)) l gs) s r3.2
  set r5 := buildVec (fun _ => cF) (fun i gs => buildBandTable n cF M D (wSlice cF 0 D (i * (b + l))) (wSlice cF (3 * (D + 1)) D (i * (b + l))) b gs) (s + 1) r4.2
  set r6 := buildVec (fun _ => cF) (fun j gs => buildBandTable n cF M D (wSlice cF (6 * (D + 1)) D (j * (b + l))) (wSlice cF (9 * (D + 1)) D (j * (b + l))) b gs) (s + 1) r5.2
  set A := l * (M * M * (M + 1))
  set B := (b + 1) * (M * M * M * M * (M * M + 2))
  have h1 : r1.2.length ≤ 0 + s * A := buildVec_len (fun _ => cF) _ A (fun i gs => buildGapTable_len n cF M _ l gs) s []
  have h2 : r2.2.length ≤ r1.2.length + s * A := buildVec_len (fun _ => cF) _ A (fun i gs => buildGapTable_len n cF M _ l gs) s r1.2
  have h3 : r3.2.length ≤ r2.2.length + s * A := buildVec_len (fun _ => cF) _ A (fun j gs => buildGapTable_len n cF M _ l gs) s r2.2
  have h4 : r4.2.length ≤ r3.2.length + s * A := buildVec_len (fun _ => cF) _ A (fun j gs => buildGapTable_len n cF M _ l gs) s r3.2
  have h5 : r5.2.length ≤ r4.2.length + (s + 1) * B := buildVec_len (fun _ => cF) _ B (fun i gs => buildBandTable_len n cF M D _ _ b gs) (s + 1) r4.2
  have h6 : r6.2.length ≤ r5.2.length + (s + 1) * B := buildVec_len (fun _ => cF) _ B (fun j gs => buildBandTable_len n cF M D _ _ b gs) (s + 1) r5.2
  have ha : 4 * s * A = s * A + s * A + s * A + s * A := by ring
  have hb : 2 * (s + 1) * B = (s + 1) * B + (s + 1) * B := by ring
  change r6.2.length ≤ 4 * s * A + 2 * (s + 1) * B
  omega

theorem buildAllTables_good (s b l : Nat) :
    GoodList (12 * (s * (b + l) + b + 1) + 2) (buildAllTables s b l).2 := by
  dsimp only [buildAllTables]
  set D := s * (b + l) + b; set M := 10 * D + 6; set n := 12 * (D + 1) + 2; set cF := 12 * (D + 1)
  have hlt : ∀ off, off + 3 * (D + 1) ≤ 12 * (D + 1) → ∀ st t c, wSlice cF off D st t c < n :=
    fun off hoff st t c => wSlice_lt cF off D st t c (by omega) hoff
  set s1 := fun i gs => buildGapTable n cF M (wSlice cF 0 D (i * (b + l) + b)) l gs
  set s2 := fun i gs => buildGapTable n cF M (wSlice cF (3 * (D + 1)) D (i * (b + l) + b)) l gs
  set s3 := fun j gs => buildGapTable n cF M (wSlice cF (6 * (D + 1)) D (j * (b + l) + b)) l gs
  set s4 := fun j gs => buildGapTable n cF M (wSlice cF (9 * (D + 1)) D (j * (b + l) + b)) l gs
  set s5 := fun i gs => buildBandTable n cF M D (wSlice cF 0 D (i * (b + l))) (wSlice cF (3 * (D + 1)) D (i * (b + l))) b gs
  set s6 := fun j gs => buildBandTable n cF M D (wSlice cF (6 * (D + 1)) D (j * (b + l))) (wSlice cF (9 * (D + 1)) D (j * (b + l))) b gs
  have hg1 := buildVec_good n (fun _ => cF) s1 (fun i gs hg => (buildGapTable_good_lt n cF M (wSlice cF 0 D (i * (b + l) + b)) (by omega) (fun t c => hlt 0 (by omega) _ t c) l gs hg).1) s [] trivial
  have hg2 := buildVec_good n (fun _ => cF) s2 (fun i gs hg => (buildGapTable_good_lt n cF M (wSlice cF (3 * (D + 1)) D (i * (b + l) + b)) (by omega) (fun t c => hlt (3 * (D + 1)) (by omega) _ t c) l gs hg).1) s _ hg1
  have hg3 := buildVec_good n (fun _ => cF) s3 (fun i gs hg => (buildGapTable_good_lt n cF M (wSlice cF (6 * (D + 1)) D (i * (b + l) + b)) (by omega) (fun t c => hlt (6 * (D + 1)) (by omega) _ t c) l gs hg).1) s _ hg2
  have hg4 := buildVec_good n (fun _ => cF) s4 (fun i gs hg => (buildGapTable_good_lt n cF M (wSlice cF (9 * (D + 1)) D (i * (b + l) + b)) (by omega) (fun t c => hlt (9 * (D + 1)) (by omega) _ t c) l gs hg).1) s _ hg3
  have hg5 := buildVec_good n (fun _ => cF) s5 (fun i gs hg => (buildBandTable_good_lt n cF M D (wSlice cF 0 D (i * (b + l))) (wSlice cF (3 * (D + 1)) D (i * (b + l))) (by omega) (fun t c => hlt 0 (by omega) _ t c) (fun t c => hlt (3 * (D + 1)) (by omega) _ t c) b gs hg).1) (s + 1) _ hg4
  exact buildVec_good n (fun _ => cF) s6 (fun i gs hg => (buildBandTable_good_lt n cF M D (wSlice cF (6 * (D + 1)) D (i * (b + l))) (wSlice cF (9 * (D + 1)) D (i * (b + l))) (by omega) (fun t c => hlt (6 * (D + 1)) (by omega) _ t c) (fun t c => hlt (9 * (D + 1)) (by omega) _ t c) b gs hg).1) (s + 1) _ hg5

theorem initPureBool_iff (s b l : Nat) (st : DPState s (s * (b + l) + b)) :
    initPureBool s b l st = true ↔
      (∀ j : Fin (s + 1), (st.m j).val = s * (b + l) + b) ∧
      VColOK s b l (s * (b + l) + b) 0 st.hL ∧
      VColOK s b l (s * (b + l) + b) b st.hC ∧
      HBoxOK s b (s * (b + l) + b) st.hL st.hC := by
  dsimp [initPureBool]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    vcolBool_iff, hboxBool_iff, and_assoc]

theorem stepAPureBool_iff (s b l : Nat) (i : Fin s) (st mid : DPState s (s * (b + l) + b)) :
    stepAPureBool s b l i st mid = true ↔
      mid.hL = st.hL ∧ (mid.m 0).val = s * (b + l) + b ∧
      VColOK s b l (s * (b + l) + b) ((i.val + 1) * (b + l)) mid.hC ∧
      (∀ j : Fin (s + 1), ∀ c : Fin 2,
        Int.natAbs (((mid.hC j c).val : Int) - 6 * (((mid.m j).val : Int) - (st.m j).val) - (st.hC j c).val) ≤ l) ∧
      ∃ cT1 : Fin (10 * (s * (b + l) + b) + 6),
        (cT1.val : Int) = ((mid.hC ⟨s, Nat.lt_succ_self s⟩ 1).val : Int) -
          6 * (((mid.m ⟨s, Nat.lt_succ_self s⟩).val : Int) - (st.m ⟨s, Nat.lt_succ_self s⟩).val) := by
  dsimp only [stepAPureBool]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    vcolBool_iff, and_assoc]
  set z : Int := ((mid.hC ⟨s, Nat.lt_succ_self s⟩ 1).val : Int) -
    6 * (((mid.m ⟨s, Nat.lt_succ_self s⟩).val : Int) - (st.m ⟨s, Nat.lt_succ_self s⟩).val)
  constructor
  · rintro ⟨hL, hm0, hvc, hst, hz0, hz1⟩
    refine ⟨funext fun j => funext fun c => hL j c, hm0, hvc, hst, ⟨z.toNat, by omega⟩, by simp only [Fin.val_mk]; omega⟩
  · rintro ⟨hL, hm0, hvc, hst, cT1, hcT⟩
    refine ⟨fun j c => by rw [hL], hm0, hvc, hst, ?_, ?_⟩ <;> omega

theorem stepBPureBool_iff (s b l : Nat) (i : Fin s) (mid st' : DPState s (s * (b + l) + b)) :
    stepBPureBool s b l i mid st' = true ↔
      st'.hL = mid.hL ∧ st'.m = mid.m ∧
      VColOK s b l (s * (b + l) + b) ((i.val + 1) * (b + l) + b) st'.hC ∧
      HBoxOK s b (s * (b + l) + b) mid.hC st'.hC := by
  dsimp only [stepBPureBool]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq,
    vcolBool_iff, hboxBool_iff, and_assoc]
  constructor
  · rintro ⟨hL, hm, hvc, hbx⟩; exact ⟨funext fun j => funext fun c => hL j c, funext hm, hvc, hbx⟩
  · rintro ⟨hL, hm, hvc, hbx⟩; exact ⟨fun j c => by rw [hL], fun j => by rw [hm], hvc, hbx⟩

theorem finalPureBool_iff (s b l : Nat) (st : DPState s (s * (b + l) + b)) :
    finalPureBool s b l st = true ↔
      ∀ j : Fin (s + 1), ∃ cR0 cR1 : Fin (10 * (s * (b + l) + b) + 6),
        (cR0.val : Int) = ((st.hC j 0).val : Int) - 6 * (((st.m j).val : Int) - (s * (b + l) + b)) ∧
        (cR1.val : Int) = ((st.hC j 1).val : Int) - 6 * (((st.m j).val : Int) - (s * (b + l) + b)) := by
  dsimp only [finalPureBool]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h j; obtain ⟨⟨⟨hz0a, hz0b⟩, hz1a⟩, hz1b⟩ := h j
    let z0 : Int := ((st.hC j 0).val : Int) - 6 * (((st.m j).val : Int) - ↑(s * (b + l) + b))
    let z1 : Int := ((st.hC j 1).val : Int) - 6 * (((st.m j).val : Int) - ↑(s * (b + l) + b))
    have e0 : (z0.toNat : Int) = z0 := Int.toNat_of_nonneg hz0a
    have e1 : (z1.toNat : Int) = z1 := Int.toNat_of_nonneg hz1a
    have hlt0 : z0.toNat < 10 * (s * (b + l) + b) + 6 :=
      Int.ofNat_lt.mp (by rw [e0]; push_cast at hz0b ⊢; exact hz0b)
    have hlt1 : z1.toNat < 10 * (s * (b + l) + b) + 6 :=
      Int.ofNat_lt.mp (by rw [e1]; push_cast at hz1b ⊢; exact hz1b)
    refine ⟨⟨z0.toNat, hlt0⟩, ⟨z1.toNat, hlt1⟩, e0, e1⟩
  · intro h j; obtain ⟨cR0, cR1, h0, h1⟩ := h j
    have ha := cR0.isLt; have hb := cR1.isLt
    have h0' : ((st.hC j 0).val : Int) - 6 * (((st.m j).val : Int) - ↑(s * (b + l) + b)) = (cR0.val : Int) := by
      push_cast; linarith
    have h1' : ((st.hC j 1).val : Int) - 6 * (((st.m j).val : Int) - ↑(s * (b + l) + b)) = (cR1.val : Int) := by
      push_cast; linarith
    refine ⟨⟨⟨by rw [h0']; omega, ?_⟩, by rw [h1']; omega⟩, ?_⟩
    · rw [h0']; push_cast; omega
    · rw [h1']; push_cast; omega

theorem buildVec_spec_good {α : Type} (n : Nat) (dflt : α) (step : Nat → List Gate → α × List Gate)
    (P : Nat → List Gate → α → Prop)
    (hext : ∀ i gs, ∃ sfx, (step i gs).2 = gs ++ sfx)
    (hmono : ∀ i gs sfx a, P i gs a → P i (gs ++ sfx) a)
    (hgood : ∀ i gs, GoodList n gs → GoodList n (step i gs).2)
    (hstep : ∀ i gs, GoodList n gs → P i (step i gs).2 (step i gs).1)
    (k : Nat) (gs : List Gate) (hg : GoodList n gs) :
    GoodList n (buildVec dflt step k gs).2 ∧
    ∀ i < k, P i (buildVec dflt step k gs).2 ((buildVec dflt step k gs).1 i) := by
  induction k with
  | zero => exact ⟨hg, fun _ hi => by omega⟩
  | succ k ih =>
    obtain ⟨hgk, hpk⟩ := ih
    refine ⟨hgood k _ hgk, fun i hi => ?_⟩
    obtain ⟨s2, hs2⟩ := hext k (buildVec dflt step k gs).2
    dsimp [buildVec]
    by_cases e : i = k
    · subst e; simp only [if_pos rfl]; exact hstep i _ hgk
    · simp only [if_neg e]; rw [hs2]; exact hmono i _ s2 _ (hpk i (by omega))

theorem buildAllTables_lt (s b l : Nat) :
    let D := s * (b + l) + b
    let tbl := (buildAllTables s b l).1
    let bd := 12 * (D + 1) + 2 + (buildAllTables s b l).2.length
    (∀ i < s, ∀ q, tbl.gapB i q < bd ∧ tbl.gapT i q < bd ∧ tbl.gapL i q < bd ∧ tbl.gapR i q < bd) ∧
    (∀ i < s + 1, ∀ q, tbl.bandBT i q < bd ∧ tbl.bandLR i q < bd) := by
  dsimp only [buildAllTables]
  set D := s * (b + l) + b; set M := 10 * D + 6; set n := 12 * (D + 1) + 2; set cF := 12 * (D + 1)
  have hlt : ∀ off, off + 3 * (D + 1) ≤ 12 * (D + 1) → ∀ st t c, wSlice cF off D st t c < n :=
    fun off hoff st t c => wSlice_lt cF off D st t c (by omega) hoff
  set fG := fun off i gs => buildGapTable n cF M (wSlice cF off D (i * (b + l) + b)) l gs
  set fB := fun off0 off1 i gs => buildBandTable n cF M D (wSlice cF off0 D (i * (b + l))) (wSlice cF off1 D (i * (b + l))) b gs
  set r1 := buildVec (fun _ => cF) (fG 0) s []
  set r2 := buildVec (fun _ => cF) (fG (3 * (D + 1))) s r1.2
  set r3 := buildVec (fun _ => cF) (fG (6 * (D + 1))) s r2.2
  set r4 := buildVec (fun _ => cF) (fG (9 * (D + 1))) s r3.2
  set r5 := buildVec (fun _ => cF) (fB 0 (3 * (D + 1))) (s + 1) r4.2
  set r6 := buildVec (fun _ => cF) (fB (6 * (D + 1)) (9 * (D + 1))) (s + 1) r5.2
  have pGap : ∀ (off : Nat) (hoff : off + 3 * (D + 1) ≤ 12 * (D + 1)) (k : Nat) (gs0 : List Gate),
      GoodList n gs0 → GoodList n (buildVec (fun _ => cF) (fG off) k gs0).2 ∧
        ∀ i < k, ∀ q, (buildVec (fun _ => cF) (fG off) k gs0).1 i q <
          n + (buildVec (fun _ => cF) (fG off) k gs0).2.length := by
    intro off hoff k gs0 hg0
    exact buildVec_spec_good n (fun _ => cF) (fG off) (fun _ gs f => ∀ q, f q < n + gs.length)
      (fun i gs => buildGapTable_ext n cF M (wSlice cF off D (i * (b + l) + b)) l gs)
      (fun _ gs sfx f hf q => by rw [List.length_append]; exact Nat.lt_of_lt_of_le (hf q) (by omega))
      (fun i gs hg => (buildGapTable_good_lt n cF M (wSlice cF off D (i * (b + l) + b)) (by omega) (fun t c => hlt off hoff _ t c) l gs hg).1)
      (fun i gs hg => (buildGapTable_good_lt n cF M (wSlice cF off D (i * (b + l) + b)) (by omega) (fun t c => hlt off hoff _ t c) l gs hg).2) k gs0 hg0
  have pBand : ∀ (off0 off1 : Nat) (h0 : off0 + 3 * (D + 1) ≤ 12 * (D + 1)) (h1 : off1 + 3 * (D + 1) ≤ 12 * (D + 1))
      (k : Nat) (gs0 : List Gate), GoodList n gs0 → GoodList n (buildVec (fun _ => cF) (fB off0 off1) k gs0).2 ∧
        ∀ i < k, ∀ q, (buildVec (fun _ => cF) (fB off0 off1) k gs0).1 i q <
          n + (buildVec (fun _ => cF) (fB off0 off1) k gs0).2.length := by
    intro off0 off1 h0 h1 k gs0 hg0
    exact buildVec_spec_good n (fun _ => cF) (fB off0 off1) (fun _ gs f => ∀ q, f q < n + gs.length)
      (fun i gs => buildBandTable_ext n cF M D (wSlice cF off0 D (i * (b + l))) (wSlice cF off1 D (i * (b + l))) b gs)
      (fun _ gs sfx f hf q => by rw [List.length_append]; exact Nat.lt_of_lt_of_le (hf q) (by omega))
      (fun i gs hg => (buildBandTable_good_lt n cF M D (wSlice cF off0 D (i * (b + l))) (wSlice cF off1 D (i * (b + l))) (by omega) (fun t c => hlt off0 h0 _ t c) (fun t c => hlt off1 h1 _ t c) b gs hg).1)
      (fun i gs hg => (buildBandTable_good_lt n cF M D (wSlice cF off0 D (i * (b + l))) (wSlice cF off1 D (i * (b + l))) (by omega) (fun t c => hlt off0 h0 _ t c) (fun t c => hlt off1 h1 _ t c) b gs hg).2) k gs0 hg0
  obtain ⟨hg1, hp1⟩ := pGap 0 (by omega) s [] trivial
  obtain ⟨hg2, hp2⟩ := pGap (3 * (D + 1)) (by omega) s r1.2 hg1
  obtain ⟨hg3, hp3⟩ := pGap (6 * (D + 1)) (by omega) s r2.2 hg2
  obtain ⟨hg4, hp4⟩ := pGap (9 * (D + 1)) (by omega) s r3.2 hg3
  obtain ⟨hg5, hp5⟩ := pBand 0 (3 * (D + 1)) (by omega) (by omega) (s + 1) r4.2 hg4
  obtain ⟨_, hp6⟩ := pBand (6 * (D + 1)) (9 * (D + 1)) (by omega) (by omega) (s + 1) r5.2 hg5
  obtain ⟨e2, he2⟩ := buildVec_ext (fun _ => cF) (fG (3 * (D + 1))) (fun i gs => buildGapTable_ext n cF M (wSlice cF (3 * (D + 1)) D (i * (b + l) + b)) l gs) s r1.2
  obtain ⟨e3, he3⟩ := buildVec_ext (fun _ => cF) (fG (6 * (D + 1))) (fun i gs => buildGapTable_ext n cF M (wSlice cF (6 * (D + 1)) D (i * (b + l) + b)) l gs) s r2.2
  obtain ⟨e4, he4⟩ := buildVec_ext (fun _ => cF) (fG (9 * (D + 1))) (fun i gs => buildGapTable_ext n cF M (wSlice cF (9 * (D + 1)) D (i * (b + l) + b)) l gs) s r3.2
  obtain ⟨e5, he5⟩ := buildVec_ext (fun _ => cF) (fB 0 (3 * (D + 1))) (fun i gs => buildBandTable_ext n cF M D (wSlice cF 0 D (i * (b + l))) (wSlice cF (3 * (D + 1)) D (i * (b + l))) b gs) (s + 1) r4.2
  obtain ⟨e6, he6⟩ := buildVec_ext (fun _ => cF) (fB (6 * (D + 1)) (9 * (D + 1))) (fun i gs => buildBandTable_ext n cF M D (wSlice cF (6 * (D + 1)) D (i * (b + l))) (wSlice cF (9 * (D + 1)) D (i * (b + l))) b gs) (s + 1) r5.2
  have l12 : r1.2.length ≤ r2.2.length := by change _ ≤ r2.2.length; change r2.2 = r1.2 ++ e2 at he2; rw [he2, List.length_append]; omega
  have l23 : r2.2.length ≤ r3.2.length := by change _ ≤ r3.2.length; change r3.2 = r2.2 ++ e3 at he3; rw [he3, List.length_append]; omega
  have l34 : r3.2.length ≤ r4.2.length := by change _ ≤ r4.2.length; change r4.2 = r3.2 ++ e4 at he4; rw [he4, List.length_append]; omega
  have l45 : r4.2.length ≤ r5.2.length := by change _ ≤ r5.2.length; change r5.2 = r4.2 ++ e5 at he5; rw [he5, List.length_append]; omega
  have l56 : r5.2.length ≤ r6.2.length := by change _ ≤ r6.2.length; change r6.2 = r5.2 ++ e6 at he6; rw [he6, List.length_append]; omega
  refine ⟨fun i hi q => ⟨?_, ?_, ?_, ?_⟩, fun i hi q => ⟨?_, ?_⟩⟩
  · have h : r1.1 i q < n + r1.2.length := hp1 i hi q; change r1.1 i q < n + r6.2.length; omega
  · have h : r2.1 i q < n + r2.2.length := hp2 i hi q; change r2.1 i q < n + r6.2.length; omega
  · have h : r3.1 i q < n + r3.2.length := hp3 i hi q; change r3.1 i q < n + r6.2.length; omega
  · have h : r4.1 i q < n + r4.2.length := hp4 i hi q; change r4.1 i q < n + r6.2.length; omega
  · have h : r5.1 i q < n + r5.2.length := hp5 i hi q; change r5.1 i q < n + r6.2.length; omega
  · have h : r6.1 i q < n + r6.2.length := hp6 i hi q; change r6.1 i q < n + r6.2.length; omega

theorem buildAllTables_wire (s b l : Nat) (B T L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool) :
    let D := s * (b + l) + b
    let M := 10 * D + 6
    let x := inputX D B T L R
    let tbl := (buildAllTables s b l).1
    let gs := (buildAllTables s b l).2
    (∀ i < s, ∀ q, WireOK x gs (tbl.gapB i q) (GapPath M (slice (liftB B) (i * (b + l) + b)) l q.1 q.2)) ∧
    (∀ i < s, ∀ q, WireOK x gs (tbl.gapT i q) (GapPath M (slice (liftB T) (i * (b + l) + b)) l q.1 q.2)) ∧
    (∀ j < s, ∀ q, WireOK x gs (tbl.gapL j q) (GapPath M (slice (liftB L) (j * (b + l) + b)) l q.1 q.2)) ∧
    (∀ j < s, ∀ q, WireOK x gs (tbl.gapR j q) (GapPath M (slice (liftB R) (j * (b + l) + b)) l q.1 q.2)) ∧
    (∀ i < s + 1, ∀ q, WireOK x gs (tbl.bandBT i q) (BandPath M D (slice (liftB B) (i * (b + l))) (slice (liftB T) (i * (b + l))) q.1 q.2.1 b q.2.2.1 q.2.2.2)) ∧
    (∀ j < s + 1, ∀ q, WireOK x gs (tbl.bandLR j q) (BandPath M D (slice (liftB L) (j * (b + l))) (slice (liftB R) (j * (b + l))) q.1 q.2.1 b q.2.2.1 q.2.2.2)) := by
  dsimp only [buildAllTables]
  let D := s * (b + l) + b
  let M := 10 * D + 6
  let n := 12 * (D + 1) + 2
  let cF := 12 * (D + 1)
  let x := inputX D B T L R
  have hlen : x.length = n := inputX_len D B T L R
  let fG := fun off i gs => buildGapTable n cF M (wSlice cF off D (i * (b + l) + b)) l gs
  let fB := fun off0 off1 i gs => buildBandTable n cF M D (wSlice cF off0 D (i * (b + l))) (wSlice cF off1 D (i * (b + l))) b gs
  let r1 := buildVec (fun _ => cF) (fG 0) s []
  let r2 := buildVec (fun _ => cF) (fG (3 * (D + 1))) s r1.2
  let r3 := buildVec (fun _ => cF) (fG (6 * (D + 1))) s r2.2
  let r4 := buildVec (fun _ => cF) (fG (9 * (D + 1))) s r3.2
  let r5 := buildVec (fun _ => cF) (fB 0 (3 * (D + 1))) (s + 1) r4.2
  let r6 := buildVec (fun _ => cF) (fB (6 * (D + 1)) (9 * (D + 1))) (s + 1) r5.2
  obtain ⟨e2, he2⟩ := buildVec_ext (fun _ => cF) (fG (3 * (D + 1))) (fun i gs => buildGapTable_ext n cF M (wSlice cF (3 * (D + 1)) D (i * (b + l) + b)) l gs) s r1.2
  obtain ⟨e3, he3⟩ := buildVec_ext (fun _ => cF) (fG (6 * (D + 1))) (fun i gs => buildGapTable_ext n cF M (wSlice cF (6 * (D + 1)) D (i * (b + l) + b)) l gs) s r2.2
  obtain ⟨e4, he4⟩ := buildVec_ext (fun _ => cF) (fG (9 * (D + 1))) (fun i gs => buildGapTable_ext n cF M (wSlice cF (9 * (D + 1)) D (i * (b + l) + b)) l gs) s r3.2
  obtain ⟨e5, he5⟩ := buildVec_ext (fun _ => cF) (fB 0 (3 * (D + 1))) (fun i gs => buildBandTable_ext n cF M D (wSlice cF 0 D (i * (b + l))) (wSlice cF (3 * (D + 1)) D (i * (b + l))) b gs) (s + 1) r4.2
  obtain ⟨e6, he6⟩ := buildVec_ext (fun _ => cF) (fB (6 * (D + 1)) (9 * (D + 1))) (fun i gs => buildBandTable_ext n cF M D (wSlice cF (6 * (D + 1)) D (i * (b + l))) (wSlice cF (9 * (D + 1)) D (i * (b + l))) b gs) (s + 1) r5.2
  have pG : ∀ (off : Nat) (A : Fin (D + 1) → Fin 3 → Bool)
      (hA : ∀ gs st t c, WireOK x gs (wSlice cF off D st t c) (slice (liftB A) st t c = true)) (k : Nat) (gs0 : List Gate),
      ∀ i < k, ∀ q, WireOK x (buildVec (fun _ => cF) (fG off) k gs0).2
        ((buildVec (fun _ => cF) (fG off) k gs0).1 i q)
        (GapPath M (slice (liftB A) (i * (b + l) + b)) l q.1 q.2) := by
    intro off A hA k gs0
    exact buildVec_spec (fun _ => cF) (fG off) (fun i gs f => ∀ q, WireOK x gs (f q) (GapPath M (slice (liftB A) (i * (b + l) + b)) l q.1 q.2))
      (fun i gs => buildGapTable_ext n cF M (wSlice cF off D (i * (b + l) + b)) l gs)
      (fun _ gs sfx f hf q => wireOK_ext (gs' := sfx) (hf q))
      (fun i gs q => by
        have bw := buildGapTable_wire gs (cFalse_ok D B T L R gs) (fun t c => hA gs (i * (b + l) + b) t c) l q
        rw [hlen] at bw; exact bw) k gs0
  have pB : ∀ (off0 off1 : Nat) (A0 A1 : Fin (D + 1) → Fin 3 → Bool)
      (hA0 : ∀ gs st t c, WireOK x gs (wSlice cF off0 D st t c) (slice (liftB A0) st t c = true))
      (hA1 : ∀ gs st t c, WireOK x gs (wSlice cF off1 D st t c) (slice (liftB A1) st t c = true)) (k : Nat) (gs0 : List Gate),
      ∀ i < k, ∀ q, WireOK x (buildVec (fun _ => cF) (fB off0 off1) k gs0).2
        ((buildVec (fun _ => cF) (fB off0 off1) k gs0).1 i q)
        (BandPath M D (slice (liftB A0) (i * (b + l))) (slice (liftB A1) (i * (b + l))) q.1 q.2.1 b q.2.2.1 q.2.2.2) := by
    intro off0 off1 A0 A1 hA0 hA1 k gs0
    exact buildVec_spec (fun _ => cF) (fB off0 off1) (fun i gs f => ∀ q, WireOK x gs (f q) (BandPath M D (slice (liftB A0) (i * (b + l))) (slice (liftB A1) (i * (b + l))) q.1 q.2.1 b q.2.2.1 q.2.2.2))
      (fun i gs => buildBandTable_ext n cF M D (wSlice cF off0 D (i * (b + l))) (wSlice cF off1 D (i * (b + l))) b gs)
      (fun _ gs sfx f hf q => wireOK_ext (gs' := sfx) (hf q))
      (fun i gs q => by
        have bw := buildBandTable_wire (len := D) gs (cFalse_ok D B T L R gs) (fun t c => hA0 gs (i * (b + l)) t c) (fun t c => hA1 gs (i * (b + l)) t c) b q
        rw [hlen] at bw; exact bw) k gs0
  have h16 : r6.2 = r1.2 ++ (e2 ++ e3 ++ e4 ++ e5 ++ e6) := by dsimp [r6, r5, r4, r3, r2]; rw [he6, he5, he4, he3, he2]; simp [List.append_assoc]
  have h26 : r6.2 = r2.2 ++ (e3 ++ e4 ++ e5 ++ e6) := by dsimp [r6, r5, r4, r3]; rw [he6, he5, he4, he3]; simp [List.append_assoc]
  have h36 : r6.2 = r3.2 ++ (e4 ++ e5 ++ e6) := by dsimp [r6, r5, r4]; rw [he6, he5, he4]; simp [List.append_assoc]
  have h46 : r6.2 = r4.2 ++ (e5 ++ e6) := by dsimp [r6, r5]; rw [he6, he5]; simp [List.append_assoc]
  have h56 : r6.2 = r5.2 ++ e6 := he6
  refine ⟨fun i hi q => ?_, fun i hi q => ?_, fun j hj q => ?_, fun j hj q => ?_, fun i hi q => ?_, fun j hj q => ?_⟩
  · change WireOK x r6.2 (r1.1 i q) _; rw [h16]; exact wireOK_ext (pG 0 B (fun gs st t c => (wSlice_ok D B T L R gs st t c).1) s [] i hi q)
  · change WireOK x r6.2 (r2.1 i q) _; rw [h26]; exact wireOK_ext (pG (3 * (D + 1)) T (fun gs st t c => (wSlice_ok D B T L R gs st t c).2.1) s r1.2 i hi q)
  · change WireOK x r6.2 (r3.1 j q) _; rw [h36]; exact wireOK_ext (pG (6 * (D + 1)) L (fun gs st t c => (wSlice_ok D B T L R gs st t c).2.2.1) s r2.2 j hj q)
  · change WireOK x r6.2 (r4.1 j q) _; rw [h46]; exact wireOK_ext (pG (9 * (D + 1)) R (fun gs st t c => (wSlice_ok D B T L R gs st t c).2.2.2) s r3.2 j hj q)
  · change WireOK x r6.2 (r5.1 i q) _; rw [h56]; exact wireOK_ext (pB 0 (3 * (D + 1)) B T (fun gs st t c => (wSlice_ok D B T L R gs st t c).1) (fun gs st t c => (wSlice_ok D B T L R gs st t c).2.1) (s + 1) r4.2 i hi q)
  · exact pB (6 * (D + 1)) (9 * (D + 1)) L R (fun gs st t c => (wSlice_ok D B T L R gs st t c).2.2.1) (fun gs st t c => (wSlice_ok D B T L R gs st t c).2.2.2) (s + 1) r5.2 j hj q

def initWires (s b l : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (st : DPState s (s * (b + l) + b)) : List Nat :=
  tbl.bandBT 0 (st.hL 0 0, st.hL ⟨s, Nat.lt_succ_self s⟩ 1, st.hC 0 0, st.hC ⟨s, Nat.lt_succ_self s⟩ 1) ::
  (List.finRange s).map (fun j => tbl.gapL j.val (st.hL j.castSucc 1, st.hL j.succ 0))

theorem initWires_len (s b l : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (st : DPState s (s * (b + l) + b)) :
    (initWires s b l tbl st).length = s + 1 := by
  simp [initWires]

def initCheck (s b l n cFalse cTrue : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) : Nat × List Gate :=
  let D := s * (b + l) + b
  let st := decSt s D idx
  if validIdx s D idx && initPureBool s b l st then
    foldBin n GateOp.and cTrue (initWires s b l tbl st) gs
  else (cFalse, gs)

def stepACheck (s b l n cFalse : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (i : Fin s) (idx1 idx2 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))))
    (gs : List Gate) : Nat × List Gate :=
  let D := s * (b + l) + b
  let st := decSt s D idx1
  let mid := decSt s D idx2
  let z : Int := ((mid.hC ⟨s, Nat.lt_succ_self s⟩ 1).val : Int) -
    6 * (((mid.m ⟨s, Nat.lt_succ_self s⟩).val : Int) - (st.m ⟨s, Nat.lt_succ_self s⟩).val)
  if validIdx s D idx1 && validIdx s D idx2 && stepAPureBool s b l i st mid then
    let cT1 : Fin (10 * D + 6) := ⟨min z.toNat (10 * D + 5), by omega⟩
    addBin n GateOp.and (tbl.gapB i.val (st.hC 0 0, mid.hC 0 0))
      (tbl.gapT i.val (st.hC ⟨s, Nat.lt_succ_self s⟩ 1, cT1)) gs
  else (cFalse, gs)

def stepBCheck (s b l cFalse : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (i : Fin s) (idx1 idx2 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) : Nat :=
  let D := s * (b + l) + b
  let mid := decSt s D idx1
  let st' := decSt s D idx2
  if validIdx s D idx1 && validIdx s D idx2 && stepBPureBool s b l i mid st' then
    tbl.bandBT (i.val + 1) (mid.hC 0 0, mid.hC ⟨s, Nat.lt_succ_self s⟩ 1, st'.hC 0 0, st'.hC ⟨s, Nat.lt_succ_self s⟩ 1)
  else cFalse

def finalWires (s b l : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (st : DPState s (s * (b + l) + b)) : List Nat :=
  let D := s * (b + l) + b
  (List.finRange s).map (fun j => tbl.gapR j.val (st.hC j.castSucc 1, st.hC j.succ 0)) ++
  (List.finRange (s + 1)).map (fun j =>
    let z0 : Int := ((st.hC j 0).val : Int) - 6 * (((st.m j).val : Int) - D)
    let z1 : Int := ((st.hC j 1).val : Int) - 6 * (((st.m j).val : Int) - D)
    tbl.bandLR j.val (st.hL j 0, ⟨min z0.toNat (10 * D + 5), by omega⟩,
      st.hL j 1, ⟨min z1.toNat (10 * D + 5), by omega⟩))

theorem finalWires_len (s b l : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (st : DPState s (s * (b + l) + b)) :
    (finalWires s b l tbl st).length = 2 * s + 1 := by
  simp [finalWires]; omega

def finalCheck (s b l n cFalse cTrue : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) : Nat × List Gate :=
  let D := s * (b + l) + b
  let st := decSt s D idx
  if validIdx s D idx && finalPureBool s b l st then
    foldBin n GateOp.and cTrue (finalWires s b l tbl st) gs
  else (cFalse, gs)

theorem initCheck_ext (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) :
    ∃ sfx, (initCheck s b l n cF cT tbl idx gs).2 = gs ++ sfx := by
  dsimp [initCheck]; split_ifs
  · exact foldBin_ext n GateOp.and cT _ gs
  · exact ⟨[], by simp⟩

theorem initCheck_len (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) :
    (initCheck s b l n cF cT tbl idx gs).2.length ≤ gs.length + (s + 1) := by
  dsimp [initCheck]; split_ifs
  · rw [foldBin_len, initWires_len]
  · simp

theorem stepACheck_ext (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (i : Fin s) (idx1 idx2 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) :
    ∃ sfx, (stepACheck s b l n cF tbl i idx1 idx2 gs).2 = gs ++ sfx := by
  dsimp [stepACheck]; split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨[], by simp⟩

theorem stepACheck_len (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (i : Fin s) (idx1 idx2 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) :
    (stepACheck s b l n cF tbl i idx1 idx2 gs).2.length ≤ gs.length + 1 := by
  dsimp [stepACheck]; split_ifs
  · simp [addBin]
  · simp

theorem finalCheck_ext (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) :
    ∃ sfx, (finalCheck s b l n cF cT tbl idx gs).2 = gs ++ sfx := by
  dsimp [finalCheck]; split_ifs
  · exact foldBin_ext n GateOp.and cT _ gs
  · exact ⟨[], by simp⟩

theorem finalCheck_len (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) :
    (finalCheck s b l n cF cT tbl idx gs).2.length ≤ gs.length + (2 * s + 1) := by
  dsimp [finalCheck]; split_ifs
  · rw [foldBin_len, finalWires_len]
  · simp

theorem initCheck_fst_lt (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < n) (hcT : cT < n)
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) :
    (initCheck s b l n cF cT tbl idx gs).1 < n + (initCheck s b l n cF cT tbl idx gs).2.length := by
  dsimp [initCheck]; split_ifs
  · exact foldBin_fst_lt _ _ _ _ _ (by omega)
  · exact Nat.lt_of_lt_of_le hcF (Nat.le_add_right _ _)

theorem initCheck_good_lt (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < n) (hcT : cT < n)
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) (hg : GoodList n gs)
    (hgL : ∀ j < s, ∀ q, tbl.gapL j q < n + gs.length) (hbBT : ∀ q, tbl.bandBT 0 q < n + gs.length) :
    GoodList n (initCheck s b l n cF cT tbl idx gs).2 ∧
    (initCheck s b l n cF cT tbl idx gs).1 < n + (initCheck s b l n cF cT tbl idx gs).2.length := by
  refine ⟨?_, initCheck_fst_lt s b l n cF cT tbl hcF hcT idx gs⟩
  dsimp [initCheck]; split_ifs
  · refine foldBin_good GateOp.and (Or.inl rfl) cT _ gs hg (by omega) ?_
    intro w hw; dsimp [initWires] at hw
    rcases List.mem_cons.mp hw with rfl | hm
    · exact hbBT _
    · rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
      exact hgL j.val j.isLt _
  · exact hg

theorem stepACheck_fst_lt (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < n) (i : Fin s) (idx1 idx2 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) :
    (stepACheck s b l n cF tbl i idx1 idx2 gs).1 < n + (stepACheck s b l n cF tbl i idx1 idx2 gs).2.length := by
  dsimp [stepACheck]; split_ifs
  · simp [addBin]
  · exact Nat.lt_of_lt_of_le hcF (Nat.le_add_right _ _)

theorem stepACheck_good_lt (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < n) (i : Fin s)
    (idx1 idx2 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) (hg : GoodList n gs)
    (hgB : ∀ q, tbl.gapB i.val q < n + gs.length) (hgT : ∀ q, tbl.gapT i.val q < n + gs.length) :
    GoodList n (stepACheck s b l n cF tbl i idx1 idx2 gs).2 ∧
    (stepACheck s b l n cF tbl i idx1 idx2 gs).1 < n + (stepACheck s b l n cF tbl i idx1 idx2 gs).2.length := by
  refine ⟨?_, stepACheck_fst_lt s b l n cF tbl hcF i idx1 idx2 gs⟩
  dsimp [stepACheck]; split_ifs
  · exact addBin_good GateOp.and (Or.inl rfl) hg (hgB _) (hgT _)
  · exact hg

theorem stepBCheck_lt (s b l bd cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < bd) (i : Fin s) (hbBT : ∀ q, tbl.bandBT (i.val + 1) q < bd)
    (idx1 idx2 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) :
    stepBCheck s b l cF tbl i idx1 idx2 < bd := by
  dsimp [stepBCheck]; split_ifs
  · exact hbBT _
  · exact hcF

theorem finalCheck_fst_lt (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < n) (hcT : cT < n)
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) :
    (finalCheck s b l n cF cT tbl idx gs).1 < n + (finalCheck s b l n cF cT tbl idx gs).2.length := by
  dsimp [finalCheck]; split_ifs
  · exact foldBin_fst_lt _ _ _ _ _ (by omega)
  · exact Nat.lt_of_lt_of_le hcF (Nat.le_add_right _ _)

theorem finalCheck_good_lt (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < n) (hcT : cT < n)
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) (gs : List Gate) (hg : GoodList n gs)
    (hgR : ∀ j < s, ∀ q, tbl.gapR j q < n + gs.length) (hbLR : ∀ j < s + 1, ∀ q, tbl.bandLR j q < n + gs.length) :
    GoodList n (finalCheck s b l n cF cT tbl idx gs).2 ∧
    (finalCheck s b l n cF cT tbl idx gs).1 < n + (finalCheck s b l n cF cT tbl idx gs).2.length := by
  refine ⟨?_, finalCheck_fst_lt s b l n cF cT tbl hcF hcT idx gs⟩
  dsimp [finalCheck]; split_ifs
  · refine foldBin_good GateOp.and (Or.inl rfl) cT _ gs hg (by omega) ?_
    intro w hw; dsimp [finalWires] at hw
    rcases List.mem_append.mp hw with hm | hm
    · rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
      exact hgR j.val j.isLt _
    · rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
      exact hbLR j.val j.isLt _
  · exact hg

theorem fin_min_eq {M : Nat} (c : Fin (M + 1)) (z : Int) (hz : (c.val : Int) = z) :
    (⟨min z.toNat M, by omega⟩ : Fin (M + 1)) = c :=
  Fin.ext (by simp only [Fin.val_mk]; omega)

theorem foldBin_append (n : Nat) (op : GateOp) (acc : Nat) (xs ys : List Nat) (gs : List Gate) :
    foldBin n op acc (xs ++ ys) gs =
      let r := foldBin n op acc xs gs
      foldBin n op r.1 ys r.2 := by
  induction xs generalizing acc gs with
  | nil => simp [foldBin]
  | cons w xs ih => simp [foldBin, ih]

theorem initCheck_wire {s b l cF cT : Nat} {B T L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool}
    {tbl : AllTables s (10 * (s * (b + l) + b) + 6)} {gs0 : List Gate}
    (hcF : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cF False)
    (hcT : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cT True)
    (hgL : ∀ j < s, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapL j q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB L) (j * (b + l) + b)) l q.1 q.2))
    (hbBT : ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.bandBT 0 q)
      (BandPath (10 * (s * (b + l) + b) + 6) (s * (b + l) + b) (slice (liftB B) 0) (slice (liftB T) 0)
        q.1 q.2.1 b q.2.2.1 q.2.2.2))
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) :
    WireOK (inputX (s * (b + l) + b) B T L R)
      (initCheck s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl idx gs0).2
      (initCheck s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl idx gs0).1
      (validIdx s (s * (b + l) + b) idx = true ∧ InitOK s b l B T L (decSt s (s * (b + l) + b) idx)) := by
  dsimp only [initCheck]
  by_cases hv : validIdx s (s * (b + l) + b) idx = true
  · by_cases hp : initPureBool s b l (decSt s (s * (b + l) + b) idx) = true
    · rw [if_pos (by simp [hv, hp])]
      dsimp only [initWires, foldBin]
      let st := decSt s (s * (b + l) + b) idx
      have h0 := addBin_and_wire hcT (hbBT (st.hL 0 0, st.hL ⟨s, Nat.lt_succ_self s⟩ 1, st.hC 0 0, st.hC ⟨s, Nat.lt_succ_self s⟩ 1))
      have hm := foldBin_and_map_aux (addBin (inputX (s * (b + l) + b) B T L R).length GateOp.and cT _ gs0).1
        (fun j : Fin s => tbl.gapL j.val (st.hL j.castSucc 1, st.hL j.succ 0))
        (List.finRange s) (addBin (inputX (s * (b + l) + b) B T L R).length GateOp.and cT _ gs0).2 h0
        (fun j _ => wireOK_ext (hgL j.val j.isLt _))
      refine wireOK_iff hm ?_
      have hp' := (initPureBool_iff s b l st).mp hp
      simp only [List.mem_finRange, true_implies, true_and, bandPath_iff_bandOK, gapPath_iff_gapOK, Nat.zero_mul]
      constructor
      · rintro ⟨hbd, hgp⟩; exact ⟨hv, hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2, hgp, hbd⟩
      · rintro ⟨_, _, _, _, _, hgp, hbd⟩; exact ⟨hbd, hgp⟩
    · rw [if_neg (by simp [hv, hp])]
      refine wireOK_iff hcF ?_
      have hpi := initPureBool_iff s b l (decSt s (s * (b + l) + b) idx)
      simp only [false_iff, not_and]; intro _ hi; apply hp; rw [hpi]
      exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1⟩
  · rw [if_neg (by simp [hv])]
    exact wireOK_iff hcF (by simp [hv])

theorem stepACheck_wire {s b l cF : Nat} {B T L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool}
    {tbl : AllTables s (10 * (s * (b + l) + b) + 6)} {gs0 : List Gate}
    (hcF : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cF False)
    (i : Fin s)
    (hgB : ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapB i.val q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB B) (i.val * (b + l) + b)) l q.1 q.2))
    (hgT : ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapT i.val q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB T) (i.val * (b + l) + b)) l q.1 q.2))
    (idx1 idx2 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) :
    WireOK (inputX (s * (b + l) + b) B T L R)
      (stepACheck s b l (inputX (s * (b + l) + b) B T L R).length cF tbl i idx1 idx2 gs0).2
      (stepACheck s b l (inputX (s * (b + l) + b) B T L R).length cF tbl i idx1 idx2 gs0).1
      (validIdx s (s * (b + l) + b) idx1 = true ∧ validIdx s (s * (b + l) + b) idx2 = true ∧
        StepAOK s b l B T i (decSt s (s * (b + l) + b) idx1) (decSt s (s * (b + l) + b) idx2)) := by
  dsimp only [stepACheck]
  by_cases hv : validIdx s (s * (b + l) + b) idx1 = true ∧ validIdx s (s * (b + l) + b) idx2 = true
  · by_cases hp : stepAPureBool s b l i (decSt s (s * (b + l) + b) idx1) (decSt s (s * (b + l) + b) idx2) = true
    · rw [if_pos (by simp [hv.1, hv.2, hp])]
      let st := decSt s (s * (b + l) + b) idx1
      let mid := decSt s (s * (b + l) + b) idx2
      let z : Int := ((mid.hC ⟨s, Nat.lt_succ_self s⟩ 1).val : Int) -
        6 * (((mid.m ⟨s, Nat.lt_succ_self s⟩).val : Int) - (st.m ⟨s, Nat.lt_succ_self s⟩).val)
      let cT0 : Fin (10 * (s * (b + l) + b) + 6) := ⟨min z.toNat (10 * (s * (b + l) + b) + 5), by omega⟩
      have hp' := (stepAPureBool_iff s b l i st mid).mp hp
      obtain ⟨cT1, hcT1⟩ := hp'.2.2.2.2
      have hce : cT0 = cT1 := fin_min_eq cT1 z hcT1
      have hm := addBin_and_wire (hgB (st.hC 0 0, mid.hC 0 0)) (hgT (st.hC ⟨s, Nat.lt_succ_self s⟩ 1, cT0))
      refine wireOK_iff hm ?_
      simp only [gapPath_iff_gapOK]
      rw [hce]
      constructor
      · rintro ⟨hB, hT⟩; exact ⟨hv.1, hv.2, hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, hB, cT1, hcT1, hT⟩
      · rintro ⟨_, _, _, _, _, _, hB, cT1', hcT1', hT'⟩
        have heq : cT1' = cT1 := Fin.ext (Int.ofNat.inj (hcT1'.trans hcT1.symm))
        rw [← heq]; exact ⟨hB, hT'⟩
    · rw [if_neg (by simp [hv.1, hv.2, hp])]
      refine wireOK_iff hcF ?_
      simp only [false_iff, not_and]; intro _ _ hs; apply hp; rw [stepAPureBool_iff]
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, let ⟨c, hc, _⟩ := hs.2.2.2.2.2; ⟨c, hc⟩⟩
  · rw [if_neg (by by_contra h; simp only [Bool.and_eq_true] at h; exact hv ⟨h.1.1, h.1.2⟩)]
    refine wireOK_iff hcF ?_
    simp only [false_iff]; rintro ⟨h1, h2, _⟩; exact hv ⟨h1, h2⟩

theorem stepBCheck_wire {s b l cF : Nat} {B T L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool}
    {tbl : AllTables s (10 * (s * (b + l) + b) + 6)} {gs0 : List Gate}
    (hcF : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cF False)
    (i : Fin s)
    (hbBT : ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.bandBT (i.val + 1) q)
      (BandPath (10 * (s * (b + l) + b) + 6) (s * (b + l) + b) (slice (liftB B) ((i.val + 1) * (b + l)))
        (slice (liftB T) ((i.val + 1) * (b + l))) q.1 q.2.1 b q.2.2.1 q.2.2.2))
    (idx1 idx2 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) :
    WireOK (inputX (s * (b + l) + b) B T L R) gs0 (stepBCheck s b l cF tbl i idx1 idx2)
      (validIdx s (s * (b + l) + b) idx1 = true ∧ validIdx s (s * (b + l) + b) idx2 = true ∧
        StepBOK s b l B T i (decSt s (s * (b + l) + b) idx1) (decSt s (s * (b + l) + b) idx2)) := by
  dsimp only [stepBCheck]
  by_cases hv : validIdx s (s * (b + l) + b) idx1 = true ∧ validIdx s (s * (b + l) + b) idx2 = true
  · by_cases hp : stepBPureBool s b l i (decSt s (s * (b + l) + b) idx1) (decSt s (s * (b + l) + b) idx2) = true
    · rw [if_pos (by simp [hv.1, hv.2, hp])]
      let mid := decSt s (s * (b + l) + b) idx1
      let st' := decSt s (s * (b + l) + b) idx2
      refine wireOK_iff (hbBT (mid.hC 0 0, mid.hC ⟨s, Nat.lt_succ_self s⟩ 1, st'.hC 0 0, st'.hC ⟨s, Nat.lt_succ_self s⟩ 1)) ?_
      have hp' := (stepBPureBool_iff s b l i mid st').mp hp
      simp only [bandPath_iff_bandOK]
      constructor
      · intro hbd; exact ⟨hv.1, hv.2, hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2, hbd⟩
      · rintro ⟨_, _, _, _, _, _, hbd⟩; exact hbd
    · rw [if_neg (by simp [hv.1, hv.2, hp])]
      refine wireOK_iff hcF ?_
      simp only [false_iff, not_and]; intro _ _ hs; apply hp; rw [stepBPureBool_iff]
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · rw [if_neg (by by_contra h; simp only [Bool.and_eq_true] at h; exact hv ⟨h.1.1, h.1.2⟩)]
    refine wireOK_iff hcF ?_
    simp only [false_iff]; rintro ⟨h1, h2, _⟩; exact hv ⟨h1, h2⟩

theorem finalCheck_wire {s b l cF cT : Nat} {B T L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool}
    {tbl : AllTables s (10 * (s * (b + l) + b) + 6)} {gs0 : List Gate}
    (hcF : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cF False)
    (hcT : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cT True)
    (hgR : ∀ j < s, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapR j q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB R) (j * (b + l) + b)) l q.1 q.2))
    (hbLR : ∀ j < s + 1, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.bandLR j q)
      (BandPath (10 * (s * (b + l) + b) + 6) (s * (b + l) + b) (slice (liftB L) (j * (b + l)))
        (slice (liftB R) (j * (b + l))) q.1 q.2.1 b q.2.2.1 q.2.2.2))
    (idx : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) :
    WireOK (inputX (s * (b + l) + b) B T L R)
      (finalCheck s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl idx gs0).2
      (finalCheck s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl idx gs0).1
      (validIdx s (s * (b + l) + b) idx = true ∧ FinalOK s b l L R (decSt s (s * (b + l) + b) idx)) := by
  dsimp only [finalCheck]
  by_cases hv : validIdx s (s * (b + l) + b) idx = true
  · by_cases hp : finalPureBool s b l (decSt s (s * (b + l) + b) idx) = true
    · rw [if_pos (by simp [hv, hp])]
      let st := decSt s (s * (b + l) + b) idx
      dsimp only [finalWires]; rw [foldBin_append]
      have h1 := foldBin_and_map cT (fun j : Fin s => tbl.gapR j.val (st.hC j.castSucc 1, st.hC j.succ 0))
        (List.finRange s) gs0 hcT (fun j _ => hgR j.val j.isLt (st.hC j.castSucc 1, st.hC j.succ 0))
      have ⟨sfx, hsfx⟩ := foldBin_ext (inputX (s * (b + l) + b) B T L R).length GateOp.and cT
        ((List.finRange s).map fun j => tbl.gapR j.val (st.hC j.castSucc 1, st.hC j.succ 0)) gs0
      have h2 := foldBin_and_map_aux _ (fun j : Fin (s + 1) =>
        let z0 : Int := ((st.hC j 0).val : Int) - 6 * (((st.m j).val : Int) - ↑(s * (b + l) + b))
        let z1 : Int := ((st.hC j 1).val : Int) - 6 * (((st.m j).val : Int) - ↑(s * (b + l) + b))
        tbl.bandLR j.val (st.hL j 0, ⟨min z0.toNat (10 * (s * (b + l) + b) + 5), by omega⟩, st.hL j 1, ⟨min z1.toNat (10 * (s * (b + l) + b) + 5), by omega⟩))
        (List.finRange (s + 1)) _ h1 (fun j _ => by rw [hsfx]; exact wireOK_ext (hbLR j.val j.isLt _))
      refine wireOK_iff h2 ?_
      have hp' := (finalPureBool_iff s b l st).mp hp
      simp only [List.mem_finRange, true_implies, gapPath_iff_gapOK, bandPath_iff_bandOK]
      have mk_eq : ∀ (j : Fin (s + 1)) (c : Fin 2) (cR : Fin (10 * (s * (b + l) + b) + 6))
          (hc : (cR.val : Int) = ((st.hC j c).val : Int) - 6 * (((st.m j).val : Int) - ↑(s * (b + l) + b))),
          (⟨min (((st.hC j c).val : Int) - 6 * (((st.m j).val : Int) - ↑(s * (b + l) + b))).toNat
            (10 * (s * (b + l) + b) + 5), by omega⟩ : Fin (10 * (s * (b + l) + b) + 6)) = cR := by
        intro j c cR hc; apply Fin.ext; simp only [Fin.val_mk]; omega
      constructor
      · rintro ⟨hgp, hbd⟩
        refine ⟨hv, hgp, fun j => ?_⟩
        obtain ⟨cR0, cR1, hc0, hc1⟩ := hp' j
        have hb := hbd j
        rw [mk_eq j 0 cR0 hc0, mk_eq j 1 cR1 hc1] at hb
        exact ⟨cR0, cR1, hc0, hc1, hb⟩
      · rintro ⟨_, hgp, hbd⟩
        refine ⟨hgp, fun j => ?_⟩
        obtain ⟨cR0, cR1, hc0, hc1, hbj⟩ := hbd j
        rw [mk_eq j 0 cR0 hc0, mk_eq j 1 cR1 hc1]; exact hbj
    · rw [if_neg (by simp [hv, hp])]
      refine wireOK_iff hcF ?_
      simp only [false_iff, not_and]; intro _ hf; apply hp; rw [finalPureBool_iff]
      intro j; obtain ⟨c0, c1, h0, h1, _⟩ := hf.2 j; exact ⟨c0, c1, h0, h1⟩
  · rw [if_neg (by simp [hv])]
    exact wireOK_iff hcF (by simp [hv])

def foldOrAnd {α : Type} (n : Nat) (w1 : α → Nat) (step : α → List Gate → Nat × List Gate) :
    List α → Nat → List Gate → Nat × List Gate
  | [], acc, gs => (acc, gs)
  | a :: xs, acc, gs =>
    let r1 := step a gs
    let r2 := addBin n GateOp.and (w1 a) r1.1 r1.2
    let r3 := addBin n GateOp.or acc r2.1 r2.2
    foldOrAnd n w1 step xs r3.1 r3.2

theorem foldOrAnd_ext {α : Type} (n : Nat) (w1 : α → Nat) (step : α → List Gate → Nat × List Gate)
    (hext : ∀ a gs, ∃ sfx, (step a gs).2 = gs ++ sfx) (xs : List α) (acc : Nat) (gs : List Gate) :
    ∃ sfx, (foldOrAnd n w1 step xs acc gs).2 = gs ++ sfx := by
  induction xs generalizing acc gs with
  | nil => exact ⟨[], by simp [foldOrAnd]⟩
  | cons a xs ih =>
    obtain ⟨s1, hs1⟩ := hext a gs
    let r2 := addBin n GateOp.and (w1 a) (step a gs).1 (step a gs).2
    let r3 := addBin n GateOp.or acc r2.1 r2.2
    obtain ⟨s2, hs2⟩ := ih r3.1 r3.2
    refine ⟨s1 ++ [⟨GateOp.and, [w1 a, (step a gs).1]⟩, ⟨GateOp.or, [acc, r2.1]⟩] ++ s2, ?_⟩
    change (foldOrAnd n w1 step xs r3.1 r3.2).2 = _
    rw [hs2]; dsimp [r3, r2, addBin]; rw [hs1]; simp [List.append_assoc]

theorem foldOrAnd_len {α : Type} (n : Nat) (w1 : α → Nat) (step : α → List Gate → Nat × List Gate)
    (B : Nat) (hlen : ∀ a gs, (step a gs).2.length ≤ gs.length + B)
    (xs : List α) (acc : Nat) (gs : List Gate) :
    (foldOrAnd n w1 step xs acc gs).2.length ≤ gs.length + xs.length * (B + 2) := by
  induction xs generalizing acc gs with
  | nil => simp [foldOrAnd]
  | cons a xs ih =>
    have h1 := hlen a gs
    dsimp [foldOrAnd]
    have h2 := ih (addBin n GateOp.or acc (addBin n GateOp.and (w1 a) (step a gs).1 (step a gs).2).1
      (addBin n GateOp.and (w1 a) (step a gs).1 (step a gs).2).2).1
      (addBin n GateOp.or acc (addBin n GateOp.and (w1 a) (step a gs).1 (step a gs).2).1
        (addBin n GateOp.and (w1 a) (step a gs).1 (step a gs).2).2).2
    simp only [addBin, List.length_append, List.length_cons, List.length_nil] at h2 ⊢
    rw [Nat.add_one_mul]; omega

theorem foldOrAnd_good_lt {α : Type} (n : Nat) (w1 : α → Nat) (step : α → List Gate → Nat × List Gate)
    (gs0 : List Gate) (hext : ∀ a gs, ∃ sfx, (step a gs).2 = gs ++ sfx)
    (hgood : ∀ a gs, GoodList n gs → (∃ sfx, gs = gs0 ++ sfx) →
      GoodList n (step a gs).2 ∧ (step a gs).1 < n + (step a gs).2.length)
    (xs : List α) (acc : Nat) (gs : List Gate) (hg : GoodList n gs)
    (hpre : ∃ sfx, gs = gs0 ++ sfx)
    (ha : acc < n + gs.length) (hw1 : ∀ a ∈ xs, w1 a < n + gs.length) :
    GoodList n (foldOrAnd n w1 step xs acc gs).2 ∧
    (foldOrAnd n w1 step xs acc gs).1 < n + (foldOrAnd n w1 step xs acc gs).2.length := by
  induction xs generalizing acc gs with
  | nil => exact ⟨hg, ha⟩
  | cons a xs ih =>
    obtain ⟨s0, hs0⟩ := hpre
    obtain ⟨hg1, hlt1⟩ := hgood a gs hg ⟨s0, hs0⟩
    obtain ⟨s1, hs1⟩ := hext a gs
    have hw1a : w1 a < n + (step a gs).2.length := by
      rw [hs1, List.length_append]; exact Nat.lt_of_lt_of_le (hw1 a List.mem_cons_self) (by omega)
    let r2 := addBin n GateOp.and (w1 a) (step a gs).1 (step a gs).2
    let r3 := addBin n GateOp.or acc r2.1 r2.2
    have hg2 : GoodList n r2.2 := addBin_good GateOp.and (Or.inl rfl) hg1 hw1a hlt1
    have hlt2 : r2.1 < n + r2.2.length := by dsimp [r2, addBin]; simp
    have ha2 : acc < n + r2.2.length := by
      dsimp [r2, addBin]; rw [List.length_append, List.length_cons, List.length_nil, hs1, List.length_append]
      exact Nat.lt_of_lt_of_le ha (by omega)
    have hg3 : GoodList n r3.2 := addBin_good GateOp.or (Or.inr rfl) hg2 ha2 hlt2
    have hlt3 : r3.1 < n + r3.2.length := by dsimp [r3, addBin]; simp
    have hr3 : r3.2 = gs ++ (s1 ++ [⟨GateOp.and, [w1 a, (step a gs).1]⟩, ⟨GateOp.or, [acc, r2.1]⟩]) := by
      dsimp [r3, r2, addBin]; rw [hs1]; simp [List.append_assoc]
    have hpre3 : ∃ sfx, r3.2 = gs0 ++ sfx := ⟨s0 ++ s1 ++ [⟨GateOp.and, [w1 a, (step a gs).1]⟩, ⟨GateOp.or, [acc, r2.1]⟩], by
      rw [hr3, hs0]; simp [List.append_assoc]⟩
    refine ih r3.1 r3.2 hg3 hpre3 hlt3 fun b hb => ?_
    have hwb := hw1 b (List.mem_cons_of_mem a hb)
    rw [hr3, List.length_append]; omega

theorem foldOrAnd_wire {α : Type} {x : List Bool} (w1 : α → Nat) (step : α → List Gate → Nat × List Gate)
    {P Q : α → Prop} {R : Prop} (gs0 : List Gate)
    (hext : ∀ a gs, ∃ sfx, (step a gs).2 = gs ++ sfx)
    (hstep : ∀ a gs, (∃ sfx, gs = gs0 ++ sfx) → WireOK x (step a gs).2 (step a gs).1 (Q a))
    (xs : List α) (acc : Nat) (gs : List Gate) (hpre : ∃ sfx, gs = gs0 ++ sfx)
    (ha : WireOK x gs acc R) (hw1 : ∀ a ∈ xs, WireOK x gs (w1 a) (P a)) :
    WireOK x (foldOrAnd x.length w1 step xs acc gs).2
      (foldOrAnd x.length w1 step xs acc gs).1 (R ∨ ∃ a ∈ xs, P a ∧ Q a) := by
  induction xs generalizing acc gs R with
  | nil => simpa [foldOrAnd] using ha
  | cons a xs ih =>
    obtain ⟨s0, hs0⟩ := hpre
    obtain ⟨s1, hs1⟩ := hext a gs
    have hs := hstep a gs ⟨s0, hs0⟩
    have ha1 : WireOK x (step a gs).2 (w1 a) (P a) := by rw [hs1]; exact wireOK_ext (hw1 a List.mem_cons_self)
    have ha2 := addBin_and_wire ha1 hs
    let r2 := addBin x.length GateOp.and (w1 a) (step a gs).1 (step a gs).2
    let r3 := addBin x.length GateOp.or acc r2.1 r2.2
    have ha_acc : WireOK x r2.2 acc R := by
      dsimp [r2, addBin]; rw [hs1, List.append_assoc]; exact wireOK_ext ha
    have ha3 := addBin_or_wire ha_acc ha2
    have hpre3 : ∃ sfx, r3.2 = gs0 ++ sfx := by
      refine ⟨s0 ++ s1 ++ [⟨GateOp.and, [w1 a, (step a gs).1]⟩, ⟨GateOp.or, [acc, r2.1]⟩], ?_⟩
      dsimp [r3, r2, addBin]; rw [hs1, hs0]; simp [List.append_assoc]
    have hw1' : ∀ b ∈ xs, WireOK x r3.2 (w1 b) (P b) := by
      intro b hb
      have hr3 : r3.2 = gs ++ (s1 ++ [⟨GateOp.and, [w1 a, (step a gs).1]⟩, ⟨GateOp.or, [acc, r2.1]⟩]) := by
        dsimp [r3, r2, addBin]; rw [hs1]; simp [List.append_assoc]
      rw [hr3]; exact wireOK_ext (hw1 b (List.mem_cons_of_mem a hb))
    exact wireOK_iff (ih r3.1 r3.2 hpre3 ha3 hw1') (by simp [or_assoc])

def dpInit (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (gs : List Gate) : (Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat) × List Gate :=
  mapBuild (initCheck s b l n cF cT tbl) (List.finRange ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) gs

def dpStepA (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (i : Fin s) (prev : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat)
    (gs : List Gate) : (Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat) × List Gate :=
  let all := List.finRange ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))
  mapBuild (fun midIdx gs' => foldOrAnd n prev (fun stIdx => stepACheck s b l n cF tbl i stIdx midIdx) all cF gs') all gs

def dpStepB (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (i : Fin s) (prev : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat)
    (gs : List Gate) : (Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat) × List Gate :=
  let all := List.finRange ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))
  mapBuild (fun stIdx' gs' => foldOrAnd n prev (fun midIdx gs'' => (stepBCheck s b l cF tbl i midIdx stIdx', gs'')) all cF gs') all gs

def dpLoop (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (dp0 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat) :
    (k : Nat) → k ≤ s → List Gate → (Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat) × List Gate
  | 0, _, gs => (dp0, gs)
  | k + 1, hk, gs =>
    let r1 := dpLoop s b l n cF tbl dp0 k (by omega) gs
    let rA := dpStepA s b l n cF tbl ⟨k, hk⟩ r1.1 r1.2
    dpStepB s b l n cF tbl ⟨k, hk⟩ rA.1 rA.2

def dpFinal (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (dpS : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat)
    (gs : List Gate) : Nat × List Gate :=
  foldOrAnd n dpS (finalCheck s b l n cF cT tbl) (List.finRange ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))) cF gs

def dpFull (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6)) (gs : List Gate) :
    Nat × List Gate :=
  let r0 := dpInit s b l n cF cT tbl gs
  let rL := dpLoop s b l n cF tbl r0.1 s (le_refl s) r0.2
  dpFinal s b l n cF cT tbl rL.1 rL.2

theorem dpInit_len (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6)) (gs : List Gate) :
    (dpInit s b l n cF cT tbl gs).2.length ≤
      gs.length + (11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)) * (s + 1) := by
  have h := mapBuild_len (initCheck s b l n cF cT tbl) (s + 1) (initCheck_len s b l n cF cT tbl)
    (List.finRange _) gs
  simpa [dpInit] using h

theorem dpStepA_len (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (i : Fin s) (prev : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat) (gs : List Gate) :
    (dpStepA s b l n cF tbl i prev gs).2.length ≤
      gs.length + ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) *
        ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)) * 3) := by
  have h := mapBuild_len (fun midIdx gs' => foldOrAnd n prev (fun stIdx => stepACheck s b l n cF tbl i stIdx midIdx) (List.finRange _) cF gs')
    ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)) * 3)
    (fun midIdx gs' => by
      have h1 := foldOrAnd_len n prev (fun stIdx => stepACheck s b l n cF tbl i stIdx midIdx) 1
        (fun stIdx => stepACheck_len s b l n cF tbl i stIdx midIdx) (List.finRange _) cF gs'
      simpa using h1) (List.finRange _) gs
  simpa [dpStepA] using h

theorem dpStepB_len (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (i : Fin s) (prev : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat) (gs : List Gate) :
    (dpStepB s b l n cF tbl i prev gs).2.length ≤
      gs.length + ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) *
        ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)) * 2) := by
  have h := mapBuild_len (fun stIdx' gs' => foldOrAnd n prev (fun midIdx gs'' => (stepBCheck s b l cF tbl i midIdx stIdx', gs'')) (List.finRange _) cF gs')
    ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)) * 2)
    (fun stIdx' gs' => by
      have h1 := foldOrAnd_len n prev (fun midIdx gs'' => (stepBCheck s b l cF tbl i midIdx stIdx', gs'')) 0
        (fun _ gs'' => Nat.le_refl gs''.length) (List.finRange _) cF gs'
      simpa using h1) (List.finRange _) gs
  simpa [dpStepB] using h

theorem dpLoop_len (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (dp0 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat)
    (k : Nat) (hk : k ≤ s) (gs : List Gate) :
    let K := (11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))
    (dpLoop s b l n cF tbl dp0 k hk gs).2.length ≤ gs.length + k * (K * (K * 5)) := by
  induction k generalizing gs with
  | zero => simp [dpLoop]
  | succ k ih =>
    intro K
    dsimp [dpLoop]
    let r1 := dpLoop s b l n cF tbl dp0 k (by omega) gs
    let rA := dpStepA s b l n cF tbl ⟨k, hk⟩ r1.1 r1.2
    have h1 : r1.2.length ≤ gs.length + k * (K * (K * 5)) := ih (by omega) gs
    have hA : rA.2.length ≤ r1.2.length + K * (K * 3) := dpStepA_len s b l n cF tbl ⟨k, hk⟩ r1.1 r1.2
    have hB : (dpStepB s b l n cF tbl ⟨k, hk⟩ rA.1 rA.2).2.length ≤ rA.2.length + K * (K * 2) :=
      dpStepB_len s b l n cF tbl ⟨k, hk⟩ rA.1 rA.2
    have hm : K * (K * 3) + K * (K * 2) = K * (K * 5) := by ring
    have hs : (k + 1) * (K * (K * 5)) = k * (K * (K * 5)) + K * (K * 5) := Nat.add_one_mul _ _
    change (dpStepB s b l n cF tbl ⟨k, hk⟩ rA.1 rA.2).2.length ≤ gs.length + (k + 1) * (K * (K * 5))
    omega

theorem dpFull_len (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6)) (gs : List Gate) :
    let K := (11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))
    (dpFull s b l n cF cT tbl gs).2.length ≤ gs.length + K * (s + 1) + s * (K * (K * 5)) + K * (2 * s + 3) := by
  intro K
  dsimp [dpFull, dpFinal]
  let r0 := dpInit s b l n cF cT tbl gs
  let rL := dpLoop s b l n cF tbl r0.1 s (le_refl s) r0.2
  have h0 : r0.2.length ≤ gs.length + K * (s + 1) := dpInit_len s b l n cF cT tbl gs
  have hL : rL.2.length ≤ r0.2.length + s * (K * (K * 5)) := dpLoop_len s b l n cF tbl r0.1 s (le_refl s) r0.2
  have hF := foldOrAnd_len n rL.1 (finalCheck s b l n cF cT tbl) (2 * s + 1)
    (finalCheck_len s b l n cF cT tbl) (List.finRange _) cF rL.2
  rw [List.length_finRange, show 2 * s + 1 + 2 = 2 * s + 3 by omega] at hF
  change (foldOrAnd n rL.1 (finalCheck s b l n cF cT tbl) (List.finRange K) cF rL.2).2.length ≤
    gs.length + K * (s + 1) + s * (K * (K * 5)) + K * (2 * s + 3)
  have hF' : (foldOrAnd n rL.1 (finalCheck s b l n cF cT tbl) (List.finRange K) cF rL.2).2.length ≤
      rL.2.length + K * (2 * s + 3) := hF
  omega

theorem foldOrAnd_fst_lt {α : Type} (n : Nat) (w1 : α → Nat) (step : α → List Gate → Nat × List Gate)
    (xs : List α) (acc : Nat) (gs : List Gate)
    (ha : acc < n + gs.length) :
    (foldOrAnd n w1 step xs acc gs).1 < n + (foldOrAnd n w1 step xs acc gs).2.length := by
  induction xs generalizing acc gs with
  | nil => exact ha
  | cons a xs ih =>
    dsimp [foldOrAnd]
    exact ih _ _ (by simp [addBin])

theorem dpInit_ext (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6)) (gs : List Gate) :
    ∃ sfx, (dpInit s b l n cF cT tbl gs).2 = gs ++ sfx :=
  mapBuild_ext _ (initCheck_ext s b l n cF cT tbl) _ gs

theorem dpInit_good_lt (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < n) (hcT : cT < n)
    (gs : List Gate) (hg : GoodList n gs)
    (hgL : ∀ j < s, ∀ q, tbl.gapL j q < n + gs.length) (hbBT : ∀ q, tbl.bandBT 0 q < n + gs.length) :
    GoodList n (dpInit s b l n cF cT tbl gs).2 ∧
    ∀ idx, (dpInit s b l n cF cT tbl gs).1 idx < n + (dpInit s b l n cF cT tbl gs).2.length := by
  have haux : ∀ ks gs', GoodList n gs' → (∃ sfx, gs' = gs ++ sfx) →
      GoodList n (mapBuild (initCheck s b l n cF cT tbl) ks gs').2 := by
    intro ks; induction ks with
    | nil => intro gs' hgg _; exact hgg
    | cons idx ks' ih =>
      intro gs' hgg ⟨sfx, hsfx⟩
      have h1 := initCheck_good_lt s b l n cF cT tbl hcF hcT idx gs' hgg
        (fun j hj q => by rw [hsfx, List.length_append]; exact Nat.lt_of_lt_of_le (hgL j hj q) (by omega))
        (fun q => by rw [hsfx, List.length_append]; exact Nat.lt_of_lt_of_le (hbBT q) (by omega))
      obtain ⟨s1, hs1⟩ := initCheck_ext s b l n cF cT tbl idx gs'
      exact ih _ h1.1 ⟨sfx ++ s1, by rw [hs1, hsfx, List.append_assoc]⟩
  refine ⟨haux _ gs hg ⟨[], by simp⟩, fun idx => ?_⟩
  exact mapBuild_lt n _ (initCheck_ext s b l n cF cT tbl)
    (initCheck_fst_lt s b l n cF cT tbl hcF hcT) _ gs idx (List.mem_finRange idx)

theorem dpStepA_ext (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (i : Fin s) (prev : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat) (gs : List Gate) :
    ∃ sfx, (dpStepA s b l n cF tbl i prev gs).2 = gs ++ sfx :=
  mapBuild_ext _ (fun midIdx => foldOrAnd_ext n prev (fun stIdx => stepACheck s b l n cF tbl i stIdx midIdx)
    (fun stIdx => stepACheck_ext s b l n cF tbl i stIdx midIdx) _ cF) _ gs

theorem dpStepA_good_lt (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < n) (i : Fin s)
    (prev : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat) (gs : List Gate)
    (hg : GoodList n gs) (hp : ∀ idx, prev idx < n + gs.length)
    (hgB : ∀ q, tbl.gapB i.val q < n + gs.length) (hgT : ∀ q, tbl.gapT i.val q < n + gs.length) :
    GoodList n (dpStepA s b l n cF tbl i prev gs).2 ∧
    ∀ idx, (dpStepA s b l n cF tbl i prev gs).1 idx < n + (dpStepA s b l n cF tbl i prev gs).2.length := by
  have hmono : ∀ gs' : List Gate, (∃ sfx, gs' = gs ++ sfx) → ∀ idx, prev idx < n + gs'.length := by
    rintro gs' ⟨sfx, rfl⟩ idx; rw [List.length_append]; exact Nat.lt_of_lt_of_le (hp idx) (by omega)
  have haux : ∀ ks gs', GoodList n gs' → (∃ sfx, gs' = gs ++ sfx) →
      GoodList n (mapBuild (fun midIdx gs'' => foldOrAnd n prev (fun stIdx => stepACheck s b l n cF tbl i stIdx midIdx)
        (List.finRange _) cF gs'') ks gs').2 := by
    intro ks; induction ks with
    | nil => intro gs' hgg _; exact hgg
    | cons midIdx ks' ih =>
      intro gs' hgg ⟨sfx, hsfx⟩
      have h1 := foldOrAnd_good_lt n prev (fun stIdx => stepACheck s b l n cF tbl i stIdx midIdx) gs
        (fun stIdx => stepACheck_ext s b l n cF tbl i stIdx midIdx)
        (fun stIdx gs'' hgg'' ⟨sfx2, hsfx2⟩ => stepACheck_good_lt s b l n cF tbl hcF i stIdx midIdx gs'' hgg''
          (fun q => by rw [hsfx2, List.length_append]; exact Nat.lt_of_lt_of_le (hgB q) (by omega))
          (fun q => by rw [hsfx2, List.length_append]; exact Nat.lt_of_lt_of_le (hgT q) (by omega)))
        (List.finRange _) cF gs' hgg ⟨sfx, hsfx⟩ (Nat.lt_of_lt_of_le hcF (Nat.le_add_right _ _))
        (fun stIdx _ => hmono gs' ⟨sfx, hsfx⟩ stIdx)
      obtain ⟨s1, hs1⟩ := foldOrAnd_ext n prev (fun stIdx => stepACheck s b l n cF tbl i stIdx midIdx)
        (fun stIdx => stepACheck_ext s b l n cF tbl i stIdx midIdx) (List.finRange _) cF gs'
      exact ih _ h1.1 ⟨sfx ++ s1, by rw [hs1, hsfx, List.append_assoc]⟩
  refine ⟨haux _ gs hg ⟨[], by simp⟩, fun idx => ?_⟩
  exact mapBuild_lt n _ (fun midIdx => foldOrAnd_ext n prev (fun stIdx => stepACheck s b l n cF tbl i stIdx midIdx)
    (fun stIdx => stepACheck_ext s b l n cF tbl i stIdx midIdx) _ cF)
    (fun midIdx gs' => foldOrAnd_fst_lt n prev _ _ cF gs' (Nat.lt_of_lt_of_le hcF (Nat.le_add_right _ _)))
    (List.finRange _) gs idx (List.mem_finRange idx)

theorem dpStepB_ext (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (i : Fin s) (prev : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat) (gs : List Gate) :
    ∃ sfx, (dpStepB s b l n cF tbl i prev gs).2 = gs ++ sfx :=
  mapBuild_ext _ (fun stIdx' => foldOrAnd_ext n prev (fun midIdx gs'' => (stepBCheck s b l cF tbl i midIdx stIdx', gs''))
    (fun _ gs'' => ⟨[], by simp⟩) _ cF) _ gs

theorem dpStepB_good_lt (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < n) (i : Fin s)
    (prev : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat) (gs : List Gate)
    (hg : GoodList n gs) (hp : ∀ idx, prev idx < n + gs.length)
    (hbBT : ∀ q, tbl.bandBT (i.val + 1) q < n + gs.length) :
    GoodList n (dpStepB s b l n cF tbl i prev gs).2 ∧
    ∀ idx, (dpStepB s b l n cF tbl i prev gs).1 idx < n + (dpStepB s b l n cF tbl i prev gs).2.length := by
  have hmono : ∀ gs' : List Gate, (∃ sfx, gs' = gs ++ sfx) → ∀ idx, prev idx < n + gs'.length := by
    rintro gs' ⟨sfx, rfl⟩ idx; rw [List.length_append]; exact Nat.lt_of_lt_of_le (hp idx) (by omega)
  have haux : ∀ ks gs', GoodList n gs' → (∃ sfx, gs' = gs ++ sfx) →
      GoodList n (mapBuild (fun stIdx' gs'' => foldOrAnd n prev (fun midIdx gs''' => (stepBCheck s b l cF tbl i midIdx stIdx', gs'''))
        (List.finRange _) cF gs'') ks gs').2 := by
    intro ks; induction ks with
    | nil => intro gs' hgg _; exact hgg
    | cons stIdx' ks' ih =>
      intro gs' hgg ⟨sfx, hsfx⟩
      have h1 := foldOrAnd_good_lt n prev (fun midIdx gs''' => (stepBCheck s b l cF tbl i midIdx stIdx', gs''')) gs
        (fun _ gs''' => ⟨[], by simp⟩)
        (fun midIdx gs''' hgg''' ⟨sfx2, hsfx2⟩ => ⟨hgg''',
          stepBCheck_lt s b l (n + gs'''.length) cF tbl (Nat.lt_of_lt_of_le hcF (Nat.le_add_right _ _)) i
            (fun q => by rw [hsfx2, List.length_append]; exact Nat.lt_of_lt_of_le (hbBT q) (by omega)) midIdx stIdx'⟩)
        (List.finRange _) cF gs' hgg ⟨sfx, hsfx⟩ (Nat.lt_of_lt_of_le hcF (Nat.le_add_right _ _))
        (fun midIdx _ => hmono gs' ⟨sfx, hsfx⟩ midIdx)
      obtain ⟨s1, hs1⟩ := foldOrAnd_ext n prev (fun midIdx gs''' => (stepBCheck s b l cF tbl i midIdx stIdx', gs'''))
        (fun _ gs''' => ⟨[], by simp⟩) (List.finRange _) cF gs'
      exact ih _ h1.1 ⟨sfx ++ s1, by rw [hs1, hsfx, List.append_assoc]⟩
  refine ⟨haux _ gs hg ⟨[], by simp⟩, fun idx => ?_⟩
  exact mapBuild_lt n _ (fun stIdx' => foldOrAnd_ext n prev (fun midIdx gs''' => (stepBCheck s b l cF tbl i midIdx stIdx', gs'''))
    (fun _ gs''' => ⟨[], by simp⟩) _ cF)
    (fun stIdx' gs' => foldOrAnd_fst_lt n prev _ _ cF gs' (Nat.lt_of_lt_of_le hcF (Nat.le_add_right _ _)))
    (List.finRange _) gs idx (List.mem_finRange idx)

theorem dpLoop_ext (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (dp0 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat)
    (k : Nat) (hk : k ≤ s) (gs : List Gate) :
    ∃ sfx, (dpLoop s b l n cF tbl dp0 k hk gs).2 = gs ++ sfx := by
  induction k generalizing gs with
  | zero => exact ⟨[], by simp [dpLoop]⟩
  | succ k ih =>
    obtain ⟨s1, hs1⟩ := ih (by omega) gs
    obtain ⟨s2, hs2⟩ := dpStepA_ext s b l n cF tbl ⟨k, hk⟩ _ (dpLoop s b l n cF tbl dp0 k (by omega) gs).2
    obtain ⟨s3, hs3⟩ := dpStepB_ext s b l n cF tbl ⟨k, hk⟩ _ _
    exact ⟨s1 ++ s2 ++ s3, by dsimp [dpLoop]; rw [hs3, hs2, hs1]; simp [List.append_assoc]⟩

theorem dpLoop_good_lt (s b l n cF : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < n)
    (dp0 : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat)
    (k : Nat) (hk : k ≤ s) (gs : List Gate) (hg : GoodList n gs) (hp : ∀ idx, dp0 idx < n + gs.length)
    (hgB : ∀ i < s, ∀ q, tbl.gapB i q < n + gs.length) (hgT : ∀ i < s, ∀ q, tbl.gapT i q < n + gs.length)
    (hbBT : ∀ i < s + 1, ∀ q, tbl.bandBT i q < n + gs.length) :
    GoodList n (dpLoop s b l n cF tbl dp0 k hk gs).2 ∧
    ∀ idx, (dpLoop s b l n cF tbl dp0 k hk gs).1 idx < n + (dpLoop s b l n cF tbl dp0 k hk gs).2.length := by
  induction k generalizing gs with
  | zero => exact ⟨hg, hp⟩
  | succ k ih =>
    obtain ⟨hg1, hp1⟩ := ih (by omega) gs hg hp hgB hgT hbBT
    obtain ⟨s1, hs1⟩ := dpLoop_ext s b l n cF tbl dp0 k (by omega) gs
    have hgB1 : ∀ q, tbl.gapB k q < n + (dpLoop s b l n cF tbl dp0 k (by omega) gs).2.length := fun q => by
      rw [hs1, List.length_append]; exact Nat.lt_of_lt_of_le (hgB k hk q) (by omega)
    have hgT1 : ∀ q, tbl.gapT k q < n + (dpLoop s b l n cF tbl dp0 k (by omega) gs).2.length := fun q => by
      rw [hs1, List.length_append]; exact Nat.lt_of_lt_of_le (hgT k hk q) (by omega)
    obtain ⟨hgA, hpA⟩ := dpStepA_good_lt s b l n cF tbl hcF ⟨k, hk⟩
      (dpLoop s b l n cF tbl dp0 k (by omega) gs).1 (dpLoop s b l n cF tbl dp0 k (by omega) gs).2 hg1 hp1 hgB1 hgT1
    obtain ⟨s2, hs2⟩ := dpStepA_ext s b l n cF tbl ⟨k, hk⟩
      (dpLoop s b l n cF tbl dp0 k (by omega) gs).1 (dpLoop s b l n cF tbl dp0 k (by omega) gs).2
    have hbBT2 : ∀ q, tbl.bandBT (k + 1) q < n + (dpStepA s b l n cF tbl ⟨k, hk⟩
        (dpLoop s b l n cF tbl dp0 k (by omega) gs).1 (dpLoop s b l n cF tbl dp0 k (by omega) gs).2).2.length := fun q => by
      rw [hs2, hs1, List.length_append, List.length_append]; exact Nat.lt_of_lt_of_le (hbBT (k + 1) (by omega) q) (by omega)
    exact dpStepB_good_lt s b l n cF tbl hcF ⟨k, hk⟩
      (dpStepA s b l n cF tbl ⟨k, hk⟩ (dpLoop s b l n cF tbl dp0 k (by omega) gs).1 (dpLoop s b l n cF tbl dp0 k (by omega) gs).2).1
      (dpStepA s b l n cF tbl ⟨k, hk⟩ (dpLoop s b l n cF tbl dp0 k (by omega) gs).1 (dpLoop s b l n cF tbl dp0 k (by omega) gs).2).2
      hgA hpA hbBT2

theorem dpFull_good_lt (s b l n cF cT : Nat) (tbl : AllTables s (10 * (s * (b + l) + b) + 6))
    (hcF : cF < n) (hcT : cT < n)
    (gs : List Gate) (hg : GoodList n gs)
    (hgB : ∀ i < s, ∀ q, tbl.gapB i q < n + gs.length) (hgT : ∀ i < s, ∀ q, tbl.gapT i q < n + gs.length)
    (hgL : ∀ j < s, ∀ q, tbl.gapL j q < n + gs.length) (hgR : ∀ j < s, ∀ q, tbl.gapR j q < n + gs.length)
    (hbBT : ∀ i < s + 1, ∀ q, tbl.bandBT i q < n + gs.length) (hbLR : ∀ j < s + 1, ∀ q, tbl.bandLR j q < n + gs.length) :
    GoodList n (dpFull s b l n cF cT tbl gs).2 ∧
    (dpFull s b l n cF cT tbl gs).1 < n + (dpFull s b l n cF cT tbl gs).2.length := by
  dsimp [dpFull, dpFinal]
  obtain ⟨hg0, hp0⟩ := dpInit_good_lt s b l n cF cT tbl hcF hcT gs hg hgL (hbBT 0 (Nat.succ_pos s))
  obtain ⟨s0, hs0⟩ := dpInit_ext s b l n cF cT tbl gs
  have hgB0 : ∀ i < s, ∀ q, tbl.gapB i q < n + (dpInit s b l n cF cT tbl gs).2.length := fun i hi q => by
    rw [hs0, List.length_append]; exact Nat.lt_of_lt_of_le (hgB i hi q) (by omega)
  have hgT0 : ∀ i < s, ∀ q, tbl.gapT i q < n + (dpInit s b l n cF cT tbl gs).2.length := fun i hi q => by
    rw [hs0, List.length_append]; exact Nat.lt_of_lt_of_le (hgT i hi q) (by omega)
  have hbBT0 : ∀ i < s + 1, ∀ q, tbl.bandBT i q < n + (dpInit s b l n cF cT tbl gs).2.length := fun i hi q => by
    rw [hs0, List.length_append]; exact Nat.lt_of_lt_of_le (hbBT i hi q) (by omega)
  obtain ⟨hgL', hpL'⟩ := dpLoop_good_lt s b l n cF tbl hcF _ s (le_refl s) _ hg0 hp0 hgB0 hgT0 hbBT0
  obtain ⟨s1, hs1⟩ := dpLoop_ext s b l n cF tbl _ s (le_refl s) (dpInit s b l n cF cT tbl gs).2
  set rL := dpLoop s b l n cF tbl (dpInit s b l n cF cT tbl gs).1 s (le_refl s) (dpInit s b l n cF cT tbl gs).2
  have hgRL : ∀ j < s, ∀ q, tbl.gapR j q < n + rL.2.length := fun j hj q => by
    change tbl.gapR j q < n + (dpLoop s b l n cF tbl _ s (le_refl s) (dpInit s b l n cF cT tbl gs).2).2.length
    rw [hs1, hs0, List.length_append, List.length_append]; exact Nat.lt_of_lt_of_le (hgR j hj q) (by omega)
  have hbLRL : ∀ j < s + 1, ∀ q, tbl.bandLR j q < n + rL.2.length := fun j hj q => by
    change tbl.bandLR j q < n + (dpLoop s b l n cF tbl _ s (le_refl s) (dpInit s b l n cF cT tbl gs).2).2.length
    rw [hs1, hs0, List.length_append, List.length_append]; exact Nat.lt_of_lt_of_le (hbLR j hj q) (by omega)
  exact foldOrAnd_good_lt n _ (finalCheck s b l n cF cT tbl) rL.2 (finalCheck_ext s b l n cF cT tbl)
    (fun idx gs' hgg' ⟨sfx, hsfx⟩ => finalCheck_good_lt s b l n cF cT tbl hcF hcT idx gs' hgg'
      (fun j hj q => by rw [hsfx, List.length_append]; exact Nat.lt_of_lt_of_le (hgRL j hj q) (by omega))
      (fun j hj q => by rw [hsfx, List.length_append]; exact Nat.lt_of_lt_of_le (hbLRL j hj q) (by omega)))
    (List.finRange _) cF rL.2 hgL' ⟨[], by simp⟩ (Nat.lt_of_lt_of_le hcF (Nat.le_add_right _ _)) (fun idx _ => hpL' idx)

def DPPrefix (s b l : Nat) (B T L : Fin (s * (b + l) + b + 1) → Fin 3 → Bool)
    (k : Nat) (hk : k ≤ s) (st : DPState s (s * (b + l) + b)) : Prop :=
  ∃ (stSeq : Fin (k + 1) → DPState s (s * (b + l) + b)) (midSeq : Fin k → DPState s (s * (b + l) + b)),
    stSeq ⟨k, Nat.lt_succ_self k⟩ = st ∧ InitOK s b l B T L (stSeq 0) ∧
    ∀ i : Fin k, StepAOK s b l B T ⟨i.val, by omega⟩ (stSeq i.castSucc) (midSeq i) ∧
      StepBOK s b l B T ⟨i.val, by omega⟩ (midSeq i) (stSeq i.succ)

theorem dpPrefix_zero (s b l : Nat) (B T L : Fin (s * (b + l) + b + 1) → Fin 3 → Bool)
    (st : DPState s (s * (b + l) + b)) :
    DPPrefix s b l B T L 0 (Nat.zero_le s) st ↔ InitOK s b l B T L st := by
  constructor
  · rintro ⟨stSeq, _, h0, hi, _⟩; rw [← h0]; exact hi
  · intro hi; exact ⟨fun _ => st, fun i => Fin.elim0 i, rfl, hi, fun i => Fin.elim0 i⟩

theorem dpPrefix_succ (s b l : Nat) (B T L : Fin (s * (b + l) + b + 1) → Fin 3 → Bool)
    (k : Nat) (hk : k + 1 ≤ s) (st' : DPState s (s * (b + l) + b)) :
    DPPrefix s b l B T L (k + 1) hk st' ↔
      ∃ st mid, DPPrefix s b l B T L k (by omega) st ∧
        StepAOK s b l B T ⟨k, hk⟩ st mid ∧ StepBOK s b l B T ⟨k, hk⟩ mid st' := by
  constructor
  · rintro ⟨stSeq, midSeq, hlast, hi, hstep⟩
    refine ⟨stSeq ⟨k, by omega⟩, midSeq ⟨k, Nat.lt_succ_self k⟩,
      ⟨fun i => stSeq ⟨i.val, by omega⟩, fun i => midSeq ⟨i.val, by omega⟩, rfl, hi, fun i => hstep ⟨i.val, by omega⟩⟩, ?_⟩
    have hk' := hstep ⟨k, Nat.lt_succ_self k⟩
    change StepAOK s b l B T ⟨k, hk⟩ (stSeq ⟨k, by omega⟩) (midSeq ⟨k, Nat.lt_succ_self k⟩) ∧
      StepBOK s b l B T ⟨k, hk⟩ (midSeq ⟨k, Nat.lt_succ_self k⟩) (stSeq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) at hk'
    rwa [hlast] at hk'
  · rintro ⟨st, mid, ⟨stSeq, midSeq, hst, hi, hstep⟩, hA, hB⟩
    let stSeq' : Fin (k + 2) → DPState s (s * (b + l) + b) := fun i =>
      if h : i.val ≤ k then stSeq ⟨i.val, by omega⟩ else st'
    let midSeq' : Fin (k + 1) → DPState s (s * (b + l) + b) := fun i =>
      if h : i.val < k then midSeq ⟨i.val, h⟩ else mid
    refine ⟨stSeq', midSeq', by simp [stSeq'], by simpa [stSeq'] using hi, fun i => ?_⟩
    by_cases hi' : i.val < k
    · have hi1 : i.val + 1 ≤ k := hi'
      simpa [stSeq', midSeq', hi', Nat.le_of_lt hi', hi1] using hstep ⟨i.val, hi'⟩
    · have e : i.val = k := by omega
      have h1 : stSeq' i.castSucc = st := by
        change (if h : (i.castSucc).val ≤ k then stSeq ⟨(i.castSucc).val, by omega⟩ else st') = st
        rw [dif_pos (by simp [e])]
        exact (congrArg stSeq (Fin.ext (by simp [e]))).trans hst
      have h2 : midSeq' i = mid := by
        change (if h : i.val < k then midSeq ⟨i.val, h⟩ else mid) = mid
        rw [dif_neg (by omega)]
      have h3 : stSeq' i.succ = st' := by
        change (if h : (i.succ).val ≤ k then stSeq ⟨(i.succ).val, by omega⟩ else st') = st'
        rw [dif_neg (by simp [e])]
      rw [h1, h2, h3]
      have hie : (⟨i.val, by omega⟩ : Fin s) = ⟨k, hk⟩ := Fin.ext e
      rw [hie]; exact ⟨hA, hB⟩

theorem dpInit_wire {s b l cF cT : Nat} {B T L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool}
    {tbl : AllTables s (10 * (s * (b + l) + b) + 6)} {gs0 : List Gate}
    (hcF : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cF False)
    (hcT : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cT True)
    (hgL : ∀ j < s, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapL j q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB L) (j * (b + l) + b)) l q.1 q.2))
    (hbBT : ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.bandBT 0 q)
      (BandPath (10 * (s * (b + l) + b) + 6) (s * (b + l) + b) (slice (liftB B) 0) (slice (liftB T) 0)
        q.1 q.2.1 b q.2.2.1 q.2.2.2)) :
    ∀ idx, WireOK (inputX (s * (b + l) + b) B T L R)
      (dpInit s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl gs0).2
      ((dpInit s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl gs0).1 idx)
      (validIdx s (s * (b + l) + b) idx = true ∧ InitOK s b l B T L (decSt s (s * (b + l) + b) idx)) := by
  intro idx
  let x := inputX (s * (b + l) + b) B T L R
  exact mapBuild_wire (x := x)
    (initCheck s b l x.length cF cT tbl)
    (fun idx' => validIdx s (s * (b + l) + b) idx' = true ∧ InitOK s b l B T L (decSt s (s * (b + l) + b) idx')) gs0
    (initCheck_ext s b l x.length cF cT tbl)
    (fun idx' gs' ⟨sfx, hsfx⟩ => by
      have hcF' : WireOK x gs' cF False := by rw [hsfx]; exact wireOK_ext hcF
      have hcT' : WireOK x gs' cT True := by rw [hsfx]; exact wireOK_ext hcT
      have hgL' : ∀ j < s, ∀ q, WireOK x gs' (tbl.gapL j q) _ := fun j hj q => by rw [hsfx]; exact wireOK_ext (hgL j hj q)
      have hbBT' : ∀ q, WireOK x gs' (tbl.bandBT 0 q) _ := fun q => by rw [hsfx]; exact wireOK_ext (hbBT q)
      exact initCheck_wire hcF' hcT' hgL' hbBT' idx')
    (List.finRange _) gs0 ⟨[], by simp⟩ idx (List.mem_finRange idx)

theorem dpStepA_wire {s b l cF : Nat} {B T L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool}
    {tbl : AllTables s (10 * (s * (b + l) + b) + 6)} {gs0 : List Gate}
    (hcF : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cF False)
    (i : Fin s)
    (hgB : ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapB i.val q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB B) (i.val * (b + l) + b)) l q.1 q.2))
    (hgT : ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapT i.val q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB T) (i.val * (b + l) + b)) l q.1 q.2))
    {P : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Prop}
    {prev : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat}
    (hprev : ∀ idx, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (prev idx) (P idx)) :
    ∀ midIdx, WireOK (inputX (s * (b + l) + b) B T L R)
      (dpStepA s b l (inputX (s * (b + l) + b) B T L R).length cF tbl i prev gs0).2
      ((dpStepA s b l (inputX (s * (b + l) + b) B T L R).length cF tbl i prev gs0).1 midIdx)
      (∃ stIdx, P stIdx ∧ validIdx s (s * (b + l) + b) stIdx = true ∧ validIdx s (s * (b + l) + b) midIdx = true ∧
        StepAOK s b l B T i (decSt s (s * (b + l) + b) stIdx) (decSt s (s * (b + l) + b) midIdx)) := by
  intro midIdx
  dsimp only [dpStepA]
  let x := inputX (s * (b + l) + b) B T L R
  let n := x.length
  let all := List.finRange ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))
  refine mapBuild_wire (x := x)
    (fun midIdx gs' => foldOrAnd n prev (fun stIdx => stepACheck s b l n cF tbl i stIdx midIdx) all cF gs')
    (fun mIdx => ∃ stIdx, P stIdx ∧ validIdx s (s * (b + l) + b) stIdx = true ∧ validIdx s (s * (b + l) + b) mIdx = true ∧
      StepAOK s b l B T i (decSt s (s * (b + l) + b) stIdx) (decSt s (s * (b + l) + b) mIdx))
    gs0
    (fun mIdx => foldOrAnd_ext n prev (fun sIdx => stepACheck s b l n cF tbl i sIdx mIdx) (fun sIdx => stepACheck_ext s b l n cF tbl i sIdx mIdx) all cF)
    (fun mIdx gs' ⟨sfx, hsfx⟩ => ?_) all gs0 ⟨[], by simp⟩ midIdx (List.mem_finRange midIdx)
  have hcF' : WireOK x gs' cF False := by rw [hsfx]; exact wireOK_ext hcF
  have hprev' : ∀ sIdx ∈ all, WireOK x gs' (prev sIdx) (P sIdx) := fun sIdx _ => by
    rw [hsfx]; exact wireOK_ext (hprev sIdx)
  have hf := foldOrAnd_wire (x := x)
    prev (fun sIdx => stepACheck s b l n cF tbl i sIdx mIdx) gs'
    (fun sIdx => stepACheck_ext s b l n cF tbl i sIdx mIdx)
    (fun sIdx gs'' ⟨sfx2, hsfx2⟩ => by
      have hcF'' : WireOK x gs'' cF False := by rw [hsfx2]; exact wireOK_ext hcF'
      have hgB'' : ∀ q, WireOK x gs'' (tbl.gapB i.val q) _ := fun q => by rw [hsfx2, hsfx]; exact wireOK_ext (wireOK_ext (hgB q))
      have hgT'' : ∀ q, WireOK x gs'' (tbl.gapT i.val q) _ := fun q => by rw [hsfx2, hsfx]; exact wireOK_ext (wireOK_ext (hgT q))
      exact stepACheck_wire hcF'' i hgB'' hgT'' sIdx mIdx)
    all cF gs' ⟨[], by simp⟩ hcF' hprev'
  exact wireOK_iff hf (by simp [all])

theorem dpStepB_wire {s b l cF : Nat} {B T L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool}
    {tbl : AllTables s (10 * (s * (b + l) + b) + 6)} {gs0 : List Gate}
    (hcF : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cF False)
    (i : Fin s)
    (hbBT : ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.bandBT (i.val + 1) q)
      (BandPath (10 * (s * (b + l) + b) + 6) (s * (b + l) + b) (slice (liftB B) ((i.val + 1) * (b + l)))
        (slice (liftB T) ((i.val + 1) * (b + l))) q.1 q.2.1 b q.2.2.1 q.2.2.2))
    {P : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Prop}
    {prev : Fin ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1))) → Nat}
    (hprev : ∀ idx, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (prev idx) (P idx)) :
    ∀ stIdx', WireOK (inputX (s * (b + l) + b) B T L R)
      (dpStepB s b l (inputX (s * (b + l) + b) B T L R).length cF tbl i prev gs0).2
      ((dpStepB s b l (inputX (s * (b + l) + b) B T L R).length cF tbl i prev gs0).1 stIdx')
      (∃ midIdx, P midIdx ∧ validIdx s (s * (b + l) + b) midIdx = true ∧ validIdx s (s * (b + l) + b) stIdx' = true ∧
        StepBOK s b l B T i (decSt s (s * (b + l) + b) midIdx) (decSt s (s * (b + l) + b) stIdx')) := by
  intro stIdx'
  dsimp only [dpStepB]
  let x := inputX (s * (b + l) + b) B T L R
  let n := x.length
  let all := List.finRange ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))
  refine mapBuild_wire (x := x)
    (fun stIdx' gs' => foldOrAnd n prev (fun midIdx gs'' => (stepBCheck s b l cF tbl i midIdx stIdx', gs'')) all cF gs')
    (fun sIdx => ∃ midIdx, P midIdx ∧ validIdx s (s * (b + l) + b) midIdx = true ∧ validIdx s (s * (b + l) + b) sIdx = true ∧
      StepBOK s b l B T i (decSt s (s * (b + l) + b) midIdx) (decSt s (s * (b + l) + b) sIdx))
    gs0
    (fun sIdx => foldOrAnd_ext n prev (fun mIdx gs'' => (stepBCheck s b l cF tbl i mIdx sIdx, gs'')) (fun _ gs'' => ⟨[], by simp⟩) all cF)
    (fun sIdx gs' ⟨sfx, hsfx⟩ => ?_) all gs0 ⟨[], by simp⟩ stIdx' (List.mem_finRange stIdx')
  have hcF' : WireOK x gs' cF False := by rw [hsfx]; exact wireOK_ext hcF
  have hprev' : ∀ mIdx ∈ all, WireOK x gs' (prev mIdx) (P mIdx) := fun mIdx _ => by
    rw [hsfx]; exact wireOK_ext (hprev mIdx)
  have hf := foldOrAnd_wire (x := x)
    prev (fun mIdx gs'' => (stepBCheck s b l cF tbl i mIdx sIdx, gs'')) gs'
    (fun _ gs'' => ⟨[], by simp⟩)
    (fun mIdx gs'' ⟨sfx2, hsfx2⟩ => by
      have hcF'' : WireOK x gs'' cF False := by rw [hsfx2]; exact wireOK_ext hcF'
      have hbBT'' : ∀ q, WireOK x gs'' (tbl.bandBT (i.val + 1) q) _ := fun q => by rw [hsfx2, hsfx]; exact wireOK_ext (wireOK_ext (hbBT q))
      exact stepBCheck_wire hcF'' i hbBT'' mIdx sIdx)
    all cF gs' ⟨[], by simp⟩ hcF' hprev'
  exact wireOK_iff hf (by simp [all])

theorem dpLoop_wire {s b l cF cT : Nat} {B T L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool}
    {tbl : AllTables s (10 * (s * (b + l) + b) + 6)} {gs0 : List Gate}
    (hcF : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cF False)
    (hcT : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cT True)
    (hgB : ∀ i < s, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapB i q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB B) (i * (b + l) + b)) l q.1 q.2))
    (hgT : ∀ i < s, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapT i q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB T) (i * (b + l) + b)) l q.1 q.2))
    (hgL : ∀ j < s, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapL j q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB L) (j * (b + l) + b)) l q.1 q.2))
    (hbBT : ∀ i < s + 1, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.bandBT i q)
      (BandPath (10 * (s * (b + l) + b) + 6) (s * (b + l) + b) (slice (liftB B) (i * (b + l)))
        (slice (liftB T) (i * (b + l))) q.1 q.2.1 b q.2.2.1 q.2.2.2))
    (k : Nat) (hk : k ≤ s) :
    ∀ idx, WireOK (inputX (s * (b + l) + b) B T L R)
      (dpLoop s b l (inputX (s * (b + l) + b) B T L R).length cF tbl
        (dpInit s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl gs0).1 k hk
        (dpInit s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl gs0).2).2
      ((dpLoop s b l (inputX (s * (b + l) + b) B T L R).length cF tbl
        (dpInit s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl gs0).1 k hk
        (dpInit s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl gs0).2).1 idx)
      (validIdx s (s * (b + l) + b) idx = true ∧ DPPrefix s b l B T L k hk (decSt s (s * (b + l) + b) idx)) := by
  induction k with
  | zero =>
    intro idx
    dsimp [dpLoop]
    refine wireOK_iff (dpInit_wire hcF hcT hgL (by simpa using hbBT 0 (Nat.succ_pos s)) idx) ?_
    simp [dpPrefix_zero]
  | succ k ih =>
    intro idx
    dsimp [dpLoop]
    let x := inputX (s * (b + l) + b) B T L R
    let r0 := dpInit s b l x.length cF cT tbl gs0
    let r1 := dpLoop s b l x.length cF tbl r0.1 k (by omega) r0.2
    let rA := dpStepA s b l x.length cF tbl ⟨k, hk⟩ r1.1 r1.2
    obtain ⟨s0, hs0⟩ := dpInit_ext s b l x.length cF cT tbl gs0
    obtain ⟨s1, hs1⟩ := dpLoop_ext s b l x.length cF tbl r0.1 k (by omega) r0.2
    obtain ⟨s2, hs2⟩ := dpStepA_ext s b l x.length cF tbl ⟨k, hk⟩ r1.1 r1.2
    have hcF1 : WireOK x r1.2 cF False := by dsimp [r1, r0]; rw [hs1, hs0]; exact wireOK_ext (wireOK_ext hcF)
    have hgB1 : ∀ q, WireOK x r1.2 (tbl.gapB k q) _ := fun q => by dsimp [r1, r0]; rw [hs1, hs0]; exact wireOK_ext (wireOK_ext (hgB k hk q))
    have hgT1 : ∀ q, WireOK x r1.2 (tbl.gapT k q) _ := fun q => by dsimp [r1, r0]; rw [hs1, hs0]; exact wireOK_ext (wireOK_ext (hgT k hk q))
    have hA := dpStepA_wire hcF1 ⟨k, hk⟩ hgB1 hgT1 (ih (by omega))
    have hcFA : WireOK x rA.2 cF False := by dsimp [rA]; rw [hs2]; exact wireOK_ext hcF1
    have hbBTA : ∀ q, WireOK x rA.2 (tbl.bandBT (k + 1) q) _ := fun q => by
      dsimp [rA, r1, r0]; rw [hs2, hs1, hs0]; exact wireOK_ext (wireOK_ext (wireOK_ext (hbBT (k + 1) (by omega) q)))
    have hB := dpStepB_wire hcFA ⟨k, hk⟩ hbBTA hA idx
    refine wireOK_iff hB ?_
    constructor
    · rintro ⟨mIdx, ⟨sIdx, ⟨hsV, hPre⟩, _, hmV, hSA⟩, _, hsV', hSB⟩
      refine ⟨hsV', (dpPrefix_succ s b l B T L k hk _).mpr ⟨decSt s _ sIdx, decSt s _ mIdx, hPre, hSA, hSB⟩⟩
    · rintro ⟨hsV', hPre'⟩
      obtain ⟨st, mid, hPre, hSA, hSB⟩ := (dpPrefix_succ s b l B T L k hk _).mp hPre'
      obtain ⟨hsV, hds⟩ := decSt_encSt s (s * (b + l) + b) st
      obtain ⟨hmV, hdm⟩ := decSt_encSt s (s * (b + l) + b) mid
      refine ⟨encSt s (s * (b + l) + b) mid, ⟨encSt s (s * (b + l) + b) st, ⟨hsV, ?_⟩, hsV, hmV, ?_⟩, hmV, hsV', ?_⟩
      · rwa [hds]
      · rwa [hds, hdm]
      · rwa [hdm]

theorem dpFull_wire {s b l cF cT : Nat} {B T L R : Fin (s * (b + l) + b + 1) → Fin 3 → Bool}
    {tbl : AllTables s (10 * (s * (b + l) + b) + 6)} {gs0 : List Gate}
    (hcF : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cF False)
    (hcT : WireOK (inputX (s * (b + l) + b) B T L R) gs0 cT True)
    (hgB : ∀ i < s, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapB i q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB B) (i * (b + l) + b)) l q.1 q.2))
    (hgT : ∀ i < s, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapT i q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB T) (i * (b + l) + b)) l q.1 q.2))
    (hgL : ∀ j < s, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapL j q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB L) (j * (b + l) + b)) l q.1 q.2))
    (hgR : ∀ j < s, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.gapR j q)
      (GapPath (10 * (s * (b + l) + b) + 6) (slice (liftB R) (j * (b + l) + b)) l q.1 q.2))
    (hbBT : ∀ i < s + 1, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.bandBT i q)
      (BandPath (10 * (s * (b + l) + b) + 6) (s * (b + l) + b) (slice (liftB B) (i * (b + l)))
        (slice (liftB T) (i * (b + l))) q.1 q.2.1 b q.2.2.1 q.2.2.2))
    (hbLR : ∀ j < s + 1, ∀ q, WireOK (inputX (s * (b + l) + b) B T L R) gs0 (tbl.bandLR j q)
      (BandPath (10 * (s * (b + l) + b) + 6) (s * (b + l) + b) (slice (liftB L) (j * (b + l)))
        (slice (liftB R) (j * (b + l))) q.1 q.2.1 b q.2.2.1 q.2.2.2)) :
    WireOK (inputX (s * (b + l) + b) B T L R)
      (dpFull s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl gs0).2
      (dpFull s b l (inputX (s * (b + l) + b) B T L R).length cF cT tbl gs0).1
      (DPValid s b l B T L R) := by
  dsimp only [dpFull, dpFinal]
  let x := inputX (s * (b + l) + b) B T L R
  let r0 := dpInit s b l x.length cF cT tbl gs0
  let rL := dpLoop s b l x.length cF tbl r0.1 s (le_refl s) r0.2
  obtain ⟨s0, hs0⟩ := dpInit_ext s b l x.length cF cT tbl gs0
  obtain ⟨s1, hs1⟩ := dpLoop_ext s b l x.length cF tbl r0.1 s (le_refl s) r0.2
  have hcFL : WireOK x rL.2 cF False := by dsimp [rL, r0]; rw [hs1, hs0]; exact wireOK_ext (wireOK_ext hcF)
  have hcTL : WireOK x rL.2 cT True := by dsimp [rL, r0]; rw [hs1, hs0]; exact wireOK_ext (wireOK_ext hcT)
  have hL := dpLoop_wire hcF hcT hgB hgT hgL hbBT s (le_refl s)
  have hF := foldOrAnd_wire (x := x) rL.1 (finalCheck s b l x.length cF cT tbl) rL.2 (finalCheck_ext s b l x.length cF cT tbl)
    (fun idx gs' ⟨sfx, hsfx⟩ => by
      have hcF' : WireOK x gs' cF False := by rw [hsfx]; exact wireOK_ext hcFL
      have hcT' : WireOK x gs' cT True := by rw [hsfx]; exact wireOK_ext hcTL
      have hgR' : ∀ j < s, ∀ q, WireOK x gs' (tbl.gapR j q) _ := fun j hj q => by
        dsimp [rL, r0] at hsfx; rw [hsfx, hs1, hs0]; exact wireOK_ext (wireOK_ext (wireOK_ext (hgR j hj q)))
      have hbLR' : ∀ j < s + 1, ∀ q, WireOK x gs' (tbl.bandLR j q) _ := fun j hj q => by
        dsimp [rL, r0] at hsfx; rw [hsfx, hs1, hs0]; exact wireOK_ext (wireOK_ext (wireOK_ext (hbLR j hj q)))
      exact finalCheck_wire hcF' hcT' hgR' hbLR' idx)
    (List.finRange _) cF rL.2 ⟨[], by simp⟩ hcFL (fun idx _ => hL idx)
  refine wireOK_iff hF ?_
  constructor
  · rintro (hff | ⟨idx, _, ⟨_, ⟨stSeq, midSeq, hlast, hi, hsa⟩⟩, _, hfin⟩)
    · exact hff.elim
    · refine ⟨stSeq, midSeq, hi, fun i => hsa i, ?_⟩; rwa [hlast]
  · rintro ⟨stSeq, midSeq, hi, hsa, hfin⟩
    obtain ⟨hv, hd⟩ := decSt_encSt s (s * (b + l) + b) (stSeq ⟨s, Nat.lt_succ_self s⟩)
    refine Or.inr ⟨encSt s (s * (b + l) + b) (stSeq ⟨s, Nat.lt_succ_self s⟩), List.mem_finRange _,
      ⟨hv, stSeq, midSeq, hd.symm, hi, fun i => hsa i⟩, hv, ?_⟩
    rwa [hd]

def dpCircuit (s b l : Nat) : Circuit :=
  let D := s * (b + l) + b
  let n := 12 * (D + 1) + 2
  let cF := 12 * (D + 1)
  let cT := 12 * (D + 1) + 1
  let tbl := buildAllTables s b l
  let r := dpFull s b l n cF cT tbl.1 tbl.2
  ⟨r.2, r.1⟩

theorem dpSize_tbl (s b l D M tblLen : Nat)
    (hsD : s ≤ D + 1) (hs1D : s + 1 ≤ D + 1) (hlD : l ≤ D + 1) (hbD : b + 1 ≤ D + 1)
    (hM : M = 10 * D + 6)
    (htbl0 : tblLen ≤ 4 * s * (l * (M * M * (M + 1))) +
      2 * (s + 1) * ((b + 1) * (M * M * M * M * (M * M + 2)))) :
    tblLen ≤ 6 * 11 ^ 6 * (D + 1) ^ 8 := by
  have hM0 : M ≤ 11 * (D + 1) := by omega
  have hM1 : M + 1 ≤ 11 * (D + 1) := by omega
  have hM2 : M * M + 2 ≤ (11 * (D + 1)) * (11 * (D + 1)) := by subst hM; nlinarith
  have htbl1 : 4 * s * (l * (M * M * (M + 1))) ≤ 4 * 11 ^ 3 * (D + 1) ^ 5 := by
    have ha : M * M * (M + 1) ≤ (11 * (D + 1)) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one]; exact Nat.mul_le_mul (Nat.mul_le_mul hM0 hM0) hM1
    have hc : l * (M * M * (M + 1)) ≤ (D + 1) * (11 * (D + 1)) ^ 3 := Nat.mul_le_mul hlD ha
    have hd : 4 * s * (l * (M * M * (M + 1))) ≤ 4 * (D + 1) * ((D + 1) * (11 * (D + 1)) ^ 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hsD) hc
    calc 4 * s * (l * (M * M * (M + 1)))
        ≤ 4 * (D + 1) * ((D + 1) * (11 * (D + 1)) ^ 3) := hd
      _ = 4 * 11 ^ 3 * (D + 1) ^ 5 := by ring
  have htbl2 : 2 * (s + 1) * ((b + 1) * (M * M * M * M * (M * M + 2))) ≤ 2 * 11 ^ 6 * (D + 1) ^ 8 := by
    have ha : M * M * M * M ≤ (11 * (D + 1)) ^ 4 := by
      rw [show (11 * (D + 1)) ^ 4 = (11 * (D + 1)) * (11 * (D + 1)) * (11 * (D + 1)) * (11 * (D + 1)) by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM0 hM0) hM0) hM0
    have hb2 : M * M * M * M * (M * M + 2) ≤ (11 * (D + 1)) ^ 6 := by
      calc M * M * M * M * (M * M + 2) ≤ (11 * (D + 1)) ^ 4 * ((11 * (D + 1)) * (11 * (D + 1))) := Nat.mul_le_mul ha hM2
        _ = (11 * (D + 1)) ^ 6 := by ring
    have hc : (b + 1) * (M * M * M * M * (M * M + 2)) ≤ (D + 1) * (11 * (D + 1)) ^ 6 := Nat.mul_le_mul hbD hb2
    calc 2 * (s + 1) * ((b + 1) * (M * M * M * M * (M * M + 2)))
        ≤ 2 * (D + 1) * ((D + 1) * (11 * (D + 1)) ^ 6) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs1D) hc
      _ = 2 * 11 ^ 6 * (D + 1) ^ 8 := by ring
  have hpow58 : (D + 1) ^ 5 ≤ (D + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow36 : (11 : Nat) ^ 3 ≤ 11 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 4 * 11 ^ 3 * (D + 1) ^ 5 ≤ 4 * 11 ^ 6 * (D + 1) ^ 8 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpow36) hpow58
  have hsum2 : tblLen ≤ 4 * 11 ^ 6 * (D + 1) ^ 8 + 2 * 11 ^ 6 * (D + 1) ^ 8 :=
    le_trans htbl0 (Nat.add_le_add (le_trans htbl1 h4) htbl2)
  omega

theorem dpSize_dp (s D K tblLen dpLen : Nat)
    (hs1 : 1 ≤ s) (hsD : s ≤ D + 1) (hs1D : s + 1 ≤ D + 1)
    (htbl : tblLen ≤ 6 * 11 ^ 6 * (D + 1) ^ 8)
    (hK_eq : K = (11 * (D + 1)) ^ (5 * (s + 1)))
    (hdp : dpLen ≤ tblLen + K * (s + 1) + s * (K * (K * 5)) + K * (2 * s + 3)) :
    dpLen ≤ (32 * (D + 1)) ^ (12 * (s + 1)) := by
  have hK1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by omega)
  have hKK : K ≤ K * K := Nat.le_mul_of_pos_right K hK1
  have hdp1 : K * (s + 1) ≤ (D + 1) * (K * K) := (Nat.mul_le_mul hKK hs1D).trans_eq (Nat.mul_comm _ _)
  have hdp2 : s * (K * (K * 5)) ≤ 5 * ((D + 1) * (K * K)) := by
    calc s * (K * (K * 5)) = 5 * s * (K * K) := by ring
      _ ≤ 5 * (D + 1) * (K * K) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hsD)
      _ = 5 * ((D + 1) * (K * K)) := by ring
  have hdp3 : K * (2 * s + 3) ≤ 3 * ((D + 1) * (K * K)) := by
    have : 2 * s + 3 ≤ 3 * (D + 1) := by omega
    calc K * (2 * s + 3) ≤ (K * K) * (3 * (D + 1)) := Nat.mul_le_mul hKK this
      _ = 3 * ((D + 1) * (K * K)) := by ring
  have hK2 : K * K = 11 ^ (10 * (s + 1)) * (D + 1) ^ (10 * (s + 1)) := by
    rw [hK_eq, ← pow_add, show 5 * (s + 1) + 5 * (s + 1) = 10 * (s + 1) by omega, Nat.mul_pow]
  have hpow8 : (D + 1) ^ 8 ≤ (D + 1) ^ (10 * (s + 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow11 : 11 ^ 6 ≤ 11 ^ (10 * (s + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have htbl' : tblLen ≤ 6 * (11 ^ (10 * (s + 1)) * (D + 1) ^ (10 * (s + 1) + 1)) := by
    calc tblLen ≤ 6 * 11 ^ 6 * (D + 1) ^ 8 := htbl
      _ ≤ 6 * 11 ^ (10 * (s + 1)) * (D + 1) ^ (10 * (s + 1) + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 6 hpow11) hpow8
      _ = 6 * (11 ^ (10 * (s + 1)) * (D + 1) ^ (10 * (s + 1) + 1)) := by ring
  have h9eq : 9 * ((D + 1) * (K * K)) = 9 * (11 ^ (10 * (s + 1)) * (D + 1) ^ (10 * (s + 1) + 1)) := by
    rw [hK2, pow_succ]; ring
  have h9 : K * (s + 1) + s * (K * (K * 5)) + K * (2 * s + 3) ≤
      9 * (11 ^ (10 * (s + 1)) * (D + 1) ^ (10 * (s + 1) + 1)) := by
    rw [← h9eq]; omega
  have hsum : dpLen ≤ 15 * (11 ^ (10 * (s + 1)) * (D + 1) ^ (10 * (s + 1) + 1)) := by omega
  have h15 : 15 ≤ 32 ^ (2 * (s + 1)) := by
    have : 15 ≤ 32 ^ 2 := by rw [pow_two]; omega
    exact le_trans this (Nat.pow_le_pow_right (by omega) (by omega))
  have h11 : 11 ^ (10 * (s + 1)) ≤ 32 ^ (10 * (s + 1)) := Nat.pow_le_pow_left (by omega) _
  have h32 : 15 * 11 ^ (10 * (s + 1)) ≤ 32 ^ (12 * (s + 1)) := by
    calc 15 * 11 ^ (10 * (s + 1)) ≤ 32 ^ (2 * (s + 1)) * 32 ^ (10 * (s + 1)) := Nat.mul_le_mul h15 h11
      _ = 32 ^ (12 * (s + 1)) := by rw [← pow_add, show 2 * (s + 1) + 10 * (s + 1) = 12 * (s + 1) by omega]
  have hDpow : (D + 1) ^ (10 * (s + 1) + 1) ≤ (D + 1) ^ (12 * (s + 1)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc dpLen ≤ 15 * (11 ^ (10 * (s + 1)) * (D + 1) ^ (10 * (s + 1) + 1)) := hsum
    _ = (15 * 11 ^ (10 * (s + 1))) * (D + 1) ^ (10 * (s + 1) + 1) := by ring
    _ ≤ 32 ^ (12 * (s + 1)) * (D + 1) ^ (12 * (s + 1)) := Nat.mul_le_mul h32 hDpow
    _ = (32 * (D + 1)) ^ (12 * (s + 1)) := (Nat.mul_pow 32 (D + 1) _).symm

theorem dpCircuit_size_le (s b l : Nat) (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l) :
    (dpCircuit s b l).size ≤ (32 * (s * (b + l) + b + 1)) ^ (12 * (s + 1)) := by
  have hsD : s ≤ s * (b + l) + b + 1 := by
    have : s ≤ s * (b + l) := Nat.le_mul_of_pos_right s (by omega)
    omega
  have hs1D : s + 1 ≤ s * (b + l) + b + 1 := by
    have : 3 * s ≤ s * (b + l) := by
      calc 3 * s = s * 3 := Nat.mul_comm 3 s
        _ ≤ s * (b + l) := Nat.mul_le_mul_left s (by omega)
    omega
  have hlD : l ≤ s * (b + l) + b + 1 := by
    have : l ≤ s * (b + l) := Nat.le_trans (Nat.le_add_left l b) (Nat.le_mul_of_pos_left _ hs)
    omega
  have hbD : b + 1 ≤ s * (b + l) + b + 1 := by omega
  have htbl := dpSize_tbl s b l (s * (b + l) + b) (10 * (s * (b + l) + b) + 6) (buildAllTables s b l).2.length
    hsD hs1D hlD hbD rfl (buildAllTables_len s b l)
  exact dpSize_dp s (s * (b + l) + b) ((11 * (s * (b + l) + b + 1)) ^ (5 * (s + 1)))
    (buildAllTables s b l).2.length (dpCircuit s b l).size hs hsD hs1D htbl rfl
    (dpFull_len s b l (12 * (s * (b + l) + b + 1) + 2) (12 * (s * (b + l) + b + 1)) (12 * (s * (b + l) + b + 1) + 1)
      (buildAllTables s b l).1 (buildAllTables s b l).2)

theorem band_circuit (s b l : Nat) (hs : 1 ≤ s) (hb : 0 < b) (hl : 2 ≤ l) :
    let D := s * (b + l) + b
    let inputs := 12 * (D + 1) + 2
    ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack inputs C ∧
      C.output < inputs + C.size ∧ C.size ≤ (32 * (D + 1)) ^ (12 * (s + 1)) ∧
      ∀ B T L R : Fin (D + 1) → Fin 3 → Bool,
        (C.wires (inputX D B T L R)).getD C.output false = true ↔
          ∃ f : Nat → Nat → Fin 3, PEqualNP.Outside.L_lib_1947_aux.Legal s b l (PEqualNP.Outside.L_lib_1947_aux.mesh b l) f ∧
            ∀ j : Fin (D + 1), B j (f j.val 0) = true ∧ T j (f j.val D) = true ∧
              L j (f 0 j.val) = true ∧ R j (f D j.val) = true := by
  let D := s * (b + l) + b
  let n := 12 * (D + 1) + 2
  let cF := 12 * (D + 1)
  let cT := 12 * (D + 1) + 1
  let tbl := buildAllTables s b l
  let r := dpFull s b l n cF cT tbl.1 tbl.2
  have hlt := buildAllTables_lt s b l
  have hgl := dpFull_good_lt s b l n cF cT tbl.1 (by omega) (by omega) tbl.2 (buildAllTables_good s b l)
    (fun i hi q => (hlt.1 i hi q).1) (fun i hi q => (hlt.1 i hi q).2.1)
    (fun j hj q => (hlt.1 j hj q).2.2.1) (fun j hj q => (hlt.1 j hj q).2.2.2)
    (fun i hi q => (hlt.2 i hi q).1) (fun j hj q => (hlt.2 j hj q).2)
  have hm := goodList_to_mono hgl.1 r.1
  have hsz := dpCircuit_size_le s b l hs hb hl
  refine ⟨dpCircuit s b l, hm.1, hm.2, hgl.2, hsz, fun B T L R => ?_⟩
  have htw := buildAllTables_wire s b l B T L R
  have hlen : (inputX D B T L R).length = n := inputX_len D B T L R
  have hcF' : WireOK (inputX D B T L R) tbl.2 cF False := cFalse_ok D B T L R tbl.2
  have hcT' : WireOK (inputX D B T L R) tbl.2 cT True := cTrue_ok D B T L R tbl.2
  have hdw := dpFull_wire hcF' hcT' htw.1 htw.2.1 htw.2.2.1 htw.2.2.2.1 htw.2.2.2.2.1 htw.2.2.2.2.2
  rw [hlen] at hdw
  change WireOK (inputX D B T L R) (dpCircuit s b l).gates (dpCircuit s b l).output (DPValid s b l B T L R) at hdw
  have heval : (dpCircuit s b l).wires (inputX D B T L R) = (dpCircuit s b l).gates.foldl stepWire (inputX D B T L R) := rfl
  rw [heval]
  exact hdw.2.trans (@PEqualNP.Outside.L_lib_1947.dp.mesh_iff_dp s b l hs hb hl B T L R)

end PEqualNP.Outside.L_lib_1947.circ

open scoped Classical in
theorem PEqualNP.Outside.L_lib_1947 :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
    let p := b+l
    let D := s*p+b
    let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
    let legal := fun (T : Nat → Nat → Prop) (f : Nat → Nat → Fin 3) => ∀ x ≤ D, ∀ y ≤ D, T x y →
      (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))
    let k := min (if b < s*(l-1) then 1 else s) (Nat.sqrt D)
    let J := Fin (D+1)
    let word := fun (A : J → Fin 3 → Bool) => (List.ofFn (fun j : J => List.ofFn (A j))).flatten
    let inputs := 12*(D+1)+2
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.output < inputs+C.size ∧ C.size ≤ (32*(D+1))^(12*(k+1)) ∧
      ∀ B T L R : J → Fin 3 → Bool,
        let ws := C.wires (word B ++ word T ++ word L ++ word R ++ [false,true])
        (ws.getD C.output false = true ↔ ∃ f : Nat → Nat → Fin 3, legal mesh f ∧
          ∀ j : J, B j (f j.val 0) = true ∧ T j (f j.val D) = true ∧
            L j (f 0 j.val) = true ∧ R j (f D j.val) = true) := by
  intro s b l hs hb hl p D mesh legal k J word inputs
  by_cases hbl : b < s * (l - 1)
  · have hD1 : 1 ≤ D := by
      have h1 : 3 ≤ b + l := by omega
      have h2 : 3 ≤ s * (b + l) := Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
      dsimp [D, p]; omega
    have hsq1 : 1 ≤ Nat.sqrt D := Nat.le_sqrt.mpr (by omega)
    have hk : k = 1 := by dsimp [k]; rw [if_pos hbl]; exact Nat.min_eq_left hsq1
    obtain ⟨hl', hD', hfr⟩ := PEqualNP.Outside.L_lib_1947_aux.frame_iff_one_hole s b l hs hb hl
    set l' := s * (b + l) - b
    have hDeq : 1 * (b + l') + b = D := hD'
    obtain ⟨C, hm, hr, ho, hsz, hspec⟩ := PEqualNP.Outside.L_lib_1947.circ.band_circuit 1 b l' (le_refl 1) hb hl'
    rw [hDeq] at hr ho hsz hspec
    refine ⟨C, hm, hr, ho, by simpa [hk] using hsz, fun B T L R => ?_⟩
    change (C.wires (PEqualNP.Outside.L_lib_1947.circ.inputX D B T L R)).getD C.output false = true ↔ _
    rw [hspec B T L R]
    constructor
    · rintro ⟨f, hleg1, hbd⟩
      have hlegF : PEqualNP.Outside.L_lib_1947_aux.Legal s b l (PEqualNP.Outside.L_lib_1947_aux.frame s b l) f := by
        intro x hx y hy hxy
        have hx' : x ≤ PEqualNP.Outside.L_lib_1947_aux.endpt 1 b l' := by dsimp [PEqualNP.Outside.L_lib_1947_aux.endpt]; rw [hD']; exact hx
        have hy' : y ≤ PEqualNP.Outside.L_lib_1947_aux.endpt 1 b l' := by dsimp [PEqualNP.Outside.L_lib_1947_aux.endpt]; rw [hD']; exact hy
        have hxy' : PEqualNP.Outside.L_lib_1947_aux.mesh b l' x y := (hfr x hx y hy).mp hxy
        have hf := hleg1 x hx' y hy' hxy'
        have hlt1 : ∀ u, u < PEqualNP.Outside.L_lib_1947_aux.endpt s b l → u < PEqualNP.Outside.L_lib_1947_aux.endpt 1 b l' := by
          intro u hu; dsimp [PEqualNP.Outside.L_lib_1947_aux.endpt]; rw [hD']; exact hu
        refine ⟨fun hxlt hx1 => hf.1 (hlt1 x hxlt) ((hfr (x + 1) (by omega) y hy).mp hx1),
                fun hylt hy1 => hf.2 (hlt1 y hylt) ((hfr x hx (y + 1) (by omega)).mp hy1)⟩
      obtain ⟨f', hleg', hag⟩ := PEqualNP.Outside.L_lib_1947_aux.frame_ext hs hl hbl hlegF
      refine ⟨f', hleg', fun j => ?_⟩
      have hj : j.val ≤ D := Nat.le_of_lt_succ j.isLt
      have hsle : s * (b + l) ≤ D := Nat.le_add_right _ b
      have hB : f' j.val 0 = f j.val 0 := hag j.val hj 0 (Nat.zero_le _) (Or.inr (Or.inl (Nat.zero_le _)))
      have hT : f' j.val D = f j.val D := hag j.val hj D (le_refl _) (Or.inr (Or.inr hsle))
      have hL : f' 0 j.val = f 0 j.val := hag 0 (Nat.zero_le _) j.val hj (Or.inl (Or.inl (Nat.zero_le _)))
      have hR : f' D j.val = f D j.val := hag D (le_refl _) j.val hj (Or.inl (Or.inr hsle))
      rw [hB, hT, hL, hR]; exact hbd j
    · rintro ⟨f, hleg, hbd⟩
      refine ⟨f, fun x hx y hy hxy => ?_, hbd⟩
      have hxD : x ≤ D := by rwa [← hDeq]
      have hyD : y ≤ D := by rwa [← hDeq]
      have hb_m : ∀ u ≤ D, PEqualNP.Outside.L_lib_1947_aux.border s b l u → PEqualNP.Outside.L_lib_1947_aux.band b l u := by
        intro u hu hbu
        dsimp [D, p] at hu
        rcases hbu with h0 | h1
        · dsimp [PEqualNP.Outside.L_lib_1947_aux.band]; rw [Nat.mod_eq_of_lt (by omega)]; exact h0
        · have hlt : u - s * (b + l) ≤ b := by omega
          have heq : u = s * (b + l) + (u - s * (b + l)) := by omega
          dsimp [PEqualNP.Outside.L_lib_1947_aux.band]; rw [heq, Nat.mul_add_mod_of_lt (by omega)]; exact hlt
      have hfm : ∀ u ≤ D, ∀ v ≤ D, PEqualNP.Outside.L_lib_1947_aux.mesh b l' u v → PEqualNP.Outside.L_lib_1947_aux.mesh b l u v := by
        intro u hu v hv huv
        rcases ((hfr u hu v hv).mpr huv) with hbu | hbv
        · exact Or.inl (hb_m u hu hbu)
        · exact Or.inr (hb_m v hv hbv)
      have hf := hleg x hxD y hyD (hfm x hxD y hyD hxy)
      have hltD : ∀ u, u < PEqualNP.Outside.L_lib_1947_aux.endpt 1 b l' → u + 1 ≤ D := by
        intro u hu; dsimp [PEqualNP.Outside.L_lib_1947_aux.endpt] at hu; rw [← hDeq]; exact hu
      refine ⟨fun hxlt hx1 => hf.1 (by dsimp [PEqualNP.Outside.L_lib_1947_aux.endpt] at hxlt; omega) (hfm (x + 1) (hltD x hxlt) y hyD hx1),
              fun hylt hy1 => hf.2 (by dsimp [PEqualNP.Outside.L_lib_1947_aux.endpt] at hylt; omega) (hfm x hxD (y + 1) (hltD y hylt) hy1)⟩
  · have hsb : s ≤ b := by
      have : s * 1 ≤ s * (l - 1) := Nat.mul_le_mul_left s (by omega)
      omega
    have hs2 : s * s ≤ D := by
      have : s * s ≤ s * (b + l) := Nat.mul_le_mul_left s (by omega)
      dsimp [D, p]; omega
    have hk : k = s := by dsimp [k]; rw [if_neg hbl]; exact Nat.min_eq_left (Nat.le_sqrt.mpr hs2)
    obtain ⟨C, hm, hr, ho, hsz, hspec⟩ := PEqualNP.Outside.L_lib_1947.circ.band_circuit s b l (by omega) hb hl
    refine ⟨C, hm, hr, ho, by simpa [hk] using hsz, fun B T L R => ?_⟩
    change (C.wires (PEqualNP.Outside.L_lib_1947.circ.inputX D B T L R)).getD C.output false = true ↔ _
    exact hspec B T L R

