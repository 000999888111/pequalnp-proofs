import Mathlib

import PEqualNP.Defs



namespace PEqualNP.Outside.L_lib_1918_aux

def Fits (b : Nat) (r : Int) (A B : Nat → Int) : Prop :=
  ∀ i ≤ b, ∀ j ≤ b, B i - A i - B j + A j ≤ r

def Slots (b : Nat) (l : Int) (A B : Nat → Int) : Prop :=
  ∀ c : Fin 3, ∃ t : Int, t % 3 = c.val ∧
    ∀ j ≤ b, 0 ≤ t + B j - A j ∧ t + B j - A j ≤ l

theorem slots_iff (b : Nat) (l : Int) (A B : Nat → Int) :
    Slots b l A B ↔ Fits b (l-2) A B := by
  let S := Finset.range (b+1)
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
  ∀ i < b, A i ≤ A (i+1) ∧ A (i+1) ≤ A i + 1

theorem fits_chain {s b : Nat} {d : Int} (F : Nat → Nat → Int)
    (h : ∀ k < s, Fits b d (F k) (F (k+1))) :
    Fits b ((s : Int) * d) (F 0) (F s) := by
  induction s with
  | zero => intro i hi j hj; simp
  | succ s ih =>
    have head := ih (fun k hk => h k (by omega))
    intro i hi j hj
    have a := head i hi j hj
    have z := h s (by omega) i hi j hj
    push_cast
    linarith

theorem interpolate {b s : Nat} {d : Int} (hd : 0 ≤ d) {A B : Nat → Int}
    (ha : Walk b A) (hb : Walk b B) (h : Fits b ((s : Int)*d) A B) :
    ∃ F : Nat → Nat → Int, F 0 = A ∧
      (∃ c : Int, ∀ j ≤ b, F s j = B j + c) ∧
      (∀ k, Walk b (F k)) ∧ ∀ k < s, Fits b d (F k) (F (k+1)) := by
  let S := Finset.range (b+1)
  have hs : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, hm, mn⟩ := Finset.exists_min_image S (fun j => B j - A j) hs
  have im : m ≤ b := by simpa [S, Nat.lt_succ_iff] using Finset.mem_range.mp hm
  let c := A m - B m
  let F := fun (k j : Nat) => if k = 0 then A j else min (A j + k*d) (B j+c)
  have minform (k j : Nat) (hj : j ≤ b) : F k j = min (A j + k*d) (B j+c) := by
    by_cases hk : k = 0
    · subst k
      have v := mn j (Finset.mem_range.mpr (by omega))
      simp only [F, if_pos rfl, Nat.cast_zero, zero_mul, add_zero]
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
    rw [minform k i (by omega), minform k (i+1) (by omega)]
    obtain ⟨a1,a2⟩ := ha i hi
    obtain ⟨b1,b2⟩ := hb i hi
    constructor <;> omega
  · have step (k j : Nat) (hj : j ≤ b) :
        F k j ≤ F (k+1) j ∧ F (k+1) j ≤ F k j + d := by
      rw [minform k j hj, minform (k+1) j hj]
      push_cast
      rw [add_mul, one_mul]
      constructor <;> omega
    intro k hk i hi j hj
    obtain ⟨_,a⟩ := step k i hi
    obtain ⟨z,_⟩ := step k j hj
    omega

end PEqualNP.Outside.L_lib_1918_aux

namespace PEqualNP.Outside.L_lib_1918_aux

abbrev Word := Nat → Fin 3
def Good (b : Nat) (A : Word) := ∀ i < b, A i ≠ A (i+1)
def up (a b : Fin 3) : Nat := if (a.val+1)%3 = b.val then 1 else 0
noncomputable def height (A : Word) (j : Nat) : Int :=
  letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  (((Finset.range j).filter (fun i => ((A i).val+1)%3 = (A (i+1)).val)).card : Nat)
def color (v : Int) : Fin 3 := ⟨(v%3).toNat, by omega⟩

@[simp] theorem color_val (v : Int) : ((color v).val : Int) = v%3 := by
  dsimp [color]; omega
@[simp] theorem height_zero (A : Word) : height A 0 = 0 := by simp [height]
theorem height_succ (A : Word) (i : Nat) :
    height A (i+1) = height A i + up (A i) (A (i+1)) := by
  classical
  unfold height up
  rw [Finset.range_add_one]
  split_ifs with h <;> simp [h, Finset.filter_insert, Finset.mem_range]
theorem up_le (a b : Fin 3) : up a b ≤ 1 := by unfold up; split <;> decide
theorem height_walk (A : Word) (b : Nat) : Walk b (height A) := by
  intro i _
  rw [height_succ]
  have h := up_le (A i) (A (i+1))
  omega
theorem advance : ∀ (a b : Fin 3), a ≠ b →
    ((a.val : Int) + 2*(up a b : Int)-1)%3 = b.val := by decide
theorem paint_step (q t : Int) (h : t = q+1 ∨ t = q-1) :
    color q ≠ color t ∧ (up (color q) (color t) : Int) = if t = q+1 then 1 else 0 := by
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
    color ((A 0).val + 2*height A j - j) = A j := by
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

theorem up_shift : ∀ (a b c d : Fin 3), up (a+c) (b+c) = up a b ∧
    (a + c = b + c ↔ a = b) ∧ up (d+a) (d+b) = up a b := by decide
theorem height_congr (A B : Word) {j : Nat} (h : ∀ i ≤ j, A i = B i) :
    height A j = height B j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [height_succ, height_succ, ih (fun i hi => h i (by omega)),
      h j (by omega), h (j+1) (by omega)]
theorem height_shift (A : Word) (c : Fin 3) (j : Nat) :
    height (fun i => A i+c) j = height A j := by
  induction j with
  | zero => simp
  | succ i ih => rw [height_succ, height_succ A, ih, (up_shift (A i) (A (i+1)) c c).1]

def fromWalk (P : Nat → Int) : Word := fun j => color (2*(P j-P 0)-j)
theorem fromWalk_spec {b : Nat} {P : Nat → Int} (h : Walk b P) :
    Good b (fromWalk P) ∧ ∀ j ≤ b, height (fromWalk P) j = P j - P 0 := by
  have step (i : Nat) (hi : i<b) :
      fromWalk P i ≠ fromWalk P (i+1) ∧
      (up (fromWalk P i) (fromWalk P (i+1)) : Int) = P (i+1)-P i := by
    obtain ⟨h1,h2⟩ := h i hi
    have z := paint_step (2*(P i-P 0)-i) (2*(P (i+1)-P 0)-(i+1 : Nat)) (by push_cast; omega)
    refine ⟨z.1, z.2.trans ?_⟩
    push_cast
    split <;> omega
  refine ⟨fun i hi => (step i hi).1, ?_⟩
  intro j hj
  induction j with
  | zero => simp
  | succ j ih => rw [height_succ, ih (by omega), (step j (by omega)).2]; ring

theorem square : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ d → c ≠ d →
    up a b + up b d = up a c + up c d := by decide

def Strip (b l : Nat) (A B : Word) : Prop :=
  ∃ f : Nat → Nat → Fin 3,
    (∀ j ≤ b, f 0 j = A j ∧ f l j = B j) ∧
    (∀ i < l, ∀ j ≤ b, f i j ≠ f (i+1) j) ∧
    ∀ i ≤ l, ∀ j < b, f i j ≠ f i (j+1)

def Admits (b l : Nat) (A B : Word) : Prop :=
  ∃ t : Int, ((A 0).val+2*t-l)%3 = (B 0).val ∧
    ∀ j ≤ b, 0 ≤ t + height B j - height A j ∧ t + height B j - height A j ≤ l

theorem strip_of_admits {b l : Nat} {A B : Word} (ha : Good b A) (hb : Good b B)
    (e : Admits b l A B) : Strip b l A B := by
  obtain ⟨t, hm, ht⟩ := e
  let P (i j : Nat) := min (height A j+i) (t+height B j)
  let f (i j : Nat) := color ((A 0).val + 2*P i j - i - j)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro j hj
    have bd := ht j hj
    have left : P 0 j = height A j := by simp [P, min_eq_left (by omega : height A j ≤ t+height B j)]
    have right : P l j = t+height B j := min_eq_right (by omega)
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
    obtain ⟨al,au⟩ := height_walk A b j hj
    obtain ⟨bl,bu⟩ := height_walk B b j hj
    apply (paint_step _ _ ?_).1
    dsimp [P]; push_cast; omega

theorem fits_strip {b l : Nat} {A B : Word} (ha : Good b A) (hb : Good b B)
    (h : Fits b ((l:Int)-2) (height A) (height B)) : Strip b l A B := by
  have slots := (slots_iff b l _ _).mpr h
  let c := color (2*((B 0).val-(A 0).val+l : Int))
  obtain ⟨t,tmod,ht⟩ := slots c
  have cm := color_val (2*((B 0).val-(A 0).val+l : Int))
  have cb := (B 0).isLt
  apply strip_of_admits ha hb
  refine ⟨t, ?_, ht⟩
  dsimp [c] at tmod
  omega

end PEqualNP.Outside.L_lib_1918_aux

namespace PEqualNP.Outside.L_lib_1918_aux

theorem height_bound (A : Word) (j : Nat) : 0 ≤ height A j ∧ height A j ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := up_le (A j) (A (j+1))
    rw [height_succ]; push_cast; omega

theorem side_balance {b : Nat} {A B : Word} (ha : Good b A) (hb : Good b B)
    (sep : ∀ j ≤ b, A j ≠ B j) {j : Nat} (hj : j ≤ b) :
    height A j + up (A j) (B j) = up (A 0) (B 0) + height B j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := square (A j) (A (j+1)) (B j) (B (j+1)) (ha j (by omega))
      (sep j (by omega)) (sep _ hj) (hb j (by omega))
    have prev := ih (by omega)
    rw [height_succ, height_succ B]
    omega

theorem admits_of_strip {b l : Nat} {A B : Word} (h : Strip b l A B) : Admits b l A B := by
  obtain ⟨f, ends, hor, vert⟩ := h
  let hrow (j : Nat) := height (fun i => f i j)
  have balance (i : Nat) (hi : i ≤ l) (j : Nat) (hj : j ≤ b) :
      height (f 0) j + hrow j i = hrow 0 i + height (f i) j := by
    induction i with
    | zero => simp [hrow]
    | succ i ih =>
      have prev := ih (by omega)
      have this := side_balance (A:=f i) (B:=f (i+1))
        (vert i (by omega)) (vert (i+1) hi) (hor i (by omega)) hj
      dsimp [hrow] at *
      rw [height_succ (fun k => f k j), height_succ (fun k => f k 0)]
      omega
  refine ⟨hrow 0 l, ?_, ?_⟩
  · have good : Good l (fun i => f i 0) := fun i hi => hor i hi 0 (by omega)
    have recov :=  recover _ good (j:=l) (le_refl l)
    have z := congrArg (fun k : Fin 3 => (k.val : Int)) recov
    simp only [color_val] at z
    dsimp [hrow]; simpa only [(ends 0 (by omega)).1, (ends 0 (by omega)).2] using z
  · intro j hj
    have bal := balance l (by omega) j hj
    rw [height_congr (f 0) A (fun k hk => (ends k (by omega)).1),
      height_congr (f l) B (fun k hk => (ends k (by omega)).2)] at bal
    have bounds := height_bound (fun i => f i j) l
    change 0 ≤ hrow j l ∧ hrow j l ≤ l at bounds
    omega

theorem good_shift {b : Nat} {A : Word} (h : Good b A) (c : Fin 3) :
    Good b (fun i => A i+c) :=
  fun i hi h' => h i hi ((add_left_inj c).mp h')

theorem good_of_agree {b : Nat} {A B : Word} (h : Good b A)
    (e : ∀ j ≤ b, B j = A j) : Good b B := by
  intro i hi
  rw [e i (by omega), e (i+1) (by omega)]
  exact h i hi

theorem fits_of_offsets {b l : Nat} {A B : Word}
    (h : ∀ q : Fin 3, ∃ A' B' : Word, Strip b l A' B' ∧
      (∀ j ≤ b, height A' j = height A j) ∧ (∀ j ≤ b, height B' j = height B j) ∧
      (((B' 0).val : Int) - (A' 0).val + l)%3 = (2*(q.val : Int))%3) :
    Fits b ((l:Int)-2) (height A) (height B) := by
  apply (slots_iff b l _ _).mp
  intro q
  obtain ⟨A',B',rect,hA,hB,hqr⟩ := h q
  obtain ⟨t, hm, ht⟩ := admits_of_strip rect
  refine ⟨t, ?_, ?_⟩
  · have eq := q.isLt; omega
  · intro j hj
    simpa only [hA j hj, hB j hj] using ht j hj

theorem fits_any (A B : Word) (b : Nat) : Fits b b (height A) (height B) := by
  have diff (W : Word) (i j : Nat) (hij : i ≤ j) :
      0 ≤ height W j - height W i ∧ height W j - height W i ≤ (j-i : Int) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have step := height_walk W (j+1) j (by omega)
      push_cast; omega
  intro i hi j hj
  by_cases ij : i ≤ j
  · have x := diff A i j ij; have y := diff B i j ij; omega
  · have x := diff A j i (by omega); have y := diff B j i (by omega); omega

end PEqualNP.Outside.L_lib_1918_aux

namespace PEqualNP.Outside.L_lib_1918_aux

abbrev pitch (b l : Nat) := b+l
abbrev endpt (s b l : Nat) := s*(b+l)+b
abbrev band (b l x : Nat) := x%(b+l) ≤ b
abbrev border (s b l x : Nat) := x ≤ b ∨ s*(b+l) ≤ x
abbrev bp (b l i u : Nat) := i*(b+l)+u
abbrev gp (b l i w : Nat) := i*(b+l)+b+w

theorem bp_div {b l i u : Nat} (hl : 0 < l) (hu : u ≤ b) :
    bp b l i u / (b+l) = i := by
  rw [bp, Nat.mul_comm i, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
theorem bp_mod {b l i u : Nat} (hl : 0 < l) (hu : u ≤ b) :
    bp b l i u % (b+l) = u := Nat.mul_add_mod_of_lt (by omega)
theorem bp_band {b l i u : Nat} (hl : 0 < l) (hu : u ≤ b) :
    band b l (bp b l i u) := (bp_mod hl hu).trans_le hu

theorem gp_zero (b l i : Nat) : gp b l i 0 = bp b l i b := by simp [gp,bp]
theorem gp_end (b l i : Nat) : gp b l i l = bp b l (i+1) 0 := by simp [gp,bp,Nat.add_mul]; omega
theorem gp_div {b l i w : Nat} (hw : w < l) : gp b l i w / (b+l) = i := by
  rw [gp, Nat.add_assoc, Nat.mul_comm i, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
theorem gp_mod {b l i w : Nat} (hw : w < l) : gp b l i w % (b+l) = b+w := by
  rw [gp, Nat.add_assoc, Nat.mul_add_mod_of_lt (by omega)]
theorem gp_interior {b l i w : Nat} (hw : 0 < w) (he : w < l) : ¬band b l (gp b l i w) := by
  dsimp [band]; rw [gp_mod he]; omega
theorem bp_le {s b l i u : Nat} (hi : i ≤ s) (hu : u ≤ b) :
    bp b l i u ≤ endpt s b l := Nat.add_le_add (Nat.mul_le_mul_right _ hi) hu
theorem gp_le {s b l i w : Nat} (hi : i < s) (hw : w ≤ l) :
    gp b l i w ≤ endpt s b l := by
  have a : gp b l i w ≤ gp b l i l := Nat.add_le_add_left hw _
  rw [gp_end] at a
  exact a.trans (bp_le (by omega) (Nat.zero_le _))
theorem bp_border {s b l i u : Nat} (hl : 0 < l) (hi : i ≤ s) (hu : u ≤ b) :
    border s b l (bp b l i u) ↔ i=0 ∨ i=s := by
  constructor
  · rintro (h|h)
    · by_cases e : i=0
      · exact Or.inl e
      · have one : 1*(b+l) ≤ i*(b+l) := Nat.mul_le_mul_right _ (by omega)
        simp only [one_mul] at one
        dsimp [bp] at h; omega
    · by_cases e : i=s
      · exact Or.inr e
      · have bound : (i+1)*(b+l) ≤ s*(b+l) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,one_mul] at bound
        dsimp [bp] at h; omega
  · rintro (rfl|rfl) <;> simp [border,bp,hu]
theorem gp_not_border {s b l i w : Nat} (hi : i < s) (hw : 0 < w) (he : w < l) :
    ¬border s b l (gp b l i w) := by
  have bound : (i+1)*(b+l) ≤ s*(b+l) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,one_mul] at bound
  dsimp [border,gp]; omega
theorem axis_point {s b l x : Nat} (hl : 0 < l) (hx : x ≤ endpt s b l) :
    (∃ i ≤ s, ∃ u ≤ b, x=bp b l i u) ∨
    ∃ i < s, ∃ w, 0<w ∧ w<l ∧ x=gp b l i w := by
  let i := x/(b+l)
  let u := x%(b+l)
  have e : i*(b+l)+u=x := Nat.div_add_mod' _ _
  have ur : u < b+l := Nat.mod_lt _ (by omega)
  have si : i ≤ s := by
    by_contra! n
    have li : (s+1)*(b+l) ≤ i*(b+l) := Nat.mul_le_mul_right _ n
    rw [Nat.add_mul,one_mul] at li
    dsimp [endpt] at hx; omega
  by_cases ub : u ≤ b
  · exact Or.inl ⟨i,si,u,ub,e.symm⟩
  · right
    have islt : i < s := by
      by_contra! ge
      have eq : i = s := by omega
      dsimp [endpt] at hx
      rw [eq] at e
      omega
    exact ⟨i,islt,u-b,by omega,by omega,by dsimp [gp]; omega⟩

theorem axis_edge {s b l x : Nat} (hl : 0 < l) (hx : x < endpt s b l) :
    (∃ i ≤ s, ∃ u < b, x=bp b l i u) ∨
    ∃ i < s, ∃ w < l, x=gp b l i w := by
  rcases axis_point hl (Nat.le_of_lt hx) with ⟨i,hi,u,hu,rfl⟩|⟨i,hi,w,_,hw,rfl⟩
  · by_cases e : u=b
    · subst u
      have si : i<s := by
        by_contra! h
        have eq : i=s := by omega
        simp [eq,bp,endpt] at hx
      exact Or.inr ⟨i,si,0,hl,(gp_zero ..).symm⟩
    · exact Or.inl ⟨i,hi,u,by omega,rfl⟩
  · exact Or.inr ⟨i,hi,w,hw,rfl⟩

theorem cross_interior {b l i w : Nat} (hl : 2≤l) (hw : w<l) :
    ¬(band b l (gp b l i w) ∧ band b l (gp b l i (w+1))) := by
  rintro ⟨ha,hb⟩
  by_cases e : w=0
  · subst w; exact gp_interior (by decide) (by omega) hb
  · exact gp_interior (by omega) hw ha

end PEqualNP.Outside.L_lib_1918_aux

namespace PEqualNP.Outside.L_lib_1918_aux

abbrev Picture := Nat → Nat → Fin 3
abbrev Patches := Nat → Nat → Picture
abbrev mesh (b l x y : Nat) := band b l x ∨ band b l y
abbrev frame (s b l x y : Nat) := border s b l x ∨ border s b l y

def Legal (s b l : Nat) (T : Nat → Nat → Prop) (f : Picture) := ∀ x ≤ endpt s b l,
  ∀ y ≤ endpt s b l, T x y →
    (x < endpt s b l → T (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < endpt s b l → T x (y+1) → f x y ≠ f x (y+1))
def Proper (w h : Nat) (f : Picture) :=
  (∀ u < w, ∀ v ≤ h, f u v ≠ f (u+1) v) ∧ ∀ u ≤ w, ∀ v < h, f u v ≠ f u (v+1)
def flipPic (f : Picture) : Picture := fun u v => f v u
theorem proper_flip {w h : Nat} {f : Picture} (p : Proper w h f) :
    Proper h w (flipPic f) := ⟨fun u hu v hv => p.2 v hv u hu,fun u hu v hv => p.1 v hv u hu⟩

def build (b l : Nat) (B H V : Patches) (x y : Nat) : Fin 3 :=
  let i := x/(b+l)
  let u := x%(b+l)
  let j := y/(b+l)
  let v := y%(b+l)
  if band b l x then
    if band b l y then B i j u v else V i j u (v-b)
  else if band b l y then H i j (u-b) v else 0

theorem build_box {s b l : Nat} (hl : 0 < l) (B H V : Patches)
    {i j u v : Nat} (_ : i ≤ s) (_ : j ≤ s) (hu : u ≤ b) (hv : v ≤ b) :
    build b l B H V (bp b l i u) (bp b l j v) = B i j u v := by
  simp only [build, if_pos (bp_band hl hu), if_pos (bp_band hl hv), bp_div hl hu,
    bp_div hl hv, bp_mod hl hu, bp_mod hl hv]

def HSeam (s b l : Nat) (B H : Patches) := ∀ i < s, ∀ j ≤ s, ∀ v ≤ b,
  H i j 0 v=B i j b v ∧ H i j l v=B (i+1) j 0 v
def VSeam (s b l : Nat) (B V : Patches) := ∀ i ≤ s, ∀ j < s, ∀ u ≤ b,
  V i j u 0=B i j u b ∧ V i j u l=B i (j+1) u 0

theorem build_h {s b l : Nat} (hl : 0 < l) (B H V : Patches) (seam : HSeam s b l B H)
    {i j w v : Nat} (hi : i < s) (hj : j ≤ s) (hw : w ≤ l) (hv : v ≤ b) :
    build b l B H V (gp b l i w) (bp b l j v) = H i j w v := by
  by_cases z : w=0
  · subst w; rw [gp_zero, build_box (s:=s) hl _ _ _ (by omega) hj (le_refl b) hv]
    exact (seam i hi j hj v hv).1.symm
  by_cases e : w=l
  · subst w; rw [gp_end, build_box (s:=s) hl _ _ _ (by omega) hj (by omega) hv]
    exact (seam i hi j hj v hv).2.symm
  have we : w < l := by omega
  simp only [build, if_neg (gp_interior (by omega) we), if_pos (bp_band hl hv),
    gp_div we,gp_mod we,bp_div hl hv,bp_mod hl hv,Nat.add_sub_cancel_left]

theorem build_v {s b l : Nat} (hl : 0 < l) (B H V : Patches) (seam : VSeam s b l B V)
    {i j u w : Nat} (hi : i ≤ s) (hj : j < s) (hu : u ≤ b) (hw : w ≤ l) :
    build b l B H V (bp b l i u) (gp b l j w) = V i j u w := by
  by_cases z : w=0
  · subst w; rw [gp_zero, build_box (s:=s) hl _ _ _ hi (by omega) hu (le_refl b)]
    exact (seam i hi j hj u hu).1.symm
  by_cases e : w=l
  · subst w; rw [gp_end, build_box (s:=s) hl _ _ _ hi (by omega) hu (by omega)]
    exact (seam i hi j hj u hu).2.symm
  have we : w < l := by omega
  simp only [build, if_pos (bp_band hl hu), if_neg (gp_interior (by omega) we),
    gp_div we,gp_mod we,bp_div hl hu,bp_mod hl hu,Nat.add_sub_cancel_left]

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
    (m' : mesh b l (x+1) y) : f x y ≠ f (x+1) y := by
  have pos : 0 < l := by omega
  rcases axis_point pos hy with ⟨j,hj,v,hv,rfl⟩|⟨j,hj,w,hw,he,rfl⟩
  · rcases axis_edge pos hx with ⟨i,hi,u,hu,rfl⟩|⟨i,hi,a,ha,rfl⟩
    · change f (bp b l i u) _ ≠ f (bp b l i (u+1)) _
      rw [box i hi j hj u (by omega) v hv,box i hi j hj (u+1) (by omega) v hv]
      exact (bproper i hi j hj).1 u hu v hv
    · change f (gp b l i a) _ ≠ f (gp b l i (a+1)) _
      rw [hstrip i hi j hj a (by omega) v hv,hstrip i hi j hj (a+1) (by omega) v hv]
      exact (hproper i hi j hj).1 a ha v hv
  · have no := gp_interior (i:=j) (b:=b) hw he
    have xb := m.resolve_right no
    have xb' := m'.resolve_right no
    rcases axis_edge pos hx with ⟨i,hi,u,hu,rfl⟩|⟨i,hi,u,hu,rfl⟩
    · change f (bp b l i u) _ ≠ f (bp b l i (u+1)) _
      rw [vstrip i hi j hj u (by omega) w (by omega),
        vstrip i hi j hj (u+1) (by omega) w (by omega)]
      exact (vproper i hi j hj).1 u hu w (by omega)
    · exact False.elim (cross_interior hl hu ⟨xb,xb'⟩)

theorem legal_of_patches {s b l : Nat} (hl : 2 ≤ l) {f : Picture} {B H V : Patches}
    (box : OnBox s b l f B) (hs : OnH s b l f H) (vs : OnV s b l f V)
    (pb : ∀ i ≤ s, ∀ j ≤ s, Proper b b (B i j))
    (ph : ∀ i < s, ∀ j ≤ s, Proper l b (H i j))
    (pv : ∀ i ≤ s, ∀ j < s, Proper b l (V i j)) : Legal s b l (mesh b l) f := by
  intro x hx y hy m
  refine ⟨fun e m' => horizontal hl box hs vs pb ph pv e hy m m', ?_⟩
  intro e m'
  let T (P : Patches) : Patches := fun i j => flipPic (P j i)
  apply horizontal (f:=flipPic f) (B:=T B) (H:=T V) (V:=T H) hl
    (fun i hi j hj u hu v hv => box j hj i hi v hv u hu)
    (fun i hi j hj w hw v hv => vs j hj i hi v hv w hw)
    (fun i hi j hj u hu w hw => hs j hj i hi w hw u hu)
    (fun i hi j hj => proper_flip (pb j hj i hi))
    (fun i hi j hj => proper_flip (pv j hj i hi))
    (fun i hi j hj => proper_flip (ph j hj i hi)) e hx m.symm m'.symm

end PEqualNP.Outside.L_lib_1918_aux

namespace PEqualNP.Outside.L_lib_1918_aux

def Agrees (s b l : Nat) (f B : Picture) := ∀ x ≤ endpt s b l, ∀ y ≤ endpt s b l,
    frame s b l x y → f x y = B x y
def outerIndex (s i : Nat) := i=0 ∨ i=s
abbrev interior (s i : Nat) := 0 < i ∧ i < s

def atBox (b l : Nat) (f : Picture) : Patches := fun i j u v => f (bp b l i u) (bp b l j v)
def atH (b l : Nat) (f : Picture) : Patches := fun i j w v => f (gp b l i w) (bp b l j v)
def atV (b l : Nat) (f : Picture) : Patches := fun i j u w => f (bp b l i u) (gp b l j w)
def LFace (s b l : Nat) (f : Picture) (j : Nat) : Word := fun v => f b (bp b l j v)
def RFace (s b l : Nat) (f : Picture) (j : Nat) : Word := fun v => f (s*(b+l)) (bp b l j v)

theorem rect_of_legal {s b l : Nat} {T : Nat → Nat → Prop} {f : Picture} (h : Legal s b l T f)
    (ox oy w d : Nat) (hx : ox+w ≤ endpt s b l) (hy : oy+d ≤ endpt s b l)
    (inc : ∀ u ≤ w, ∀ v ≤ d, T (ox+u) (oy+v)) :
    Proper w d (fun u v => f (ox+u) (oy+v)) := by
  constructor
  · intro u hu v hv
    exact (h _ (by omega) _ (by omega) (inc u (by omega) v hv)).1 (by omega) (inc (u+1) (by omega) v hv)
  · intro u hu v hv
    exact (h _ (by omega) _ (by omega) (inc u hu v (by omega))).2 (by omega) (inc u hu (v+1) (by omega))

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
theorem mesh_h {s b l : Nat} (hl : 0 < l) {f : Picture} (h : Legal s b l (mesh b l) f)
    {i j : Nat} (hi : i < s) (hj : j ≤ s) : Proper l b (atH b l f i j) := by
  apply rect_of_legal h _ _ _ _ (gp_le hi (le_refl l)) (bp_le hj (le_refl b))
  intro _ _ _ hv; exact Or.inr (bp_band hl hv)

theorem flip_legal {s b l : Nat} {T : Nat → Nat → Prop} {f : Picture}
    (h : Legal s b l T f) (sym : ∀ x y, T x y → T y x) : Legal s b l T (flipPic f) := by
  intro x hx y hy t
  have a := h y hy x hx (sym _ _ t)
  exact ⟨fun hx' u => a.2 hx' (sym _ _ u), fun hy' u => a.1 hy' (sym _ _ u)⟩
theorem flip_agrees {s b l : Nat} {f B : Picture} (a : Agrees s b l f B) :
    Agrees s b l (flipPic f) (flipPic B) := fun x hx y hy t => a y hy x hx t.symm

theorem boundary_good {s b l : Nat} (hl : 0 < l) {f : Picture}
    (h : Legal s b l (frame s b l) f) {j : Nat} (hj : j ≤ s) :
    Good b (LFace s b l f j) ∧ Good b (RFace s b l f j) := by
  have left := frame_box hl h (i:=0) (Nat.zero_le s) hj (Or.inl (Or.inl rfl))
  have right := frame_box hl h (i:=s) (le_refl s) hj (Or.inl (Or.inr rfl))
  constructor
  · simpa [Good,LFace,atBox,bp] using left.2 b (le_refl b)
  · simpa [Good,RFace,atBox,bp] using right.2 0 (Nat.zero_le b)

theorem agrees_of_patches {s b l : Nat} (hl : 0 < l) {f B : Picture}
    (boxes : ∀ i ≤ s, ∀ j ≤ s, outerIndex s i ∨ outerIndex s j → ∀ u ≤ b, ∀ v ≤ b,
      atBox b l f i j u v = atBox b l B i j u v)
    (horiz : ∀ i < s, ∀ j ≤ s, outerIndex s j → ∀ w ≤ l, ∀ v ≤ b,
      atH b l f i j w v = atH b l B i j w v)
    (vert : ∀ i ≤ s, ∀ j < s, outerIndex s i → ∀ u ≤ b, ∀ w ≤ l,
      atV b l f i j u w = atV b l B i j u w) : Agrees s b l f B := by
  intro x hx y hy h
  rcases axis_point hl hx with ⟨i,hi,u,hu,rfl⟩|⟨i,hi,u,hu,eu,rfl⟩ <;>
    rcases axis_point hl hy with ⟨j,hj,v,hv,rfl⟩|⟨j,hj,v,hv,ev,rfl⟩
  · exact boxes i hi j hj (h.imp ((bp_border hl hi hu).mp) ((bp_border hl hj hv).mp)) u hu v hv
  · exact vert i hi j hj ((bp_border hl hi hu).mp (h.resolve_right (gp_not_border hj hv ev))) u hu v (by omega)
  · exact horiz i hi j hj ((bp_border hl hj hv).mp (h.resolve_left (gp_not_border hi hu eu))) u (by omega) v hv
  · exact False.elim (h.elim (gp_not_border hi hu eu) (gp_not_border hj hv ev))

theorem outside_iff {s i : Nat} (hi : i ≤ s) : ¬outerIndex s i ↔ interior s i := by
  unfold outerIndex interior; omega

end PEqualNP.Outside.L_lib_1918_aux

namespace PEqualNP.Outside.L_lib_1918_aux

def Chain (s b l : Nat) (A B : Word) (W : Nat → Word) :=
  W 0=A ∧ W s=B ∧ (∀ i ≤ s, Good b (W i)) ∧
  ∀ i < s, Fits b ((l:Int)-2) (height (W i)) (height (W (i+1)))

theorem make_chain {s b l : Nat} (hs : 0 < s) (hl : 2 ≤ l) {A B : Word}
    (a : Good b A) (z : Good b B)
    (h : Fits b ((s:Int)*((l:Int)-2)) (height A) (height B)) :
    ∃ W, Chain s b l A B W := by
  obtain ⟨P,first,⟨c,last⟩,walk,steps⟩ := interpolate (by omega : (0:Int) ≤ l-2)
    (height_walk A b) (height_walk B b) h
  let W (i : Nat) : Word := if i=0 then A else if i=s then B else fromWalk (P i)
  have left : W 0=A := by simp [W]
  have right : W s=B := by simp [W,Nat.ne_of_gt hs]
  have normalized (i j : Nat) (hj : j ≤ b) : height (W i) j = P i j-P i 0 := by
    by_cases e : i=0
    · subst i; rw [left, first]; simp
    by_cases f : i=s
    · subst i; rw [right,last j hj,last 0 (by omega),height_zero]; ring
    · simp only [W,if_neg e,if_neg f]; exact (fromWalk_spec (walk i)).2 j hj
  refine ⟨W,left,right,?_,?_⟩
  · intro i _
    by_cases e : i=0
    · simpa only [e,left] using a
    by_cases f : i=s
    · simpa only [f,right] using z
    simp only [W,if_neg e,if_neg f]; exact (fromWalk_spec (walk i)).1
  · intro i hi u hu v hv
    rw [normalized (i+1) u hu, normalized (i+1) v hv, normalized i u hu, normalized i v hv]
    have hit := steps i hi u hu v hv
    omega

theorem relative_height {b : Nat} {A P : Word} {k : Fin 3}
    (eq : ∀ j ≤ b, A j = P j+k) {j : Nat} (hj : j ≤ b) :
    height A j = height P j := by
  exact (height_congr A (fun v => P v+k) (fun v hv => eq v (by omega))).trans (height_shift P k j)

end PEqualNP.Outside.L_lib_1918_aux

namespace PEqualNP.Outside.L_lib_1918_aux

abbrev Words := Nat → Nat → Word
def transW (T : Words) : Words := fun i j => T j i
def transP (T : Patches) : Patches := fun i j => flipPic (T j i)
def Faces (s b l : Nat) (B : Picture) (r : Nat) := ∀ j : Nat, 0 < j → j < s →
  Fits b r (height (LFace s b l B j)) (height (RFace s b l B j)) ∧
  Fits b r (height (LFace s b l (flipPic B) j)) (height (RFace s b l (flipPic B) j))
def Plan (s b l : Nat) (B : Picture) (Y : Words) := ∀ j, interior s j →
  Chain s b l (LFace s b l B j) (RFace s b l B j) (fun i => Y i j)
noncomputable def makeBox (s b l : Nat) (B : Picture) (X Y : Words) (z : Picture) : Patches := by
  classical
  exact fun i j u v => if outerIndex s i ∨ outerIndex s j then atBox b l B i j u v
    else X i j u + Y i j v + z i j

theorem plans {s b l : Nat} (hs : 0 < s) (hl : 2 ≤ l) {B : Picture}
    (leg : Legal s b l (frame s b l) B) (fits : Faces s b l B (s*(l-2))) :
    (∃ Y, Plan s b l B Y) ∧ (∃ XT, Plan s b l (flipPic B) XT) := by
  classical
  have buildPlan (A : Picture) (ok : Legal s b l (frame s b l) A)
      (fit : ∀ j, interior s j → Fits b ((s*(l-2):Nat):Int)
        (height (LFace s b l A j)) (height (RFace s b l A j))) : ∃ Y, Plan s b l A Y := by
    have one (j : Nat) (hj : interior s j) : ∃ W,
        Chain s b l (LFace s b l A j) (RFace s b l A j) W := by
      obtain ⟨a,b'⟩ := boundary_good (by omega) ok (le_of_lt hj.2)
      apply make_chain hs hl a b'
      simpa only [Nat.cast_mul,Nat.cast_sub hl,Nat.cast_ofNat] using fit j hj
    let Y : Words := fun i j => if h : interior s j then (one j h).choose i else fun _ => 0
    refine ⟨Y, fun j hj => ?_⟩
    have e : (fun i => Y i j) = (one j hj).choose := by
      funext i; exact dif_pos hj
    rw [e]; exact (one j hj).choose_spec
  exact ⟨buildPlan B leg (fun j hj => (fits j hj.1 hj.2).1),
    buildPlan (flipPic B) (flip_legal leg (fun _ _ e => e.symm)) (fun j hj => (fits j hj.1 hj.2).2)⟩

theorem boxes_proper {s b l : Nat} (hl : 0 < l) {B : Picture} {X Y : Words} (z : Picture)
    (leg : Legal s b l (frame s b l) B) (px : Plan s b l (flipPic B) (transW X))
    (py : Plan s b l B Y) {i j : Nat} (hi : i ≤ s) (hj : j ≤ s) :
    Proper b b (makeBox s b l B X Y z i j) := by
  classical
  by_cases bd : outerIndex s i ∨ outerIndex s j
  · have eq : makeBox s b l B X Y z i j = atBox b l B i j := by
      funext u v; simp [makeBox,bd]
    rw [eq]; exact frame_box hl leg hi hj bd
  have xi := (px i ((outside_iff hi).mp (fun h => bd (Or.inl h)))).2.2.1 j hj
  have yj := (py j ((outside_iff hj).mp (fun h => bd (Or.inr h)))).2.2.1 i hi
  constructor
  · intro u hu v hv e
    apply xi u hu
    simpa [makeBox,bd,transW] using e
  · intro u hu v hv e
    apply yj v hv
    simpa [makeBox,bd] using e

theorem face_profile {s b l : Nat} {B : Picture} {X Y : Words} {z : Picture}
    (py : Plan s b l B Y) {i j u : Nat} (hi : i ≤ s) (hj : interior s j)
    (beg : i=0 → u=b) (last : i=s → u=0) (v : Nat) :
    height (makeBox s b l B X Y z i j u) v = height (Y i j) v := by
  classical
  have nj : ¬outerIndex s j := (outside_iff (le_of_lt hj.2)).mpr hj
  by_cases e : i=0
  · subst i; have ub := beg rfl; subst u
    have eq : makeBox s b l B X Y z 0 j b = LFace s b l B j := by
      funext k; simp [makeBox,outerIndex,atBox,bp,LFace]
    exact congrArg (fun W => height W v) (eq.trans (py j hj).1.symm)
  by_cases a : i=s
  · subst i; have ub := last rfl; subst u
    have eq : makeBox s b l B X Y z s j 0 = RFace s b l B j := by
      funext k; simp [makeBox,outerIndex,atBox,bp,RFace]
    exact congrArg (fun W => height W v) (eq.trans (py j hj).2.1.symm)
  · have ni : ¬outerIndex s i := fun t => t.elim e a
    have eq : makeBox s b l B X Y z i j u = (fun k => Y i j k + (X i j u + z i j)) := by
      funext k; simp [makeBox,ni,nj,add_comm,add_left_comm,add_assoc]
    rw [eq,height_shift]

theorem horizontal_patches {s b l : Nat} (hl : 2 ≤ l) {B : Picture} {X Y : Words} {z : Picture}
    (leg : Legal s b l (frame s b l) B) (py : Plan s b l B Y)
    (pb : ∀ i ≤ s, ∀ j ≤ s, Proper b b (makeBox s b l B X Y z i j)) :
    ∃ H : Patches, (∀ i < s, ∀ j ≤ s, Proper l b (H i j)) ∧
      HSeam s b l (makeBox s b l B X Y z) H ∧
      ∀ i < s, ∀ j ≤ s, outerIndex s j → H i j = atH b l B i j := by
  classical
  let bx := makeBox s b l B X Y z
  have one (i j : Nat) (hi : i < s) (hj : j ≤ s) : ∃ f : Picture,
      Proper l b f ∧ (∀ v ≤ b, f 0 v = bx i j b v ∧ f l v = bx (i+1) j 0 v) ∧
      (outerIndex s j → f=atH b l B i j) := by
    by_cases bd : outerIndex s j
    · refine ⟨atH b l B i j,frame_h (by omega) leg hi hj bd,?_,fun _ => rfl⟩
      intro v hv; simp [bx,makeBox,bd,atH,atBox,gp_zero,gp_end]
    · have ins := (outside_iff hj).mp bd
      have ha : Good b (bx i j b) := (pb i (by omega) j hj).2 b (le_refl b)
      have hb : Good b (bx (i+1) j 0) := (pb (i+1) (by omega) j hj).2 0 (Nat.zero_le b)
      have fit := (py j ins).2.2.2 i hi
      have f2 : Fits b ((l:Int)-2) (height (bx i j b)) (height (bx (i+1) j 0)) := by
        intro u hu v hv
        dsimp only [bx]
        have leq := face_profile (X:=X) (z:=z) py (i:=i) (u:=b) (by omega) ins (fun _ => rfl) (by omega)
        have req := face_profile (X:=X) (z:=z) py (i:=i+1) (u:=0) (by omega) ins (by omega) (fun _ => rfl)
        rw [leq u, leq v, req u, req v]
        exact fit u hu v hv
      obtain ⟨f, ends, h, v⟩ := fits_strip ha hb f2
      exact ⟨f,⟨h,v⟩,ends,fun h => (bd h).elim⟩
  let H : Patches := fun i j => if ok : i < s ∧ j ≤ s then (one i j ok.1 ok.2).choose else fun _ _ => 0
  have spec (i j : Nat) (hi : i < s) (hj : j ≤ s) := (one i j hi hj).choose_spec
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i hi j hj; simpa [H,hi,hj] using (spec i j hi hj).1
  · intro i hi j hj v hv; simpa [H,hi,hj,bx] using (spec i j hi hj).2.1 v hv
  · intro i hi j hj bd; simpa [H,hi,hj] using (spec i j hi hj).2.2 bd

end PEqualNP.Outside.L_lib_1918_aux

namespace PEqualNP.Outside.L_lib_1918_aux

def Independent (s b l : Nat) (B : Picture) := ∃ X Y : Words, ∀ z : Picture, ∃ f : Picture,
  Legal s b l (mesh b l) f ∧ Agrees s b l f B ∧
  ∀ i : Nat, 0 < i → i < s → ∀ j : Nat, 0 < j → j < s → ∀ u ≤ b, ∀ v ≤ b,
    f (bp b l i u) (bp b l j v) = X i j u + Y i j v + z i j

theorem trans_boxes (s b l : Nat) (B : Picture) (X Y : Words) (z : Picture) :
    transP (makeBox s b l B X Y z) =
      makeBox s b l (flipPic B) (transW Y) (transW X) (flipPic z) := by
  funext i j u v
  by_cases h : outerIndex s i ∨ outerIndex s j
  · simp [transP, flipPic, makeBox, h, h.symm, atBox]
  · have h' : ¬(outerIndex s j ∨ outerIndex s i) := fun hi => h hi.symm
    simp [transP,flipPic,transW,makeBox,h,h',add_comm]

theorem suff {s b l : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l) {B : Picture}
    (leg : Legal s b l (frame s b l) B) (fits : Faces s b l B (s*(l-2))) :
    Independent s b l B := by
  classical
  obtain ⟨⟨Y,py⟩,⟨XT,pt⟩⟩ := plans (by omega) hl leg fits
  let X := transW XT
  have px : Plan s b l (flipPic B) (transW X) := pt
  refine ⟨X,Y,?_⟩
  intro z
  let bx := makeBox s b l B X Y z
  have pb : ∀ i ≤ s, ∀ j ≤ s, Proper b b (bx i j) :=
    fun _ hi _ hj => boxes_proper (by omega) z leg px py hi hj
  obtain ⟨H,ph,sh,oh⟩ := horizontal_patches hl leg py pb
  let bxt := makeBox s b l (flipPic B) (transW Y) (transW X) (flipPic z)
  have eq : transP bx = bxt := trans_boxes .. 
  have pbt : ∀ i ≤ s, ∀ j ≤ s, Proper b b (bxt i j) := by
    intro i hi j hj; rw [←eq]; exact proper_flip (pb j hj i hi)
  obtain ⟨T,pT,sT,oT⟩ := horizontal_patches hl (flip_legal leg (fun _ _ e => e.symm)) px pbt
  let V := transP T
  have pv : ∀ i ≤ s, ∀ j < s, Proper b l (V i j) := fun i hi j hj => proper_flip (pT j hj i hi)
  have sv : VSeam s b l bx V := by
    intro i hi j hj u hu
    have t : T j i 0 u = bxt j i b u ∧ T j i l u = bxt (j+1) i 0 u := sT j hj i hi u hu
    rw [←eq] at t; exact t
  let f := build b l bx H V
  have eb : OnBox s b l f bx := fun _ hi _ hj _ hu _ hv => build_box (by omega) _ _ _ hi hj hu hv
  have eh : OnH s b l f H := fun _ hi _ hj _ hw _ hv => build_h (by omega) _ _ _ sh hi hj hw hv
  have ev : OnV s b l f V := fun _ hi _ hj _ hu _ hw => build_v (by omega) _ _ _ sv hi hj hu hw
  refine ⟨f,legal_of_patches hl eb eh ev pb ph pv,?_,?_⟩
  · apply agrees_of_patches (by omega)
    · intro i hi j hj bd u hu v hv
      change f _ _ = _
      rw [eb i hi j hj u hu v hv]; simp [bx,makeBox,bd]
    · intro i hi j hj bd w hw v hv
      change f _ _ = _
      rw [eh i hi j hj w hw v hv,oh i hi j hj bd]
    · intro i hi j hj bd u hu w hw
      change f _ _ = _
      rw [ev i hi j hj u hu w hw]
      change T j i w u = _
      rw [oT j hj i hi bd]; rfl
  · intro i ip ie j jp je u hu v hv
    have ni := (outside_iff (le_of_lt ie)).mpr ⟨ip,ie⟩
    have nj := (outside_iff (le_of_lt je)).mpr ⟨jp,je⟩
    rw [eb i (le_of_lt ie) j (le_of_lt je) u hu v hv]
    simp [bx,makeBox,ni,nj]

end PEqualNP.Outside.L_lib_1918_aux

namespace PEqualNP.Outside.L_lib_1918_aux

noncomputable def phase (s : Nat) (z : Picture) (i j : Nat) : Fin 3 := by
  classical exact if outerIndex s i then 0 else z i j

def rowWord (s b l : Nat) (B : Picture) (Y : Words) (j i : Nat) : Word :=
  if i=0 then LFace s b l B j else if i=s then RFace s b l B j else Y i j

def baseFace (s b l : Nat) (B : Picture) (X Y : Words) (j i u : Nat) : Word :=
  if i=0 then LFace s b l B j else if i=s then RFace s b l B j else fun v => X i j u+Y i j v

theorem residue_right (a d q : Fin 3) (l : Nat) :
    ∃ c : Fin 3, (((d+c).val:Int)-a.val+l)%3=(2*(q.val:Int))%3 := by
  let t := color (2*(q.val:Int) + a.val - l)
  refine ⟨t-d, ?_⟩; rw [add_sub_cancel]
  have h := color_val (2*(q.val:Int) + a.val - l)
  change (t.val - (a.val:Int) + l)%3 = _; dsimp [t]; omega
theorem residue_left (a d q : Fin 3) (l : Nat) :
    ∃ c : Fin 3, (((d.val:Int)-(a+c).val+l)%3)=(2*(q.val:Int))%3 := by
  let t := color ((d.val:Int) + l - 2*(q.val:Int))
  refine ⟨t-a, ?_⟩; rw [add_sub_cancel]
  have h := color_val ((d.val:Int) + l - 2*(q.val:Int))
  change ((d.val:Int) - t.val + l)%3 = _; dsimp [t]; omega

theorem phase_pair {s i : Nat} (hs : 2 ≤ s) (hi : i < s) (j : Nat) (a d q : Fin 3) (l : Nat) :
    ∃ z : Picture, (((d+phase s z (i+1) j).val:Int) - (a+phase s z i j).val+l)%3 =
      (2*(q.val:Int))%3 := by
  classical
  by_cases e : i+1=s
  · obtain ⟨c,hc⟩ := residue_left a d q l
    have ni : ¬outerIndex s i := by unfold outerIndex; omega
    have nr : outerIndex s (i+1) := Or.inr e
    refine ⟨fun _ _ => c, ?_⟩
    simpa [phase,ni,nr] using hc
  · obtain ⟨c,hc⟩ := residue_right a d q l
    have ni : ¬outerIndex s (i+1) := by unfold outerIndex; omega
    let z : Picture := fun k _ => if k=i+1 then c else 0
    have left : phase s z i j=0 := by
      by_cases f : outerIndex s i <;> simp [phase,f,z]
    refine ⟨z, ?_⟩
    rw [left,add_zero]; simpa [phase,ni,z] using hc

theorem projected_height (s b l : Nat) (B : Picture) (X Y : Words) (z : Picture)
    (j i u k : Nat) :
    height (fun v => baseFace s b l B X Y j i u v + phase s z i j) k =
      height (rowWord s b l B Y j i) k := by
  classical
  rw [height_shift]
  by_cases e : i=0
  · simp [baseFace,rowWord,e]
  by_cases f : i=s
  · simp [baseFace,rowWord,e,f]
  · simp only [baseFace,rowWord,e,f,if_false]
    have eq : (fun v => X i j u + Y i j v) = (fun v => Y i j v+X i j u) := by
      funext v; exact add_comm _ _
    rw [eq,height_shift]

theorem location {s b l : Nat} {B f z : Picture} {X Y : Words}
    (agree : Agrees s b l f B)
    (box : ∀ i : Nat, 0 < i → i < s → ∀ j : Nat, 0 < j → j < s → ∀ u ≤ b, ∀ v ≤ b,
      f (bp b l i u) (bp b l j v)=X i j u + Y i j v + z i j)
    {j i u v : Nat} (hj : interior s j) (hi : i ≤ s) (hu : u ≤ b) (hv : v ≤ b)
    (beg : i=0 → u=b) (last : i=s → u=0) :
    f (bp b l i u) (bp b l j v) = baseFace s b l B X Y j i u v + phase s z i j := by
  classical
  by_cases e : i=0
  · subst i; have eq := beg rfl; subst u
    have a := agree _ (bp_le (Nat.zero_le s) (le_refl b)) _ (bp_le (le_of_lt hj.2) hv)
      (Or.inl (Or.inl (by simp [bp])))
    simpa [phase,outerIndex,baseFace,bp,LFace] using a
  by_cases a : i=s
  · subst i; have eq := last rfl; subst u
    have aa := agree _ (bp_le (le_refl s) (Nat.zero_le b)) _ (bp_le (le_of_lt hj.2) hv)
      (Or.inl (Or.inr (by simp [bp])))
    simpa [phase,outerIndex,baseFace,bp,RFace,e] using aa
  · have no : ¬outerIndex s i := fun h => h.elim e a
    simpa [baseFace,e,a,phase,no] using box i (by omega) (by omega) j hj.1 hj.2 u hu v hv

theorem one_necessary {s b l : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l) {B : Picture}
    (indep : Independent s b l B) {j : Nat} (hj : interior s j) :
    Fits b ((s*(l-2):Nat):Int) (height (LFace s b l B j)) (height (RFace s b l B j)) := by
  classical
  obtain ⟨X,Y,realize⟩ := indep
  let W := rowWord s b l B Y j
  have step (i : Nat) (hi : i < s) : Fits b ((l:Int)-2) (height (W i)) (height (W (i+1))) := by
    apply fits_of_offsets
    intro q
    let A := baseFace s b l B X Y j i b
    let D := baseFace s b l B X Y j (i+1) 0
    obtain ⟨z, mod⟩ := phase_pair hs hi j (A 0) (D 0) q l
    obtain ⟨f,leg,agree,box⟩ := realize z
    let a : Word := fun v => A v + phase s z i j
    let d : Word := fun v => D v + phase s z (i+1) j
    refine ⟨a,d,?_,fun k _ => projected_height ..,fun k _ => projected_height ..,mod⟩
    have pr := mesh_h (by omega) leg hi (le_of_lt hj.2)
    refine ⟨atH b l f i j, ?_, pr.1,pr.2⟩
    intro v hv
    change f (gp b l i 0) (bp b l j v)=_ ∧ f (gp b l i l) (bp b l j v)=_
    rw [gp_zero,gp_end]
    exact ⟨location agree box hj (by omega) (le_refl b) hv (fun _ => rfl) (by omega),
      location agree box hj (by omega) (Nat.zero_le b) hv (by omega) (fun _ => rfl)⟩
  have chain := fits_chain (fun k => height (W k)) step
  have s0 : s ≠ 0 := by omega
  simpa [W,rowWord,s0,Nat.cast_sub hl] using chain

theorem flip_indep {s b l : Nat} {B : Picture} (h : Independent s b l B) :
    Independent s b l (flipPic B) := by
  obtain ⟨X,Y,ext⟩ := h
  refine ⟨transW Y,transW X,?_⟩
  intro z
  obtain ⟨f,leg,a,box⟩ := ext (flipPic z)
  refine ⟨flipPic f,flip_legal leg (fun _ _ t => t.symm),flip_agrees a,?_⟩
  intro i ia ib j ja jb u hu v hv
  simpa only [transW, flipPic, add_comm (X j i v)] using box j ja jb i ia ib v hv u hu

theorem necessary {s b l : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l) {B : Picture}
    (h : Independent s b l B) : Faces s b l B (s*(l-2)) :=
  fun _ jp js => ⟨one_necessary hs hl h ⟨jp,js⟩,one_necessary hs hl (flip_indep h) ⟨jp,js⟩⟩

end PEqualNP.Outside.L_lib_1918_aux

namespace PEqualNP.Outside.L_lib_1918_aux

def side (i u y : Nat) : Fin 3 := color ((u:Int) + if i=0 then (y:Int) else -(y:Int))
theorem side_x (i u y : Nat) : side i u y ≠ side i (u+1) y := by
  apply (paint_step _ _ ?_).1; left; push_cast; omega
theorem side_y (i u y : Nat) : side i u y ≠ side i u (y+1) := by
  apply (paint_step _ _ ?_).1; push_cast; split <;> omega

theorem wide_frame {s b l : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l) :
    ∃ B : Picture, Legal s b l (frame s b l) B ∧
      ∀ v ≤ b, LFace s b l B 1 v = color (((b:Int)+(b+l:Nat))+v) ∧
        RFace s b l B 1 v = color (-((b+l:Nat):Int)-v) := by
  classical
  let w := s*(b+l)-b
  have span2 : 2*(b+l) ≤ s*(b+l) := Nat.mul_le_mul_right _ hs
  have span : b+w = s*(b+l) := by dsimp [w]; omega
  have room : b+2 ≤ w := by dsimp [w]; omega
  have wh : 2 ≤ w := by omega
  have sameEnd : endpt 1 b w = endpt s b l := by simp only [endpt,one_mul,span]
  let corners : Patches := fun i j u v => side i u (bp b w j v)
  let vertical : Patches := fun i j u t => side i u (gp b w j t)
  have cb (i j : Nat) : Proper b b (corners i j) :=
    ⟨fun u _ v _ => side_x i u _,fun u _ v _ => side_y i u _⟩
  have cv (i j : Nat) : Proper b w (vertical i j) :=
    ⟨fun u _ v _ => side_x i u _,fun u _ v _ => side_y i u _⟩
  have sv : VSeam 1 b w corners vertical := by
    intro i hi j hj u hu
    simp only [corners,vertical,gp_zero,gp_end,and_self]
  have fill (i j : Nat) : Strip b w (corners i j b) (corners (i+1) j 0) := by
    apply fits_strip ((cb i j).2 b (le_refl b)) ((cb (i+1) j).2 0 (by omega))
    intro v hv u hu
    have bd := fits_any (corners i j b) (corners (i+1) j 0) b v hv u hu
    omega
  let H : Patches := fun i j => (fill i j).choose
  have seam : HSeam 1 b w corners H := fun i _ j _ v hv => (fill i j).choose_spec.1 v hv
  let B := build b w corners H vertical
  have ebox : OnBox 1 b w B corners := fun _ hi _ hj _ hu _ hv => build_box (by omega) _ _ _ hi hj hu hv
  have eh : OnH 1 b w B H := fun _ hi _ hj _ hw _ hv => build_h (by omega) _ _ _ seam hi hj hw hv
  have ev : OnV 1 b w B vertical := fun _ hi _ hj _ hu _ hw => build_v (by omega) _ _ _ sv hi hj hu hw
  have legal := legal_of_patches wh ebox eh ev (fun i _ j _ => cb i j)
    (fun i _ j _ => (fill i j).choose_spec.2) (fun i _ j _ => cv i j)
  have inBand (x : Nat) (hx : x ≤ endpt s b l) (bd : border s b l x) : band b w x := by
    rcases bd with a|a
    · simpa [bp] using (bp_band (b:=b) (l:=w) (i:=0) (by omega) a)
    · have eq : x=bp b w 1 (x-s*(b+l)) := by simp [bp,span]; omega
      have ub : x-s*(b+l) ≤ b := by dsimp [endpt] at hx; omega
      rw [eq]; exact bp_band (by omega) ub
  have sub (x y : Nat) (hx : x ≤ endpt s b l) (hy : y ≤ endpt s b l)
      (fr : frame s b l x y) : mesh b w x y := fr.imp (inBand x hx) (inBand y hy)
  have borderLegal : Legal s b l (frame s b l) B := by
    intro x hx y hy t
    have base := legal x (sameEnd.ge.trans' hx) y (sameEnd.ge.trans' hy) (sub _ _ hx hy t)
    exact ⟨fun lt t' => base.1 (by omega) (sub _ _ (by omega) hy t'),
      fun lt t' => base.2 (by omega) (sub _ _ hx (by omega) t')⟩
  have read (i u y : Nat) (hi : i ≤ 1) (hu : u ≤ b) (hy : y ≤ endpt 1 b w) :
      B (bp b w i u) y = side i u y := by
    rcases axis_point (by omega : 0<w) hy with ⟨j,hj,v,hv,rfl⟩|⟨j,hj,v,hv,ve,rfl⟩
    · exact ebox i hi j hj u hu v hv
    · exact ev i hi j hj u hu v (by omega)
  refine ⟨B,borderLegal,?_⟩
  intro v hv
  have y : bp b l 1 v ≤ endpt 1 b w := by rw [sameEnd]; exact bp_le (by omega) hv
  have left := read 0 b _ (by decide) (le_refl b) y
  have right := read 1 0 _ (by decide) (Nat.zero_le b) y
  constructor
  · simpa [LFace,bp,side,add_assoc] using left
  · simpa [RFace,bp,side,span,neg_add_rev,sub_eq_add_neg,add_comm,add_assoc] using right

theorem slope_up (a : Int) (i : Nat) : height (fun v : Nat => color (a+v)) i = i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [height_succ,ih]
    have e : a+(i+1:Nat)=a+i+1 := by push_cast; omega
    have h := (paint_step _ _ (Or.inl e)).2
    rw [if_pos e] at h
    push_cast at h ⊢; omega
theorem slope_down (a : Int) (i : Nat) : height (fun v : Nat => color (a-v)) i = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [height_succ,ih]
    have e : a-(i+1:Nat)=a-i-1 := by push_cast; omega
    have n : a-(i+1:Nat) ≠ a-i+1 := by omega
    have h := (paint_step _ _ (Or.inr e)).2
    rw [if_neg n] at h
    omega

theorem threshold {s b l : Nat} (hs : 2 ≤ s) (hl : 2 ≤ l) :
    (∀ B : Picture, Legal s b l (frame s b l) B → Independent s b l B) ↔ b ≤ s*(l-2) := by
  constructor
  · intro all
    obtain ⟨B,leg,forced⟩ := wide_frame hs hl (b:=b)
    have fits := (necessary hs hl (all B leg) 1 (by decide) (by omega)).1 0 (by omega) b (le_refl b)
    have a := height_congr _ _ (j:=b) fun k hk => (forced k hk).1
    have d := height_congr _ _ (j:=b) fun k hk => (forced k hk).2
    rw [slope_up] at a
    rw [slope_down] at d
    simp only [height_zero] at fits
    omega
  · intro small B leg
    apply suff hs hl leg
    intro j _ _
    constructor
    · intro u hu v hv
      exact (fits_any _ _ b u hu v hv).trans (by exact_mod_cast small)
    · intro u hu v hv
      exact (fits_any _ _ b u hu v hv).trans (by exact_mod_cast small)

end PEqualNP.Outside.L_lib_1918_aux

theorem PEqualNP.Outside.L_lib_1918 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let C := Nat → Nat → Fin 3
  let band := fun (x : Nat) => x % p ≤ b
  let border := fun (x : Nat) => x ≤ b ∨ s*p ≤ x
  let mesh := fun (x y : Nat) => band x ∨ band y
  let frame := fun (x y : Nat) => border x ∨ border y
  let legal := fun (T : Nat → Nat → Prop) (f : C) => ∀ x ≤ D, ∀ y ≤ D, T x y →
    (x < D → T (x+1) y → f x y ≠ f (x+1) y) ∧ (y < D → T x (y+1) → f x y ≠ f x (y+1))
  let agrees := fun (f B : C) => ∀ x ≤ D, ∀ y ≤ D, frame x y → f x y = B x y
  let W := Nat → Fin 3
  let rise := fun (A : W) (j : Nat) => ((Finset.range j).filter (fun i =>
    ((A i).val+1)%3 = (A (i+1)).val)).card
  let close := fun (A B : W) (r : Nat) => ∀ i ≤ b, ∀ j ≤ b,
    (rise B i : Int) - (rise A i : Int) - (rise B j : Int) + (rise A j : Int) ≤ (r : Int)
  let facesFit := fun (B : C) (r : Nat) => ∀ j : Nat, 0 < j → j < s →
    close (fun t => B b (j*p+t)) (fun t => B (s*p) (j*p+t)) r ∧
    close (fun t => B (j*p+t) b) (fun t => B (j*p+t) (s*p)) r
  let independent := fun (B : C) => ∃ X Y : Nat → Nat → W,
    ∀ z : C, ∃ f : C, legal mesh f ∧ agrees f B ∧
      ∀ i : Nat, 0 < i → i < s → ∀ j : Nat, 0 < j → j < s →
      ∀ u ≤ b, ∀ v ≤ b, f (i*p+u) (j*p+v) = X i j u + Y i j v + z i j
  (∀ B : C, legal frame B → (independent B ↔ facesFit B (s*(l-2)))) ∧
    ((∀ B : C, legal frame B → independent B) ↔ b ≤ s*(l-2))) := by
  change ∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
    (∀ B : PEqualNP.Outside.L_lib_1918_aux.Picture, PEqualNP.Outside.L_lib_1918_aux.Legal s b l (PEqualNP.Outside.L_lib_1918_aux.frame s b l) B →
      (PEqualNP.Outside.L_lib_1918_aux.Independent s b l B ↔ PEqualNP.Outside.L_lib_1918_aux.Faces s b l B (s*(l-2)))) ∧
    ((∀ B : PEqualNP.Outside.L_lib_1918_aux.Picture, PEqualNP.Outside.L_lib_1918_aux.Legal s b l (PEqualNP.Outside.L_lib_1918_aux.frame s b l) B →
      PEqualNP.Outside.L_lib_1918_aux.Independent s b l B) ↔ b ≤ s*(l-2))
  intro s b l hs _ hl
  exact ⟨fun _ leg => ⟨PEqualNP.Outside.L_lib_1918_aux.necessary hs hl,PEqualNP.Outside.L_lib_1918_aux.suff hs hl leg⟩,
    PEqualNP.Outside.L_lib_1918_aux.threshold hs hl⟩
