import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2749_aux

open Finset

abbrev C := ℕ → ℕ → Fin 3

def mesh (b l x y : ℕ) := x % (b+l) ≤ b ∨ y % (b+l) ≤ b

def legal (b l s : ℕ) (f : C) :=
  ∀ x ≤ s*(b+l)+b, ∀ y ≤ s*(b+l)+b, mesh b l x y →
    (x < s*(b+l)+b → mesh b l (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < s*(b+l)+b → mesh b l x (y+1) → f x y ≠ f x (y+1))

def rim (b l s : ℕ) (f : C) :=
  ∀ x ≤ s*(b+l)+b, ∀ y ≤ s*(b+l)+b,
    x=0 ∨ x=s*(b+l)+b ∨ y=0 ∨ y=s*(b+l)+b →
    (f x y).val = (x+y)%3

def step (a c : Fin 3) : ℤ := if (a.val+1)%3 = c.val then 1 else -1

def hx (l : ℕ) (f : C) (x y : ℕ) := ∑ i ∈ range l, step (f (x+i) y) (f (x+i+1) y)
def vy (l : ℕ) (f : C) (x y : ℕ) := ∑ i ∈ range l, step (f x (y+i)) (f x (y+i+1))
def around (l : ℕ) (f : C) (x y : ℕ) := hx l f x y + vy l f (x+l) y - hx l f x (y+l) - vy l f x y
def corner (b l i : ℕ) := i*(b+l)+b

def fits (b l s : ℕ) (w : Fin s × Fin s → ℤ) :=
  ∃ f : C, legal b l s f ∧ rim b l s f ∧
    ∀ i : Fin s × Fin s, around l f (corner b l i.1.val) (corner b l i.2.val) = 6*w i

def dist {s : ℕ} (a z : Fin s) := (z.val+s-a.val)%s
def rot {s : ℕ} (cut j : Fin s) := dist cut j

def answers (b l s : ℕ) (v : Bool × Fin s) (w : Fin s → ℤ) :=
  fits b l s (fun h => ∑ j : Fin s,
    let r := rot v.2 j
    let k := if v.1 then s-1-r else r
    if h.1.val = k ∧ h.2.val = s-1-k then w j else 0)

def hit (b l : ℕ) {s : ℕ} (cut : Fin s) (e : Fin s × Fin s) :=
  e.1 ≠ e.2 ∧ answers b l s (false,cut) (fun j => if j = e.1 then -1 else if j = e.2 then 1 else 0)

def bit (a c : Fin 3) : ℤ := if (a.val+1)%3 = c.val then 0 else 1
def hor (f : C) (x y : ℕ) := bit (f x y) (f (x+1) y)
def ver (f : C) (x y : ℕ) := bit (f x y) (f x (y+1))
def curl (f : C) (x y : ℕ) := hor f x y + ver f (x+1) y - hor f x (y+1) - ver f x y

theorem bitBounds (a c : Fin 3) : 0 ≤ bit a c ∧ bit a c ≤ 1 := by
  unfold bit
  split <;> omega

theorem bitMod {a c : Fin 3} (h : a ≠ c) :
    ((c.val : ℤ) - a.val - 1 - bit a c) % 3 = 0 := by
  have ha := a.isLt
  have hc := c.isLt
  have hn : a.val ≠ c.val := fun e => h (Fin.ext e)
  unfold bit
  split <;> omega

theorem stepBit (a c : Fin 3) : step a c = 1 - 2*bit a c := by
  simp only [step, bit]
  split <;> norm_num

theorem tel (v : ℕ → ℤ) (x n : ℕ) :
    ∑ i ∈ range n, (v (x+i+1) - v (x+i)) = v (x+n) - v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp only [← Nat.add_assoc]
    ring

def H (f : C) (n x y : ℕ) := ∑ i ∈ range n, hor f (x+i) y
def V (f : C) (n x y : ℕ) := ∑ i ∈ range n, ver f x (y+i)

theorem rectCurl (f : C) (x y m n : ℕ) :
    ∑ i ∈ range m, ∑ j ∈ range n, curl f (x+i) (y+j) =
      H f m x y + V f n (x+m) y - H f m x (y+n) - V f n x y := by
  calc
    _ = (∑ i ∈ range m, ∑ j ∈ range n, (ver f (x+i+1) (y+j) - ver f (x+i) (y+j))) -
        (∑ i ∈ range m, ∑ j ∈ range n, (hor f (x+i) (y+j+1) - hor f (x+i) (y+j))) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      unfold curl
      ring
    _ = _ := by
      have ev (j : ℕ) : (∑ i ∈ range m, (ver f (x+i+1) (y+j) - ver f (x+i) (y+j))) =
          ver f (x+m) (y+j) - ver f x (y+j) := tel (fun u => ver f u (y+j)) x m
      have eh (i : ℕ) : (∑ j ∈ range n, (hor f (x+i) (y+j+1) - hor f (x+i) (y+j))) =
          hor f (x+i) (y+n) - hor f (x+i) y := tel (hor f (x+i)) y n
      rw [sum_comm (s := range m) (t := range n),
        sum_congr rfl (fun j (_ : j ∈ range n) => ev j),
        sum_congr rfl (fun i (_ : i ∈ range m) => eh i),
        sum_sub_distrib, sum_sub_distrib]
      unfold H V
      ring

theorem hxBit (l : ℕ) (f : C) (x y : ℕ) : hx l f x y = l - 2*H f l x y := by
  simp [hx, H, hor, stepBit, sum_sub_distrib, mul_sum, Nat.add_assoc]

theorem vyBit (l : ℕ) (f : C) (x y : ℕ) : vy l f x y = l - 2*V f l x y := by
  simp [vy, V, ver, stepBit, sum_sub_distrib, mul_sum, Nat.add_assoc]

theorem aroundCurl (l : ℕ) (f : C) (x y : ℕ) :
    around l f x y = -2 * (∑ i ∈ range l, ∑ j ∈ range l, curl f (x+i) (y+j)) := by
  rw [rectCurl]
  simp only [around, hxBit, vyBit]
  ring

theorem curlZero {b l s x y : ℕ} {f : C} (ok : legal b l s f)
    (hx : x < s*(b+l)+b) (hy : y < s*(b+l)+b)
    (a : mesh b l x y) (r : mesh b l (x+1) y)
    (u : mesh b l x (y+1)) (v : mesh b l (x+1) (y+1)) : curl f x y = 0 := by
  have e₁ := bitMod ((ok x hx.le y hy.le a).1 hx r)
  have e₂ := bitMod ((ok (x+1) (by omega) y hy.le r).2 hy v)
  have e₃ := bitMod ((ok x hx.le (y+1) (by omega) u).1 hx v)
  have e₄ := bitMod ((ok x hx.le y hy.le a).2 hy u)
  have b₁ := bitBounds (f x y) (f (x+1) y)
  have b₂ := bitBounds (f (x+1) y) (f (x+1) (y+1))
  have b₃ := bitBounds (f x (y+1)) (f (x+1) (y+1))
  have b₄ := bitBounds (f x y) (f x (y+1))
  unfold curl hor ver
  omega

theorem periodMod (b l i u : ℕ) (hu : u < b+l) : (i*(b+l)+u)%(b+l) = u := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]

theorem stripX {b l s x y : ℕ} {f : C} (hl : 2 ≤ l) (ok : legal b l s f)
    (hx : x < s*(b+l)+b) (hy : y < s*(b+l)+b) (i u : ℕ)
    (eq : x = i*(b+l)+u) (hu : u < b) : curl f x y = 0 := by
  have h₀ : x%(b+l) ≤ b := by rw [eq, periodMod b l i u (by omega)]; omega
  have h₁ : (x+1)%(b+l) ≤ b := by
    rw [eq, Nat.add_assoc, periodMod b l i (u+1) (by omega)]
    omega
  exact curlZero ok hx hy (.inl h₀) (.inl h₁) (.inl h₀) (.inl h₁)

theorem stripY {b l s x y : ℕ} {f : C} (hl : 2 ≤ l) (ok : legal b l s f)
    (hx : x < s*(b+l)+b) (hy : y < s*(b+l)+b) (i u : ℕ)
    (eq : y = i*(b+l)+u) (hu : u < b) : curl f x y = 0 := by
  have h₀ : y%(b+l) ≤ b := by rw [eq, periodMod b l i u (by omega)]; omega
  have h₁ : (y+1)%(b+l) ≤ b := by
    rw [eq, Nat.add_assoc, periodMod b l i (u+1) (by omega)]
    omega
  exact curlZero ok hx hy (.inr h₀) (.inr h₀) (.inr h₁) (.inr h₁)

theorem periodBound {b l m i u : ℕ} (hi : i < m) (hu : u < b+l) :
    i*(b+l)+u < m*(b+l) := by
  have h := Nat.mul_le_mul_right (b+l) (show i+1 ≤ m by omega)
  rw [Nat.succ_mul] at h
  omega

theorem tailBlocks {A : Type*} [AddCommMonoid A] (b l m : ℕ) (g : ℕ → A)
    (zero : ∀ i < m, ∀ u < b, g (i*(b+l)+u) = 0) :
    ∑ x ∈ range (m*(b+l)), g x =
      ∑ i ∈ range m, ∑ u ∈ range l, g (corner b l i + u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ,
      ih (fun i hi u hu => zero i (by omega) u hu)]
    congr 1
    rw [sum_range_add]
    have hz : (∑ u ∈ range b, g (m*(b+l)+u)) = 0 :=
      sum_eq_zero fun u hu => zero m (by omega) u (mem_range.mp hu)
    simp [hz, corner, Nat.add_assoc]

theorem prefixHoles {b l s k : ℕ} {f : C} (hl : 2 ≤ l) (hk : k ≤ s)
    (ok : legal b l s f) :
    ∑ x ∈ range (k*(b+l)), ∑ y ∈ range (s*(b+l)+b), curl f x y =
      ∑ i ∈ range k, ∑ j ∈ range s,
        ∑ u ∈ range l, ∑ v ∈ range l,
          curl f (corner b l i + u) (corner b l j + v) := by
  have hks := Nat.mul_le_mul_right (b+l) hk
  rw [tailBlocks b l k _ (fun i hi u hu => sum_eq_zero fun y hy =>
    stripX hl ok (by have := periodBound (l := l) hi (show u < b+l by omega); omega)
      (mem_range.mp hy) i u rfl hu)]
  apply sum_congr rfl
  intro i hi
  have row (u : ℕ) (hu : u ∈ range l) :
      ∑ y ∈ range (s*(b+l)+b), curl f (corner b l i + u) y =
        ∑ j ∈ range s, ∑ v ∈ range l, curl f (corner b l i + u) (corner b l j + v) := by
    have hx : corner b l i + u < s*(b+l)+b := by
      have h := periodBound (b := b) (l := l) (mem_range.mp hi)
        (show b+u < b+l by have := mem_range.mp hu; omega)
      simp only [corner, Nat.add_assoc]
      omega
    rw [sum_range_add, tailBlocks b l s _ (fun j hj v hv =>
      stripY hl ok hx (by have := periodBound (l := l) hj (show v < b+l by omega); omega)
        j v rfl hv)]
    rw [sum_eq_zero (s := range b) (fun v hv =>
      stripY hl ok hx (by have := mem_range.mp hv; omega) s v rfl (mem_range.mp hv)), add_zero]
  simp_rw [sum_congr rfl row]
  exact sum_comm

theorem outerHor {b l s : ℕ} {f : C} (br : rim b l s f)
    {x y : ℕ} (hx : x < s*(b+l)+b) (hy : y = 0 ∨ y = s*(b+l)+b) :
    hor f x y = 0 := by
  have hy' : y ≤ s*(b+l)+b := by rcases hy with h|h <;> omega
  unfold hor bit
  rw [br x hx.le y hy' (Or.inr (Or.inr hy)),
      br (x+1) (by omega) y hy' (Or.inr (Or.inr hy))]
  split <;> omega

theorem outerVer {b l s : ℕ} {f : C} (br : rim b l s f)
    {y : ℕ} (hy : y < s*(b+l)+b) : ver f 0 y = 0 := by
  unfold ver bit
  rw [br 0 (Nat.zero_le _) y hy.le (.inl rfl),
      br 0 (Nat.zero_le _) (y+1) (by omega) (.inl rfl)]
  split <;> omega

theorem prefixNonnegative {b l s k : ℕ} {f : C} (hk : k ≤ s) (br : rim b l s f) :
    0 ≤ ∑ x ∈ range (k*(b+l)), ∑ y ∈ range (s*(b+l)+b), curl f x y := by
  have hks := Nat.mul_le_mul_right (b+l) hk
  have hh (y : ℕ) (hy : y = 0 ∨ y = s*(b+l)+b) : H f (k*(b+l)) 0 y = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [Nat.zero_add]
    exact outerHor br (by have := mem_range.mp hi; omega) hy
  have hv : V f (s*(b+l)+b) 0 0 = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [Nat.zero_add]
    exact outerVer br (mem_range.mp hi)
  have hv' : 0 ≤ V f (s*(b+l)+b) (k*(b+l)) 0 :=
    sum_nonneg fun _ _ => (bitBounds _ _).1
  have h := rectCurl f 0 0 (k*(b+l)) (s*(b+l)+b)
  simp only [Nat.zero_add, hh 0 (Or.inl rfl), hh _ (Or.inr rfl), hv, zero_add, sub_zero] at h
  rwa [h]

theorem rotLt {s : ℕ} (c j : Fin s) : rot c j < s := Nat.mod_lt _ (by have := c.isLt; omega)

theorem distCases {s : ℕ} (a c : Fin s) :
    dist a c = if a.val ≤ c.val then c.val-a.val else c.val+s-a.val := by
  unfold dist
  have ha := a.isLt
  have hc := c.isLt
  split
  · rw [show c.val+s-a.val = (c.val-a.val)+s by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem rotInj {s : ℕ} (c : Fin s) : Function.Injective (rot c) := by
  intro a z h
  apply Fin.ext
  simp only [rot, distCases] at h
  split at h <;> split at h <;> have := a.isLt <;> have := z.isLt <;> omega

def site {s : ℕ} (c j : Fin s) : Fin s × Fin s :=
  (⟨rot c j, rotLt c j⟩, ⟨s-1-rot c j, by have := rotLt c j; omega⟩)

theorem siteEq {s : ℕ} (c j : Fin s) (h : Fin s × Fin s) :
    (h.1.val = rot c j ∧ h.2.val = s-1-rot c j) ↔ h = site c j := by
  constructor
  · rintro ⟨hx,hy⟩
    exact Prod.ext (Fin.ext hx) (Fin.ext hy)
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem siteInj {s : ℕ} (c : Fin s) : Function.Injective (site c) :=
  fun _ _ h => rotInj c (congrArg (fun p : Fin s × Fin s => p.1.val) h)

def charge {s : ℕ} (a z : Fin s × Fin s) (i j : ℕ) : ℤ :=
  if i=a.1.val ∧ j=a.2.val then -1 else if i=z.1.val ∧ j=z.2.val then 1 else 0

theorem readCharges {s : ℕ} (c a z : Fin s) (ne : a ≠ z) (h : Fin s × Fin s) :
    (∑ j : Fin s, if h.1.val = rot c j ∧ h.2.val = s-1-rot c j then
        if j=a then (-1 : ℤ) else if j=z then 1 else 0 else 0) =
      charge (site c a) (site c z) h.1.val h.2.val := by
  classical
  change _ = if h.1.val = rot c a ∧ h.2.val = s-1-rot c a then -1 else
    if h.1.val = rot c z ∧ h.2.val = s-1-rot c z then 1 else 0
  simp only [siteEq]
  by_cases ha : h = site c a
  · rw [sum_eq_single a]
    · simp [ha]
    · intro j _ hj
      have hn : h ≠ site c j := fun e => hj (siteInj c (e.symm.trans ha))
      simp [hn]
    · simp
  · by_cases hz : h = site c z
    · rw [sum_eq_single z]
      · simp only [ite_eq_right ha, ite_eq_left hz, ite_eq_right ne.symm, ite_true]
      · intro j _ hj
        have hn : h ≠ site c j := fun e => hj (siteInj c (e.symm.trans hz))
        simp [hn]
      · simp
    · rw [if_neg ha, if_neg hz]
      apply sum_eq_zero
      intro j _
      by_cases hj : h = site c j
      · have nja : j ≠ a := fun e => ha (e ▸ hj)
        have njz : j ≠ z := fun e => hz (e ▸ hj)
        simp [nja,njz]
      · simp [hj]

theorem hitCharges {b l s : ℕ} {c a z : Fin s} :
    hit b l c (a,z) ↔ a ≠ z ∧ ∃ f : C, legal b l s f ∧ rim b l s f ∧
      ∀ i j : Fin s, around l f (corner b l i.val) (corner b l j.val) =
        6*charge (site c a) (site c z) i.val j.val := by
  classical
  simp only [hit, answers, fits, Prod.fst, Prod.snd, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨hne,f,hl,hr,hf⟩
    refine ⟨hne,f,hl,hr,fun i j => ?_⟩
    rw [← readCharges c a z hne (i,j)]
    exact hf (i,j)
  · rintro ⟨hne,f,hl,hr,hf⟩
    refine ⟨hne,f,hl,hr,?_⟩
    rintro ⟨i,j⟩
    change _ = 6 * (∑ d : Fin s, if (i,j).1.val = rot c d ∧ (i,j).2.val = s-1-rot c d
      then if d=a then -1 else if d=z then 1 else 0 else 0)
    rw [readCharges c a z hne (i,j)]
    exact hf i j

theorem hitNec {b l s : ℕ} {c a z : Fin s} (hl : 2 ≤ l) (h : hit b l c (a,z)) :
    rot c a < rot c z := by
  obtain ⟨ne,f,ok,br,ww⟩ := hitCharges.mp h
  by_contra hn
  have hlt : rot c z < rot c a := by
    have hd : rot c a ≠ rot c z := fun e => ne (rotInj c e)
    omega
  let k := rot c a
  have hk : k ≤ s := (rotLt c a).le
  have hsum : (∑ i ∈ range k, ∑ j ∈ range s,
      ∑ u ∈ range l, ∑ v ∈ range l, curl f (corner b l i + u) (corner b l j + v)) = -3 := by
    have he (i j : ℕ) (hi : i ∈ range k) (hj : j ∈ range s) :
        ∑ u ∈ range l, ∑ v ∈ range l, curl f (corner b l i + u) (corner b l j + v) =
          if i=rot c z ∧ j=s-1-rot c z then -3 else 0 := by
      have hi' := mem_range.mp hi
      have e := ww ⟨i, by omega⟩ ⟨j, mem_range.mp hj⟩
      rw [aroundCurl] at e
      have hn' : ¬ (i = rot c a ∧ j = s-1-rot c a) := fun hh => (Nat.ne_of_lt hi') hh.1
      change -2 * (∑ u ∈ range l, ∑ v ∈ range l, curl f (corner b l i + u) (corner b l j + v)) =
        6 * (if i=rot c a ∧ j=s-1-rot c a then -1 else
          if i=rot c z ∧ j=s-1-rot c z then 1 else 0) at e
      simp only [ite_eq_right hn'] at e
      by_cases hh : i=rot c z ∧ j=s-1-rot c z
      · simp only [ite_eq_left hh] at e ⊢
        omega
      · simp only [ite_eq_right hh] at e ⊢
        omega
    rw [sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => he i j hi hj))]
    rw [sum_eq_single_of_mem (rot c z) (mem_range.mpr hlt)]
    · rw [sum_eq_single_of_mem (s-1-rot c z) (mem_range.mpr (by have := rotLt c z; omega))]
      · simp
      · intro j _ hj
        simp [hj]
    · intro i _ hi
      simp [hi]
  have hf := prefixNonnegative (f := f) hk br
  rw [prefixHoles hl hk ok, hsum] at hf
  omega

theorem cornerEnd (b l i : ℕ) : corner b l i + l = (i+1)*(b+l) := by
  unfold corner
  ring

theorem cornerSep {b l i j : ℕ} (hb : 0 < b) (h : i < j) :
    corner b l i + l < corner b l j := by
  rw [cornerEnd]
  have hh := Nat.mul_le_mul_right (b+l) (show i+1 ≤ j by omega)
  unfold corner
  omega

theorem cornerRem {b l i : ℕ} (hl : 2 ≤ l) : corner b l i % (b+l) = b :=
  periodMod b l i b (by omega)

theorem cornerNextRem {b l i : ℕ} (hl : 2 ≤ l) : (corner b l i + 1) % (b+l) = b+1 := by
  rw [corner, Nat.add_assoc, periodMod b l i (b+1) (by omega)]

def height (K lo hi x y : ℕ) :=
  if y ≤ lo then 0 else if y ≤ hi then min 3 (x+y-K) else 3

def color (u h : ℕ) : Fin 3 := ⟨(u+h)%3,Nat.mod_lt _ (by decide)⟩

def paint (xS yS yT : ℕ) : C := fun x y => color (x+y) (height (xS+yS) yS yT x y)

def jump (xS yS xT yT x y : ℕ) : ℤ :=
  (if y=yS ∧ xS+2≤x then 1 else 0) + (if y=yT ∧ x≤xT then 1 else 0)

theorem paintEdge {u h k : ℕ} (inc : k=h ∨ k=h+1 ∨ k=h+3) :
    color u h ≠ color (u+1) k ∧
      bit (color u h) (color (u+1) k) = (k:ℤ)-h-3*(if k=h+3 then 1 else 0) := by
  constructor
  · intro eq
    have he := congrArg Fin.val eq
    change (u+h)%3 = (u+1+k)%3 at he
    rcases inc with e|e|e <;> omega
  · change (if ((u+h)%3+1)%3 = (u+1+k)%3 then (0 : ℤ) else 1) = _
    rcases inc with e|e|e <;> split <;> (try split) <;> omega

theorem paintH (xS yS yT x y : ℕ) :
    paint xS yS yT x y ≠ paint xS yS yT (x+1) y ∧
      hor (paint xS yS yT) x y =
        (height (xS+yS) yS yT (x+1) y : ℤ) - height (xS+yS) yS yT x y := by
  let k := height (xS+yS) yS yT (x+1) y
  let h := height (xS+yS) yS yT x y
  have inc : k = h ∨ k = h+1 := by
    dsimp only [k,h,height]
    split <;> try omega
    split <;> omega
  have j : ¬ k = h+3 := by omega
  have p := paintEdge (u := x+y) (h := h) (k := k)
    (inc.elim Or.inl (fun e => Or.inr (Or.inl e)))
  simp only [j, ite_false, mul_zero, sub_zero] at p
  convert p using 2 <;> simp [paint,hor,k,h,Nat.add_right_comm]

theorem paintV {xS yS xT yT x y : ℕ} (lohi : yS < yT) (diag : xS+yS=xT+yT)
    (ss : y=yS → x≠xS+1) (tt : y=yT → x≠xT+1) :
    paint xS yS yT x y ≠ paint xS yS yT x (y+1) ∧
      ver (paint xS yS yT) x y =
        (height (xS+yS) yS yT x (y+1) : ℤ) - height (xS+yS) yS yT x y - 3*jump xS yS xT yT x y := by
  let h := height (xS+yS) yS yT x y
  let k := height (xS+yS) yS yT x (y+1)
  have hcases : (k=h ∨ k=h+1 ∨ k=h+3) ∧
      (k=h+3 ↔ (y=yS ∧ xS+2≤x) ∨ (y=yT ∧ x≤xT)) := by
    by_cases hS : y=yS
    · have hne := ss hS
      subst y
      simp only [h,k,height,le_refl,if_true, show ¬ yS+1≤yS by omega, ite_false,
        show yS+1≤yT by omega, true_and, show yS≠yT by omega, false_and, or_false]
      omega
    · by_cases hT : y=yT
      · have hne := tt hT
        subst y
        simp only [h,k,height,hS, show ¬ yT≤yS by omega, show ¬ yT+1≤yS by omega,
          show ¬ yT+1≤yT by omega, ite_false, le_refl, if_true, false_and, false_or, true_and]
        omega
      · simp only [h,k,height,hS,hT,false_and,or_self,iff_false]
        by_cases a : y≤yS
        · simp [a, show y+1≤yS by omega]
        · by_cases d : y≤yT
          · simp only [a,d,show ¬ y+1≤yS by omega,show y+1≤yT by omega,ite_false,if_true]
            omega
          · simp [a,d, show ¬ y+1≤yS by omega,show ¬ y+1≤yT by omega]
  have hej : (if k=h+3 then (1:ℤ) else 0) = jump xS yS xT yT x y := by
    simp only [hcases.2]
    by_cases hS : y=yS ∧ xS+2≤x
    · have hT : ¬ (y=yT ∧ x≤xT) := by omega
      simp only [jump,ite_eq_left hS,ite_eq_right hT,ite_eq_left (Or.inl hS),add_zero]
    · by_cases hT : y=yT ∧ x≤xT
      · simp only [jump,ite_eq_right hS,ite_eq_left hT,ite_eq_left (Or.inr hT),zero_add]
      · simp only [jump,ite_eq_right hS,ite_eq_right hT,ite_eq_right (not_or.mpr ⟨hS,hT⟩),zero_add]
  have p := paintEdge (u := x+y) hcases.1
  rw [hej] at p
  simpa only [paint,ver,Nat.add_assoc,h,k] using p

theorem paintBad {b l jX jY x y : ℕ} (hl : 2 ≤ l) (m : mesh b l x (y+1))
    (hy : y=corner b l jY) : x ≠ corner b l jX+1 := by
  intro hx
  unfold mesh at m
  rw [hx, hy, cornerNextRem hl, cornerNextRem hl] at m
  omega

theorem paintLegal {b l s iS jS iT jT : ℕ} (hl : 2 ≤ l)
    (ord : corner b l jS < corner b l jT)
    (diag : corner b l iS + corner b l jS = corner b l iT + corner b l jT) :
    legal b l s (paint (corner b l iS) (corner b l jS) (corner b l jT)) := by
  intro x _ y _ _
  exact ⟨fun _ _ => (paintH _ _ _ _ _).1, fun _ m =>
    (paintV ord diag (paintBad hl m) (paintBad hl m)).1⟩

theorem paintRim {b l s iS jS jT : ℕ} (hl : 2 ≤ l)
    (hiS : iS < s) (hjT : jT < s)
    (ord : corner b l jS < corner b l jT) (diag : corner b l jT ≤ corner b l iS+corner b l jS) :
    rim b l s (paint (corner b l iS) (corner b l jS) (corner b l jT)) := by
  intro x hx y hy hr
  have hs : corner b l iS+l ≤ s*(b+l) := by
    rw [cornerEnd]
    exact Nat.mul_le_mul_right _ (by omega)
  have ht : corner b l jT+l ≤ s*(b+l) := by
    rw [cornerEnd]
    exact Nat.mul_le_mul_right _ (by omega)
  have hh : height (corner b l iS + corner b l jS) (corner b l jS) (corner b l jT) x y = 0 ∨
      height (corner b l iS + corner b l jS) (corner b l jS) (corner b l jT) x y = 3 := by
    unfold height
    rcases hr with h|h|h|h
    · split <;> try omega
      split <;> omega
    · split <;> try omega
      split <;> omega
    · subst y
      simp
    · simp [h, show ¬ s*(b+l)+b≤corner b l jS by omega,
        show ¬ s*(b+l)+b≤corner b l jT by omega]
  change (x+y+height _ _ _ _ _)%3=(x+y)%3
  rcases hh with eq|eq <;> rw [eq] <;> omega

theorem sumPoint (a y l : ℕ) (P : Prop) [Decidable P] :
    (∑ i ∈ range l, if y+i=a ∧ P then (1:ℤ) else 0) =
      if (y≤a ∧ a<y+l) ∧ P then 1 else 0 := by
  by_cases hh : (y≤a ∧ a<y+l) ∧ P
  · rw [if_pos hh, sum_eq_single_of_mem (a-y) (mem_range.mpr (by omega))]
    · exact if_pos ⟨by omega,hh.2⟩
    · intro i _ hi
      exact ite_eq_right (fun h => hi (by omega))
  · rw [if_neg hh]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    exact ite_eq_right (fun h => hh ⟨⟨by omega,by omega⟩,h.2⟩)

theorem cornerIn {b l j k : ℕ} (hb : 0 < b) (hl : 2 ≤ l) :
    (corner b l j ≤ corner b l k ∧ corner b l k < corner b l j+l) ↔ j=k := by
  rcases lt_trichotomy j k with h|h|h
  · have := cornerSep (l := l) hb h
    omega
  · subst k
    simp
    omega
  · have := cornerSep (l := l) hb h
    omega

theorem paintWind {b l iS jS iT jT : ℕ} (hb : 0 < b) (hl : 2 ≤ l)
    (ord : corner b l jS < corner b l jT)
    (diag : corner b l iS + corner b l jS = corner b l iT + corner b l jT)
    (i j : ℕ) :
    around l (paint (corner b l iS) (corner b l jS) (corner b l jT)) (corner b l i) (corner b l j) =
      6 * ((if i=iS ∧ j=jS then (1 : ℤ) else 0) - (if i=iT ∧ j=jT then 1 else 0)) := by
  let xS := corner b l iS
  let yS := corner b l jS
  let xT := corner b l iT
  let yT := corner b l jT
  let f := paint xS yS yT
  let A := height (xS+yS) yS yT
  let x := corner b l i
  let y := corner b l j
  have horizontal (u v : ℕ) : H f l u v = (A (u+l) v : ℤ)-A u v := by
    rw [H, sum_congr rfl (fun k _ => (paintH xS yS yT (u+k) v).2)]
    exact tel (fun c => A c v) u l
  have vertical (u : ℕ) (hu : u % (b+l) ≤ b) :
      V f l u y = (A u (y+l) : ℤ)-A u y -
        3*((if j=jS ∧ xS+2≤u then (1 : ℤ) else 0) + (if j=jT ∧ u≤xT then 1 else 0)) := by
    have state (k : ℕ) := (paintV (x := u) (y := y+k) ord diag
      (paintBad hl (.inl hu)) (paintBad hl (.inl hu))).2
    rw [V, sum_congr rfl (fun k _ => state k), sum_sub_distrib, ← mul_sum,
      show (∑ k ∈ range l, ((A u (y+k+1) : ℤ)-A u (y+k))) = _ from tel (fun c => A u c) y l]
    simp only [jump, sum_add_distrib, sumPoint, y, xS, xT, cornerIn hb hl]
  have right : (x+l) % (b+l) ≤ b := by simp [x, cornerEnd]
  have left : x % (b+l) ≤ b := by dsimp [x]; rw [cornerRem hl]
  have up : (if j=jS ∧ xS+2≤x+l then (1:ℤ) else 0) - (if j=jS ∧ xS+2≤x then 1 else 0) =
      if i=iS ∧ j=jS then 1 else 0 := by
    by_cases h : j=jS
    · rcases lt_trichotomy i iS with lt|eq|gt
      · have sep := cornerSep (l := l) hb lt
        simp [h,Nat.ne_of_lt lt,show ¬ xS+2≤x+l by dsimp [xS,x]; omega,
          show ¬ xS+2≤x by dsimp [xS,x]; omega]
      · subst i
        simp [h,x,xS,hl]
      · have sep := cornerSep (l := l) hb gt
        simp [h,Ne.symm (Nat.ne_of_lt gt),show xS+2≤x+l by dsimp [xS,x]; omega,
          show xS+2≤x by dsimp [xS,x]; omega]
    · simp [h]
  have down : (if j=jT ∧ x≤xT then (1:ℤ) else 0) - (if j=jT ∧ x+l≤xT then 1 else 0) =
      if i=iT ∧ j=jT then 1 else 0 := by
    by_cases h : j=jT
    · rcases lt_trichotomy i iT with lt|eq|gt
      · have sep := cornerSep (l := l) hb lt
        simp [h,Nat.ne_of_lt lt,show x+l≤xT by dsimp [xT,x]; omega,
          show x≤xT by dsimp [xT,x]; omega]
      · subst i
        simp [h,x,xT,show l≠0 by omega]
      · have sep := cornerSep (l := l) hb gt
        simp [h,Ne.symm (Nat.ne_of_lt gt),show ¬ x+l≤xT by dsimp [xT,x]; omega,
          show ¬ x≤xT by dsimp [xT,x]; omega]
    · simp [h]
  change around l f x y = _
  rw [aroundCurl, rectCurl, horizontal, horizontal, vertical _ right, vertical _ left]
  omega

theorem hitSuff {b l s : ℕ} {c a z : Fin s} (hb : 0 < b) (hl : 2 ≤ l)
    (lt : rot c a < rot c z) : hit b l c (a,z) := by
  let A := site c a
  let Z := site c z
  have ne : a ≠ z := by intro e; subst z; omega
  have yy : Z.2.val < A.2.val := by
    have := rotLt c z
    change s-1-rot c z < s-1-rot c a
    omega
  have ord : corner b l Z.2.val < corner b l A.2.val :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (cornerSep hb yy)
  have hai : A.1.val + A.2.val = s-1 := by
    have := rotLt c a
    change rot c a + (s-1-rot c a) = s-1
    omega
  have hzi : Z.1.val + Z.2.val = s-1 := by
    have := rotLt c z
    change rot c z + (s-1-rot c z) = s-1
    omega
  have diag : corner b l Z.1.val + corner b l Z.2.val = corner b l A.1.val + corner b l A.2.val := by
    unfold corner
    calc
      _ = (Z.1.val+Z.2.val)*(b+l)+2*b := by ring
      _ = (A.1.val+A.2.val)*(b+l)+2*b := by rw [hai,hzi]
      _ = _ := by ring
  refine hitCharges.mpr ⟨ne,paint (corner b l Z.1.val) (corner b l Z.2.val) (corner b l A.2.val),
    paintLegal hl ord diag,paintRim hl Z.1.isLt A.2.isLt ord (by omega),?_⟩
  intro i j
  rw [paintWind hb hl ord diag]
  change _ = 6 * charge A Z i.val j.val
  have diff : ¬ ((i.val=Z.1.val ∧ j.val=Z.2.val) ∧ (i.val=A.1.val ∧ j.val=A.2.val)) := by omega
  by_cases hA : i.val=A.1.val ∧ j.val=A.2.val <;>
    by_cases hZ : i.val=Z.1.val ∧ j.val=Z.2.val <;> simp [charge,hA,hZ] at * <;> omega

theorem hitOrder {b l s : ℕ} (hb : 0 < b) (hl : 2 ≤ l) (c a z : Fin s) :
    hit b l c (a,z) ↔ rot c a < rot c z :=
  ⟨hitNec hl,hitSuff hb hl⟩

abbrev Words (n q : ℕ) := Fin n → Finset (Fin q)
abbrev Probes (n q : ℕ) := Fin q → Fin n × Fin n

def probe {n : ℕ} (e : Fin n × Fin n) (c : Fin n) := rot c e.1 < rot c e.2
def reach {n : ℕ} (e : Fin n × Fin n) := min (dist e.2 e.1) (dist e.1 e.2)

noncomputable def points {n : ℕ} (P : Fin n → Prop) : Finset (Fin n) :=
  @Finset.filter _ P (fun _ => Classical.propDecidable _) univ

noncomputable def count {n : ℕ} (P : Fin n → Prop) : ℕ := (points P).card

theorem pointsMem {n : ℕ} {P : Fin n → Prop} {c : Fin n} : c ∈ points P ↔ P c := by
  unfold points
  rw [@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _]
  simp

noncomputable def word {n q : ℕ} (E : Probes n q) : Words n q :=
  fun c => @Finset.filter _ (fun j => probe (E j) c) (fun _ => Classical.propDecidable _) univ

def limited {n q : ℕ} (S : Words n q) (t : ℕ) :=
  ∀ w : Finset (Fin q), count (fun c => S c=w) ≤ t

theorem wordMem {n q : ℕ} (E : Probes n q) (c : Fin n) (j : Fin q) :
    j ∈ word E c ↔ probe (E j) c := by classical simp [word]

theorem countMono {n : ℕ} {P Q : Fin n → Prop} (h : ∀ i, P i → Q i) : count P ≤ count Q := by
  classical
  apply card_le_card
  intro i hi
  exact pointsMem.mpr (h i (pointsMem.mp hi))

theorem countSum {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    count P = ∑ i : Fin n, if P i then 1 else 0 := by
  rw [← sum_filter]
  have h : points P = univ.filter P := Finset.ext fun i => by simp [pointsMem]
  simp [count,h]

theorem countPull {n : ℕ} (e : Fin n ≃ Fin n) (P : Fin n → Prop) :
    count (fun c => P (e c)) = count P := by
  classical
  unfold count
  apply card_bij (fun i _ => e i)
  · intro i hi
    exact pointsMem.mpr ((pointsMem (P := fun c => P (e c))).mp hi)
  · intro i _ j _ eq
    exact e.injective eq
  · intro j hj
    exact ⟨e.symm j,pointsMem.mpr (by simpa using pointsMem.mp hj),
      e.apply_symm_apply j⟩

theorem distShift {n : ℕ} (base c a : Fin n) :
    dist c a = if dist base c ≤ dist base a then dist base a - dist base c
      else dist base a+n-dist base c := by
  have ba := distCases base a
  have bc := distCases base c
  have ca := distCases c a
  have := base.isLt
  have := c.isLt
  have := a.isLt
  split <;> split at ba <;> split at bc <;> split at ca <;> omega

noncomputable def turn {n : ℕ} (b : Fin n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun c => ⟨rot b c, rotLt b c⟩)
    (by
      have inj : Function.Injective (fun c => (⟨rot b c,rotLt b c⟩ : Fin n)) :=
        fun _ _ h => rotInj b (congrArg Fin.val h)
      exact ⟨inj,Finite.injective_iff_surjective.mp inj⟩)

theorem turnVal {n : ℕ} (b c : Fin n) : (turn b c).val = rot b c := rfl

theorem probeShape {n : ℕ} (base c a z : Fin n) :
    probe (a,z) c ↔
      if rot base z ≤ rot base a then rot base z < rot base c ∧ rot base c ≤ rot base a
      else rot base c ≤ rot base a ∨ rot base z < rot base c := by
  change dist c a < dist c z ↔ _
  rw [distShift base c a,distShift base c z]
  have := rotLt base a
  have := rotLt base z
  have := rotLt base c
  change (if rot base c ≤ rot base a then rot base a-rot base c else rot base a+n-rot base c) <
    (if rot base c ≤ rot base z then rot base z-rot base c else rot base z+n-rot base c) ↔ _
  split <;> split <;> (try split) <;> omega

theorem rotSelf {n : ℕ} (c : Fin n) : rot c c = 0 := by
  simp [rot,distCases]

theorem rotZero {n : ℕ} (base a : Fin n) (h : base.val=0) : rot base a = a.val := by
  simp [rot,distCases,h]

theorem intervalCount {n : ℕ} (lo hi : ℕ) (hn : hi < n) :
    count (fun c : Fin n => lo < c.val ∧ c.val ≤ hi) = hi-lo := by
  classical
  conv_rhs => rw [← card_range (hi-lo)]
  unfold count
  refine card_bij (fun c _ => c.val-(lo+1)) ?_ ?_ ?_
  · intro i hi'
    have h := pointsMem.mp hi'
    exact mem_range.mpr (by omega)
  · intro i hi' j hj' he
    have hh := pointsMem.mp hi'
    have h' := pointsMem.mp hj'
    exact Fin.ext (by omega)
  · intro i hi'
    have h := mem_range.mp hi'
    refine ⟨⟨lo+1+i,by omega⟩,pointsMem.mpr ?_,?_⟩
    · change lo < lo+1+i ∧ lo+1+i ≤ hi
      omega
    · change lo+1+i-(lo+1)=i
      omega

theorem probeCount {n : ℕ} (a z : Fin n) : count (probe (a,z)) = dist z a := by
  have h (c : Fin n) : probe (a,z) c ↔ 0 < (turn z c).val ∧ (turn z c).val ≤ rot z a := by
    simp [probeShape z c a z,rotSelf,turnVal]
  simp_rw [funext fun c => propext (h c)]
  rw [countPull (turn z) (fun d => 0 < d.val ∧ d.val ≤ rot z a),intervalCount _ _ (rotLt z a),Nat.sub_zero]
  rfl

theorem wordFiber {n q : ℕ} {S T : Words n q}
    (same : ∀ c d, S c=S d ↔ T c=T d) {t : ℕ} (ok : limited S t) : limited T t := by
  classical
  intro w
  by_cases hw : ∃ c, T c=w
  · obtain ⟨c,rfl⟩ := hw
    exact le_trans (countMono fun d eq => (same d c).mpr eq) (ok (S c))
  · have h : (fun c => T c=w) = (fun _ => False) :=
      funext fun c => propext ⟨fun h => hw ⟨c,h⟩,False.elim⟩
    simp [h,count,points]

noncomputable def norm {n q : ℕ} (E : Probes n q) : Probes n q := fun j =>
  if dist (E j).2 (E j).1 ≤ dist (E j).1 (E j).2 then E j else ((E j).2,(E j).1)

theorem normCount {n q : ℕ} (E : Probes n q) (j : Fin q) :
    count (fun c => j ∈ word (norm E) c) = reach (E j) := by
  simp_rw [funext (fun c => propext (wordMem (norm E) c j))]
  unfold norm reach
  split <;> rename_i hh
  · exact (probeCount (E j).1 (E j).2).trans (min_eq_left hh).symm
  · exact (probeCount (E j).2 (E j).1).trans (min_eq_right (le_of_not_ge hh)).symm

theorem normLimited {n q t : ℕ} (E : Probes n q) (ok : limited (word E) t) :
    limited (word (norm E)) t := by
  apply wordFiber (S := word E) (T := word (norm E)) _ ok
  intro c d
  have h (j : Fin q) :
      (j ∈ word E c ↔ j ∈ word E d) ↔
      (j ∈ word (norm E) c ↔ j ∈ word (norm E) d) := by
    simp only [wordMem,norm]
    split
    · rfl
    · rename_i hn
      have ne : (E j).1 ≠ (E j).2 := by intro eq; apply hn; rw [eq]
      have h' (x : Fin n) : probe ((E j).2,(E j).1) x ↔ ¬ probe (E j) x := by
        have hne : rot x (E j).1 ≠ rot x (E j).2 := fun e => ne (rotInj x e)
        unfold probe
        simp only [Prod.fst,Prod.snd]
        omega
      simp only [h',not_iff_not]
  exact ⟨fun eq => Finset.ext fun j => (h j).mp (by rw [eq]),
    fun eq => Finset.ext fun j => (h j).mpr (by rw [eq])⟩

theorem countOrder {n q t : ℕ} (S : Words n q) (ok : limited S t)
    (w : Finset (Fin q)) :
    count (fun c => S c=w) ≤ t := ok w

def convex {n q : ℕ} (S : Words n q) :=
  ∀ j (a b c : Fin n), a≤b → b≤c → j∈S a → j∈S c → j∈S b

theorem wordConvex {n q : ℕ} (E : Probes n q) (base : Fin n) (empty : word E base = ∅) :
    convex (fun c => word E ((turn base).symm c)) := by
  intro j a b c ab bc ha hc
  have e : rot base (E j).2 ≤ rot base (E j).1 := by
    by_contra hn
    have m : j ∈ word E base := (wordMem _ _ _).mpr (by exact Nat.lt_of_not_ge hn)
    simp [empty] at m
  rcases eq : E j with ⟨u,v⟩
  have hs (c : Fin n) : j ∈ word E ((turn base).symm c) ↔ rot base v < c.val ∧ c.val ≤ rot base u := by
    rw [wordMem,eq,probeShape base]
    have ev := congrArg Fin.val ((turn base).apply_symm_apply c)
    simp only [turnVal] at ev
    simp only [ev,ite_eq_left (by simpa only [eq] using e)]
  rw [hs] at ha hc ⊢
  exact ⟨lt_of_lt_of_le ha.1 ab,le_trans bc hc.2⟩

theorem limitedPull {n q t : ℕ} (S : Words n q) (e : Fin n ≃ Fin n) (ok : limited S t) :
    limited (fun c => S (e c)) t := by
  intro w
  rw [countPull e (fun c => S c=w)]
  exact ok w

theorem countNonempty {n : ℕ} {P : Fin n → Prop} (h : ¬ ∃ c, P c) : count P = 0 := by
  classical
  rw [countSum]
  exact sum_eq_zero fun c _ => ite_eq_right (fun hc => h ⟨c,hc⟩)

theorem wordCard {q : ℕ} (s : Finset (Fin q)) :
    s.card = ∑ j : Fin q, if j ∈ s then (1:ℕ) else 0 := by rw [← sum_filter]; simp

theorem massEq {n q : ℕ} (S : Words n q) :
    (∑ c, (S c).card) = ∑ j, count (fun c => j ∈ S c) := by
  classical
  simp_rw [countSum,wordCard]
  exact sum_comm

theorem onSum {n q : ℕ} (S : Words n q) :
    n ≤ count (fun c => S c=∅) + ∑ j, count (fun c => j∈S c) := by
  classical
  rw [← massEq, countSum, ← sum_add_distrib]
  calc
    _ = ∑ c : Fin n, (1:ℕ) := by simp
    _ ≤ _ := sum_le_sum fun c _ => by
      by_cases h : S c=∅
      · simp [h]
      · simp only [ite_eq_right h,zero_add]
        exact card_pos.mpr (nonempty_iff_ne_empty.mpr h)

theorem halfPoint {q : ℕ} (w : Finset (Fin q)) :
    2 ≤ 2*(if w=∅ then 1 else 0) + (∑ j : Fin q, if w={j} then 1 else 0) + w.card := by
  classical
  by_cases h : w=∅
  · simp [h]
  · simp only [ite_eq_right h,mul_zero,zero_add]
    by_cases h1 : w.card=1
    · obtain ⟨j,rfl⟩ := card_eq_one.mp h1
      have p := single_le_sum (s := (univ : Finset (Fin q)))
        (f := fun i => if ({j} : Finset _) = {i} then (1:ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      have p' : 1 ≤ ∑ i : Fin q, if ({j} : Finset _) = {i} then (1:ℕ) else 0 := by simpa using p
      rw [card_singleton]
      omega
    · have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      omega

theorem halfSum {n q : ℕ} (S : Words n q) :
    2*n ≤ 2*count (fun c => S c=∅) + (∑ j, count (fun c => S c={j})) +
      ∑ j, count (fun c => j∈S c) := by
  classical
  rw [← massEq, countSum, mul_sum]
  simp_rw [countSum (fun c => S c={_})]
  rw [sum_comm (s := (univ : Finset (Fin q))) (t := (univ : Finset (Fin n)))]
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ c : Fin n, (2:ℕ) := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun c _ => halfPoint (S c)

theorem coverBound {n q R t : ℕ} (S : Words n q) (ok : limited S t)
    (cap : ∀ j, count (fun c => j∈S c) ≤ R)
    (I : Finset (Fin q)) (G : Finset (Finset (Fin q)))
    (cover : ∀ c, (∃ i ∈ I, i∈S c) ∨ S c ∈ G) :
    n ≤ I.card*R + G.card*t := by
  classical
  let U := I.biUnion (fun j => points (fun c => j∈S c))
  let W := G.biUnion (fun w => points (fun c => S c=w))
  have sub : (univ : Finset (Fin n)) ⊆ U ∪ W := by
    intro c _
    rcases cover c with ⟨i,hi,hc⟩|hw
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,pointsMem.mpr hc⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨S c,hw,pointsMem.mpr rfl⟩)
  have hU : U.card ≤ I.card*R := calc
    _ ≤ ∑ j ∈ I, count (fun c => j∈S c) := card_biUnion_le
    _ ≤ _ := by simpa using sum_le_sum (s := I) (fun j _ => cap j)
  have hW : W.card ≤ G.card*t := calc
    _ ≤ ∑ w ∈ G, count (fun c => S c=w) := card_biUnion_le
    _ ≤ _ := by simpa using sum_le_sum (s := G) (fun w _ => ok w)
  have h := (card_le_card sub).trans (card_union_le U W)
  simp only [card_univ,Fintype.card_fin] at h
  omega

theorem patternCover {n q R t : ℕ} (S : Words n q) (ok : limited S t)
    (cap : ∀ j, count (fun c => j∈S c) ≤ R)
    (I : Finset (Fin q)) (G : Finset (Finset (Fin q)))
    (cover : ∀ c, 2≤(S c).card → (∃ j ∈ I, j ∈ S c) ∨ S c∈G) :
    n ≤ I.card*R + (1+(q-I.card)+G.card)*t := by
  classical
  let Y := (univ \ I).image (fun j => ({j} : Finset (Fin q)))
  have cy : Y.card ≤ q-I.card := by
    calc
      _ ≤ (univ \ I).card := card_image_le
      _ = _ := by rw [card_sdiff_of_subset (subset_univ I)]; simp
  have cg : (insert ∅ (Y ∪ G)).card ≤ 1+(q-I.card)+G.card :=
    (card_insert_le _ _).trans (by have := card_union_le (s := Y) (t := G); omega)
  apply (coverBound S ok cap I (insert ∅ (Y ∪ G)) ?_).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right t cg) _)
  intro c
  by_cases h : 2 ≤ (S c).card
  · rcases cover c h with h'|h'
    · exact Or.inl h'
    · exact Or.inr (mem_insert_of_mem (mem_union_right _ h'))
  · have hh : (S c).card = 0 ∨ (S c).card=1 := by omega
    rcases hh with hh|hh
    · exact Or.inr (by simp [card_eq_zero.mp hh])
    · obtain ⟨j,hj⟩ := card_eq_one.mp hh
      by_cases ji : j∈I
      · exact Or.inl ⟨j,ji,by simp [hj]⟩
      · exact Or.inr (mem_insert_of_mem (mem_union_left _
          (mem_image.mpr ⟨j,by simp [ji],hj.symm⟩)))

theorem privateOrder {n q : ℕ} {S : Words n q} (h : ∀ i, ∃ c, S c={i}) :
    ∃ (e : Fin q ≃ Fin q) (p : Fin q → Fin n), StrictMono p ∧ ∀ i, S (p i)={e i} := by
  classical
  choose f hf using h
  have inj : Function.Injective f := by
    intro a b e
    simpa using (hf a).symm.trans (congrArg S e |>.trans (hf b))
  let s := (univ : Finset (Fin q)).image f
  have hs : s.card = q := by simp [s,card_image_of_injective _ inj]
  let F : Fin q → s := fun j => ⟨f j,mem_image_of_mem f (mem_univ j)⟩
  let fe := Equiv.ofBijective F
    ⟨fun _ _ h => inj (congrArg Subtype.val h),fun x => by
      obtain ⟨i,_,hi⟩ := mem_image.mp x.property
      exact ⟨i,Subtype.ext hi⟩⟩
  let order := s.orderIsoOfFin hs
  let e := order.toEquiv.trans fe.symm
  refine ⟨e,fun i => (order i).val,fun a b hab => ?_,fun i => ?_⟩
  · exact order.strictMono hab
  · have he := congrArg Subtype.val (fe.apply_symm_apply (order i))
    exact (congrArg S he).symm.trans (hf (e i))

theorem consecutive {n q : ℕ} {S : Words n q} (lin : convex S)
    (e : Fin q ≃ Fin q) (p : Fin q → Fin n) (mono : StrictMono p)
    (hp : ∀ i, S (p i)={e i}) {c : Fin n} {i k : Fin q} (lt : i<k)
    (hi : e i ∈ S c) (hk : e k ∈ S c) : k.val=i.val+1 := by
  by_contra hn
  have ik : i.val < k.val := lt
  let j : Fin q := ⟨i.val+1,by have := k.isLt; omega⟩
  have ij : i<j := by change i.val < i.val+1; omega
  have jk : j<k := by change i.val+1 < k.val; omega
  have cj : c < p j := by
    by_contra! hh
    have m := lin (e i) (p i) (p j) c (mono ij).le hh (by simp [hp]) hi
    rw [hp,mem_singleton] at m
    exact (ne_of_lt ij) (e.injective m)
  have jc : p j < c := by
    by_contra! hh
    have m := lin (e k) c (p j) (p k) hh (mono jk).le hk (by simp [hp])
    rw [hp,mem_singleton] at m
    exact (ne_of_gt jk) (e.injective m)
  exact (not_lt_of_ge cj.le) jc

noncomputable def oddChosen (q m : ℕ) : Finset (Fin q) :=
  points (fun j : Fin q => j.val % 2 = 1 ∧ j.val / 2 < m)

theorem oddCard {q m : ℕ} (hm : 2*m ≤ q) : (oddChosen q m).card = m := by
  classical
  conv_rhs => rw [← card_range m]
  unfold oddChosen
  refine card_bij (fun i _ => i.val/2) ?_ ?_ ?_
  · intro j hj
    exact mem_range.mpr (pointsMem.mp hj).2
  · intro i hi j hj eq
    have h₁ := (pointsMem.mp hi).1
    have h₂ := (pointsMem.mp hj).1
    exact Fin.ext (by omega)
  · intro i hi
    have il := mem_range.mp hi
    refine ⟨⟨2*i+1,by omega⟩,pointsMem.mpr ?_,?_⟩
    · change (2*i+1)%2=1 ∧ (2*i+1)/2<m
      omega
    · change (2*i+1)/2=i
      omega

theorem lineBound {n q R t m : ℕ} (S : Words n q) (ok : limited S t)
    (cap : ∀ j, count (fun c => j∈S c) ≤ R) (lin : convex S)
    (all : ∀ j, ∃ c, S c={j}) (hm : m=q/2 ∨ q=2*(m+1)) :
    n ≤ m*R + (1+(q-m)+(if m=q/2 then 0 else 1))*t := by
  classical
  obtain ⟨e,p,mono,hp⟩ := privateOrder all
  have hm' : 2*m≤q := by omega
  let I := (oddChosen q m).map e.toEmbedding
  have nonemptyq : 0 < q ∨ m=q/2 := by omega
  let G : Finset (Finset (Fin q)) := if he : m=q/2 then ∅ else
    {{e ⟨q-2,by omega⟩, e ⟨q-1,by omega⟩}}
  have ci : I.card=m := by simp [I,oddCard hm']
  have cg : G.card=if m=q/2 then 0 else 1 := by by_cases h : m=q/2 <;> simp [G,h]
  suffices n ≤ I.card*R + (1+(q-I.card)+G.card)*t by simpa only [ci,cg] using this
  apply patternCover S ok cap I G
  intro c hc
  by_cases hI : ∃ j∈I, j∈S c
  · exact Or.inl hI
  right
  have no (i : Fin q) (ih : e i ∈ S c) : ¬ ((i : ℕ) % 2 = 1 ∧ (i : ℕ) / 2 < m) := by
    intro hh
    exact hI ⟨e i,mem_map.mpr ⟨i,pointsMem.mpr hh,rfl⟩,ih⟩
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1<(S c).card by omega)
  have pair (i k : Fin q) (lt : i<k) (hi : e i∈S c) (hk : e k∈S c) :
      m≠q/2 ∧ i.val=q-2 ∧ k.val=q-1 := by
    have eq := consecutive lin e p mono hp lt hi hk
    have hb := i.isLt
    have hd := k.isLt
    have h₁ := no i hi
    have h₂ := no k hk
    omega
  have order (i k : Fin q) (ne : i≠k) (hi : e i∈S c) (hk : e k∈S c) :
      m≠q/2 ∧ ((i.val=q-2 ∧ k.val=q-1) ∨ (k.val=q-2 ∧ i.val=q-1)) := by
    rcases lt_or_gt_of_ne ne with ht|ht
    · obtain ⟨h,a,b⟩ := pair i k ht hi hk
      exact ⟨h,Or.inl ⟨a,b⟩⟩
    · obtain ⟨h,a,b⟩ := pair k i ht hk hi
      exact ⟨h,Or.inr ⟨a,b⟩⟩
  have main := order (e.symm u) (e.symm v) (e.symm.injective.ne ne) (by simpa) (by simpa)
  have hq : 2≤q := by omega
  let a : Fin q := ⟨q-2,by omega⟩
  let b : Fin q := ⟨q-1,by omega⟩
  have uv : (u=e a ∧ v=e b) ∨ (v=e a ∧ u=e b) := by
    rcases main.2 with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨by simpa using congrArg e (Fin.ext h₁ : e.symm u=a),
        by simpa using congrArg e (Fin.ext h₂ : e.symm v=b)⟩
    · exact Or.inr ⟨by simpa using congrArg e (Fin.ext h₁ : e.symm v=a),
        by simpa using congrArg e (Fin.ext h₂ : e.symm u=b)⟩
  have hab : e a∈S c ∧ e b∈S c := by rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  have hword : S c={e a,e b} := by
    ext j
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hj
      by_cases ja : j=e a
      · exact Or.inl ja
      · have ho := order (e.symm j) a
          (fun h => ja (by simpa using congrArg e h)) (by simpa) hab.1
        right
        have he : (e.symm j).val=q-1 := by
          have ha : a.val=q-2 := rfl
          have := ho.2
          omega
        simpa using congrArg e (Fin.ext he : e.symm j=b)
    · rintro (rfl|rfl)
      · exact hab.1
      · exact hab.2
  simpa [G,main.1,hword,a,b]

def prev {n : ℕ} (c : Fin n) : Fin n :=
  ⟨if c.val=0 then n-1 else c.val-1,by have := c.isLt; split <;> omega⟩

def after {n : ℕ} (c : Fin n) : Fin n :=
  ⟨(c.val+1)%n,Nat.mod_lt _ (by have := c.isLt; omega)⟩

theorem afterCases {n : ℕ} (c : Fin n) :
    (after c).val = if c.val+1=n then 0 else c.val+1 := by
  have := c.isLt
  change (c.val+1)%n = _
  split <;> rename_i h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

theorem probeStay {n : ℕ} (c a z : Fin n) (ha : c ≠ after a) (hz : c ≠ after z) :
    probe (a,z) (prev c) ↔ probe (a,z) c := by
  let base : Fin n := ⟨0,by have := c.isLt; omega⟩
  have fp := probeShape base (prev c) a z
  have fc := probeShape base c a z
  simp only [rotZero base _ rfl] at fp fc
  rw [fp,fc]
  have h₁ : c.val ≠ (after a).val := fun e => ha (Fin.ext e)
  have h₂ : c.val ≠ (after z).val := fun e => hz (Fin.ext e)
  rw [afterCases] at h₁ h₂
  have h₃ : (prev c).val = if c.val=0 then n-1 else c.val-1 := rfl
  rw [h₃]
  have := a.isLt
  have := z.isLt
  have := c.isLt
  split at h₁ <;> split at h₂ <;> split <;> (try split) <;> omega

theorem prevForcesConst {n : ℕ} {A : Type*} (S : Fin n → A) (c : Fin n)
    (p : ∀ i, S i=S c → S (prev i)=S c) : ∀ i, S i=S c := by
  have down (j : Fin n) (h : S j=S c) (k : ℕ) (i : Fin n) (eq : i.val+k=j.val) : S i=S c := by
    induction k generalizing i with
    | zero => exact (congrArg S (Fin.ext (by omega))).trans h
    | succ k ih =>
      let a : Fin n := ⟨i.val+1,by have := j.isLt; omega⟩
      have ea : a.val+k=j.val := by change i.val+1+k=j.val; omega
      have ep : prev a=i := by
        apply Fin.ext
        change (if i.val+1=0 then n-1 else i.val+1-1) = i.val
        simp
      simpa only [ep] using p a (ih a ea)
  let z : Fin n := ⟨0,by have := c.isLt; omega⟩
  have hz : S z=S c := down c rfl c.val z (Nat.zero_add _)
  intro i
  apply down (prev z) (p z hz) ((prev z).val-i.val) i
  have e : (prev z).val = n-1 := rfl
  have := i.isLt
  omega

theorem wordRuns {n q t : ℕ} (E : Probes n q) (hq : 0<q) (ok : limited (word E) t) :
    n ≤ 2*q*t := by
  classical
  let S := word E
  let D : Finset (Fin n) := (univ : Finset (Fin q)).biUnion fun j => {after (E j).1,after (E j).2}
  have keep (c : Fin n) (h : c∉D) : S (prev c)=S c := by
    ext j
    simp only [S, wordMem]
    rcases eq : E j with ⟨a,z⟩
    apply probeStay
    · intro he
      exact h (mem_biUnion.mpr ⟨j,mem_univ _,by simp [eq,he]⟩)
    · intro he
      exact h (mem_biUnion.mpr ⟨j,mem_univ _,by simp [eq,he]⟩)
  by_cases all : ∃ c, ∀ i, S i=S c
  · obtain ⟨c,hc⟩ := all
    have e : (fun i => S i=S c) = fun _ => True := funext fun i => propext ⟨fun _ => trivial,fun _ => hc i⟩
    have nt := ok (S c)
    rw [e] at nt
    have nt' : n≤t := by simpa [count,points] using nt
    exact nt'.trans (by simpa using Nat.mul_le_mul_right t (show 1≤2*q by omega))
  · let G := D.image S
    have agrees (c : Fin n) : S c ∈ G := by
      by_contra hn
      apply all
      refine ⟨c,prevForcesConst S c ?_⟩
      intro i eq
      have hi : i∉D := fun h => hn (mem_image.mpr ⟨i,h,eq⟩)
      exact (keep i hi).trans eq
    have h := coverBound S ok (R := n) (fun j => by
      have := card_le_card (subset_univ (points (fun c => j∈S c)))
      simpa [count] using this) ∅ G (fun c => Or.inr (agrees c))
    have cd : D.card ≤ q*2 := calc
      _ ≤ ∑ j : Fin q, ({after (E j).1,after (E j).2} : Finset _).card := card_biUnion_le
      _ ≤ ∑ _j : Fin q, (2:ℕ) := sum_le_sum fun _ _ => (card_insert_le _ _).trans (by simp)
      _ = _ := by simp
    have cg : G.card ≤ 2*q := card_image_le.trans (by simpa [Nat.mul_comm] using cd)
    exact (by simpa using h : n≤G.card*t).trans (Nat.mul_le_mul_right t cg)

theorem sumOverPriv {n q t : ℕ} (S : Words n q) (ok : limited S t) (I : Finset (Fin q))
    (missing : ∀ j, j∉I → ¬ ∃ c, S c={j}) :
    (∑ j, count (fun c => S c={j})) ≤ I.card*t := by
  classical
  calc
    _ = ∑ j ∈ I, count (fun c => S c={j}) := by
      apply (sum_subset (subset_univ I) _).symm
      intro j _ hj
      exact countNonempty (missing j hj)
    _ ≤ _ := by simpa using sum_le_sum (s := I) (fun j _ => ok {j})

theorem jointCount {n q t : ℕ} (hn : 0<n) (S : Words n q) (J : Fin q) (ok : limited S t)
    (lin : convex S) (priv : ∀ j ≠ J, ∃ c, S c={j}) :
    count (fun c => J∈S c ∧ (S c).card=2) ≤ 2*t := by
  classical
  let N := points (fun j : Fin q => j≠J ∧ ∃ c, S c={J,j})
  let f (i : Fin q) : Fin n := if h : i≠J then Classical.choose (priv i h) else ⟨0,hn⟩
  have fSpec (i : Fin q) (hi : i∈N) : S (f i)={i} := by
    have h := (pointsMem.mp hi).1
    simpa only [f,dite_eq_left h] using Classical.choose_spec (priv i h)
  by_cases neN : N.Nonempty
  · let Q := N.image f
    have neQ : Q.Nonempty := neN.image _
    let a := Q.min' neQ
    let z := Q.max' neQ
    obtain ⟨u,hu,ua⟩ := mem_image.mp (Q.min'_mem neQ)
    obtain ⟨v,hv,vz⟩ := mem_image.mp (Q.max'_mem neQ)
    obtain ⟨x,hx⟩ := (pointsMem.mp hu).2
    obtain ⟨y,hy⟩ := (pointsMem.mp hv).2
    have only : N ⊆ {u,v} := by
      intro j hj
      have jp : f j ∈ Q := mem_image_of_mem _ hj
      have aJ : f u ≤ f j := ua ▸ Q.min'_le _ jp
      have jZ : f j ≤ f v := vz ▸ Q.le_max' _ jp
      simp only [mem_insert,mem_singleton]
      by_contra! h
      have neq (i k : Fin q) (hi : i∈N) (hk : k∈N) (e : f i=f k) : i=k :=
        by simpa using (fSpec i hi).symm.trans ((congrArg S e).trans (fSpec k hk))
      have uJ : f u < f j := lt_of_le_of_ne aJ (fun e => h.1 (neq u j hu hj e).symm)
      have Jv : f j < f v := lt_of_le_of_ne jZ (fun e => h.2 (neq j v hj hv e))
      have xJ : x < f j := by
        by_contra! hp
        have hbad := lin u (f u) (f j) x uJ.le hp (by simp [fSpec u hu]) (by simp [hx])
        exact h.1 ((show u=j by simpa [fSpec j hj] using hbad).symm)
      have Jy : f j < y := by
        by_contra! hp
        have hbad := lin v y (f j) (f v) hp Jv.le (by simp [hy]) (by simp [fSpec v hv])
        exact h.2 ((show v=j by simpa [fSpec j hj] using hbad).symm)
      have hbad := lin J x (f j) y xJ.le Jy.le (by simp [hx]) (by simp [hy])
      exact (pointsMem.mp hj).1 ((show J=j by simpa [fSpec j hj] using hbad).symm)
    have every (c : Fin n) (h : J∈S c ∧ (S c).card=2) : S c={J,u} ∨ S c={J,v} := by
      have pos : 0 < ((S c).erase J).card := by rw [card_erase_of_mem h.1,h.2]; decide
      obtain ⟨j,hj⟩ := card_pos.mp pos
      have hJ := mem_erase.mp hj
      have eq : S c={J,j} := by
        symm
        apply eq_of_subset_of_card_le
        · intro i hi
          simp only [mem_insert,mem_singleton] at hi
          rcases hi with rfl|rfl
          · exact h.1
          · exact hJ.2
        · simp [h.2,hJ.1,Ne.symm hJ.1]
      have hj' := only (pointsMem.mpr ⟨hJ.1,⟨c,eq⟩⟩)
      simp only [mem_insert,mem_singleton] at hj'
      rcases hj' with rfl|rfl <;> tauto
    have sub : points (fun c => J∈S c ∧ (S c).card=2) ⊆
        points (fun c => S c={J,u}) ∪ points (fun c => S c={J,v}) := by
      intro c hc
      simpa only [mem_union,pointsMem] using every c (pointsMem.mp hc)
    have h := (card_le_card sub).trans (card_union_le _ _)
    change count _ ≤ count (fun c => S c={J,u}) + count (fun c => S c={J,v}) at h
    have := ok {J,u}
    have := ok {J,v}
    omega
  · rw [countNonempty]
    · omega
    · rintro ⟨c,h⟩
      have pos : 0 < ((S c).erase J).card := by rw [card_erase_of_mem h.1,h.2]; decide
      obtain ⟨j,hj⟩ := card_pos.mp pos
      have hJ := mem_erase.mp hj
      have eq : S c={J,j} := by
        symm
        apply eq_of_subset_of_card_le
        · intro i hi
          simp only [mem_insert,mem_singleton] at hi
          rcases hi with rfl|rfl
          · exact h.1
          · exact hJ.2
        · simp [h.2,hJ.1,Ne.symm hJ.1]
      exact neN ⟨j,pointsMem.mpr ⟨hJ.1,⟨c,eq⟩⟩⟩

theorem discountHalf {n q : ℕ} (S : Words n q) (J : Fin q)
    (no : ∀ c, S c≠{J}) :
    2*n + count (fun c => J∈S c) ≤
      2*count (fun c => S c=∅) + (∑ j, count (fun c => S c={j})) +
        (∑ j, count (fun c => j∈S c)) + count (fun c => J∈S c ∧ (S c).card=2) := by
  classical
  have pt (c : Fin n) :
      2 + (if J∈S c then 1 else 0) ≤
        2*(if S c=∅ then 1 else 0) + (∑ j : Fin q, if S c={j} then 1 else 0) +
          (S c).card + if J∈S c ∧ (S c).card=2 then 1 else 0 := by
    by_cases h : J∈S c
    · have hpos := card_pos.mpr ⟨J,h⟩
      have hne : (S c).card ≠ 1 := by
        intro he
        obtain ⟨j,hj⟩ := card_eq_one.mp he
        have e : J=j := by simpa [hj] using h
        exact no c (e ▸ hj)
      by_cases hh : (S c).card=2 <;> simp only [h,hh,true_and,ite_true,ite_false] <;> omega
    · simpa only [h,false_and,ite_false,add_zero] using halfPoint (S c)
  rw [← massEq]
  simp_rw [countSum]
  rw [sum_comm (s := (univ : Finset (Fin q))) (t := (univ : Finset (Fin n))),
    mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  have h : 2*n = ∑ c : Fin n, (2:ℕ) := by simp [Nat.mul_comm]
  rw [h,← sum_add_distrib]
  exact sum_le_sum fun c _ => pt c

theorem intermediate {n q R t m g d : ℕ} (hn : 0<n) (hR : R≤3*t)
    (hg : q=2*m+g) (cases : (g=0 ∧ d=0) ∨ (g=1 ∧ d=0) ∨ (g=2 ∧ d=1))
    (S : Words n q) (ok : limited S t) (per : ∀ j, count (fun c => j∈S c) ≤ R)
    (lin : convex S ∨ count (fun c => S c=∅)=0) :
    n ≤ m*R+(1+(q-m)+d)*t := by
  classical
  have z := ok ∅
  have sg := sumOverPriv S ok univ (by simp)
  simp only [card_univ,Fintype.card_fin] at sg
  have ms : (∑ j, count (fun c => j∈S c)) ≤ q*R := by
    simpa using sum_le_sum (s := (univ : Finset (Fin q))) (fun j _ => per j)
  have half := halfSum S
  have algebra : 2*(m*R+(1+(q-m)+d)*t)+g*R = q*R+q*t+(2+g+2*d)*t := by
    rw [show q-m=m+g by omega,hg]
    ring
  suffices 2*n+g*R ≤ q*R+q*t+(2+g+2*d)*t by omega
  have pad : g*R ≤ (2+g+2*d)*t := by
    rcases cases with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> simp [u,v] <;> omega
  by_cases zero : g=0
  · have dz : d=0 := by omega
    simp only [zero,dz,zero_mul,add_zero] at *
    omega
  rcases lin with lin|lin
  · by_cases all : ∀ j, ∃ c, S c={j}
    · have h := lineBound S ok per lin all (m := m) (by omega)
      have hd : (if m=q/2 then 0 else 1) = d := by split <;> omega
      rw [hd] at h
      omega
    · push_neg at all
      obtain ⟨J,HJ⟩ := all
      have sg1 := sumOverPriv S ok (univ.erase J) (fun i hi => by
        have he : i=J := by simpa using hi
        subst i
        exact fun ⟨c,h⟩ => HJ c h)
      simp only [card_erase_of_mem (mem_univ J),card_univ,Fintype.card_fin] at sg1
      have sgt : (∑ j, count (fun c => S c={j})) + t ≤ q*t := by
        have pos := J.isLt
        have e : q*t=(q-1)*t+t := by
          calc
            _ = ((q-1)+1)*t := by rw [show (q-1)+1=q by omega]
            _ = _ := by ring
        omega
      by_cases small : R≤2*t
      · have pad' : g*R+t ≤ (2+g+2*d)*t := by
          rcases cases with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> simp [u,v] <;> omega
        omega
      · by_cases rest : ∀ j ≠ J, ∃ c, S c={j}
        · have pairs := jointCount hn S J ok lin rest
          have half' := discountHalf S J HJ
          have omitCol : (∑ j, count (fun c => j∈S c)) + R ≤ q*R+count (fun c => J∈S c) := by
            have hj : J∈(univ : Finset (Fin q)) := mem_univ _
            have hh : (∑ j ∈ univ.erase J, count (fun c => j∈S c)) ≤ (q-1)*R := by
              simpa [card_erase_of_mem hj] using
                sum_le_sum (s := (univ : Finset (Fin q)).erase J) (fun j _ => per j)
            have he := sum_erase_add (univ : Finset (Fin q)) (fun j => count (fun c => j∈S c)) hj
            have hq : q=(q-1)+1 := by have := J.isLt; omega
            have et : q*R=(q-1)*R+R := by
              calc
                _ = ((q-1)+1)*R := congrArg (·*R) hq
                _ = _ := by ring
            omega
          have pad' : g*R+3*t ≤ R+(2+g+2*d)*t := by
            rcases cases with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> simp [u,v] <;> omega
          omega
        · push_neg at rest
          obtain ⟨K,hK,HK⟩ := rest
          have sg2 := sumOverPriv S ok ((univ.erase J).erase K) (fun i hi => by
            by_cases e : i=J
            · subst i; exact fun ⟨c,h⟩ => HJ c h
            · have he : i=K := by simpa [e] using hi
              subst i; exact fun ⟨c,h⟩ => HK c h)
          have hKmem : K∈(univ : Finset (Fin q)).erase J := by simp [hK]
          simp only [card_erase_of_mem hKmem,card_erase_of_mem (mem_univ J),card_univ,Fintype.card_fin] at sg2
          have hq : 2≤q := by
            have a := J.isLt
            have b := K.isLt
            have ne : J.val≠K.val := fun e => hK (Fin.ext e.symm)
            omega
          have ey : q*t=(q-1-1)*t+2*t := by
            calc
              _ = ((q-1-1)+2)*t := congrArg (·*t) (by omega)
              _ = _ := by ring
          omega
  · omega

def capacity (q t R : ℕ) :=
  t + q * min t R + (q/2) * min t (R-t) + ((q-1)/2) * min t (R-2*t)

theorem capacityLow {q t R : ℕ} (h : R≤t) : capacity q t R=t+q*R := by
  simp [capacity,min_eq_right h,show R-t=0 by omega,show R-2*t=0 by omega]

theorem capacityMid {q t R : ℕ} (h : t≤R) (hh : R≤2*t) :
    capacity q t R=(q/2)*R+(1+(q-q/2))*t := by
  have ee : q*t=(q-q/2)*t+(q/2)*t := by rw [← Nat.add_mul]; congr 1; omega
  have er : (q/2)*R=(q/2)*t+(q/2)*(R-t) := by rw [← Nat.mul_add]; congr 1; omega
  simp only [capacity,min_eq_left h,min_eq_right (show R-t≤t by omega),
    show R-2*t=0 by omega,min_eq_right (Nat.zero_le t),mul_zero,add_zero,Nat.add_mul,one_mul]
  omega

theorem capacityHigh {q t R : ℕ} (hq : 0<q) (h : 2*t≤R) (hh : R≤3*t) :
    let m := (q-1)/2
    let d := if q%2=0 then 1 else 0
    capacity q t R=m*R+(1+(q-m)+d)*t := by
  dsimp only
  let m := (q-1)/2
  let d := if q%2=0 then 1 else 0
  change capacity q t R=m*R+(1+(q-m)+d)*t
  have ey : q/2=m+d := by dsimp [m,d]; split <;> omega
  have ee : q*t=(q-m)*t+m*t := by rw [← Nat.add_mul]; congr 1; dsimp [m]; omega
  have er : m*R=2*(m*t)+m*(R-2*t) := by
    calc
      _ = m*(2*t+(R-2*t)) := congrArg (m*·) (by omega)
      _ = _ := by ring
  have ez : (q/2)*t=m*t+d*t := by rw [ey,Nat.add_mul]
  simp only [capacity,min_eq_left (show t≤R by omega),min_eq_left (show t≤R-t by omega),
    min_eq_right (show R-2*t≤t by omega),Nat.add_mul,one_mul]
  change t+q*t+(q/2)*t+m*(R-2*t)=_
  omega

theorem capacityMax {q t R : ℕ} (hq : 0<q) (h : 3*t≤R) : capacity q t R=2*q*t := by
  simp only [capacity,min_eq_left (show t≤R by omega),min_eq_left (show t≤R-t by omega),
    min_eq_left (show t≤R-2*t by omega)]
  calc
    _ = (1+q+q/2+(q-1)/2)*t := by ring
    _ = _ := by congr 1; omega

theorem capNec {n q t R : ℕ} (hn : 0<n) (hq : 0<q) (E : Probes n q)
    (ok : limited (word E) t) (per : ∀ j, count (fun c => j∈word E c) ≤ R) :
    n≤capacity q t R := by
  classical
  by_cases hh : R≤t
  · rw [capacityLow hh]
    have := onSum (word E)
    have := ok ∅
    have hm : (∑ j, count (fun c => j∈word E c)) ≤ q*R := by
      simpa using sum_le_sum (s := (univ : Finset (Fin q))) (fun j _ => per j)
    omega
  by_cases hh' : 3*t≤R
  · rw [capacityMax hq hh']
    exact wordRuns E hq ok
  obtain ⟨S,hs,hper,hl⟩ : ∃ S : Words n q, limited S t ∧
      (∀ j, count (fun c => j∈S c) ≤ R) ∧ (convex S ∨ count (fun c => S c=∅)=0) := by
    by_cases h : ∃ c, word E c=∅
    · obtain ⟨b,hb⟩ := h
      refine ⟨fun c => word E ((turn b).symm c),limitedPull _ _ ok,fun j => ?_,
        Or.inl (wordConvex E b hb)⟩
      rw [countPull _ (fun c => j∈word E c)]
      exact per j
    · exact ⟨word E,ok,per,Or.inr (countNonempty h)⟩
  by_cases hm : R≤2*t
  · rw [capacityMid (by omega) hm]
    simpa only [add_zero] using intermediate hn (by omega) (m := q/2) (g := q%2) (d := 0)
      (by omega) (by omega) S hs hper hl
  · rw [capacityHigh hq (by omega) (by omega)]
    exact intermediate hn (by omega) (g := if q%2=0 then 2 else 1)
      (by split <;> omega) (by split <;> omega) S hs hper hl

theorem trimRange (f : ℕ → ℕ) (k d : ℕ) (bound : d ≤ ∑ i ∈ range k, f i) :
    ∃ v : ℕ → ℕ, (∀ i < k, v i ≤ f i) ∧ (∑ i ∈ range k, v i)=d := by
  induction k generalizing d with
  | zero =>
    have hd : d=0 := by simpa using bound
    subst d
    exact ⟨fun _ => 0,fun _ _ => Nat.zero_le _,by simp⟩
  | succ k ih =>
    rw [sum_range_succ] at bound
    let m := min d (f k)
    have hm : d-m ≤ ∑ i ∈ range k, f i := by
      dsimp [m]
      omega
    obtain ⟨v,hv,sv⟩ := ih (d-m) hm
    let w : ℕ → ℕ := fun i => if i=k then m else v i
    refine ⟨w,fun i hi => ?_,?_⟩
    · by_cases eq : i=k
      · subst i; simp [w,m]
      · simpa [w,eq] using hv i (by omega)
    · rw [sum_range_succ]
      have hsum : (∑ i ∈ range k,w i) = d-m := by
        rw [← sv]
        apply sum_congr rfl
        intro i hi
        simp [w,ne_of_lt (mem_range.mp hi)]
      simp only [hsum,w,ite_eq_left rfl]
      exact Nat.sub_add_cancel (min_le_left _ _)

theorem sumAlt (a b k : ℕ) :
    (∑ i ∈ range k, if i%2=0 then a else b) = ((k+1)/2)*a+(k/2)*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    by_cases h : k%2=0
    · have h₁ : (k+1+1)/2=(k+1)/2+1 := by omega
      have h₂ : (k+1)/2=k/2 := by omega
      simp only [ite_eq_left h,Nat.succ_eq_add_one]
      rw [h₁,h₂,Nat.add_mul,one_mul]
      omega
    · have h₁ : (k+1+1)/2=(k+1)/2 := by omega
      have h₂ : (k+1)/2=k/2+1 := by omega
      simp only [ite_eq_right h,Nat.succ_eq_add_one]
      rw [h₁]
      conv_rhs => rw [show (k+1)/2*b=(k/2+1)*b by rw [h₂]]
      rw [Nat.add_mul,one_mul]
      omega

def overlaps (q t R i : ℕ) := if i+1<q then
  if i%2=0 then min t (R-t) else min t (R-2*t) else 0

theorem overlapSum {q t R : ℕ} (hq : 0<q) :
    (∑ i ∈ range q, overlaps q t R i) =
      (q/2)*min t (R-t)+((q-1)/2)*min t (R-2*t) := by
  have eq : q-1+1=q := by omega
  have hs := sum_range_succ (f := overlaps q t R) (n := q-1)
  rw [eq] at hs
  rw [hs,show overlaps q t R (q-1)=0 by simp [overlaps,eq],add_zero]
  have same : (∑ i ∈ range (q-1), overlaps q t R i) =
      ∑ i ∈ range (q-1), if i%2=0 then min t (R-t) else min t (R-2*t) := by
    apply sum_congr rfl
    intro i hi
    unfold overlaps
    rw [ite_eq_left (show i+1<q by have := mem_range.mp hi; omega)]
  rw [same,sumAlt,eq]

def incoming (u : ℕ → ℕ) (i : ℕ) := if i=0 then 0 else u (i-1)

theorem overlapBounds {q t R : ℕ} (hR : t≤R) {u : ℕ → ℕ}
    (hu : ∀ i < q, u i ≤ overlaps q t R i) :
    ∀ i < q, t+u i+incoming u i ≤ R := by
  intro i hi
  let a := min t (R-t)
  let b := min t (R-2*t)
  have total : t+a+b≤R := by
    dsimp [a,b]
    omega
  have h (j : ℕ) (hj : j<q) : u j ≤ if j%2=0 then a else b := by
    apply (hu j hj).trans
    unfold overlaps
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have h₁ := h i hi
  by_cases zero : i=0
  · subst i
    simp [incoming] at h₁ ⊢
    omega
  · have h₂ := h (i-1) (by omega)
    simp only [incoming,ite_eq_right zero]
    by_cases even : i%2=0
    · simp only [ite_eq_left even,ite_eq_right (show ¬ (i-1)%2=0 by omega)] at h₁ h₂
      omega
    · simp only [ite_eq_right even,ite_eq_left (show (i-1)%2=0 by omega)] at h₁ h₂
      omega

def blockStart (z : ℕ) (s u : ℕ → ℕ) (i : ℕ) := z + ∑ j ∈ range i, (s j+u j)

theorem prefixStep (z : ℕ) (s u : ℕ → ℕ) (i : ℕ) :
    blockStart z s u (i+1) = blockStart z s u i+s i+u i := by
  unfold blockStart
  rw [sum_range_succ]
  omega

theorem prefixMono (z : ℕ) (s u : ℕ → ℕ) : Monotone (blockStart z s u) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [prefixStep]
  omega

theorem partitionIndex (P : ℕ → ℕ) (x q : ℕ) (h₀ : P 0≤x) (hq : x<P q) :
    ∃ i < q, P i ≤ x ∧ x < P (i+1) := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h : x<P q
    · obtain ⟨i,hi,lo,up⟩ := ih h
      exact ⟨i,by omega,lo,up⟩
    · exact ⟨q,by omega,by omega,hq⟩

theorem startCount {n : ℕ} (z : ℕ) (hz : z≤n) :
    count (fun c : Fin n => c.val < z)=z := by
  classical
  conv_rhs => rw [←card_range z]
  unfold count
  apply card_bij (fun i _ => i.val)
  · exact fun i hi => mem_range.mpr (pointsMem.mp hi)
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    have h := mem_range.mp hj
    exact ⟨⟨j,by omega⟩,pointsMem.mpr h,rfl⟩

theorem halfOpenCount {n : ℕ} (lo hi : ℕ) (hlo : 0<lo) (h : lo≤hi) (hn : hi≤n) :
    count (fun c : Fin n => lo ≤ c.val ∧ c.val < hi) = hi-lo := by
  have h' (c : Fin n) : (lo ≤ c.val ∧ c.val < hi) ↔ (lo-1 < c.val ∧ c.val ≤ hi-1) := by omega
  rw [funext fun c => propext (h' c),intervalCount _ _ (by omega)]
  omega

theorem incomingSum (u : ℕ → ℕ) (q : ℕ) :
    (∑ i ∈ range (q+1), incoming u i) = ∑ i ∈ range q,u i := by
  induction q with
  | zero => simp [incoming]
  | succ q ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    simp [incoming]

theorem layout {n q t : ℕ} (hq : 0<q) (z : ℕ) (s u : ℕ → ℕ)
    (zpos : 0<z) (zt : z≤t) (sl : ∀ i < q, s i≤t) (ul : ∀ i < q, u i≤t)
    (last : u (q-1)=0) (total : blockStart z s u q=n) :
    ∃ E : Probes n q, limited (word E) t ∧
      ∀ j, count (probe (E j)) = s j.val+u j.val+incoming u j.val := by
  classical
  let P := blockStart z s u
  let L (i : ℕ) := P i-incoming u i
  have po : P 0=z := by simp [P,blockStart]
  have pm : Monotone P := prefixMono z s u
  have stepP (i : ℕ) : P (i+1)=P i+s i+u i := prefixStep z s u i
  have lzero : L 0=z := by simp [L,incoming,po]
  have lsucc (i : ℕ) : L (i+1)=P i+s i := by
    simp only [L,incoming,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
    have := stepP i
    omega
  have yl (i : ℕ) : z≤L i := by
    cases i with
    | zero => rw [lzero]
    | succ i =>
      rw [lsucc]
      have h := pm (Nat.zero_le i)
      omega
  have lp (i : ℕ) : L i≤P i := Nat.sub_le _ _
  have qtot : P q=n := total
  have zp : z≤n := by have := pm (Nat.zero_le q); omega
  have nd (j : Fin q) : P (j.val+1) ≤ n := qtot ▸ pm (by have := j.isLt; omega)
  have lh (j : Fin q) : L j.val≤P (j.val+1) := (lp _).trans (pm (by omega))
  let E : Probes n q := fun j =>
    (⟨P (j.val+1)-1,by have := nd j; have := lh j; have := yl j.val; omega⟩,
     ⟨L j.val-1,by have := nd j; have := lh j; have := yl j.val; omega⟩)
  have hn : 0<n := by omega
  let base : Fin n := ⟨0,hn⟩
  have read (j : Fin q) (c : Fin n) : j∈word E c ↔ L j.val≤c.val ∧ c.val<P (j.val+1) := by
    rw [wordMem]
    change probe (E j) c ↔ _
    have form := probeShape base c (E j).1 (E j).2
    have ll := lh j
    have zs := yl j.val
    simp only [rotZero base _ rfl, E] at form
    rw [form]
    simp only [ite_eq_left (show L j.val-1≤P (j.val+1)-1 by omega)]
    omega
  have ar (j : Fin q) : count (probe (E j)) = s j.val+u j.val+incoming u j.val := by
    have er : probe (E j) = fun c => L j.val≤c.val ∧ c.val<P (j.val+1) :=
      funext fun c => propext ((wordMem E c j).symm.trans (read j c))
    rw [er,halfOpenCount _ _ (by have := yl j.val; omega) (lh j) (nd j)]
    have eqL : P j.val=L j.val+incoming u j.val := by
      cases h : j.val with
      | zero => simp [L,incoming,h]
      | succ k =>
        simp only [L,incoming,h,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
        rw [stepP k]
        omega
    have := stepP j.val
    omega
  refine ⟨E,?_,ar⟩
  have forms (c : Fin n) :
      (word E c=∅ ∧ c.val<z) ∨
      (∃ i : Fin q, word E c={i} ∧ P i.val≤c.val ∧ c.val<P i.val+s i.val) ∨
      (∃ (i j : Fin q), j.val=i.val+1 ∧ word E c={i,j} ∧
        P i.val+s i.val≤c.val ∧ c.val<P (i.val+1)) := by
    by_cases h : c.val<z
    · left
      refine ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun j hj => ?_),h⟩
      have := (read j c).mp hj
      have := yl j.val
      omega
    · right
      obtain ⟨k,hk,hlo,hhi⟩ := partitionIndex P c.val q (by omega) (by rw [qtot]; exact c.isLt)
      let i : Fin q := ⟨k,hk⟩
      have ist : i∈word E c := (read i c).mpr ⟨(lp k).trans hlo,hhi⟩
      have none (j : Fin q) (nj : j∈word E c) : j.val=k ∨ j.val=k+1 := by
        have hh := (read j c).mp nj
        by_contra! hne
        by_cases ord : j.val<k
        · have e := pm (show j.val+1≤k by omega)
          omega
        · have e := pm (show k+1≤j.val-1 by omega)
          have ex : L j.val=P (j.val-1)+s (j.val-1) := by
            have eq : j.val-1+1=j.val := by omega
            simpa only [eq] using lsucc (j.val-1)
          omega
      by_cases endS : c.val<P k+s k
      · left
        refine ⟨i,?_,hlo,endS⟩
        ext j
        simp only [mem_singleton]
        constructor
        · intro hj
          rcases none j hj with h₁|h₂
          · exact Fin.ext h₁
          · have hh := (read j c).mp hj
            rw [h₂,lsucc] at hh
            omega
        · rintro rfl
          exact ist
      · right
        have next : k+1<q := by
          by_contra h
          have lk : k=q-1 := by omega
          have hu : u k=0 := by rw [lk,last]
          have := stepP k
          omega
        let j : Fin q := ⟨k+1,next⟩
        have jst : j∈word E c := (read j c).mpr (by
          change L (k+1)≤c.val ∧ c.val<P (k+1+1)
          rw [lsucc]
          exact ⟨by omega,lt_of_lt_of_le hhi (pm (by omega))⟩)
        refine ⟨i,j,rfl,?_,by change P k+s k≤c.val; omega,hhi⟩
        ext v
        simp only [mem_insert,mem_singleton]
        exact ⟨fun hv => (none v hv).imp Fin.ext Fin.ext,fun h => by rcases h with rfl|rfl <;> assumption⟩
  intro w
  by_cases used : ∃ c, word E c=w
  · obtain ⟨c,rfl⟩ := used
    rcases forms c with ⟨w0,_⟩|⟨i,wi,_,_⟩|⟨i,j,ji,wij,_,_⟩
    · have sub : ∀ x, word E x=word E c → x.val<z := by
        intro x hx
        rw [w0] at hx
        rcases forms x with ex|⟨k,ek,_,_⟩|⟨k,v,_,ev,_,_⟩
        · exact ex.2
        · simp [ek] at hx
        · simp [ev] at hx
      exact (countMono sub).trans ((startCount z zp).le.trans zt)
    · have hi : P i.val+s i.val≤n := by have := stepP i.val; have := nd i; omega
      have sub : ∀ x, word E x=word E c → P i.val≤x.val ∧ x.val<P i.val+s i.val := by
        intro x hx
        rw [wi] at hx
        rcases forms x with ⟨e,_⟩|⟨k,ek,lo,up⟩|⟨k,v,vk,ev,_,_⟩
        · simp [e] at hx
        · have h : k=i := by simpa [ek] using hx
          subst k
          exact ⟨lo,up⟩
        · have hk : k=i := by
            have h : k ∈ word E x := by simp [ev]
            simpa [hx] using h
          have hv : v=i := by
            have h : v ∈ word E x := by simp [ev]
            simpa [hx] using h
          subst k
          subst v
          omega
      refine (countMono sub).trans ?_
      rw [halfOpenCount _ _ (by have := yl i.val; have := lp i.val; omega) (by omega) hi]
      simpa using sl i.val i.isLt
    · have sub : ∀ x, word E x=word E c → P i.val+s i.val≤x.val ∧ x.val<P (i.val+1) := by
        intro x hx
        rw [wij] at hx
        rcases forms x with ⟨e,_⟩|⟨k,ek,_,_⟩|⟨k,v,vk,ev,lo,up⟩
        · have hh : i∈word E x := by simp [hx]
          simp [e] at hh
        · have h₁ : i=k := by
            have hh : i∈word E x := by simp [hx]
            simpa [ek] using hh
          have h₂ : j=k := by
            have hh : j∈word E x := by simp [hx]
            simpa [ek] using hh
          subst i
          subst j
          omega
        · have ki : k=i ∨ k=j := by
            have hh : k∈word E x := by simp [ev]
            simpa only [hx,mem_insert,mem_singleton] using hh
          have ik : i=k ∨ i=v := by
            have hh : i∈word E x := by simp [hx]
            simpa only [ev,mem_insert,mem_singleton] using hh
          have eq : k=i := by
            rcases ki with h|h
            · exact h
            · rcases ik with h'|h'
              · exact h'.symm
              · subst k
                subst v
                omega
          subst k
          exact ⟨lo,up⟩
      refine (countMono sub).trans ?_
      rw [halfOpenCount _ _ (by have := yl i.val; have := lp i.val; omega) (by have := stepP i.val; omega) (nd i)]
      have := stepP i.val
      have := ul i.val i.isLt
      omega
  · rw [countNonempty used]
    exact Nat.zero_le _

theorem layoutTotal {q : ℕ} (hq : 0<q) (s u : ℕ → ℕ) (last : u (q-1)=0) :
    (∑ j : Fin q, (s j.val+u j.val+incoming u j.val)) =
      (∑ i ∈ range q,s i) + 2*(∑ i ∈ range q,u i) := by
  have e : q-1+1=q := by omega
  have a := incomingSum u (q-1)
  have b := sum_range_succ (f := u) (n := q-1)
  rw [e] at a b
  rw [last,add_zero] at b
  rw [Fin.sum_univ_eq_sum_range (fun i => s i+u i+incoming u i),
    sum_add_distrib,sum_add_distrib,a,← b]
  omega

def arcWorks (n q t R B : ℕ) :=
  ∃ E : Probes n q, (∀ j, reach (E j)≤R) ∧ (∑ j, reach (E j))≤B ∧ limited (word E) t

theorem fromLayout {n q t R B : ℕ} (hq : 0<q) (z : ℕ) (s u : ℕ → ℕ)
    (zpos : 0<z) (zt : z≤t) (sl : ∀ i < q, s i≤t) (ul : ∀ i < q, u i≤t)
    (last : u (q-1)=0) (total : blockStart z s u q=n)
    (columns : ∀ i < q, s i+u i+incoming u i≤R)
    (budget : (∑ i ∈ range q,s i)+2*(∑ i ∈ range q,u i)≤B) :
    arcWorks n q t R B := by
  obtain ⟨E,ok,cols⟩ := layout hq z s u zpos zt sl ul last total
  have h (j : Fin q) : reach (E j) ≤ s j.val+u j.val+incoming u j.val := by
    have hc : count (probe (E j))=dist (E j).2 (E j).1 := probeCount _ _
    rw [← cols j,hc]
    exact min_le_left _ _
  refine ⟨E,fun j => (h j).trans (columns j.val j.isLt),?_,ok⟩
  apply (sum_le_sum (fun j (_ : j∈univ) => h j)).trans
  rwa [layoutTotal hq s u last]

theorem arcSuff {n q t R B : ℕ} (hn : 0<n) (hq : 0<q) (ht : 0<t)
    (hc : n≤capacity q t R) (hB : n≤t+B) (h2B : 2*n≤(q+2)*t+B) :
    arcWorks n q t R B := by
  by_cases low : n≤t+q*min t R
  · let z := min n t
    let d := n-z
    obtain ⟨s,hs,ns⟩ := trimRange (fun _ => min t R) q d (by simp; dsimp [d,z]; omega)
    have hz : 0<z := by dsimp [z]; omega
    have hb : d≤B := by dsimp [d,z]; omega
    have hzt : z≤t := min_le_right _ _
    have eq : z+d=n := by dsimp [d,z]; omega
    apply fromLayout hq z s (fun _ => 0) hz hzt (fun i hi => (hs i hi).trans (min_le_left _ _))
      (fun _ _ => Nat.zero_le _) rfl
    · simpa only [blockStart,add_zero,ns] using eq
    · intro i hi
      simpa [incoming] using (hs i hi).trans (min_le_right t R)
    · simpa [ns] using hb
  · have tr : t<R := by
      by_contra htR
      rw [capacityLow (by omega)] at hc
      simp only [min_eq_right (show R≤t by omega)] at low
      omega
    have lt : t+q*t<n := by simp only [min_eq_left tr.le] at low; omega
    let d := n-(t+q*t)
    obtain ⟨u,hu,nu⟩ := trimRange (overlaps q t R) q d (by
      rw [overlapSum hq]
      simp only [capacity,min_eq_left tr.le] at hc
      dsimp [d]
      omega)
    have ul (i : ℕ) (hi : i<q) : u i≤t := by
      apply (hu i hi).trans
      unfold overlaps
      split
      · split <;> exact min_le_left _ _
      · exact Nat.zero_le _
    have last : u (q-1)=0 := by
      have h := hu (q-1) (by omega)
      simp [overlaps,show q-1+1=q by omega] at h
      exact h
    have eq : t+q*t+d=n := by dsimp [d]; omega
    apply fromLayout hq t (fun _ => t) u ht le_rfl (fun _ _ => le_rfl) ul last
    · simpa [blockStart,sum_add_distrib,nu,Nat.add_assoc] using eq
    · exact overlapBounds tr.le hu
    · rw [show (q+2)*t=q*t+2*t by ring] at h2B
      simp only [sum_const,card_range,nsmul_eq_mul,nu]
      change q*t+2*d≤B
      omega

theorem arcExact {n q t R B : ℕ} (hn : 0<n) (hq : 0<q) (ht : 0<t) :
    arcWorks n q t R B ↔ n≤capacity q t R ∧ n≤t+B ∧ 2*n≤(q+2)*t+B := by
  classical
  constructor
  · rintro ⟨E,per,budget,ok⟩
    let S := word (norm E)
    have oks := normLimited E ok
    have caps (j : Fin q) : count (fun c => j∈S c) ≤ R := (normCount E j).trans_le (per j)
    have sumB : (∑ j : Fin q, count (fun c => j∈S c)) ≤ B := by simpa only [S,normCount] using budget
    have emp : count (fun c => S c=∅) ≤ t := oks ∅
    have sing := sumOverPriv S oks univ (by simp)
    simp only [card_univ,Fintype.card_fin] at sing
    have h1 := onSum S
    have h2 := halfSum S
    refine ⟨capNec hn hq (norm E) oks caps,by omega,?_⟩
    rw [show (q+2)*t=q*t+2*t by ring]
    omega
  · rintro ⟨h,hB,h2⟩
    exact arcSuff hn hq ht h hB h2

def hitWorks (b l n q t R B : ℕ) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ E : Probes n q, (∀ j, reach (E j)≤R) ∧ (∑ j, reach (E j))≤B ∧
    ∀ x : Fin q → Bool, (univ.filter (fun c : Fin n =>
      ∀ j, (x j=true ↔ hit b l c (E j)))).card ≤ t

theorem hitToArc {b l n q t R B : ℕ} (hb : 0<b) (hl : 2≤l) :
    hitWorks b l n q t R B ↔ arcWorks n q t R B := by
  classical
  have atj (E : Probes n q) (c : Fin n) (j : Fin q) : hit b l c (E j) ↔ j∈word E c :=
    (hitOrder hb hl c (E j).1 (E j).2).trans (wordMem E c j).symm
  have fiber (E : Probes n q) (x : Fin q → Bool) (w : Finset (Fin q))
      (h : ∀ j, (x j=true ↔ j∈w)) :
      points (fun c => ∀ j, (x j=true ↔ hit b l c (E j))) =
        points (fun c => word E c=w) := by
    ext c
    simp only [pointsMem,atj,h]
    exact ⟨fun h => Finset.ext fun j => (h j).symm,fun h j => by rw [h]⟩
  constructor
  · rintro ⟨E,per,B,ok⟩
    refine ⟨E,per,B,fun w => ?_⟩
    let x (j : Fin q) : Bool := if j∈w then true else false
    have eq : ∀ j, (x j=true ↔ j∈w) := by intro j; by_cases h : j∈w <;> simp [x,h]
    have h := ok x
    change (points (fun c => ∀ j, (x j=true ↔ hit b l c (E j)))).card≤t at h
    rwa [fiber E x w eq] at h
  · rintro ⟨E,per,B,ok⟩
    refine ⟨E,per,B,fun x => ?_⟩
    let w := points (fun j => x j=true)
    have eq (j : Fin q) : x j=true ↔ j∈w := (pointsMem (P := fun j => x j=true)).symm
    change (points (fun c => ∀ j, (x j=true ↔ hit b l c (E j)))).card≤t
    rw [fiber E x w eq]
    exact ok w

end PEqualNP.Outside.L_lib_2749_aux

open PEqualNP.Outside.L_lib_2749_aux in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_2749 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ b l : ℕ, 0 < b → 2 ≤ l →
  let hit := fun (s : ℕ) (cut : Fin s) (e : Fin s × Fin s) =>
    let p := b+l
    let D := s*p+b
    let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
    let C := ℕ → ℕ → Fin 3
    let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
    let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
      (f x y).val = (x+y) % 3
    let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
    let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
    let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
    let around := fun (f : C) (x y : ℕ) =>
      hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
    let F := Fin s × Fin s
    let V := F → ℤ
    let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
      ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
    let J := Fin s
    let W := J → ℤ
    let layout := Bool × J
    let answers := fun (v : layout) (w : W) => fits (fun h =>
      ∑ j : J,
        let r := (j.val + s - v.2.val) % s
        let k := if v.1 then s-1-r else r
        if h.1.val = k ∧ h.2.val = s-1-k then w j else 0)
    e.1 ≠ e.2 ∧
      answers (false,cut) (fun j => if j = e.1 then -1 else if j = e.2 then 1 else 0)
  let reach := fun (s : ℕ) (e : Fin s × Fin s) =>
    min ((e.1.val+s-e.2.val)%s) ((e.2.val+s-e.1.val)%s)
  let works := fun (n q t B : ℕ) (R : Fin q → ℕ) =>
    ∃ E : Fin q → Fin n × Fin n,
      (∀ j, reach n (E j) ≤ R j) ∧ (∑ j, reach n (E j)) ≤ B ∧
      ∀ x : Fin q → Bool, (Finset.univ.filter (fun c : Fin n =>
        ∀ j, (x j = true ↔ hit n c (E j)))).card ≤ t
  ∀ n q t R B : ℕ, 0 < n → 0 < q → 0 < t →
    let cap := t + q * min t R + (q/2) * min t (R-t) +
      ((q-1)/2) * min t (R-2*t)
    works n q t B (fun _ => R) ↔
      n ≤ cap ∧ n ≤ t+B ∧ 2*n ≤ (q+2)*t+B := by
  classical
  dsimp only
  intro b l hb hl n q t R B hn hq ht
  have eq := (hitToArc (n := n) (q := q) (t := t) (R := R) (B := B) hb hl).trans (arcExact hn hq ht)
  unfold hitWorks hit answers fits legal mesh rim around hx vy step rot reach
    PEqualNP.Outside.L_lib_2749_aux.dist corner capacity at eq
  convert eq using 1 <;> congr! <;> apply Subsingleton.elim
