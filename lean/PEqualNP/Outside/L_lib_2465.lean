import Mathlib
import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype

namespace PEqualNP.Outside.L_lib_2465

namespace MeshCriterion
open Finset

abbrev Coloring := ℕ → ℕ → Fin 3
def step (a c : Fin 3) : ℤ := if (a.val+1)%3=c.val then 1 else -1
def path (v : ℕ → Fin 3) (x n : ℕ) : ℤ :=
  ∑ i ∈ range n, step (v (x+i)) (v (x+i+1))
def east (f : Coloring) (x y w : ℕ) := path (fun i => f i y) x w
def north (f : Coloring) (x y h : ℕ) := path (f x) y h
def circ (f : Coloring) (x y w h : ℕ) :=
  east f x y w + north f (x+w) y h - east f x (y+h) w - north f x y h

theorem path_add (v : ℕ → Fin 3) (x a b : ℕ) :
    path v x (a+b)=path v x a+path v (x+a) b := by
  simp only [path,sum_range_add,Nat.add_assoc]

theorem splitX (f : Coloring) (x y a b h : ℕ) :
    circ f x y (a+b) h = circ f x y a h + circ f (x+a) y b h := by
  simp only [circ,east,path_add,Nat.add_assoc]
  ring

theorem splitY (f : Coloring) (x y w a b : ℕ) :
    circ f x y w (a+b) = circ f x y w a + circ f x (y+a) w b := by
  simp only [circ,north,path_add,Nat.add_assoc]
  ring

theorem tiledX (f : Coloring) (x y w h n : ℕ) :
    circ f x y (n*w) h=∑ i ∈ range n, circ f (x+i*w) y w h := by
  induction n with
  | zero => simp [circ,east,path]
  | succ n ih => rw [Nat.succ_mul,splitX,ih,sum_range_succ]

theorem tiledY (f : Coloring) (x y w h n : ℕ) :
    circ f x y w (n*h)=∑ i ∈ range n, circ f x (y+i*h) w h := by
  induction n with
  | zero => simp [circ,north,path]
  | succ n ih => rw [Nat.succ_mul,splitY,ih,sum_range_succ]

def mesh (p b x y : ℕ) := x%p ≤ b ∨ y%p ≤ b
def legal (D p b : ℕ) (f : Coloring) := ∀ x ≤ D, ∀ y ≤ D, mesh p b x y →
    (x < D → mesh p b (x+1) y → f x y≠f (x+1) y) ∧
    (y < D → mesh p b x (y+1) → f x y≠f x (y+1))
def rim (D : ℕ) (f : Coloring) := ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val=(x+y)%3

theorem square : ∀ a b c d : Fin 3, a≠b → b≠c → d≠c → a≠d →
    step a b + step b c - step d c - step a d=0 := by decide

theorem solid {D p b} {f : Coloring} (law : legal D p b f) {x y w h : ℕ}
    (bx : x+w ≤ D) (by' : y+h ≤ D)
    (cells : ∀ i ≤ w, ∀ j ≤ h, mesh p b (x+i) (y+j)) : circ f x y w h=0 := by
  have unit (i j : ℕ) (hi : i < w) (hj : j < h) : circ f (x+i) (y+j) 1 1=0 := by
    have c00:=cells i (by omega) j (by omega)
    have c10:=cells (i+1) (by omega) j (by omega)
    have c01:=cells i (by omega) (j+1) (by omega)
    have c11:=cells (i+1) (by omega) (j+1) (by omega)
    simp only [← Nat.add_assoc] at c10 c01 c11
    have a:=law (x+i) (by omega) (y+j) (by omega) c00
    have d:=law (x+i) (by omega) (y+j+1) (by omega) c01
    have b':=law (x+i+1) (by omega) (y+j) (by omega) c10
    simpa [circ,east,north,path] using square _ _ _ _ (a.1 (by omega) c10)
      (b'.2 (by omega) c11) (d.1 (by omega) c11) (a.2 (by omega) c01)
  calc
    circ f x y w h = ∑ i ∈ range w, circ f (x+i) y 1 h := by simpa using tiledX f x y 1 h w
    _ = 0 := by
      apply sum_eq_zero
      intro i hi
      calc
        circ f (x+i) y 1 h = ∑ j ∈ range h, circ f (x+i) (y+j) 1 1 := by
          simpa using tiledY f (x+i) y 1 1 h
        _ = 0 := sum_eq_zero (fun j hj => unit i j (mem_range.mp hi) (mem_range.mp hj))

theorem xstrip {D p b} {f : Coloring} (law : legal D p b f) (bp : b < p)
    {i y h : ℕ} (bx : i*p+b ≤ D) (by' : y+h ≤ D) : circ f (i*p) y b h=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inl (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hu bp)] using hu)

theorem ystrip {D p b} {f : Coloring} (law : legal D p b f) (bp : b < p)
    {x j w : ℕ} (bx : x+w ≤ D) (by' : j*p+b ≤ D) : circ f x (j*p) w b=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inr (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hv bp)] using hv)

theorem coarse {D p b l} {f : Coloring} (law : legal D p b f) (bp : b < p)
    (hp : p=b+l) {i j : ℕ} (bx : i*p+p ≤ D) (by' : j*p+p ≤ D) :
    circ f (i*p) (j*p) p p=circ f (i*p+b) (j*p+b) l l := by
  rw [show circ f (i*p) (j*p) p p=circ f (i*p) (j*p) b p+circ f (i*p+b) (j*p) l p
    from hp ▸ splitX f (i*p) (j*p) b l p]
  rw [xstrip law bp (by omega) by',zero_add]
  calc
    circ f (i*p+b) (j*p) l p = circ f (i*p+b) (j*p) l b + circ f (i*p+b) (j*p+b) l l := by
      conv_lhs => arg 5; rw [hp]
      exact splitY ..
    _ = _ := by rw [ystrip law bp (by omega) (by omega),zero_add]

theorem path_bounds (v : ℕ → Fin 3) (x n : ℕ) : -(n:ℤ) ≤ path v x n ∧ path v x n ≤ n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [show n+1=n+1 by rfl,path_add]
    have h : path v (x+n) 1=-1 ∨ path v (x+n) 1=1 := by
      simp only [path,sum_range_one,Nat.add_zero,step]
      split <;> simp
    push_cast
    omega

theorem affine_path (v : ℕ → Fin 3) (o x n : ℕ)
    (aff : ∀ i ≤ n, (v (x+i)).val=(x+i+o)%3) : path v x n=n := by
  have unit (i : ℕ) (hi : i < n) : step (v (x+i)) (v (x+i+1))=1 := by
    have a:=aff i (by omega)
    have c:=aff (i+1) (by omega)
    simp only [← Nat.add_assoc] at c
    unfold step
    rw [a,c]
    split <;> omega
  simp [path,sum_congr rfl (fun i hi => unit i (mem_range.mp hi))]

theorem dim_bound {s i : ℕ} (p b : ℕ) (hi : i < s) : i*p+p ≤ s*p+b := by
  have h:=Nat.mul_le_mul_right p (show i+1 ≤ s by omega)
  rw [Nat.succ_mul] at h
  omega

theorem row_sum {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (bp : b < p) (hp : p=b+l) {j : ℕ} (hj : j < s) :
    circ f 0 (j*p) (s*p+b) p =
      ∑ i : Fin s, circ f (i.val*p+b) (j*p+b) l l := by
  rw [splitX,tiledX]
  simp only [Nat.zero_add]
  rw [xstrip law bp (by omega) (dim_bound p b hj),add_zero,
    Fin.sum_univ_eq_sum_range (fun i => circ f (i*p+b) (j*p+b) l l) s]
  apply sum_congr rfl
  intro i hi
  exact coarse law bp hp (dim_bound p b (mem_range.mp hi)) (dim_bound p b hj)

theorem east_rim {D : ℕ} {f : Coloring} (pin : rim D f) {x y n : ℕ}
    (bx : x+n ≤ D) (by' : y ≤ D) (edge : y=0 ∨ y=D) : east f x y n=n := by
  apply affine_path _ y
  intro i hi
  exact pin (x+i) (by omega) y by' (Or.inr (Or.inr edge))

theorem north_rim {D : ℕ} {f : Coloring} (pin : rim D f) {x y n : ℕ}
    (bx : x ≤ D) (by' : y+n ≤ D) (edge : x=0 ∨ x=D) : north f x y n=n := by
  apply affine_path _ x
  intro i hi
  have v:=pin x bx (y+i) (by omega) (by tauto)
  simpa [Nat.add_comm] using v

theorem row_transport {D : ℕ} {f : Coloring} (pin : rim D f) {y h : ℕ}
    (by' : y+h ≤ D) (zero : circ f 0 y D h=0) : east f 0 y D=east f 0 (y+h) D := by
  simp only [circ,Nat.zero_add] at zero
  rw [north_rim pin (le_refl D) by' (Or.inr rfl),
      north_rim pin (Nat.zero_le D) by' (Or.inl rfl)] at zero
  omega

abbrev Cell (s : ℕ) := Fin s × Fin s

theorem full_run {f : Coloring} {y h D : ℕ} (pin : rim D f) (bound : y+h ≤ D) :
    circ f 0 y D h=east f 0 y D-east f 0 (y+h) D := by
  simp only [circ,Nat.zero_add]
  rw [north_rim pin (le_refl _) bound (Or.inr rfl),north_rim pin (Nat.zero_le _) bound (Or.inl rfl)]
  ring

theorem suffix_max (v : ℕ→Fin 3) (n w : ℕ) (full : path v 0 (n+w)=((n+w : ℕ):ℤ)) :
    path v n w=w := by
  rw [path_add,Nat.zero_add,Nat.cast_add] at full
  have upper:=path_bounds v 0 n
  have rest:=path_bounds v n w
  omega

theorem prefix_max (v : ℕ→Fin 3) {n D : ℕ} (hn : n ≤ D) (full : path v 0 D=D) : path v 0 n=n := by
  have eq : D=n+(D-n) := by omega
  rw [eq,path_add,Nat.zero_add,Nat.cast_add] at full
  have upper:=path_bounds v 0 n
  have rest:=path_bounds v n (D-n)
  omega

noncomputable def mark (q : Prop) : ℤ := @ite ℤ q (Classical.propDecidable q) 1 0
@[simp] theorem mark_true (q : Prop) (h : q) : mark q=1 := ite_eq_left h
@[simp] theorem mark_false (q : Prop) (h : ¬q) : mark q=0 := ite_eq_right h
theorem mark_le (q : Prop) : 0 ≤ mark q ∧ mark q≤1 := by by_cases h : q <;> simp [h]
theorem mark_succ (a x : ℕ) : mark (a < x+1)-mark (a < x)=mark (x=a) := by
  rcases lt_trichotomy a x with h|h|h
  · simp [h,show a < x+1 by omega,show x≠a by omega]
  · subst x; simp
  · simp [show ¬a < x+1 by omega,show ¬a < x by omega,show x≠a by omega]

theorem interval_diff {a b y : ℕ} (h : a ≤ b) :
    mark (a < y)-mark (b < y)=mark (a < y ∧ y ≤ b) := by
  by_cases ha : a < y <;> by_cases hb : b < y <;> by_cases hc : y ≤ b <;> simp_all <;> omega

theorem mark_mul (P Q : Prop) : mark P*mark Q=mark (P∧Q) := by
  by_cases h : P <;> by_cases h' : Q <;> simp [h,h']

structure Route where
  start : ℕ
  bend : ℕ
  stop : ℕ
  lo : ℕ
  hi : ℕ

noncomputable def Route.potential (r : Route) (x y : ℕ) : ℤ :=
  mark (r.start < x)*mark (r.hi < y) + mark (r.bend < x)*(mark (r.lo < y)-mark (r.hi < y)) -
    mark (r.stop < x)*mark (r.lo < y)
def Route.crossX (r : Route) (x y : ℕ) := x=r.bend ∧ r.lo < y ∧ y ≤ r.hi
def Route.crossY (r : Route) (x y : ℕ) :=
  (y=r.hi ∧ r.start < x ∧ x ≤ r.bend) ∨ (y=r.lo ∧ r.bend < x ∧ x ≤ r.stop)

theorem Route.dx (r : Route) (x y : ℕ) (h : r.lo ≤ r.hi) :
    r.potential (x+1) y-r.potential x y =
      mark (r.crossX x y)+mark (x=r.start)*mark (r.hi < y) -mark (x=r.stop)*mark (r.lo < y) := by
  simp only [Route.potential,Route.crossX,←mark_mul,←interval_diff h,←mark_succ]
  ring

theorem Route.dy (r : Route) (x y : ℕ) (a : r.start ≤ r.bend) (b : r.bend ≤ r.stop) :
    r.potential x (y+1)-r.potential x y=mark (r.crossY x y) := by
  have add (P Q : Prop) (ex : ¬(P∧Q)) : mark (P∨Q)=mark P+mark Q := by
    by_cases h : P <;> by_cases h' : Q <;> simp_all
  rw [Route.crossY,add _ _ (by rintro ⟨⟨_,_,l⟩,⟨_,u,_⟩⟩; omega)]
  simp only [Route.potential,←mark_mul,←interval_diff a,←interval_diff b,←mark_succ]
  ring

noncomputable def cutValue (start stop sy ey x y : ℕ) : ℤ :=
  mark (start < x)*mark (sy ≤ y)-mark (stop < x)*mark (ey ≤ y)
theorem cut_dx (start stop sy ey x y : ℕ) :
    cutValue start stop sy ey (x+1) y - cutValue start stop sy ey x y =
        mark (x=start)*mark (sy ≤ y)-mark (x=stop)*mark (ey ≤ y) := by
  simp only [cutValue,←mark_succ]
  ring

theorem cut_mixed (start stop sy ey x y w h : ℕ) :
    cutValue start stop sy ey (x+w) y - cutValue start stop sy ey x y -
    cutValue start stop sy ey (x+w) (y+h) + cutValue start stop sy ey x (y+h) =
    mark (x ≤ stop ∧ stop < x+w)*mark (y < ey ∧ ey ≤ y+h) -
    mark (x ≤ start ∧ start < x+w)*mark (y < sy ∧ sy ≤ y+h) := by
  have hor (a : ℕ) : mark (a < x+w)-mark (a < x)=mark (x ≤ a ∧ a < x+w) := by
    by_cases left : x ≤ a <;> by_cases right : a < x+w <;> by_cases lower : a < x <;> simp_all <;> omega
  have ver (a : ℕ) : mark (a ≤ y+h)-mark (a ≤ y)=mark (y < a ∧ a ≤ y+h) := by
    by_cases low : y < a <;> by_cases high : a ≤ y+h <;> by_cases lower : a ≤ y <;> simp_all <;> omega
  simp only [cutValue,←hor,←ver]
  ring

noncomputable def modColor (h : ℤ) : Fin 3 := ⟨(h%3).toNat,by omega⟩
theorem modColor_shift (h z : ℤ) : modColor (h+3*z)=modColor h := by
  apply Fin.ext; simp only [modColor]; omega

theorem color_step {a b : ℤ} (valid : b-a=1 ∨ b-a= -1) :
    modColor a≠modColor b ∧ step (modColor a) (modColor b)=b-a := by
  constructor
  · intro eq
    have v:=congrArg Fin.val eq
    simp only [modColor] at v
    omega
  · unfold step
    split <;> simp only [modColor] at * <;> omega

theorem integral {v : ℕ→Fin 3} {P : ℕ→ℤ} (x w : ℕ)
    (edges : ∀ i < w, step (v (x+i)) (v (x+i+1))=P (x+i+1)-P (x+i)) :
    path v x w=P (x+w)-P x := by
  calc
    _ = ∑ i ∈ range w, (P (x+i+1)-P (x+i)) := sum_congr rfl (fun i hi => edges i (mem_range.mp hi))
    _ = _ := by simpa [Nat.add_assoc] using sum_range_sub (fun i => P (x+i)) w

theorem unique_load {T : Type} [Fintype T] (occupied : T→Prop)
    (uniq : ∀ i j, occupied i → occupied j → i=j) : (∑ i, mark (occupied i))=0 ∨
      (∑ i, mark (occupied i))=1 := by
  classical
  by_cases ex : ∃ i, occupied i
  · obtain ⟨i,hi⟩:=ex
    right
    rw [sum_eq_single i,mark_true _ hi]
    · intro j hj ne
      exact mark_false _ (fun h => ne (uniq _ _ h hi))
    · simp
  · exact Or.inl (sum_eq_zero (fun i _ => mark_false _ (fun h => ex ⟨i,h⟩)))

theorem block_index {a c p x : ℕ} (ax : a*p ≤ x) (xa : x < a*p+p) (cx : c*p ≤ x) (xc : x < c*p+p) :
    a=c := by
  rcases lt_trichotomy a c with h|h|h
  · have v:=Nat.mul_le_mul_right p (show a+1 ≤ c by omega)
    rw [Nat.succ_mul] at v; omega
  · exact h
  · have v:=Nat.mul_le_mul_right p (show c+1 ≤ a by omega)
    rw [Nat.succ_mul] at v; omega

theorem rem_interior {a p b x : ℕ} (low : a*p+b < x) (high : x < a*p+p) : b < x%p := by
  have eq : x=a*p+(x-a*p) := by omega
  have h : x-a*p < p := by omega
  conv_rhs => rw [eq,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt h]
  omega

theorem threshold_at_gap {a p b t y : ℕ} (lo : a*p+b ≤ t) (hi : t < a*p+p) (gap : y%p ≤ b) :
    (t < y) ↔ a*p+p ≤ y := by
  constructor
  · intro above
    by_contra h
    have := rem_interior (a:=a) (p:=p) (b:=b) (x:=y) (by omega) (by omega)
    omega
  · omega

theorem vertical_gap {a j p b x : ℕ} (bp : b+1 < p) (low : j*p+b < x) (high : x < j*p+p)
    (legal' : mesh p b x (a*p+b+1)) : False := by
  have remx:=rem_interior low high
  have remy : (a*p+b+1)%p=b+1 := by
    rw [Nat.add_assoc,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt bp]
  rcases legal' with h|h <;> omega

theorem normalize_ite {α : Sort u} {q : Prop} [d : Decidable q] (a b : α) :
    @ite α q d a b = @ite α q (Classical.propDecidable q) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable q)]

end MeshCriterion

namespace MeshCriterion.General
open Finset

abbrev UnitAt {s : ℕ} (d : Cell s→ℕ) := (h : Cell s) × Fin (d h)
abbrev Ticket {s : ℕ} (d : Cell s→ℕ) := UnitAt d × Fin 3
abbrev dest {s : ℕ} {d : Cell s→ℕ} (u : Ticket d) : Cell s := u.1.1

theorem count_units {s : ℕ} (d : Cell s→ℕ) : Fintype.card (UnitAt d)=∑ h, d h := by
  simp [UnitAt,Fintype.card_sigma]

def xbase {s : ℕ} (p : ℕ) (a : Cell s) := a.1.val*p
def ybase {s : ℕ} (p : ℕ) (a : Cell s) := a.2.val*p
def beginX {s : ℕ} (p b : ℕ) (a : Cell s) := xbase p a+b
def finishX {s : ℕ} (p : ℕ) (a : Cell s) := xbase p a+p-1
def ceilingY {s : ℕ} (p : ℕ) (a : Cell s) := ybase p a+p

theorem three {T : Type} [Fintype T] (g : T→ℤ) : (∑ u : T × Fin 3, g u.1)=3*∑ i, g i := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_congr rfl (fun i _ => by simp)

noncomputable def jump {s : ℕ} (p b : ℕ) (a t : Cell s) (x y : ℕ) :=
  cutValue (beginX p b a) (finishX p t) (ceilingY p a) (ceilingY p t) x y

def possible {s : ℕ} (b l : ℕ) (w : Cell s→ℤ) :=
  let p:=b+l
  let D:=s*p+b
  ∃ f : Coloring, legal D p b f ∧ rim D f ∧
    ∀ h : Cell s, circ f (h.1.val*p+b) (h.2.val*p+b) l l=6*w h

end MeshCriterion.General

namespace MeshCriterion.Several
open Finset General

theorem conservation {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (pin : rim (s*p+b) f) (bp : b < p) (hp : p=b+l) {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q) :
    ∑ q, w q=0 := by
  let D:=s*p+b
  have zero : circ f 0 0 D D=0 := by
    rw [full_run pin (by omega),Nat.zero_add,
      east_rim pin (by omega) (by omega) (Or.inl rfl),
      east_rim pin (by omega) (le_refl D) (Or.inr rfl),sub_self]
  have split : circ f 0 0 D D=circ f 0 0 D (s*p)+circ f 0 (s*p) D b := by
    simpa only [Nat.zero_add] using splitY f 0 0 D (s*p) b
  rw [split,ystrip law bp (by omega) (le_refl D),add_zero,tiledY] at zero
  simp only [Nat.zero_add] at zero
  rw [← Fin.sum_univ_eq_sum_range (fun j => circ f 0 (j*p) D p) s] at zero
  have charge (j : Fin s) : circ f 0 (j.val*p) D p = 6*∑ i : Fin s, w (i,j) := by
    rw [row_sum law bp hp j.isLt,Finset.mul_sum]
    exact sum_congr rfl (fun i _ => winds (i,j))
  simp_rw [charge] at zero
  rw [← Finset.mul_sum,Finset.sum_comm] at zero
  rw [Fintype.sum_prod_type]
  omega

theorem individual {s p b l : ℕ} {f : Coloring} {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q) :
    ∀ q, 3*(w q).natAbs≤2*l := by
  intro q
  let x:=q.1.val*p+b
  let y:=q.2.val*p+b
  have e:=path_bounds (fun i => f i y) x l
  have n:=path_bounds (f (x+l)) y l
  have t:=path_bounds (fun i => f i (y+l)) x l
  have v:=path_bounds (f x) y l
  have h:=winds q
  change path (fun i => f i y) x l+path (f (x+l)) y l-path (fun i => f i (y+l)) x l-path (f x) y l=6*w q at h
  have bound : 3*|w q|≤2*(l:ℤ) := by
    rcases le_total 0 (w q) with pos|neg
    · rw [abs_of_nonneg pos]; omega
    · rw [abs_of_nonpos neg]; omega
  zify
  simpa only [Int.natCast_natAbs] using bound

theorem prefix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (left : F 0=0) (pos : ∀ i ≤ n, 0 ≤ F i) (down : ∀ i < n, taking (i+1) → taking i) :
    (∑ i ∈ range n, if taking i then F i-F (i+1) else 0)≤0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i < n) : (if taking i then F i-F (i+1) else 0) ≤ G i-G (i+1) := by
    have p:=pos (i+1) (by omega)
    have d:=down i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub' G] at sum
  have start : G 0=0 := by simp [G,left]
  have finish : 0 ≤ G n := by by_cases h : taking n <;> simp [G,h,pos n (le_refl n)]
  omega

theorem suffix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (top : F n=0) (pos : ∀ i ≤ n, 0 ≤ F i) (up : ∀ i < n, taking i → taking (i+1)) :
    (∑ i ∈ range n, if taking i then F (i+1)-F i else 0)≤0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i < n) : (if taking i then F (i+1)-F i else 0) ≤ G (i+1)-G i := by
    have p:=pos (i+1) (by omega)
    have u:=up i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub G] at sum
  have finish : G n=0 := by simp [G,top]
  have start : 0 ≤ G 0 := by by_cases h : taking 0 <;> simp [G,h,pos 0 (by omega)]
  omega

def Before {s : ℕ} (a h : Cell s) := a.1 ≤ h.1 ∧ h.2 ≤ a.2

theorem ideals {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f) (pin : rim (s*p+b) f)
    (bp : b < p) (hp : p=b+l) {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q)
    (I : Finset (Cell s)) (closed : ∀ h∈I, ∀ a, Before a h → a∈I) : (∑ h∈I, w h)≤0 := by
  classical
  let D:=s*p+b
  let U:=fun i j : ℕ => (p:ℤ)-east f (i*p) (j*p) p
  let R:=fun i j : ℕ => (p:ℤ)-north f (i*p) (j*p) p
  have un (i j : ℕ) : 0 ≤ U i j := sub_nonneg.mpr (path_bounds _ _ _).2
  have rn (i j : ℕ) : 0 ≤ R i j := sub_nonneg.mpr (path_bounds _ _ _).2
  have total : east f 0 (s*p) D=D := by
    have move:=row_transport pin (y:=s*p) (h:=b) (le_refl D) (ystrip law bp (by omega) (le_refl D))
    exact move.trans (east_rim pin (by omega) (le_refl D) (Or.inr rfl))
  have ut (i : Fin s) : U i.val s=0 := by
    have upto:=prefix_max (fun x => f x (s*p)) (n:=i.val*p+p) (dim_bound p b i.isLt) total
    have atseg:=suffix_max (fun x => f x (s*p)) (i.val*p) p upto
    exact sub_eq_zero.mpr atseg.symm
  have rt (j : Fin s) : R 0 j.val=0 := by
    have side:=north_rim pin (x:=0) (y:=j.val*p) (n:=p) (by omega) (dim_bound p b j.isLt) (Or.inl rfl)
    simpa [R] using sub_eq_zero.mpr side.symm
  have balance (i j : Fin s) : 6*w (i,j) =
      (U i.val (j.val+1)-U i.val j.val)+(R i.val j.val-R (i.val+1) j.val) := by
    rw [←winds (i,j),←coarse law bp hp (dim_bound p b i.isLt) (dim_bound p b j.isLt)]
    simp only [U,R,circ,Nat.succ_mul]
    ring
  let hd:=fun (i j : Fin s) => if (i,j)∈I then U i.val (j.val+1)-U i.val j.val else 0
  let vd:=fun (i j : Fin s) => if (i,j)∈I then R i.val j.val-R (i.val+1) j.val else 0
  have rows (j : Fin s) : (∑ i : Fin s, vd i j)≤0 := by
    let yes:=fun t : ℕ => ∃ i : Fin s, i.val=t ∧ (i,j)∈I
    have monotone (t : ℕ) (lt : t < s) : yes (t+1) → yes t := by
      rintro ⟨i,eq,inside⟩
      refine ⟨⟨t,lt⟩,rfl,closed _ inside _ ⟨?_,le_refl _⟩⟩
      change t ≤ i.val; omega
    have bound:=prefix_flux s (fun t => R t j.val) yes (rt j) (fun t _ => rn t _) monotone
    rw [←Fin.sum_univ_eq_sum_range (fun t => if yes t then R t j.val-R (t+1) j.val else 0) s] at bound
    have eq (i : Fin s) : yes i.val ↔ (i,j)∈I := by
      constructor
      · rintro ⟨h,e,inside⟩
        exact Fin.ext e ▸ inside
      · intro inside; exact ⟨i,rfl,inside⟩
    simpa only [eq,vd] using bound
  have cols (i : Fin s) : (∑ j : Fin s, hd i j)≤0 := by
    let yes:=fun t : ℕ => t=s ∨ ∃ j : Fin s, j.val=t ∧ (i,j)∈I
    have monotone (t : ℕ) (lt : t < s) : yes t → yes (t+1) := by
      rintro (eq|⟨j,eq,inside⟩)
      · omega
      · by_cases last : t+1=s
        · exact Or.inl last
        · have smaller : t+1 < s := by omega
          exact Or.inr ⟨⟨t+1,smaller⟩,rfl,closed _ inside _ ⟨le_refl _,by change j.val ≤ t+1; omega⟩⟩
    have bound:=suffix_flux s (U i.val) yes (ut i) (fun t _ => un _ t) monotone
    rw [←Fin.sum_univ_eq_sum_range (fun t => if yes t then U i.val (t+1)-U i.val t else 0) s] at bound
    have eq (j : Fin s) : yes j.val ↔ (i,j)∈I := by
      constructor
      · rintro (eq|⟨h,e,inside⟩)
        · exact False.elim (j.isLt.ne eq)
        · exact Fin.ext e ▸ inside
      · intro inside; exact Or.inr ⟨j,rfl,inside⟩
    simpa only [eq,hd] using bound
  have each (i j : Fin s) : (if (i,j)∈I then 6*w (i,j) else 0)=hd i j+vd i j := by
    by_cases h : (i,j)∈I <;> simp [h,hd,vd,balance]
  have full : (∑ h∈I, 6*w h)≤0 := by
    have filtered : univ.filter (fun h : Cell s => h∈I)=I := by ext; simp
    calc
      _ = ∑ h : Cell s, if h∈I then 6*w h else 0 := by rw [←sum_filter,filtered]
      _ = (∑ i : Fin s, ∑ j : Fin s, hd i j)+(∑ j : Fin s, ∑ i : Fin s, vd i j) := by
        rw [Fintype.sum_prod_type]
        simp_rw [each,sum_add_distrib]
        rw [sum_comm (f:=vd)]
      _ ≤ 0 := add_nonpos (sum_nonpos (fun i _ => cols i)) (sum_nonpos (fun j _ => rows j))
  rw [←Finset.mul_sum] at full
  omega

def plus {s : ℕ} (w : Cell s→ℤ) (q : Cell s) := (w q).toNat
def minus {s : ℕ} (w : Cell s→ℤ) (q : Cell s) := (-(w q)).toNat
theorem difference {s : ℕ} (w : Cell s→ℤ) (q : Cell s) : w q=(plus w q:ℤ)-(minus w q:ℤ) := by
  unfold plus minus; omega

theorem copies_in {s : ℕ} (d : Cell s→ℕ) (I : Finset (Cell s)) :
    (univ.filter (fun v : UnitAt d => v.1∈I)).card=∑ h∈I,d h := by
  rw [Finset.card_filter,Fintype.sum_sigma]
  change (∑ h : Cell s, ∑ _ : Fin (d h), if h∈I then 1 else 0)=∑ h∈I,d h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have each (h : Cell s) : d h*(if h∈I then 1 else 0)=if h∈I then d h else 0 := by
    by_cases mem : h∈I <;> simp [mem]
  simp_rw [each]
  rw [←sum_filter]
  congr 1
  ext; simp

theorem matching {s : ℕ} (w : Cell s→ℤ) (total : ∑ h,w h=0)
    (cuts : ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h)≤0) :
    ∃ e : UnitAt (plus w) ≃ UnitAt (minus w), ∀ v, Before (e v).1 v.1 := by
  classical
  let choices:=fun v : UnitAt (plus w) => univ.filter (fun u : UnitAt (minus w) => Before u.1 v.1)
  have hall (S : Finset (UnitAt (plus w))) : S.card≤(S.biUnion choices).card := by
    let I:=univ.filter (fun q : Cell s => ∃ v∈S, Before q v.1)
    have mem (h : Cell s) : h∈I ↔ ∃ v∈S, Before h v.1 := by simp [I]
    have closed : ∀ h∈I, ∀ a, Before a h → a∈I := by
      intro h hh a prior
      obtain ⟨v,hv,prev⟩:=(mem h).mp hh
      exact (mem a).mpr ⟨v,hv,prior.1.trans prev.1,prev.2.trans prior.2⟩
    have le:=cuts I closed
    have when (h : Cell s) (hh : h∈I) : w h=(plus w h:ℤ)-(minus w h:ℤ) := difference w h
    rw [sum_congr rfl when,sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at le
    have num : (∑ q∈I,plus w q)≤∑ q∈I,minus w q := by omega
    have left : S⊆univ.filter (fun v : UnitAt (plus w) => v.1∈I) := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,(mem _).mpr ⟨v,hv,le_refl _,le_refl _⟩⟩
    have right : S.biUnion choices=univ.filter (fun u : UnitAt (minus w) => u.1∈I) := by
      ext u
      simp [choices,mem]
    rw [right,copies_in]
    exact (card_le_card left).trans ((copies_in (plus w) I) ▸ num)
  obtain ⟨f,inj,valid⟩:=(all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  have equal : Fintype.card (UnitAt (plus w))=Fintype.card (UnitAt (minus w)) := by
    rw [count_units,count_units]
    have sum:=Finset.sum_congr (s₁:=univ) rfl (fun h _ => difference w h)
    rw [total,sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at sum
    omega
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,equal⟩
  exact ⟨Equiv.ofBijective f bij,fun v => (mem_filter.mp (valid v)).2⟩

theorem pair_split {G T : Type} [Fintype G] [Fintype T]
    (left right : T→G × Fin 2) (li : Function.Injective left) (ri : Function.Injective right) :
    ∃ useE : T→Bool,
      (∀ u v, useE u=useE v → (left u).1=(left v).1 → u=v) ∧
      (∀ u v, useE u=useE v → (right u).1=(right v).1 → u=v) := by
  classical
  obtain ⟨π,extends'⟩:=Equiv.Perm.exists_extending_pair left right li ri
  let nb:=fun g : G => univ.image (fun t : Fin 2 => (π (g,t)).1)
  have hall (A : Finset G) : A.card≤(A.biUnion nb).card := by
    have incl : (A ×ˢ (univ : Finset (Fin 2))).image π ⊆ A.biUnion nb ×ˢ univ := by
      intro x hx
      obtain ⟨⟨g,t⟩,src,rfl⟩:=mem_image.mp hx
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨g,(mem_product.mp src).1,mem_image_of_mem _ (mem_univ t)⟩,mem_univ _⟩
    have sz:=card_le_card incl
    rw [card_image_of_injective _ π.injective] at sz
    simp only [card_product,card_univ,Fintype.card_fin] at sz
    omega
  obtain ⟨f,fi,neighbor⟩:=(all_card_le_biUnion_card_iff_existsInjective' nb).mp hall
  have surj:=((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩).2
  have exists_slot (g : G) : ∃ t : Fin 2, (π (g,t)).1=f g := by
    obtain ⟨t,_,e⟩:=mem_image.mp (neighbor g)
    exact ⟨t,e⟩
  choose pick hp using exists_slot
  let chosen:=fun x : G × Fin 2 => x.2=pick x.1
  have assigned (x : G × Fin 2) (h : chosen x) : (π x).1=f x.1 := by
    rcases x with ⟨g,t⟩
    change t=pick g at h
    subst t; exact hp g
  have left_unique (x y : G × Fin 2) (same : chosen x ↔ chosen y) (group : x.1=y.1) : x=y := by
    apply Prod.ext group
    by_cases hx : chosen x
    · exact hx.trans ((congrArg pick group).trans (same.mp hx).symm)
    · have hy:=mt same.mpr hx
      change x.2≠pick x.1 at hx
      change y.2≠pick y.1 at hy
      rw [group] at hx
      have dis : ∀ a b c : Fin 2, a≠c → b≠c → a=b := by decide
      exact dis _ _ _ hx hy
  have right_pos (x y : G × Fin 2) (hx : chosen x) (hy : chosen y) (group : (π x).1=(π y).1) : x=y := by
    exact left_unique _ _ (iff_of_true hx hy) (fi ((assigned x hx).symm.trans (group.trans (assigned y hy))))
  have right_unique (x y : G × Fin 2) (same : chosen x ↔ chosen y) (group : (π x).1=(π y).1) : x=y := by
    by_cases hx : chosen x
    · exact right_pos _ _ hx (same.mp hx) group
    have hy:=mt same.mpr hx
    obtain ⟨g,eg⟩:=surj (π x).1
    let z: G × Fin 2 := (g,pick g)
    have hz : chosen z := rfl
    have center : (π z).1=(π x).1 := (hp g).trans eg
    have other (q : G × Fin 2) (no : ¬chosen q) (key : (π z).1=(π q).1) : (π q).2≠(π z).2 := by
      intro e
      have eq:=π.injective (Prod.ext key.symm e)
      exact no (eq ▸ hz)
    have dis : ∀ a b c : Fin 2, a≠c → b≠c → a=b := by decide
    exact π.injective (Prod.ext group (dis _ _ _ (other x hx center) (other y hy (center.trans group))))
  refine ⟨fun t => decide (chosen (left t)),?_,?_⟩
  · intro u v eq gr
    exact li (left_unique _ _ (by simpa using eq) gr)
  · intro u v eq gr
    exact li (right_unique _ _ (by simpa using eq) (by simpa only [extends'] using gr))

abbrev Jobs {s : ℕ} (w : Cell s→ℤ) := UnitAt (plus w)
abbrev Threads {s : ℕ} (w : Cell s→ℤ) := Jobs w × Fin 3
abbrev Group (s l : ℕ) := Cell s × Fin l
def Separate {s : ℕ} (w : Cell s→ℤ) :=
  ∀ a h : Cell s, w a≠0 → w h≠0 → a≠h → a.1≠h.1 ∧ a.2≠h.2

def ticket_no {s : ℕ} {d : Cell s→ℕ} (t : Ticket d) := 3*t.1.2.val+t.2.val
def port {s l : ℕ} {d : Cell s→ℕ} (cap : ∀ h,3*d h≤2*l) (t : Ticket d) : Group s l × Fin 2 :=
  ((t.1.1,⟨ticket_no t/2,by have h:=cap t.1.1; have a:=t.1.2.isLt; have b:=t.2.isLt; unfold ticket_no; omega⟩),
    ⟨ticket_no t%2,Nat.mod_lt _ (by decide)⟩)

theorem port_inj {s l : ℕ} {d : Cell s→ℕ} (cap : ∀ h,3*d h≤2*l) : Function.Injective (port cap) := by
  rintro ⟨⟨h,i⟩,t⟩ ⟨⟨j,k⟩,v⟩ eq
  have same:=congrArg (fun x : Group s l × Fin 2 => x.1.1) eq
  change h=j at same
  subst j
  have a:=congrArg (fun x : Group s l × Fin 2 => x.1.2.val) eq
  have b:=congrArg (fun x : Group s l × Fin 2 => x.2.val) eq
  simp only [port,ticket_no] at a b
  have ti:=t.isLt
  have vi:=v.isLt
  have ik : i=k := Fin.ext (by omega)
  have tv : t=v := Fin.ext (by omega)
  subst k; subst v; rfl

structure Network {s : ℕ} (w : Cell s→ℤ) (l : ℕ) where
  assign : Jobs w ≃ UnitAt (minus w)
  direction : Threads w→Bool
  laneS : Threads w→Fin l
  laneT : Threads w→Fin l
  ahead : ∀ j, Before (assign j).1 j.1
  source_unique : ∀ u v, direction u=direction v → (assign u.1).1=(assign v.1).1 → laneS u=laneS v → u=v
  sink_unique : ∀ u v, direction u=direction v → u.1.1=v.1.1 → laneT u=laneT v → u=v

theorem network_exists {s l : ℕ} (w : Cell s→ℤ) (total : ∑ h,w h=0)
    (cap : ∀ h,3*(w h).natAbs≤2*l)
    (cuts : ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h)≤0) :
    Nonempty (Network w l) := by
  classical
  obtain ⟨e,he⟩:=matching w total cuts
  have split_cap (q : Cell s) : 3*plus w q≤2*l ∧ 3*minus w q≤2*l := by
    have h:=cap q
    unfold plus minus
    cases z : w q with
    | ofNat n => simpa [z] using h
    | negSucc n => simpa [z] using h
  let move : Threads w ≃ Ticket (minus w) := e.prodCongr (Equiv.refl _)
  let L:=fun t : Threads w => port (fun q => (split_cap q).2) (move t)
  let R:=fun t : Threads w => port (fun q => (split_cap q).1) t
  have li : Function.Injective L := (port_inj _).comp move.injective
  have ri : Function.Injective R := port_inj _
  obtain ⟨dir,u,v⟩:=pair_split L R li ri
  exact ⟨⟨e,dir,fun t => (L t).1.2,fun t => (R t).1.2,he,
    fun i j eq same lane => u i j eq (Prod.ext same lane),
    fun i j eq same lane => v i j eq (Prod.ext same lane)⟩⟩

abbrev src {s l : ℕ} {w : Cell s→ℤ} (net : Network w l) (j : Jobs w) := (net.assign j).1
abbrev dst {s : ℕ} {w : Cell s→ℤ} (j : Jobs w) := j.1

theorem signs {s l : ℕ} {w : Cell s→ℤ} (net : Network w l) (j : Jobs w) :
    w (src net j)<0 ∧ 0 < w (dst j) := by
  have x:=(net.assign j).2.isLt
  have y:=j.2.isLt
  change _ < (-(w (src net j))).toNat at x
  change _ < (w (dst j)).toNat at y
  omega

theorem strict_order {s l : ℕ} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (j : Jobs w) :
    (src net j).1.val<(dst j).1.val ∧ (dst j).2.val<(src net j).2.val := by
  obtain ⟨neg,pos⟩:=signs net j
  have diff : src net j≠dst j := by intro eq; rw [eq] at neg; omega
  obtain ⟨x,y⟩:=sep _ _ neg.ne pos.ne' diff
  obtain ⟨x',y'⟩:=net.ahead j
  exact ⟨lt_of_le_of_ne x' (fun e => x (Fin.ext e)),lt_of_le_of_ne y' (fun e => y.symm (Fin.ext e))⟩

theorem separate_x {s : ℕ} {w : Cell s→ℤ} (sep : Separate w) {a b : Cell s}
    (ha : w a≠0) (hb : w b≠0) (same : a.1.val=b.1.val) : a=b := by
  by_contra ne
  exact (sep _ _ ha hb ne).1 (Fin.ext same)

theorem separate_y {s : ℕ} {w : Cell s→ℤ} (sep : Separate w) {a b : Cell s}
    (ha : w a≠0) (hb : w b≠0) (same : a.2.val=b.2.val) : a=b := by
  by_contra ne
  exact (sep _ _ ha hb ne).2 (Fin.ext same)

def terminal {s l} {w : Cell s→ℤ} (net : Network w l) (source : Bool) (u : Threads w) :=
  if source then src net u.1 else dst u.1
def lane {s l} {w : Cell s→ℤ} (net : Network w l) (source : Bool) (u : Threads w) :=
  if source then net.laneS u else net.laneT u
theorem nonzero {s l} {w : Cell s→ℤ} (net : Network w l) (side : Bool) (u : Threads w) :
    w (terminal net side u)≠0 := by
  obtain ⟨neg,pos⟩:=signs net u.1
  cases side <;> simp [terminal,neg.ne,pos.ne']

theorem identify {s l} {w : Cell s→ℤ} (net : Network w l) (u v : Threads w) (r t : Bool)
    (same : r=t → net.direction u=net.direction v) (host : terminal net r u=terminal net t v)
    (eq : lane net r u=lane net t v) : u=v := by
  obtain ⟨un,up⟩:=signs net u.1
  obtain ⟨vn,vp⟩:=signs net v.1
  cases r <;> cases t <;> simp only [terminal,lane,Bool.false_eq_true,ite_false,ite_true] at host eq
  · exact net.sink_unique u v (same rfl) host eq
  · rw [host] at up; omega
  · rw [host] at un; omega
  · exact net.source_unique u v (same rfl) host eq

noncomputable def layout {s l} {w : Cell s→ℤ} (net : Network w l) (p b : ℕ) (u : Threads w) : Route :=
  let source:=src net u.1
  let target:=dst u.1
  let flag:=net.direction u
  {start:=beginX p b source, stop:=finishX p target,
   bend:=xbase p (terminal net (!flag) u)+b+(lane net (!flag) u).val,
   hi:=ybase p source+b+(if flag then (net.laneS u).val else 0),
   lo:=ybase p target+b+(if flag then 0 else (net.laneT u).val)}

theorem margins {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hp : p=b+l)
    (u : Threads w) :
    let r:=layout net p b u
    r.start ≤ r.bend ∧ r.bend ≤ r.stop ∧ ybase p (src net u.1)+b ≤ r.hi ∧ r.hi < ceilingY p (src net u.1) ∧
    ybase p (dst u.1)+b ≤ r.lo ∧ r.lo < ceilingY p (dst u.1) ∧ r.lo ≤ r.hi := by
  obtain ⟨x,y⟩:=strict_order net sep u.1
  have left:=Nat.mul_le_mul_right p (show (src net u.1).1.val+1≤(dst u.1).1.val from x)
  have up:=Nat.mul_le_mul_right p (show (dst u.1).2.val+1≤(src net u.1).2.val from y)
  rw [Nat.succ_mul] at left up
  change xbase p (src net u.1)+p ≤ xbase p (dst u.1) at left
  change ybase p (dst u.1)+p ≤ ybase p (src net u.1) at up
  have a:=(net.laneS u).isLt
  have c:=(net.laneT u).isLt
  cases flag : net.direction u <;> simp [layout,flag,terminal,lane,beginX,finishX,ceilingY] <;> omega

theorem unique_h {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hp : p=b+l)
    (x y : ℕ) (u v : Threads w) (hu : (layout net p b u).crossX x y)
    (hv : (layout net p b v).crossX x y) : u=v := by
  let r:= !(net.direction u)
  let t:= !(net.direction v)
  have xu:=hu.1
  have xv:=hv.1
  change x=xbase p (terminal net r u)+b+(lane net r u).val at xu
  change x=xbase p (terminal net t v)+b+(lane net t v).val at xv
  have a:=(lane net r u).isLt
  have c:=(lane net t v).isLt
  have index:=block_index (a:=(terminal net r u).1.val) (c:=(terminal net t v).1.val) (p:=p) (x:=x)
    (by change xbase p (terminal net r u) ≤ x; omega) (by change x < xbase p (terminal net r u)+p; omega)
    (by change xbase p (terminal net t v) ≤ x; omega) (by change x < xbase p (terminal net t v)+p; omega)
  have same:=separate_x sep (nonzero net r u) (nonzero net t v) index
  rw [same] at xu
  apply identify net u v r t (fun eq => by simpa [r,t] using eq) same
  exact Fin.ext (by omega)

theorem level {s l p b} {w : Cell s→ℤ} (net : Network w l) (hl : 2 ≤ l) (hp : p=b+l)
    (x y : ℕ) (allowed : mesh p b x (y+1)) (u : Threads w) (cross : (layout net p b u).crossY x y) :
    y=ybase p (terminal net (net.direction u) u)+b+(lane net (net.direction u) u).val := by
  have bp : b+1 < p := by omega
  cases flag : net.direction u
  · rcases cross with ⟨hit,lo,hi⟩|c
    · simp [layout,flag,terminal,lane,beginX] at hit lo hi
      subst y
      have n:=(net.laneS u).isLt
      exact False.elim (vertical_gap (a:=(src net u.1).2.val) (j:=(src net u.1).1.val) bp lo
        (by change x < xbase p (src net u.1)+p; omega) allowed)
    · simpa [layout,flag,terminal,lane] using c.1
  · rcases cross with c|⟨hit,lo,hi⟩
    · simpa [layout,flag,terminal,lane] using c.1
    · simp [layout,flag,terminal,lane,finishX] at hit lo hi
      subst y
      exact False.elim (vertical_gap (a:=(dst u.1).2.val) (j:=(dst u.1).1.val) bp
        (by change xbase p (dst u.1)+b < x; omega) (by change x < xbase p (dst u.1)+p; omega) allowed)

theorem unique_v {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l) (hp : p=b+l)
    (x y : ℕ) (allowed : mesh p b x (y+1)) (u v : Threads w) (hu : (layout net p b u).crossY x y)
    (hv : (layout net p b v).crossY x y) : u=v := by
  let r:=net.direction u
  let t:=net.direction v
  have yu:=level net hl hp x y allowed u hu
  have yv:=level net hl hp x y allowed v hv
  change y=ybase p (terminal net r u)+b+(lane net r u).val at yu
  change y=ybase p (terminal net t v)+b+(lane net t v).val at yv
  have a:=(lane net r u).isLt
  have c:=(lane net t v).isLt
  have index:=block_index (a:=(terminal net r u).2.val) (c:=(terminal net t v).2.val) (p:=p) (x:=y)
    (by change ybase p (terminal net r u) ≤ y; omega) (by change y < ybase p (terminal net r u)+p; omega)
    (by change ybase p (terminal net t v) ≤ y; omega) (by change y < ybase p (terminal net t v)+p; omega)
  have same:=separate_y sep (nonzero net r u) (nonzero net t v) index
  rw [same] at yu
  exact identify net u v r t id same (Fin.ext (by omega))

noncomputable def height {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) : ℤ :=
  (x:ℤ)+y-2*∑ u : Threads w, (layout net p b u).potential x y
noncomputable def jumps {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) :=
  ∑ j : Jobs w, jump p b (src net j) (dst j) x y
noncomputable def topHeight {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) :=
  height net p b x y+6*jumps net p b x y
noncomputable def coloring {s l} {w : Cell s→ℤ} (net : Network w l) (p b x y : ℕ) :=
  modColor (height net p b x y)

theorem corrected {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l)
    (hp : p=b+l) {x y : ℕ} (at0 : mesh p b x y) (at1 : mesh p b (x+1) y) (u : Threads w) :
    let r:=layout net p b u
    r.potential (x+1) y-r.potential x y=mark (r.crossX x y) +
      (jump p b (src net u.1) (dst u.1) (x+1) y-jump p b (src net u.1) (dst u.1) x y) := by
  let r:=layout net p b u
  let a:=src net u.1
  let t:=dst u.1
  obtain ⟨_,_,shi,thi,slo,tlo,order⟩:=margins net sep hp u
  have hstart : mark (x=r.start)*mark (r.hi < y)=mark (x=beginX p b a)*mark (ceilingY p a ≤ y) := by
    change mark (x=beginX p b a)*_=_
    by_cases eq : x=beginX p b a
    · subst x
      have away:=rem_interior (a:=a.1.val) (p:=p) (b:=b) (x:=beginX p b a+1)
        (by dsimp [beginX,xbase]; omega) (by dsimp [beginX,xbase]; omega)
      have gap : y%p ≤ b := at1.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=a.2.val) (p:=p) (b:=b) (t:=r.hi) shi thi gap
      change (r.hi < y) ↔ ceilingY p a ≤ y at cut
      rw [cut]
    · simp [eq]
  have hstop : mark (x=r.stop)*mark (r.lo < y)=mark (x=finishX p t)*mark (ceilingY p t ≤ y) := by
    change mark (x=finishX p t)*_=_
    by_cases eq : x=finishX p t
    · subst x
      have away:=rem_interior (a:=t.1.val) (p:=p) (b:=b) (x:=finishX p t)
        (by dsimp [finishX,xbase]; omega) (by dsimp [finishX,xbase]; omega)
      have gap : y%p ≤ b := at0.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=t.2.val) (p:=p) (b:=b) (t:=r.lo) slo tlo gap
      change (r.lo < y) ↔ ceilingY p t ≤ y at cut
      rw [cut]
    · simp [eq]
  change r.potential (x+1) y-r.potential x y=_
  rw [Route.dx _ _ _ order,hstart,hstop,jump,jump,cut_dx]
  ring

theorem dx {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l) (hp : p=b+l)
    {x y : ℕ} (at0 : mesh p b x y) (at1 : mesh p b (x+1) y) :
    coloring net p b x y≠coloring net p b (x+1) y ∧
      step (coloring net p b x y) (coloring net p b (x+1) y)=topHeight net p b (x+1) y-topHeight net p b x y := by
  let used := fun u : Threads w => (layout net p b u).crossX x y
  have load:=unique_load used (unique_h net sep hp x y)
  have balance : (∑ u : Threads w, (layout net p b u).potential (x+1) y)-
      (∑ u : Threads w, (layout net p b u).potential x y)=(∑ u, mark (used u))+
      3*(jumps net p b (x+1) y-jumps net p b x y) := by
    rw [←sum_sub_distrib]
    simp_rw [corrected net sep hl hp at0 at1]
    rw [sum_add_distrib,three (fun j : Jobs w => jump p b (src net j) (dst j) (x+1) y-jump p b (src net j) (dst j) x y)]
    simp only [jumps,sum_sub_distrib,used]
  have val : topHeight net p b (x+1) y-topHeight net p b x y=1 ∨ topHeight net p b (x+1) y-topHeight net p b x y= -1 := by
    simp only [topHeight,height,Nat.cast_add,Nat.cast_one]
    rcases load with v|v
    · left; omega
    · right; omega
  have same (z t : ℕ) : modColor (topHeight net p b z t)=coloring net p b z t := by
    unfold topHeight coloring
    rw [show 6*jumps net p b z t=3*(2*jumps net p b z t) by ring,modColor_shift]
  simpa only [same] using color_step val

theorem dy {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l) (hp : p=b+l)
    {x y : ℕ} (at1 : mesh p b x (y+1)) : coloring net p b x y≠coloring net p b x (y+1) ∧
      step (coloring net p b x y) (coloring net p b x (y+1))=height net p b x (y+1)-height net p b x y := by
  let used := fun u : Threads w => (layout net p b u).crossY x y
  have load:=unique_load used (unique_v net sep hl hp x y at1)
  have balance : (∑ u : Threads w, (layout net p b u).potential x (y+1))-
      (∑ u : Threads w, (layout net p b u).potential x y)=∑ u, mark (used u) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro u hu
    have lim:=margins net sep hp u
    exact Route.dy _ _ _ lim.1 lim.2.1
  apply color_step
  simp only [height,Nat.cast_add,Nat.cast_one]
  rcases load with z|z
  · left; omega
  · right; omega

theorem legal_net {s l p b D} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l) (hp : p=b+l) :
    legal D p b (coloring net p b) := by
  intro x hx y hy at0
  exact ⟨fun _ at1 => (dx net sep hl hp at0 at1).1,fun _ at1 => (dy net sep hl hp at1).1⟩

theorem rim_net {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hp : p=b+l) :
    rim (s*p+b) (coloring net p b) := by
  let D:=s*p+b
  intro x hx y hy boundary
  have sufficient (val : ∃ z : ℤ, height net p b x y=(x:ℤ)+y+3*z) :
      (coloring net p b x y).val=(x+y)%3 := by
    obtain ⟨z,eq⟩:=val
    simp only [coloring,eq,modColor]; omega
  apply sufficient
  rcases boundary with rfl|rfl|rfl|rfl
  · exact ⟨0,by simp [height,Route.potential]⟩
  · have vanish (u : Threads w) : (layout net p b u).potential D y=0 := by
      have end' : (layout net p b u).stop < D := by
        have v:=dim_bound p b (dst u.1).1.isLt
        change xbase p (dst u.1)+p ≤ D at v
        change xbase p (dst u.1)+p-1 < D
        have pos:=(net.laneT u).isLt
        omega
      have lim:=margins net sep hp u
      have bend : (layout net p b u).bend < D := by omega
      have start : (layout net p b u).start < D := by omega
      simp [Route.potential,end',bend,start]
    exact ⟨0,by change height net p b D y=_; simp [height,vanish,D]⟩
  · exact ⟨0,by simp [height,Route.potential]⟩
  · have top (u : Threads w) : (layout net p b u).potential x D =
        mark (beginX p b (src net u.1) < x)-mark (finishX p (dst u.1) < x) := by
      have lim:=margins net sep hp u
      have by':=dim_bound p b (src net u.1).2.isLt
      change ceilingY p (src net u.1) ≤ D at by'
      have h : (layout net p b u).hi < D := by omega
      have low : (layout net p b u).lo < D := by omega
      simp only [Route.potential,mark_true _ h,mark_true _ low,mul_one,sub_self,mul_zero,add_zero]
      rfl
    refine ⟨-2*∑ j : Jobs w, (mark (beginX p b (src net j) < x)-mark (finishX p (dst j) < x)),?_⟩
    change height net p b x D=_
    simp only [height,top,three (fun j : Jobs w => mark (beginX p b (src net j) < x)-mark (finishX p (dst j) < x))]
    ring

theorem corners {s l p b : ℕ} (a t z : Cell s) (hl : 2 ≤ l) (hp : p=b+l) :
    let x:=z.1.val*p+b
    let y:=z.2.val*p+b
    jump p b a t (x+l) y-jump p b a t x y-jump p b a t (x+l) (y+l)+jump p b a t x (y+l)=
      mark (z=t)-mark (z=a) := by
  let x:=z.1.val*p+b
  let y:=z.2.val*p+b
  have bump (r t : ℕ) : (r*p+b < t*p+p ∧ t*p+p ≤ r*p+b+l) ↔ r=t := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=t*p+p-1) <;> omega
    · rintro rfl; omega
  have west (t : Cell s) : (x ≤ beginX p b t ∧ beginX p b t < x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=beginX p b t)
      all_goals dsimp [x,beginX,xbase] at *; omega
    · intro eq; simp only [x,beginX,xbase,eq]; omega
  have east (t : Cell s) : (x ≤ finishX p t ∧ finishX p t < x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=finishX p t)
      all_goals dsimp [x,finishX,xbase] at *; omega
    · intro eq; simp only [x,finishX,xbase,eq]; omega
  have row (t : Cell s) : (y < ceilingY p t ∧ ceilingY p t ≤ y+l) ↔ z.2.val=t.2.val :=
    bump z.2.val t.2.val
  have pair (t : Cell s) : (z.1.val=t.1.val ∧ z.2.val=t.2.val) ↔ z=t := by
    constructor
    · rintro ⟨i,j⟩; exact Prod.ext (Fin.ext i) (Fin.ext j)
    · rintro rfl; exact ⟨rfl,rfl⟩
  have single (t : Cell s) :
      jump p b a t (x+l) y-jump p b a t x y-jump p b a t (x+l) (y+l)+jump p b a t x (y+l)=
      mark (z=t)-mark (z=a) := by
    unfold jump
    rw [cut_mixed,west,east,row,row,mark_mul,mark_mul,pair,pair]
  exact single t

theorem mass {s : ℕ} (d : Cell s→ℕ) (z : Cell s) : (∑ q : UnitAt d, mark (z=q.1))=(d z:ℤ) := by
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_eq_single z,mark_true _ rfl,mul_one]
  · intro t _ ne; simp [ne.symm]
  · simp

theorem wound {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2 ≤ l)
    (hp : p=b+l) (z : Cell s) : circ (coloring net p b) (z.1.val*p+b) (z.2.val*p+b) l l=6*w z := by
  let x:=z.1.val*p+b
  let y:=z.2.val*p+b
  have charge : jumps net p b (x+l) y-jumps net p b x y-jumps net p b (x+l) (y+l)+jumps net p b x (y+l)=w z := by
    unfold jumps
    rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    have each (j : Jobs w) :
        jump p b (src net j) (dst j) (x+l) y-jump p b (src net j) (dst j) x y-
        jump p b (src net j) (dst j) (x+l) (y+l)+jump p b (src net j) (dst j) x (y+l)=
        mark (z=dst j)-mark (z=src net j) := corners (src net j) (dst j) z hl hp
    rw [sum_congr rfl (fun j _ => each j),sum_sub_distrib]
    have red : (∑ j : Jobs w, mark (z=src net j))=(minus w z:ℤ) := by
      calc
        _ = ∑ q : UnitAt (minus w), mark (z=q.1) := Equiv.sum_comp net.assign (fun q => mark (z=q.1))
        _ = _ := mass (minus w) z
    rw [red,show (∑ j : Jobs w, mark (z=dst j))=(plus w z:ℤ) from mass (plus w) z]
    exact (difference w z).symm
  have low (i : ℕ) : (i*p+b)%p ≤ b := by simp [Nat.add_mod,Nat.mod_eq_of_lt (show b < p by omega)]
  have high (i : ℕ) : (i*p+b+l)%p ≤ b := by rw [Nat.add_assoc,←hp]; simp
  have horizont (x y n : ℕ) (line : y%p ≤ b) :
      east (coloring net p b) x y n=topHeight net p b (x+n) y-topHeight net p b x y := by
    apply integral (P:=fun i => topHeight net p b i y)
    intro i hi; exact (dx net sep hl hp (Or.inr line) (Or.inr line)).2
  have vert (x y n : ℕ) (line : x%p ≤ b) :
      north (coloring net p b) x y n=height net p b x (y+n)-height net p b x y := by
    apply integral (P:=fun j => height net p b x j)
    intro i hi; exact (dy net sep hl hp (Or.inl line)).2
  change circ (coloring net p b) x y l l=_
  rw [circ,horizont x y l (low _),vert (x+l) y l (high _),horizont x (y+l) l (high _),vert x y l (low _)]
  simp only [topHeight]
  linarith

theorem characterization {s l b : ℕ} (hl : 2 ≤ l) (w : Cell s→ℤ) (sep : Separate w) :
    possible b l w ↔ (∑ h,w h)=0 ∧ (∀ h,3*(w h).natAbs≤2*l) ∧
      ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h)≤0 := by
  let p:=b+l
  have bp : b < p := by dsimp [p]; omega
  constructor
  · rintro ⟨f,law,pin,wind⟩
    exact ⟨conservation law pin bp rfl wind,individual wind,ideals law pin bp rfl wind⟩
  · rintro ⟨total,cap,cuts⟩
    obtain ⟨net⟩:=network_exists w total cap cuts
    exact ⟨coloring net p b,legal_net net sep hl rfl,rim_net net sep rfl,wound net sep hl rfl⟩

end MeshCriterion.Several

open MeshCriterion MeshCriterion.General MeshCriterion.Several in
theorem MeshCriterion : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : ℕ, 0 < s → 0 < b → 2 ≤ l →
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
  let before := fun (a h : F) => a.1 ≤ h.1 ∧ h.2 ≤ a.2
  ∀ w : V, (∀ a h : F, w a ≠ 0 → w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2) →
    (fits w ↔
      (∑ h : F, w h) = 0 ∧ (∀ h : F, 3*(w h).natAbs ≤ 2*l) ∧
      ∀ I : Finset F, (∀ h ∈ I, ∀ a : F, before a h → a ∈ I) → (∑ h ∈ I, w h) ≤ 0)) := by
  intro s b l hs hb hl
  dsimp only
  intro w separated
  simpa only [possible,Separate,Before,legal,mesh,rim,circ,east,north,path,step,normalize_ite] using
    characterization (b:=b) hl w separated
end PEqualNP.Outside.L_lib_2465


namespace PEqualNP.Outside.L_lib_2465
abbrev Layout (m n s : Nat) := (Fin m → Fin s × Fin s) × (Fin n → Fin s × Fin s)
def Good {m n s : Nat} (g : Layout m n s) : Prop :=
  Function.Injective (fun t : Fin m ⊕ Fin n => ((Sum.elim g.1 g.2) t).1) ∧
  Function.Injective (fun t : Fin m ⊕ Fin n => ((Sum.elim g.1 g.2) t).2) ∧
  StrictMono (fun i => (g.1 i).1) ∧ StrictMono (fun i => (g.1 i).2) ∧
  StrictMono (fun j => (g.2 j).1) ∧ StrictMono (fun j => (g.2 j).2)
theorem monoId {n : Nat} (f : Fin n → Fin n) (h : StrictMono f) (i : Fin n) : f i = i := by
  apply le_antisymm _ (h.id_le i)
  simpa using ((Fin.rev_strictAnti.comp_strictMono h).comp Fin.rev_strictAnti).id_le (Fin.rev i)
theorem axisRight {n : Nat} (g : Layout n 0 n) : Good g ↔
    g = ((fun i => (i,i)), Fin.elim0) := by
  constructor
  · intro h
    apply Prod.ext
    · funext i
      exact Prod.ext (monoId _ h.2.2.1 i) (monoId _ h.2.2.2.1 i)
    · funext j
      exact Fin.elim0 j
  · rintro rfl
    constructor
    · intro x y h
      cases x with
      | inl x => cases y with
                 | inl y => exact congrArg Sum.inl h
                 | inr y => exact Fin.elim0 y
      | inr x => exact Fin.elim0 x
    constructor
    · intro x y h
      cases x with
      | inl x => cases y with
                 | inl y => exact congrArg Sum.inl h
                 | inr y => exact Fin.elim0 y
      | inr x => exact Fin.elim0 x
    exact ⟨strictMono_id, strictMono_id, fun {x} => Fin.elim0 x, fun {x} => Fin.elim0 x⟩
theorem axisLeft {n : Nat} (g : Layout 0 n n) : Good g ↔
    g = (Fin.elim0, (fun i => (i,i))) := by
  constructor
  · intro h
    apply Prod.ext
    · funext j
      exact Fin.elim0 j
    · funext i
      exact Prod.ext (monoId _ h.2.2.2.2.1 i) (monoId _ h.2.2.2.2.2 i)
  · rintro rfl
    constructor
    · intro x y h
      cases x with
      | inr x => cases y with
                 | inr y => exact congrArg Sum.inr h
                 | inl y => exact Fin.elim0 y
      | inl x => exact Fin.elim0 x
    constructor
    · intro x y h
      cases x with
      | inr x => cases y with
                 | inr y => exact congrArg Sum.inr h
                 | inl y => exact Fin.elim0 y
      | inl x => exact Fin.elim0 x
    exact ⟨fun {x} => Fin.elim0 x, fun {x} => Fin.elim0 x, strictMono_id, strictMono_id⟩
theorem oneImage {A B : Type} [Fintype A] (key : A) (pred : A → Prop) [DecidablePred pred]
    (iffKey : ∀ x, pred x ↔ x=key) (encode : A → B) [DecidableEq B] :
    ((Finset.univ.filter pred).image encode).card=1 := by
  classical
  have h : Finset.univ.filter pred = {key} := by ext x; simp [iffKey]
  rw [h,Finset.image_singleton,Finset.card_singleton]
end PEqualNP.Outside.L_lib_2465
namespace PEqualNP.Outside.L_lib_2465
abbrev Pick (m n : Nat) := {s : Finset (Fin (m+n)) // s.card=m}
def leftSeq {m n : Nat} (s : Pick m n) := s.val.orderEmbOfFin s.property
def rightSeq {m n : Nat} (s : Pick m n) := s.valᶜ.orderEmbOfFin (k:=n) (by
  rw [Finset.card_compl,s.property,Fintype.card_fin]
  omega)
theorem leftIn {m n : Nat} (s : Pick m n) (i : Fin m) : leftSeq s i ∈ s.val := by
  exact Finset.orderEmbOfFin_mem _ _ _
theorem rightOut {m n : Nat} (s : Pick m n) (i : Fin n) : rightSeq s i ∉ s.val := by
  exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)
theorem combineInj {m n : Nat} (s : Pick m n) :
    Function.Injective (Sum.elim (leftSeq s) (rightSeq s)) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl ((leftSeq s).injective h)
    | inr j => change leftSeq s i = rightSeq s j at h
               exact False.elim (rightOut s j (h ▸ leftIn s i))
  | inr i =>
    cases b with
    | inl j => change rightSeq s i = leftSeq s j at h
               exact False.elim (rightOut s i (h.symm ▸ leftIn s j))
    | inr j => exact congrArg Sum.inr ((rightSeq s).injective h)
def decode {m n : Nat} (q : Pick m n × Pick m n) : Layout m n (m+n) :=
  (fun i => (leftSeq q.1 i,leftSeq q.2 i),fun j => (rightSeq q.1 j,rightSeq q.2 j))
theorem decodeGood {m n : Nat} (q : Pick m n × Pick m n) : Good (decode q) := by
  refine ⟨?_,?_,(leftSeq q.1).strictMono,(leftSeq q.2).strictMono,(rightSeq q.1).strictMono,(rightSeq q.2).strictMono⟩
  · intro x y h
    apply combineInj q.1
    cases x <;> cases y <;> exact h
  · intro x y h
    apply combineInj q.2
    cases x <;> cases y <;> exact h
def pickSeq {m n : Nat} (f : Fin m → Fin (m+n)) (h : StrictMono f) : Pick m n :=
  ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ h.injective]; simp⟩
theorem recoverLeft {m n : Nat} (f : Fin m → Fin (m+n)) (h : StrictMono f) :
    f = leftSeq (pickSeq f h) := by
  apply Finset.orderEmbOfFin_unique _ _ h
  exact fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
theorem recoverRight {m n : Nat} (f : Fin m → Fin (m+n)) (g : Fin n → Fin (m+n)) (h : StrictMono f)
    (hg : StrictMono g) (dis : ∀ i j, f i ≠ g j) : g = rightSeq (pickSeq f h) := by
  apply Finset.orderEmbOfFin_unique _ _ hg
  intro j
  apply Finset.mem_compl.mpr
  intro mem
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
  exact dis i j hi
def encode {m n : Nat} (p : {g : Layout m n (m+n) // Good g}) : Pick m n × Pick m n :=
  (pickSeq (fun i => (p.val.1 i).1) p.property.2.2.1,
    pickSeq (fun i => (p.val.1 i).2) p.property.2.2.2.1)
theorem recoverLayout {m n : Nat} (p : {g : Layout m n (m+n) // Good g}) :
    p.val = decode (encode p) := by
  obtain ⟨⟨a,b⟩,xinj,yinj,ax,ay,bx,by'⟩ := p
  apply Prod.ext
  · funext i
    exact Prod.ext (congrFun (recoverLeft _ ax) i) (congrFun (recoverLeft _ ay) i)
  · funext j
    have dx : ∀ i j, (a i).1 ≠ (b j).1 := fun i j eq => Sum.inl_ne_inr (xinj (a₁:=Sum.inl i) (a₂:=Sum.inr j) eq)
    have dy : ∀ i j, (a i).2 ≠ (b j).2 := fun i j eq => Sum.inl_ne_inr (yinj (a₁:=Sum.inl i) (a₂:=Sum.inr j) eq)
    exact Prod.ext (congrFun (recoverRight _ _ ax bx dx) j) (congrFun (recoverRight _ _ ay by' dy) j)
end PEqualNP.Outside.L_lib_2465
namespace PEqualNP.Outside.L_lib_2465
def layoutEquiv (m n : Nat) : {g : Layout m n (m+n) // Good g} ≃ Pick m n × Pick m n where
  toFun := encode
  invFun q := ⟨decode q,decodeGood q⟩
  left_inv p := Subtype.ext (recoverLayout p).symm
  right_inv q := by
    apply Prod.ext
    · exact Subtype.ext (Finset.image_orderEmbOfFin_univ q.1.val q.1.property)
    · exact Subtype.ext (Finset.image_orderEmbOfFin_univ q.2.val q.2.property)
theorem layoutCount (m n : Nat) [Fintype {g : Layout m n (m+n) // Good g}] :
    Fintype.card {g : Layout m n (m+n) // Good g} = (Nat.choose (m+n) m)^2 := by
  rw [Fintype.card_congr (layoutEquiv m n), Fintype.card_prod]
  simp [Pick,Fintype.card_finset_len,pow_two]
theorem relationUpper {m n : Nat} {B : Type} (encodeRelation : Layout m n (m+n) → B)
    [Fintype (Layout m n (m+n))] [DecidablePred (Good (m:=m) (n:=n) (s:=m+n))] [DecidableEq B] :
    ((Finset.univ.filter Good).image encodeRelation).card ≤ (Nat.choose (m+n) m)^2 := by
  apply Finset.card_image_le.trans
  rw [← Fintype.card_subtype,layoutCount]
end PEqualNP.Outside.L_lib_2465
namespace PEqualNP.Outside.L_lib_2465
def Push {T F : Type} [Fintype T] [DecidableEq F] (f : T → F) (q : T → ℤ) (z : F) : ℤ :=
  ∑ t, if f t = z then q t else 0
theorem pushAt {T F : Type} [Fintype T] [DecidableEq F] (f : T → F) (hf : Function.Injective f)
    (q : T → ℤ) (t : T) : Push f q (f t) = q t := by
  classical
  simp [Push,hf.eq_iff]
theorem pushOff {T F : Type} [Fintype T] [DecidableEq F] (f : T → F) (q : T → ℤ) (z : F)
    (hz : z ∉ Set.range f) : Push f q z = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro t _
  simp [show f t ≠ z from fun e => hz ⟨t,e⟩]
theorem pushSum {T F : Type} [Fintype T] [DecidableEq F] (f : T → F) (q : T → ℤ) (U : Finset F) :
    (∑ z ∈ U, Push f q z) = ∑ t ∈ Finset.univ.filter (fun t => f t ∈ U), q t := by
  classical
  rw [Finset.sum_filter]
  unfold Push
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [eq_comm]
def Ideal {A : Type} (r : A → A → Prop) (U : Finset A) : Prop :=
  ∀ j ∈ U, ∀ i, r i j → i ∈ U
def CutRule {A : Type} (r : A → A → Prop) (w : A → ℤ) : Prop :=
  ∀ U : Finset A, Ideal r U → (∑ i ∈ U, w i) ≤ 0
theorem pushCuts {T F : Type} [Fintype T] [Fintype F] [DecidableEq F]
    (f : T → F) (q : T → ℤ) (r : F → F → Prop) (refl : ∀ x, r x x)
    (trans : ∀ {x y z}, r x y → r y z → r x z) :
    CutRule r (Push f q) ↔ CutRule (fun i j => r (f i) (f j)) q := by
  classical
  constructor
  · intro all U hu
    let cover := Finset.univ.filter (fun z => ∃ j ∈ U, r z (f j))
    have hc : Ideal r cover := by
      intro j hj i hij
      obtain ⟨t,ht,hj'⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,ht,trans hij hj'⟩
    have pre : Finset.univ.filter (fun t => f t ∈ cover) = U := by
      ext i
      simp only [cover,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun ⟨j,hj,le⟩ => hu j hj i le,fun hi => ⟨i,hi,refl _⟩⟩
    have result := all cover hc
    rwa [pushSum,pre] at result
  · intro all U hu
    rw [pushSum]
    apply all
    intro j hj i hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu _ (Finset.mem_filter.mp hj).2 _ hij⟩
theorem pushTotal {T F : Type} [Fintype T] [Fintype F] [DecidableEq F] (f : T → F) (q : T → ℤ) :
    (∑ z, Push f q z) = ∑ i, q i := by simp [pushSum]
theorem pushCap {T F : Type} [Fintype T] [DecidableEq F] (f : T → F) (hf : Function.Injective f)
    (q : T → ℤ) (l : Nat) :
    (∀ z, 3*(Push f q z).natAbs ≤ 2*l) ↔ ∀ i, 3*(q i).natAbs ≤ 2*l := by
  constructor
  · intro h i
    simpa [pushAt f hf] using h (f i)
  · intro h z
    by_cases hz : z ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hz
      simpa [pushAt f hf] using h i
    · simp [pushOff f q z hz]
end PEqualNP.Outside.L_lib_2465
namespace PEqualNP.Outside.L_lib_2465
def Fits (s b l : Nat) (w : Fin s × Fin s → ℤ) : Prop :=
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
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
    fits w
def Before {s : Nat} (u v : Fin s × Fin s) : Prop := u.1 ≤ v.1 ∧ v.2 ≤ u.2
def Allowed {T : Type} [Fintype T] (l : Nat) (r : T → T → Prop) (q : T → ℤ) : Prop :=
  (∑ i, q i) = 0 ∧ (∀ i, 3*(q i).natAbs ≤ 2*l) ∧ CutRule r q
theorem fitsPush {T : Type} [Fintype T] (s b l : Nat) (hs : 0<s) (hb : 0<b) (hl : 2≤l)
    (f : T → Fin s × Fin s) (hx : Function.Injective (fun i => (f i).1))
    (hy : Function.Injective (fun i => (f i).2)) (q : T → ℤ) :
    Fits s b l (Push f q) ↔ Allowed l (fun i j => Before (f i) (f j)) q := by
  classical
  have hinj : Function.Injective f := fun _ _ eq => hx (congrArg Prod.fst eq)
  have src (z) (hn : Push f q z ≠ 0) : z ∈ Set.range f := by
    by_contra no
    exact hn (pushOff f q z no)
  have rook : ∀ a h, Push f q a ≠ 0 → Push f q h ≠ 0 → a ≠ h →
      a.1 ≠ h.1 ∧ a.2 ≠ h.2 := by
    intro a h ha hh ne
    obtain ⟨i,rfl⟩ := src a ha
    obtain ⟨j,rfl⟩ := src h hh
    exact ⟨fun eq => ne (congrArg f (hx eq)),fun eq => ne (congrArg f (hy eq))⟩
  have crit : Fits s b l (Push f q) ↔ (∑ z, Push f q z) = 0 ∧
      (∀ z, 3*(Push f q z).natAbs ≤ 2*l) ∧ CutRule Before (Push f q) :=
    PEqualNP.Outside.L_lib_2465.MeshCriterion s b l hs hb hl _ rook
  have tr {x y z : Fin s × Fin s} (h : Before x y) (k : Before y z) : Before x z :=
    ⟨h.1.trans k.1,k.2.trans h.2⟩
  rw [crit,pushTotal,pushCap f hinj,pushCuts f q Before (fun x => ⟨le_rfl,le_rfl⟩) tr]
  rfl
end PEqualNP.Outside.L_lib_2465
namespace PEqualNP.Outside.L_lib_2465
def Probe {T : Type} [DecidableEq T] (u v t : T) : ℤ :=
  (if t=v then 1 else 0) - (if t=u then 1 else 0)
theorem probeSum {T : Type} [DecidableEq T] (u v : T) (U : Finset T) :
    (∑ t ∈ U, Probe u v t) = (if v ∈ U then 1 else 0) - (if u ∈ U then 1 else 0) := by
  classical
  simp [Probe,Finset.sum_sub_distrib]
theorem probeAllowed {T : Type} [Fintype T] [DecidableEq T] (l : Nat) (hl : 2≤l)
    (r : T → T → Prop) (refl : ∀ x, r x x) (trans : ∀ {i j k}, r i j → r j k → r i k)
    (u v : T) : Allowed l r (Probe u v) ↔ r u v := by
  classical
  constructor
  · intro h
    let I := Finset.univ.filter (fun t => r t v)
    have ideal : Ideal r I := fun j hj i hij =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,trans hij (Finset.mem_filter.mp hj).2⟩
    have cut := h.2.2 I ideal
    rw [probeSum] at cut
    by_contra no
    have hv : v ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,refl _⟩
    have hu : u ∉ I := fun hm => no (Finset.mem_filter.mp hm).2
    simp [hv,hu] at cut
  · intro edge
    refine ⟨?_,?_,?_⟩
    · simp [probeSum]
    · intro i
      unfold Probe
      split <;> split <;> norm_num <;> omega
    · intro U hu
      rw [probeSum]
      by_cases hv : v ∈ U
      · simp [hv,hu v hv u edge]
      · simp [hv]
        split <;> decide
theorem relationDetects {T : Type} [Fintype T] [DecidableEq T] (l : Nat) (hl : 2≤l)
    (r s : T → T → Prop) (hr : ∀ i, r i i) (hs : ∀ i, s i i)
    (tr : ∀ {i j k}, r i j → r j k → r i k) (ts : ∀ {i j k}, s i j → s j k → s i k) :
    (∀ q, Allowed l r q ↔ Allowed l s q) ↔ ∀ i j, r i j ↔ s i j := by
  constructor
  · intro same i j
    exact (probeAllowed l hl r hr tr i j).symm.trans ((same (Probe i j)).trans (probeAllowed l hl s hs ts i j))
  · intro same
    have eq : r=s := funext fun i => funext fun j => propext (same i j)
    subst s
    intro q
    rfl
end PEqualNP.Outside.L_lib_2465
namespace PEqualNP.Outside.L_lib_2465
def place {m n s : Nat} (g : Layout m n s) := Sum.elim g.1 g.2
def orderTable {m n s : Nat} (g : Layout m n s) (i j : Fin m ⊕ Fin n) : Prop :=
  Before (place g i) (place g j)
def answerSet {m n s : Nat} (b l : Nat) (g : Layout m n s) : Set ((Fin m → ℤ) × (Fin n → ℤ)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  {w | Fits s b l (fun z => (∑ i, if g.1 i = z then w.1 i else 0) + ∑ j, if g.2 j = z then w.2 j else 0)}
theorem answerIff {m n s b l : Nat} (hs : 0<s) (hb : 0<b) (hl : 2≤l)
    (g : Layout m n s) (good : Good g) (w : (Fin m → ℤ) × (Fin n → ℤ)) :
    w ∈ answerSet b l g ↔ Allowed l (orderTable g) (Sum.elim w.1 w.2) := by
  have crit := fitsPush s b l hs hb hl (place g) good.1 good.2.1 (Sum.elim w.1 w.2)
  apply Iff.trans _ crit
  apply iff_of_eq
  change Fits s b l _ = Fits s b l _
  apply congrArg (Fits s b l)
  funext z
  simp only [Push,Fintype.sum_sum_type,place,Sum.elim_inl,Sum.elim_inr]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    by_cases e : g.1 i = z <;> simp [e]
  · apply Finset.sum_congr rfl
    intro j hj
    by_cases e : g.2 j = z <;> simp [e]
theorem sameAnswers {m n s b l : Nat} (hs : 0<s) (hb : 0<b) (hl : 2≤l)
    (g h : Layout m n s) (gg : Good g) (gh : Good h) :
    answerSet b l g = answerSet b l h ↔ orderTable g = orderTable h := by
  have refl (z : Layout m n s) (i) : orderTable z i i := ⟨le_rfl,le_rfl⟩
  have trans (z : Layout m n s) {i j k} (x : orderTable z i j) (y : orderTable z j k) :
      orderTable z i k := ⟨x.1.trans y.1,y.2.trans x.2⟩
  constructor
  · intro e
    have same (q : Fin m ⊕ Fin n → ℤ) : Allowed l (orderTable g) q ↔ Allowed l (orderTable h) q := by
      let w : (Fin m → ℤ) × (Fin n → ℤ) := (q ∘ Sum.inl,q ∘ Sum.inr)
      have extq : Sum.elim w.1 w.2 = q := funext fun t => by cases t <;> rfl
      rw [← extq, ← answerIff hs hb hl g gg w, ← answerIff hs hb hl h gh w,e]
    have pointwise := (relationDetects l hl _ _ (refl g) (refl h) (trans g) (trans h)).mp same
    exact funext fun i => funext fun j => propext (pointwise i j)
  · intro e
    ext w
    rw [answerIff hs hb hl g gg,answerIff hs hb hl h gh,e]
theorem cardImageCongr {A B C : Type} [DecidableEq B] [DecidableEq C]
    (s : Finset A) (f : A → B) (g : A → C)
    (same : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  classical
  let pick (v : B) (hv : v ∈ s.image f) : A := Classical.choose (Finset.mem_image.mp hv)
  have spec (v : B) (hv : v ∈ s.image f) : pick v hv ∈ s ∧ f (pick v hv) = v :=
    Classical.choose_spec (Finset.mem_image.mp hv)
  apply Finset.card_bij (fun v hv => g (pick v hv))
  · intro v hv
    exact Finset.mem_image.mpr ⟨_,(spec v hv).1,rfl⟩
  · intro v hv u hu eq
    exact (spec v hv).2.symm.trans (((same _ (spec v hv).1 _ (spec u hu).1).mpr eq).trans (spec u hu).2)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have hv := Finset.mem_image_of_mem f hx
    exact ⟨f x,hv,(same _ (spec _ hv).1 x hx).mp (spec _ hv).2⟩
end PEqualNP.Outside.L_lib_2465
namespace PEqualNP.Outside.L_lib_2465
noncomputable def combinCount (m n : Nat) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ.filter (Good (m:=m) (n:=n) (s:=m+n))).image orderTable).card
noncomputable def meshCount (b l m n : Nat) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ.filter (Good (m:=m) (n:=n) (s:=m+n))).image (answerSet b l)).card
theorem removeMesh {m n b l : Nat} (hb : 0<b) (hl : 2≤l) :
    meshCount b l m n = combinCount m n := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold meshCount combinCount
  apply cardImageCongr
  intro g hg h hh
  by_cases hp : 0 < m + n
  · exact sameAnswers hp hb hl _ _ (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hh).2
  obtain ⟨hm,hn⟩ := Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hp)
  subst m
  subst n
  have eq : g=h := Subsingleton.elim _ _
  subst h
  exact ⟨fun _ => rfl,fun _ => rfl⟩
end PEqualNP.Outside.L_lib_2465


namespace PEqualNP.Outside.L_lib_2465
abbrev Column := Nat × Nat
def firstCol (m : Nat) (xs : List Column) : Column := xs.headD (m,m)
def floorCol (p : Column) : Column := (min p.1 p.2,min p.1 p.2)
def signedCol (p : Column) : Option Column := if p.1 = p.2 then none else some p
def valid (m : Nat) : List Column → Prop
  | [] => True
  | p::xs => p.1 ≤ (firstCol m xs).1 ∧ p.2 ≤ (firstCol m xs).2 ∧ valid m xs
def clear (m : Nat) : List Column → Prop
  | [] => True
  | p::xs => (p.1 = p.2 → p.1 = min (firstCol m xs).1 (firstCol m xs).2) ∧ clear m xs
def normalize (m : Nat) : List (Option Column) → List Column
  | [] => []
  | none::xs => let rest := normalize m xs; floorCol (firstCol m rest) :: rest
  | some p::xs => p :: normalize m xs
theorem normalizedSigns (m : Nat) (xs : List Column) :
    (normalize m (xs.map signedCol)).map signedCol = xs.map signedCol ∧ clear m (normalize m (xs.map signedCol)) := by
  induction xs with
  | nil => exact ⟨rfl,trivial⟩
  | cons p xs ih =>
    by_cases eq : p.1=p.2
    · simpa [signedCol,eq,normalize,floorCol,clear] using ih
    · simpa [signedCol,eq,normalize,clear] using ih
theorem eqNormalized (m : Nat) {xs : List Column} (h : clear m xs) :
    normalize m (xs.map signedCol) = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases e : p.1=p.2
    · have first := h.1 e
      have col : floorCol (firstCol m xs) = p := Prod.ext first.symm (first.symm.trans e)
      simp [signedCol,e,normalize,ih h.2,col]
    · simp [signedCol,e,normalize,ih h.2]
theorem normalizedValid (m : Nat) {xs : List Column} (h : valid m xs) :
    valid m (normalize m (xs.map signedCol)) ∧
    (firstCol m xs).1 ≤ (firstCol m (normalize m (xs.map signedCol))).1 ∧
    (firstCol m xs).2 ≤ (firstCol m (normalize m (xs.map signedCol))).2 := by
  induction xs with
  | nil => exact ⟨trivial,le_rfl,le_rfl⟩
  | cons p xs ih =>
    obtain ⟨ok,lo,hi⟩ := ih h.2.2
    have a := h.1.trans lo
    have b := h.2.1.trans hi
    by_cases e : p.1=p.2
    · simp only [List.map_cons,signedCol,e,if_true,normalize]
      exact ⟨⟨min_le_left _ _,min_le_right _ _,ok⟩,le_min a (e ▸ b),le_min (e ▸ a) b⟩
    · simp only [List.map_cons,signedCol,e,if_false,normalize]
      exact ⟨⟨a,b,ok⟩,le_rfl,le_rfl⟩
end PEqualNP.Outside.L_lib_2465

namespace PEqualNP.Outside.L_lib_2465
def Cross (p : Column) (i : Nat) : Prop × Prop :=
  (i < p.1 ∧ p.2 ≤ i, p.1 ≤ i ∧ i < p.2)
theorem intervalEnds {a b c d m : Nat} (ab : a < b) (cd : c < d) (bm : b ≤ m) (dm : d ≤ m)
    (same : ∀ i < m, (a ≤ i ∧ i < b) ↔ (c ≤ i ∧ i < d)) : a=c ∧ b=d := by
  have ha := (same a (by omega)).mp ⟨le_rfl,ab⟩
  have hc := (same c (by omega)).mpr ⟨le_rfl,cd⟩
  have hb := (same (b-1) (by omega)).mp ⟨by omega,by omega⟩
  have hd := (same (d-1) (by omega)).mpr ⟨by omega,by omega⟩
  omega
theorem columnDetected {m : Nat} (p q : Column)
    (px : p.1 ≤ m) (py : p.2 ≤ m) (qx : q.1 ≤ m) (qy : q.2 ≤ m) :
    (∀ i < m, Cross p i = Cross q i) ↔ signedCol p = signedCol q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  change a ≤ m at px
  change b ≤ m at py
  change c ≤ m at qx
  change d ≤ m at qy
  constructor
  · intro same
    have hx (i) (hi : i < m) : (b ≤ i ∧ i < a) ↔ (d ≤ i ∧ i < c) := by
      have e := congrArg Prod.fst (same i hi)
      change (i < a ∧ b ≤ i) = (i < c ∧ d ≤ i) at e
      simpa only [and_comm] using Iff.of_eq e
    have hy (i) (hi : i < m) : (a ≤ i ∧ i < b) ↔ (c ≤ i ∧ i < d) :=
      Iff.of_eq (congrArg Prod.snd (same i hi))
    rcases lt_trichotomy a b with h | h | h
    · have left := (hy a (by omega)).mp ⟨le_rfl,h⟩
      obtain ⟨rfl,rfl⟩ := intervalEnds h (by omega : c < d) py qy hy
      rfl
    · subst b
      have e : c=d := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with lt|gt
        · have z := (hy c (by omega)).mpr ⟨le_rfl,lt⟩; omega
        · have z := (hx d (by omega)).mpr ⟨le_rfl,gt⟩; omega
      simp [signedCol,e]
    · have left := (hx b (by omega)).mp ⟨le_rfl,h⟩
      obtain ⟨rfl,rfl⟩ := intervalEnds h (by omega : d < c) px qx hx
      rfl
  · intro same i _
    by_cases e : a=b
    · have eq : c=d := by simpa [signedCol,e] using same.symm
      subst a
      subst c
      apply Prod.ext <;> apply propext <;> change (_ ∧ _) ↔ (_ ∧ _) <;> omega
    · by_cases k : c=d
      · simp [signedCol,e,k] at same
      · have eq : (a,b)=(c,d) := by simpa [signedCol,e,k] using same
        rw [eq]
end PEqualNP.Outside.L_lib_2465

namespace PEqualNP.Outside.L_lib_2465
theorem firstAppend (m i : Nat) (pre tail : List Column) :
    firstCol m (pre ++ (i,i)::tail) = firstCol i pre := by cases pre <;> rfl
theorem validAppend (m i : Nat) (pre tail : List Column) :
    valid m (pre ++ (i,i)::tail) ↔ valid i pre ∧ valid m ((i,i)::tail) := by
  induction pre with
  | nil => simp [valid]
  | cons a pre ih =>
    change (_ ∧ _ ∧ valid m (pre ++ (i,i)::tail)) ↔ (_ ∧ _ ∧ valid i pre) ∧ _
    rw [show firstCol m (pre.append ((i,i)::tail)) = firstCol i pre from firstAppend m i pre tail,ih]
    tauto
theorem clearAppend (m i : Nat) (pre tail : List Column) :
    clear m (pre ++ (i,i)::tail) ↔ clear i pre ∧ clear m ((i,i)::tail) := by
  induction pre with
  | nil => simp [clear]
  | cons a pre ih =>
    change ((_ → _) ∧ clear m (pre ++ (i,i)::tail)) ↔ ((_ → _) ∧ clear i pre) ∧ _
    rw [show firstCol m (pre.append ((i,i)::tail)) = firstCol i pre from firstAppend m i pre tail,ih]
    tauto
def splitAtCorner (m : Nat) : List Column → Option (List Column × Nat × List Column)
  | [] => none
  | p::xs =>
    if p.1 = p.2 ∧ p.1 < min (firstCol m xs).1 (firstCol m xs).2 then some ([],p.1,xs)
    else (splitAtCorner m xs).map (fun k => (p::k.1,k.2))
theorem splitNone (m : Nat) (xs : List Column) (ok : valid m xs) :
    splitAtCorner m xs = none ↔ clear m xs := by
  induction xs with
  | nil => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | cons p xs ih =>
    have lo := ok.1
    have hi := ok.2.1
    specialize ih ok.2.2
    by_cases bad : p.1 = p.2 ∧ p.1 < min (firstCol m xs).1 (firstCol m xs).2
    · simp only [splitAtCorner,if_pos bad,clear,Option.some_ne_none,false_iff,not_and]
      exact fun h => False.elim ((ne_of_lt bad.2) (h bad.1))
    · have stable : p.1 = p.2 → p.1 = min (firstCol m xs).1 (firstCol m xs).2 := by
        intro e
        exact le_antisymm (le_min lo (e ▸ hi)) (le_of_not_gt fun h => bad ⟨e,h⟩)
      simp only [splitAtCorner,if_neg bad,Option.map_eq_none_iff,clear,stable,imp_self,true_and,ih] <;> tauto
theorem splitJoin (m i : Nat) (pre tail : List Column) (clean : clear i pre)
    (jump : i < min (firstCol m tail).1 (firstCol m tail).2) :
    splitAtCorner m (pre ++ (i,i)::tail) = some (pre,i,tail) := by
  induction pre with
  | nil =>
    change (if i=i ∧ i < min (firstCol m tail).1 (firstCol m tail).2 then some ([],i,tail) else _) = _
    rw [if_pos ⟨rfl,jump⟩]
  | cons p pre ih =>
    have noJump : ¬ (p.1 = p.2 ∧ p.1 < min (firstCol i pre).1 (firstCol i pre).2) := by
      intro ⟨e,h⟩
      exact (ne_of_lt h) (clean.1 e)
    simp only [List.cons_append,splitAtCorner,firstAppend m i pre tail,if_neg noJump,ih clean.2,Option.map_some]
end PEqualNP.Outside.L_lib_2465

namespace PEqualNP.Outside.L_lib_2465
def rank {k s : Nat} (f : Fin k → Fin s) (z : Fin s) := (Finset.univ.filter (fun i => f i < z)).card
theorem rankSelf {k s : Nat} (f : Fin k → Fin s) (h : StrictMono f) (i : Fin k) : rank f (f i) = i.val := by
  unfold rank
  rw [show Finset.univ.filter (fun j => f j < f i) = Finset.Iio i by ext j; simp [h.lt_iff_lt],Fin.card_Iio]
theorem beforeRank {k s : Nat} (f : Fin k → Fin s) (h : StrictMono f) (z : Fin s) (i : Fin k) :
    f i < z ↔ i.val < rank f z := by
  constructor
  · intro lo
    have sub : Finset.Iic i ⊆ Finset.univ.filter (fun j => f j < z) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h.monotone (Finset.mem_Iic.mp hj)).trans_lt lo⟩
    have ineq := Finset.card_le_card sub
    simpa [rank,Fin.card_Iic,Nat.succ_le_iff] using ineq
  · contrapose!
    intro lo
    have sub : Finset.univ.filter (fun j => f j < z) ⊆ Finset.Iio i :=
      fun j hj => Finset.mem_Iio.mpr (h.lt_iff_lt.mp ((Finset.mem_filter.mp hj).2.trans_le lo))
    simpa [rank,Fin.card_Iio] using Finset.card_le_card sub
def leftCount {m n : Nat} (s : Pick m n) (j : Fin n) := rank (leftSeq s) (rightSeq s j)
theorem prefixBound {m n : Nat} (s : Pick m n) (j : Fin n) : leftCount s j ≤ m := by
  unfold leftCount rank
  exact (Finset.card_filter_le _ _).trans_eq (by simp)
theorem prefixMono {m n : Nat} (s : Pick m n) : Monotone (leftCount s) := by
  intro i j ij
  unfold leftCount rank
  apply Finset.card_le_card
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.trans_le ((rightSeq s).monotone ij)⟩
theorem rightPosition {m n : Nat} (s : Pick m n) (j : Fin n) :
    (rightSeq s j).val = leftCount s j + j.val := by
  classical
  let e := Equiv.ofBijective (Sum.elim (leftSeq s) (rightSeq s))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨combineInj s,by simp⟩)
  let z := rightSeq s j
  have sum := e.sum_comp (fun k => if k < z then (1:Nat) else 0)
  change (∑ t : Fin m ⊕ Fin n, if Sum.elim (leftSeq s) (rightSeq s) t < z then 1 else 0) = _ at sum
  rw [Fintype.sum_sum_type] at sum
  have cardSum {k : Nat} (f : Fin k → Fin (m+n)) : (∑ i, if f i < z then (1:Nat) else 0) = rank f z :=
    Finset.sum_boole _ _
  simp only [Sum.elim_inl,Sum.elim_inr] at sum
  have key : rank (leftSeq s) z + rank (rightSeq s) z = rank id z :=
    ((congrArg₂ Nat.add (cardSum (leftSeq s)) (cardSum (rightSeq s))).symm.trans sum).trans (cardSum id)
  have left := rankSelf _ (rightSeq s).strictMono j
  have total := rankSelf id strictMono_id z
  exact total.symm.trans ((key.symm).trans (congrArg (fun k => leftCount s j + k) left))
end PEqualNP.Outside.L_lib_2465

namespace PEqualNP.Outside.L_lib_2465
abbrev Levels (m n : Nat) := {p : Fin n → Nat // Monotone p ∧ ∀ j, p j ≤ m}
def rightAt {m n : Nat} (p : Levels m n) (j : Fin n) : Fin (m+n) :=
  ⟨p.val j + j.val,Nat.add_lt_add_of_le_of_lt (p.property.2 j) j.isLt⟩
theorem rightAtStrict {m n : Nat} (p : Levels m n) : StrictMono (rightAt p) := fun _ _ ij =>
  Nat.add_lt_add_of_le_of_lt (p.property.1 (le_of_lt ij)) ij
def pickLevels {m n : Nat} (p : Levels m n) : Pick m n :=
  ⟨(Finset.univ.image (rightAt p))ᶜ, by
    rw [Finset.card_compl,Finset.card_image_of_injective _ (rightAtStrict p).injective]
    simp⟩
theorem restoreRight {m n : Nat} (p : Levels m n) : rightAt p = rightSeq (pickLevels p) := by
  apply Finset.orderEmbOfFin_unique _ _ (rightAtStrict p)
  intro j
  change rightAt p j ∈ (Finset.univ.image (rightAt p))ᶜᶜ
  simp
def axisLevels (m n : Nat) : Pick m n ≃ Levels m n :=
  { toFun := fun s => ⟨leftCount s,prefixMono s,prefixBound s⟩
    invFun := pickLevels
    left_inv := by
      intro s
      apply Subtype.ext
      change (Finset.univ.image (rightAt ⟨leftCount s,prefixMono s,prefixBound s⟩))ᶜ = s.val
      have eq : rightAt ⟨leftCount s,prefixMono s,prefixBound s⟩ = rightSeq s :=
        funext fun j => Fin.ext (rightPosition s j).symm
      rw [eq]
      have comp : Finset.univ.image (rightSeq s) = s.valᶜ := Finset.image_orderEmbOfFin_univ _ _
      rw [comp,compl_compl]
    right_inv := by
      intro p
      apply Subtype.ext
      funext j
      have pos := rightPosition (pickLevels p) j
      rw [← restoreRight] at pos
      exact Nat.add_right_cancel (show leftCount (pickLevels p) j + j.val = p.val j + j.val from pos.symm) }
end PEqualNP.Outside.L_lib_2465

namespace PEqualNP.Outside.L_lib_2465
abbrev Profile (m n : Nat) := {xs : List Column // xs.length = n ∧ valid m xs}
abbrev ClearProfile (m n : Nat) := {p : Profile m n // clear m p.val}
def cellAt (m : Nat) (xs : List Column) (i : Nat) := xs.getD i (m,m)
theorem stepsValid (m : Nat) (xs : List Column) : valid m xs ↔
    ∀ i, cellAt m xs i ≤ cellAt m xs (i+1) := by
  induction xs with
  | nil => exact ⟨fun _ _ => le_rfl,fun _ => trivial⟩
  | cons p xs ih =>
    have head : cellAt m (p::xs) 1 = firstCol m xs := by cases xs <;> rfl
    constructor
    · intro h i
      cases i with
      | zero => rw [show 0+1=1 from rfl,head]; exact ⟨h.1,h.2.1⟩
      | succ i => exact (ih.mp h.2.2) i
    · intro h
      have first := h 0
      rw [show 0+1=1 from rfl,head] at first
      exact ⟨first.1,first.2,ih.mpr (fun i => h (i+1))⟩
theorem cellBound {m : Nat} {xs : List Column} (h : valid m xs) (i : Nat) :
    cellAt m xs i ≤ (m,m) := by
  have mono := monotone_nat_of_le_succ ((stepsValid m xs).mp h)
  have stop : cellAt m xs (max i xs.length) = (m,m) := by
    simp [cellAt,List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_max_right i xs.length)]
  exact stop ▸ mono (le_max_left i xs.length)
def zipLevels {m n : Nat} (p : Levels m n × Levels m n) : Profile m n :=
  ⟨List.ofFn (fun j => (p.1.val j,p.2.val j)),List.length_ofFn, by
    apply (stepsValid _ _).mpr
    intro i
    by_cases h : i+1 < n
    · have hi : i < n := by omega
      simp [cellAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,hi,h]
      exact ⟨p.1.property.1 (show (⟨i,hi⟩ : Fin n) ≤ ⟨i+1,h⟩ by exact Nat.le_succ _),
        p.2.property.1 (show (⟨i,hi⟩ : Fin n) ≤ ⟨i+1,h⟩ by exact Nat.le_succ _)⟩
    · have last : ¬ i+1 < (List.ofFn (fun j : Fin n => (p.1.val j,p.2.val j))).length := by simpa using h
      by_cases hi : i < n
      · simp [cellAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,hi,h]
        exact ⟨p.1.property.2 _,p.2.property.2 _⟩
      · simp [cellAt,List.getD_eq_getElem?_getD,hi,h]⟩
def readLevels {m n : Nat} (p : Profile m n) : Levels m n × Levels m n :=
  let mono := monotone_nat_of_le_succ ((stepsValid _ _).mp p.property.2)
  (⟨fun j => (cellAt m p.val j.val).1,fun _ _ h => (mono h).1,fun j => (cellBound p.property.2 j.val).1⟩,
   ⟨fun j => (cellAt m p.val j.val).2,fun _ _ h => (mono h).2,fun j => (cellBound p.property.2 j.val).2⟩)
theorem cellZip {m n : Nat} (p : Levels m n × Levels m n) (j : Fin n) :
    cellAt m (zipLevels p).val j.val = (p.1.val j,p.2.val j) := by
  simp [cellAt,zipLevels,List.getD_eq_getElem?_getD,j.isLt]
def profileEquiv (m n : Nat) : (Levels m n × Levels m n) ≃ Profile m n where
  toFun := zipLevels
  invFun := readLevels
  left_inv p := by
    apply Prod.ext
    · exact Subtype.ext (funext fun j => congrArg Prod.fst (cellZip p j))
    · exact Subtype.ext (funext fun j => congrArg Prod.snd (cellZip p j))
  right_inv p := by
    apply Subtype.ext
    apply List.ext_getElem
    · simpa [zipLevels] using p.property.1.symm
    · intro i hi hj
      change (List.ofFn _)[i] = _
      simp [List.getElem_ofFn,readLevels,cellAt,List.getD_eq_getElem?_getD,hj]
end PEqualNP.Outside.L_lib_2465

namespace PEqualNP.Outside.L_lib_2465
def profiles (m n : Nat) : (Pick m n × Pick m n) ≃ Profile m n :=
  ((axisLevels m n).prodCongr (axisLevels m n)).trans (profileEquiv m n)
theorem lenNorm (m : Nat) (xs : List (Option Column)) : (normalize m xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons o xs ih => cases o <;> simp [normalize,ih]
def canonical {m n : Nat} (p : Profile m n) : ClearProfile m n :=
  ⟨⟨normalize m (p.val.map signedCol),by rw [lenNorm,List.length_map,p.property.1],(normalizedValid m p.property.2).1⟩,
    (normalizedSigns m p.val).2⟩
theorem canonOnto {m n : Nat} (p : ClearProfile m n) : canonical p.val = p :=
  Subtype.ext (Subtype.ext (eqNormalized _ p.property))
theorem canonEq {m n : Nat} (p q : Profile m n) : canonical p = canonical q ↔
    ∀ j : Fin n, signedCol (cellAt m p.val j.val) = signedCol (cellAt m q.val j.val) := by
  have lists : canonical p = canonical q ↔ p.val.map signedCol = q.val.map signedCol := by
    constructor
    · intro eq
      exact (normalizedSigns m p.val).1.symm.trans ((congrArg (fun z : ClearProfile m n => z.val.val.map signedCol) eq).trans (normalizedSigns m q.val).1)
    · exact fun eq => Subtype.ext (Subtype.ext (congrArg (normalize m) eq))
  rw [lists]
  constructor
  · intro e j
    have point (v : Profile m n) : (v.val.map signedCol).getD j.val none = signedCol (cellAt m v.val j.val) := by
      have h : j.val < v.val.length := by rw [v.property.1]; exact j.isLt
      simp [cellAt,List.getD_eq_getElem?_getD,h]
    exact (point p).symm.trans ((congrArg (fun u : List (Option Column) => u.getD j.val none) e).trans (point q))
  · intro same
    apply List.ext_getElem
    · simp [p.property.1,q.property.1]
    · intro i hi hj
      have pi : i < p.val.length := by simpa using hi
      have qi : i < q.val.length := by simpa using hj
      have h := same ⟨i,by rw [← p.property.1]; exact pi⟩
      simpa [cellAt,List.getD_eq_getElem?_getD,pi,qi] using h
theorem leftWeak {m n : Nat} (s : Pick m n) (i : Fin m) (j : Fin n) :
    leftSeq s i ≤ rightSeq s j ↔ i.val < leftCount s j := by
  have ne : leftSeq s i ≠ rightSeq s j := fun eq => rightOut s j (eq ▸ leftIn s i)
  exact (le_iff_lt_or_eq.trans (or_iff_left ne)).trans (beforeRank _ (leftSeq s).strictMono _ i)
theorem rightWeak {m n : Nat} (s : Pick m n) (i : Fin m) (j : Fin n) :
    rightSeq s j ≤ leftSeq s i ↔ leftCount s j ≤ i.val := by
  simpa only [leftCount,not_lt] using not_congr (beforeRank _ (leftSeq s).strictMono (rightSeq s j) i)
theorem crosses {m n : Nat} (s : Pick m n × Pick m n) (i : Fin m) (j : Fin n) :
    (orderTable (decode s) (Sum.inl i) (Sum.inr j),orderTable (decode s) (Sum.inr j) (Sum.inl i)) =
      Cross (cellAt m ((profiles m n) s).val j.val) i.val := by
  have cell : cellAt m ((profiles m n) s).val j.val = (leftCount s.1 j,leftCount s.2 j) := cellZip _ _
  rw [cell]
  apply Prod.ext
  · exact propext (and_congr (leftWeak s.1 i j) (rightWeak s.2 i j))
  · exact propext (and_congr (rightWeak s.1 i j) (leftWeak s.2 i j))
theorem orderCanon {m n : Nat} (p q : Pick m n × Pick m n) :
    orderTable (decode p) = orderTable (decode q) ↔ canonical (profiles m n p) = canonical (profiles m n q) := by
  rw [canonEq]
  have cols (j : Fin n) := columnDetected (m:=m) (cellAt m ((profiles m n) p).val j) (cellAt m ((profiles m n) q).val j)
    (cellBound ((profiles m n) p).property.2 j).1 (cellBound ((profiles m n) p).property.2 j).2
    (cellBound ((profiles m n) q).property.2 j).1 (cellBound ((profiles m n) q).property.2 j).2
  constructor
  · intro e j
    apply (cols j).mp
    intro i hi
    rw [← crosses p ⟨i,hi⟩ j,← crosses q ⟨i,hi⟩ j,e]
  · intro ss
    funext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        change (leftSeq p.1 i ≤ leftSeq p.1 j ∧ leftSeq p.2 j ≤ leftSeq p.2 i) = (leftSeq q.1 i ≤ leftSeq q.1 j ∧ leftSeq q.2 j ≤ leftSeq q.2 i)
        simp only [OrderEmbedding.le_iff_le]
      | inr j =>
        have e := (crosses p i j).trans (((cols j).mpr (ss j) i i.isLt).trans (crosses q i j).symm)
        exact congrArg Prod.fst e
    | inr j =>
      cases b with
      | inl i =>
        have e := (crosses p i j).trans (((cols j).mpr (ss j) i i.isLt).trans (crosses q i j).symm)
        exact congrArg Prod.snd e
      | inr i =>
        change (rightSeq p.1 j ≤ rightSeq p.1 i ∧ rightSeq p.2 i ≤ rightSeq p.2 j) = (rightSeq q.1 j ≤ rightSeq q.1 i ∧ rightSeq q.2 i ≤ rightSeq q.2 j)
        simp only [OrderEmbedding.le_iff_le]
end PEqualNP.Outside.L_lib_2465

namespace PEqualNP.Outside.L_lib_2465
theorem cardAll (m n : Nat) : Nat.card (Profile m n) = (Nat.choose (m+n) m)^2 := by
  classical
  rw [Nat.card_congr (profiles m n).symm,Nat.card_eq_fintype_card,Fintype.card_prod]
  simp [Pick,Fintype.card_finset_len,pow_two]
theorem canonSurj (m n : Nat) :
    Function.Surjective (fun p : Pick m n × Pick m n => canonical (profiles m n p)) := fun x =>
  ⟨(profiles m n).symm x.val,by change canonical ((profiles m n) ((profiles m n).symm x.val)) = x; rw [Equiv.apply_symm_apply,canonOnto]⟩
theorem cardClean (m n : Nat) : combinCount m n = Nat.card (ClearProfile m n) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  letI : Finite (ClearProfile m n) := Finite.of_surjective _ (canonSurj m n)
  letI : Fintype (ClearProfile m n) := Fintype.ofFinite _
  unfold combinCount
  have img : (Finset.univ.filter (Good (m:=m) (n:=n) (s:=m+n))).image orderTable =
      Finset.univ.image (fun p : Pick m n × Pick m n => orderTable (decode p)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hv
      let a : {g : Layout m n (m+n) // Good g} := ⟨g,(Finset.mem_filter.mp hg).2⟩
      exact Finset.mem_image.mpr ⟨encode a,Finset.mem_univ _,congrArg orderTable (recoverLayout a).symm⟩
    · intro hv
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨decode p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decodeGood p⟩,rfl⟩
  rw [img]
  have eq := cardImageCongr Finset.univ (fun p : Pick m n × Pick m n => orderTable (decode p))
      (fun p => canonical (profiles m n p)) (fun x _ y _ => orderCanon x y)
  rw [eq,Finset.image_univ_of_surjective (canonSurj m n),Finset.card_univ,Nat.card_eq_fintype_card]
end PEqualNP.Outside.L_lib_2465

namespace PEqualNP.Outside.L_lib_2465
def bothMap (f : Nat → Nat) (p : Column) : Column := (f p.1,f p.2)
theorem firstMap (f : Nat → Nat) (m : Nat) (xs : List Column) :
    firstCol (f m) (xs.map (bothMap f)) = bothMap f (firstCol m xs) := by cases xs <;> rfl
theorem validMap (f : Nat → Nat) (mono : Monotone f) {m : Nat} {xs : List Column} (h : valid m xs) :
    valid (f m) (xs.map (bothMap f)) := by
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    change _ ≤ (firstCol (f m) (xs.map (bothMap f))).1 ∧ _ ≤ (firstCol (f m) (xs.map (bothMap f))).2 ∧ _
    rw [firstMap]
    exact ⟨mono h.1,mono h.2.1,ih h.2.2⟩
theorem headLow {m : Nat} {xs : List Column} (h : valid m xs) (p : Column) (hp : p ∈ xs) :
    firstCol m xs ≤ p := by
  induction xs with
  | nil => simp at hp
  | cons a xs ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact le_rfl
    · exact (show a ≤ firstCol m xs from ⟨h.1,h.2.1⟩).trans (ih h.2.2 hp)
theorem startBound (m : Nat) (xs : List Column) (h : valid m xs) : firstCol m xs ≤ (m,m) := by
  have eq : cellAt m xs 0 = firstCol m xs := by cases xs <;> rfl
  rw [← eq]
  exact cellBound h 0
theorem hasCut (m : Nat) (xs : List Column) (h : valid m xs) : clear m xs ∨
    ∃ pre i tail, xs = pre ++ (i,i)::tail ∧ clear i pre ∧ i < min (firstCol m tail).1 (firstCol m tail).2 := by
  induction xs with
  | nil => exact Or.inl trivial
  | cons p xs ih =>
    by_cases bad : p.1=p.2 ∧ p.1 < min (firstCol m xs).1 (firstCol m xs).2
    · exact Or.inr ⟨[],p.1,xs,by simp only [List.nil_append]; rw [show (p.1,p.1)=p from Prod.ext rfl bad.1],trivial,bad.2⟩
    · have stable : p.1=p.2 → p.1 = min (firstCol m xs).1 (firstCol m xs).2 := by
        intro e
        exact le_antisymm (le_min h.1 (e ▸ h.2.1)) (le_of_not_gt fun k => bad ⟨e,k⟩)
      rcases ih h.2.2 with clean|⟨pre,i,tail,rfl,clean,jump⟩
      · exact Or.inl ⟨stable,clean⟩
      · rw [firstAppend] at stable
        exact Or.inr ⟨p::pre,i,tail,rfl,⟨stable,clean⟩,jump⟩
abbrev Pieces (m n : Nat) := Σ i : Fin (m+1), Σ j : Fin (n+1), ClearProfile i.val j.val × Profile (m-i.val) (n-j.val)
def assembleCut {m n : Nat} (a : Pieces m n) : Profile (m+1) (n+1) := by
  obtain ⟨i,j,pre,tail⟩ := a
  let shift := fun x : Nat => x+(i.val+1)
  let rest := tail.val.map (bothMap shift)
  have endEq : shift (m-i.val) = m+1 := by dsimp [shift]; omega
  have head : firstCol (m+1) rest = bothMap shift (firstCol (m-i.val) tail.val) := by
    exact (congrArg (fun w => firstCol w rest) endEq.symm).trans (firstMap _ _ _)
  refine ⟨pre.val.val ++ (i.val,i.val)::rest,?_,(validAppend _ _ _ _).mpr ⟨pre.val.property.2,?_,?_,?_⟩⟩
  · simp [rest,pre.val.property.1,tail.property.1]; omega
  · rw [head]; dsimp [bothMap,shift]; omega
  · rw [head]; dsimp [bothMap,shift]; omega
  · exact (congrArg (fun w => valid w rest) endEq).mp (validMap shift (fun _ _ h => Nat.add_le_add_right h _) tail.property.2)
end PEqualNP.Outside.L_lib_2465

namespace PEqualNP.Outside.L_lib_2465
theorem splitBuilt {m n : Nat} (a : Pieces m n) :
    splitAtCorner (m+1) (assembleCut a).val =
      some (a.2.2.1.val.val,a.1.val,a.2.2.2.val.map (bothMap (fun x => x+(a.1.val+1)))) := by
  obtain ⟨i,j,pre,tail⟩ := a
  apply splitJoin _ _ _ _ pre.property
  have eq : (m-i.val)+(i.val+1)=m+1 := by omega
  have h := firstMap (fun x => x+(i.val+1)) (m-i.val) tail.val
  rw [eq] at h
  rw [h,lt_min_iff]
  dsimp [bothMap]
  omega
theorem piecesInj {m n : Nat} : Function.Injective (@assembleCut m n) := by
  rintro ⟨i,j,pre,tail⟩ ⟨i',j',pre',tail'⟩ e
  have eq := (splitBuilt (m:=m) (n:=n) ⟨i,j,pre,tail⟩).symm.trans
    ((congrArg (fun p : Profile (m+1) (n+1) => splitAtCorner (m+1) p.val) e).trans (splitBuilt ⟨i',j',pre',tail'⟩))
  obtain ⟨hp,hi,ht⟩ := Prod.mk.inj (Option.some.inj eq) |>.imp_right Prod.mk.inj
  have ei : i=i' := Fin.ext hi
  subst i'
  have ej : j=j' := Fin.ext (pre.val.property.1.symm.trans ((congrArg List.length hp).trans pre'.val.property.1))
  subst j'
  have ep : pre=pre' := Subtype.ext (Subtype.ext hp)
  subst pre'
  have inject : Function.Injective (bothMap (fun x => x + (i.val+1))) := by
    intro a b h
    exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h)) (Nat.add_right_cancel (congrArg Prod.snd h))
  have et : tail=tail' := Subtype.ext ((List.map_injective_iff.mpr inject) ht)
  subst tail'
  rfl
def joinAll {m n : Nat} : ClearProfile (m+1) (n+1) ⊕ Pieces m n → Profile (m+1) (n+1) :=
  Sum.elim Subtype.val assembleCut
theorem joinInj {m n : Nat} : Function.Injective (@joinAll m n) := by
  have dis (a : ClearProfile (m+1) (n+1)) (b : Pieces m n) : a.val ≠ assembleCut b := by
    intro e
    have hx := (splitNone _ _ a.val.property.2).mpr a.property
    rw [e,splitBuilt] at hx
    contradiction
  intro a b h
  cases a with
  | inl a => cases b with
    | inl b => exact congrArg Sum.inl (Subtype.ext h)
    | inr b => exact False.elim (dis a b h)
  | inr a => cases b with
    | inl b => exact False.elim (dis b a h.symm)
    | inr b => exact congrArg Sum.inr (piecesInj h)
end PEqualNP.Outside.L_lib_2465

namespace PEqualNP.Outside.L_lib_2465
theorem joinOnto {m n : Nat} : Function.Surjective (@joinAll m n) := by
  rintro ⟨xs,length,ok⟩
  rcases hasCut (m+1) xs ok with clean|⟨pre,i,tail,rfl,clean,jump⟩
  · exact ⟨Sum.inl ⟨⟨xs,length,ok⟩,clean⟩,rfl⟩
  obtain ⟨preOK,_,_,tailOK⟩ := (validAppend _ _ _ _).mp ok
  have bounds := startBound _ _ tailOK
  obtain ⟨jumpX,jumpY⟩ := lt_min_iff.mp jump
  have im : i < m+1 := jumpX.trans_le bounds.1
  have len : pre.length + (tail.length + 1) = n+1 := by simpa using length
  have jn : pre.length < n+1 := by omega
  let a : Fin (m+1) := ⟨i,im⟩
  let b : Fin (n+1) := ⟨pre.length,jn⟩
  let left : ClearProfile a.val b.val := ⟨⟨pre,rfl,preOK⟩,clean⟩
  let down := fun x : Nat => x-(i+1)
  let right : Profile (m-a.val) (n-b.val) :=
    ⟨tail.map (bothMap down),by simp [b]; omega, by
      have h := validMap down (fun _ _ q => Nat.sub_le_sub_right q _) tailOK
      exact (congrArg (fun w => valid w (tail.map (bothMap down))) (show down (m+1) = m-a.val by dsimp [down,a]; omega)).mp h⟩
  refine ⟨Sum.inr ⟨a,b,left,right⟩,Subtype.ext ?_⟩
  change pre ++ (i,i)::((tail.map (bothMap down)).map (bothMap (fun x => x + (i+1)))) = _
  congr 2
  rw [List.map_map]
  have each : ∀ p ∈ tail, (bothMap (fun x => x+(i+1)) ∘ bothMap down) p = id p := by
    intro p hp
    have low := headLow tailOK p hp
    exact Prod.ext (Nat.sub_add_cancel (jumpX.trans_le low.1)) (Nat.sub_add_cancel (jumpY.trans_le low.2))
  exact (List.map_congr_left each).trans (List.map_id _)
end PEqualNP.Outside.L_lib_2465

namespace PEqualNP.Outside.L_lib_2465
theorem profileRec (m n : Nat) :
    combinCount (m+1) (n+1) + (∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
        combinCount i j * (Nat.choose ((m-i)+(n-j)) (m-i))^2) = (Nat.choose (m+n+2) (m+1))^2 := by
  classical
  letI (a b : Nat) : Finite (Profile a b) := Finite.of_surjective _ (profiles a b).surjective
  letI (a b : Nat) : Finite (ClearProfile a b) := Finite.of_surjective _ (canonSurj a b)
  have eq := Nat.card_congr (Equiv.ofBijective (@joinAll m n) ⟨joinInj,joinOnto⟩)
  rw [Nat.card_sum,cardAll,← cardClean] at eq
  have rest : Nat.card (Pieces m n) = ∑ i : Fin (m+1), ∑ j : Fin (n+1),
      combinCount i.val j.val * (Nat.choose ((m-i.val)+(n-j.val)) (m-i.val))^2 := by
    unfold Pieces
    rw [Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.card_prod,← cardClean,cardAll]
  rw [rest] at eq
  simp_rw [← Fin.sum_univ_eq_sum_range]
  simpa only [show m+1+(n+1)=m+n+2 by omega] using eq
end PEqualNP.Outside.L_lib_2465

open PEqualNP.Outside.L_lib_2465 in
theorem PEqualNP.Outside.L_lib_2465 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ b l : ℕ, 0 < b → 2 ≤ l →
  let count := fun (m n : ℕ) =>
    let s := m+n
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
    let I := Fin m
    let J := Fin n
    let good := fun (a : I → F) (c : J → F) =>
      Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).1) ∧
      Function.Injective (fun t : I ⊕ J => ((Sum.elim a c) t).2) ∧
      StrictMono (fun i => (a i).1) ∧ StrictMono (fun i => (a i).2) ∧
      StrictMono (fun j => (c j).1) ∧ StrictMono (fun j => (c j).2)
    let realizes := fun (a : I → F) (c : J → F) (u : I → ℤ) (v : J → ℤ) =>
      fits (fun h => (∑ i, if a i = h then u i else 0) + ∑ j, if c j = h then v j else 0)
    let layouts := (Finset.univ : Finset ((I → F) × (J → F))).filter (fun g => good g.1 g.2)
    let relations := layouts.image (fun g =>
      ({w : (I → ℤ) × (J → ℤ) | realizes g.1 g.2 w.1 w.2} : Set ((I → ℤ) × (J → ℤ))))
    relations.card
  (∀ m, count m 0 = 1) ∧ (∀ n, count 0 n = 1) ∧ ∀ m n : ℕ,
    count (m+1) (n+1) +
      (∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
        count i j * (Nat.choose ((m-i)+(n-j)) (m-i))^2) =
      (Nat.choose (m+n+2) (m+1))^2) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro b l hb hl
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro m
    refine @oneImage _ _ _ ((fun i => (i,i)), Fin.elim0) _ _ ?_ _ _
    exact axisRight (n:=m)
  · intro n
    rw [Nat.zero_add]
    refine @oneImage _ _ _ (Fin.elim0, (fun i => (i,i))) _ _ ?_ _ _
    exact axisLeft (n:=n)
  · intro m n
    change meshCount b l (m+1) (n+1) +
      (∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
        meshCount b l i j * (Nat.choose ((m-i)+(n-j)) (m-i))^2) =
      (Nat.choose (m+n+2) (m+1))^2
    simp only [removeMesh hb hl]
    exact profileRec m n
