import Mathlib
import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype

namespace PEqualNP.Outside.L_lib_2517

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
end PEqualNP.Outside.L_lib_2517


namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517
namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517
namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517
namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517
namespace PEqualNP.Outside.L_lib_2517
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
    PEqualNP.Outside.L_lib_2517.MeshCriterion s b l hs hb hl _ rook
  have tr {x y z : Fin s × Fin s} (h : Before x y) (k : Before y z) : Before x z :=
    ⟨h.1.trans k.1,k.2.trans h.2⟩
  rw [crit,pushTotal,pushCap f hinj,pushCuts f q Before (fun x => ⟨le_rfl,le_rfl⟩) tr]
  rfl
end PEqualNP.Outside.L_lib_2517
namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517
namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517
namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517


namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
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
end PEqualNP.Outside.L_lib_2517


namespace PEqualNP.Outside.L_lib_2517
theorem canonSurj (m n : Nat) :
    Function.Surjective (fun p : Pick m n × Pick m n => canonical (profiles m n p)) := fun x =>
  ⟨(profiles m n).symm x.val,by change canonical ((profiles m n) ((profiles m n).symm x.val)) = x; rw [Equiv.apply_symm_apply,canonOnto]⟩

def activePair {m n s : Nat} (g : Layout m n s) (e : Fin m × Fin n) : Prop :=
  ((g.1 e.1).1 < (g.2 e.2).1 ∧ (g.2 e.2).2 < (g.1 e.1).2) ∨
  ((g.2 e.2).1 < (g.1 e.1).1 ∧ (g.1 e.1).2 < (g.2 e.2).2)
noncomputable def compSize {m n : Nat} (P : Fin m × Fin n → Prop) :=
  Nat.card (Quot (fun e f : {x // P x} => e.val.1 = f.val.1 ∨ e.val.2 = f.val.2))
theorem compZero {m n : Nat} (P : Fin m × Fin n → Prop) : compSize P = 0 ↔ ∀ e, ¬P e := by
  classical
  let E := {x // P x}
  let r := fun (e f : E) => e.val.1 = f.val.1 ∨ e.val.2 = f.val.2
  change Nat.card (Quot r) = 0 ↔ _
  constructor
  · intro h e he
    haveI : Nonempty (Quot r) := ⟨Quot.mk r ⟨e,he⟩⟩
    exact (Nat.card_pos (α:=Quot r)).ne' h
  · intro empty
    haveI : IsEmpty (Quot r) := ⟨fun q => Quot.inductionOn q (fun e => empty e.val e.property)⟩
    exact Nat.card_of_isEmpty
theorem orderOnBank {u s : Nat} (v : Fin u → Fin s × Fin s)
    (x : StrictMono fun i => (v i).1) (y : StrictMono fun i => (v i).2) (i j : Fin u) :
    Before (v i) (v j) ↔ i=j := by
  change (_ ≤ _ ∧ _ ≤ _) ↔ _
  rw [x.le_iff_le,y.le_iff_le]
  exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩
theorem crossPresent {m n s : Nat} (g : Layout m n s) (hg : Good g)
    (i : Fin m) (j : Fin n) :
    activePair g (i,j) ↔ orderTable g (.inl i) (.inr j) ∨ orderTable g (.inr j) (.inl i) := by
  have nx : (g.1 i).1 ≠ (g.2 j).1 := fun h => Sum.inl_ne_inr (hg.1 (a₁:=Sum.inl i) (a₂:=Sum.inr j) h)
  have ny : (g.1 i).2 ≠ (g.2 j).2 := fun h => Sum.inl_ne_inr (hg.2.1 (a₁:=Sum.inl i) (a₂:=Sum.inr j) h)
  change (_ ∨ _) ↔ ((_ ≤ _ ∧ _ ≤ _) ∨ (_ ≤ _ ∧ _ ≤ _))
  exact or_congr (and_congr (le_iff_lt_or_eq.trans (or_iff_left nx)).symm
      (le_iff_lt_or_eq.trans (or_iff_left ny.symm)).symm)
    (and_congr (le_iff_lt_or_eq.trans (or_iff_left nx.symm)).symm
      (le_iff_lt_or_eq.trans (or_iff_left ny)).symm)
theorem emptyOrder {m n s : Nat} (g : Layout m n s) (hg : Good g) (zero : compSize (activePair g)=0) :
    orderTable g = Eq := by
  have neg := (compZero _).mp zero
  funext a b
  apply propext
  cases a with
  | inl i => cases b with
    | inl j => exact (orderOnBank _ hg.2.2.1 hg.2.2.2.1 i j).trans ⟨congrArg Sum.inl,Sum.inl.inj⟩
    | inr j =>
      simpa only [Sum.inl_ne_inr,iff_false] using fun h => neg (i,j) ((crossPresent g hg i j).mpr (Or.inl h))
  | inr i => cases b with
    | inr j => exact (orderOnBank _ hg.2.2.2.2.1 hg.2.2.2.2.2 i j).trans ⟨congrArg Sum.inr,Sum.inr.inj⟩
    | inl j =>
      simpa only [Sum.inr_ne_inl,iff_false] using fun h => neg (j,i) ((crossPresent g hg j i).mpr (Or.inr h))
noncomputable def layerCount (b l m n k : Nat) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ.filter (fun g : Layout m n (m+n) => Good g ∧ compSize (activePair g)=k)).image (answerSet b l)).card
theorem zeroLayer (m n b l : Nat) (hb : 0 < b) (hl : 2 ≤ l) : layerCount b l m n 0 = 1 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s : Pick m n := pickSeq (Fin.castAdd n) (fun _ _ h => h)
  let d := decode (s,s)
  have hz : compSize (activePair d)=0 := by
    apply (compZero _).mpr
    intro e
    change ¬ ((_ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _))
    exact fun h => h.elim (fun w => (lt_asymm w.1 w.2)) (fun w => (lt_asymm w.1 w.2))
  unfold layerCount
  apply Finset.card_eq_one.mpr
  refine ⟨answerSet b l d,?_⟩
  ext v
  constructor
  · intro mem
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨gg,zg⟩ := (Finset.mem_filter.mp hg).2
    apply Finset.mem_singleton.mpr
    by_cases hp : 0 < m+n
    · exact (sameAnswers hp hb hl _ _ gg (decodeGood _)).mpr ((emptyOrder g gg zg).trans (emptyOrder d (decodeGood _) hz).symm)
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hp)
      exact congrArg _ (Subsingleton.elim g d)
  · intro mem
    obtain rfl := Finset.mem_singleton.mp mem
    exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decodeGood _,hz⟩,rfl⟩
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def covered {m n : Nat} (p : Profile m n) (e : Fin m × Fin n) : Prop :=
  let bits := Cross (cellAt m p.val e.2.val) e.1.val
  bits.1 ∨ bits.2
theorem sameSupport {m n : Nat} (p : Profile m n) : covered (canonical p).val = covered p := by
  funext e
  apply propext
  have eq := (canonEq _ _).mp (canonOnto (canonical p)) e.2
  have bits := (columnDetected (m:=m) _ _ (cellBound (canonical p).val.property.2 e.2).1
    (cellBound (canonical p).val.property.2 e.2).2 (cellBound p.property.2 e.2).1
    (cellBound p.property.2 e.2).2).mpr eq e.1.val e.1.isLt
  unfold covered
  rw [bits]
theorem decodeSupport {m n : Nat} (a : Pick m n × Pick m n) :
    activePair (decode a) = covered (canonical (profiles m n a)).val := by
  rw [sameSupport]
  funext e
  apply propext
  have bits := crosses a e.1 e.2
  exact (crossPresent _ (decodeGood a) _ _).trans
    (or_congr (Iff.of_eq (congrArg Prod.fst bits)) (Iff.of_eq (congrArg Prod.snd bits)))
abbrev Stratum (m n k : Nat) := {p : ClearProfile m n // compSize (covered p.val) = k}
theorem layerCard {b l : Nat} (hb : 0<b) (hl : 2≤l) (m n k : Nat) :
    layerCount b l m n k = Nat.card (Stratum m n k) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  letI : Finite (ClearProfile m n) := Finite.of_surjective _ (canonSurj m n)
  letI : Fintype (ClearProfile m n) := Fintype.ofFinite _
  let cand := Finset.univ.filter (fun a : Pick m n × Pick m n => compSize (activePair (decode a))=k)
  have img : (Finset.univ.filter (fun g : Layout m n (m+n) => Good g ∧ compSize (activePair g)=k)).image (answerSet b l) =
      cand.image (fun a => answerSet b l (decode a)) := by
    ext v
    constructor
    · rintro hv
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨gg,kk⟩ := (Finset.mem_filter.mp hg).2
      let obj : {g : Layout m n (m+n) // Good g} := ⟨g,gg⟩
      have eq : g=decode (encode obj) := recoverLayout obj
      exact Finset.mem_image.mpr ⟨encode obj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ kk⟩,congrArg _ eq.symm⟩
    · intro hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decodeGood a,(Finset.mem_filter.mp ha).2⟩,rfl⟩
  have eq := cardImageCongr cand (fun a => answerSet b l (decode a))
    (fun a => canonical (profiles m n a)) (by
      intro x _ y _
      by_cases hp : 0 < m+n
      · exact (sameAnswers hp hb hl _ _ (decodeGood _) (decodeGood _)).trans (orderCanon x y)
      · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hp)
        have ex : x=y := by
          have de : decode x=decode y := Subsingleton.elim _ _
          exact (layoutEquiv 0 0).symm.injective (Subtype.ext de)
        subst y
        exact ⟨fun _ => rfl,fun _ => rfl⟩)
  have members : cand.image (fun a => canonical (profiles m n a)) =
      Finset.univ.filter (fun p : ClearProfile m n => compSize (covered p.val)=k) := by
    ext p
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(decodeSupport a) ▸ (Finset.mem_filter.mp ha).2⟩
    · intro hp
      obtain ⟨a,rfl⟩ := canonSurj m n p
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(decodeSupport a).symm ▸ (Finset.mem_filter.mp hp).2⟩,rfl⟩
  unfold layerCount
  rw [img,eq,members,← Fintype.card_subtype,Nat.card_eq_fintype_card]
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def Touch {A B : Type} {P : A × B → Prop} (x y : {e // P e}) : Prop :=
  x.val.1 = y.val.1 ∨ x.val.2 = y.val.2
def Band (w h : Nat) := {p : Fin h → Column //
  (Monotone (fun j => (p j).1) ∧ Monotone (fun j => (p j).2)) ∧
  (∀ j, (p j).1 < (p j).2 ∧ (p j).2 ≤ w) ∧
  (∀ (j : Nat) (hj : j+1<h), (p ⟨j+1,hj⟩).1 < (p ⟨j,by omega⟩).2)}
def bandPixels {w h : Nat} (p : Band w h) (z : Fin w × Fin h) : Prop :=
  (p.val z.2).1 ≤ z.1.val ∧ z.1.val < (p.val z.2).2
theorem bandOne {w h : Nat} (p : Band w (h+1)) : compSize (bandPixels p) = 1 := by
  let E := {z // bandPixels p z}
  let r : E → E → Prop := Touch
  let anchor (j : Fin (h+1)) : E := ⟨(⟨(p.val j).1,(p.property.2.1 j).1.trans_le (p.property.2.1 j).2⟩,j),le_rfl,(p.property.2.1 j).1⟩
  have chain (j : Nat) (hj : j+1 < h+1) :
      Quot.mk r (anchor ⟨j,by omega⟩) = Quot.mk r (anchor ⟨j+1,hj⟩) := by
    let a : Fin (h+1) := ⟨j,by omega⟩
    let b : Fin (h+1) := ⟨j+1,hj⟩
    let shared : E := ⟨((anchor b).val.1,a),p.property.1.1 (show a ≤ b from Nat.le_succ _),p.property.2.2 j hj⟩
    exact (Quot.sound (r:=r) (a:=anchor a) (b:=shared) (Or.inr rfl)).trans (Quot.sound (r:=r) (a:=shared) (b:=anchor b) (Or.inl rfl))
  have reach (j : Nat) (hj : j < h+1) : Quot.mk r (anchor 0) = Quot.mk r (anchor ⟨j,hj⟩) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (chain j hj)
  have all (q : Quot r) : q=Quot.mk r (anchor 0) := by
    induction q using Quot.inductionOn with
    | h z => exact (Quot.sound (r:=r) (a:=z) (b:=anchor z.val.2) (Or.inr rfl)).trans (reach z.val.2 z.val.2.isLt).symm
  let eq : Quot r ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => Quot.mk r (anchor 0)
    left_inv := fun q => (all q).symm
    right_inv := fun _ => rfl }
  exact (Nat.card_congr eq).trans (by simp)
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
abbrev TightBand (u v : Nat) := {p : Band (u+1) (v+1) // (p.val 0).1=0 ∧ (p.val (Fin.last v)).2=u+1}
abbrev Nested (u v : Nat) := {p : Levels u v × Levels u v // ∀ j, p.1.val j ≤ p.2.val j}
theorem monoConsZero {n : Nat} {f : Fin n → Nat} (hf : Monotone f) : Monotone (Fin.cons 0 f) := by
  intro i
  refine Fin.cases ?_ (fun a => ?_) i
  · intro j _
    exact Nat.zero_le _
  · intro j
    refine Fin.cases ?_ (fun b h => ?_) j
    · intro h
      have h' : a.val + 1 ≤ 0 := h
      omega
    · exact hf (Fin.succ_le_succ_iff.mp h)
theorem monoSnocCap {m n : Nat} {f : Fin n → Nat} (hf : Monotone f) (bound : ∀ j, f j ≤ m) :
    Monotone (Fin.snoc f m) := by
  intro i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · intro j hj
    have eq : j=Fin.last _ := le_antisymm (Fin.le_last _) hj
    subst j
    exact le_rfl
  · intro j
    refine Fin.lastCases ?_ (fun b h => ?_) j
    · intro _
      simpa only [Fin.snoc_last,Fin.snoc_castSucc] using bound a
    · simpa only [Fin.snoc_castSucc] using hf (Fin.castSucc_le_castSucc_iff.mp h)
def buildBand {u v : Nat} (pair : Nested u v) : TightBand u v := by
  let a := pair.val.1
  let b := pair.val.2
  let low : Fin (v+1) → Nat := Fin.cons 0 a.val
  let high : Fin (v+1) → Nat := Fin.snoc (fun j => b.val j + 1) (u+1)
  have lm : Monotone low := monoConsZero a.property.1
  have hm : Monotone high := monoSnocCap (fun _ _ h => Nat.add_le_add_right (b.property.1 h) 1)
    (fun j => Nat.add_le_add_right (b.property.2 j) 1)
  have lb (j : Fin (v+1)) : low j ≤ u := Fin.cases (Nat.zero_le _) (fun i => a.property.2 i) j
  refine ⟨⟨fun j => (low j,high j),⟨lm,hm⟩,?_,?_⟩,by simp [low],by simp [high]⟩
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change low (Fin.last _) < high (Fin.last _) ∧ high (Fin.last _) ≤ _
      simp only [high,Fin.snoc_last]
      exact ⟨Nat.lt_succ_of_le (lb _),le_rfl⟩
    · have le := lm (Fin.castSucc_le_succ i)
      change low i.castSucc < high i.castSucc ∧ high i.castSucc ≤ _
      simp only [high,Fin.snoc_castSucc]
      change low i.castSucc ≤ a.val i at le
      exact ⟨Nat.lt_succ_of_le (le.trans (pair.property i)),Nat.succ_le_succ (b.property.2 i)⟩
  · intro j hj
    let i : Fin v := ⟨j,by omega⟩
    change low i.succ < high i.castSucc
    simp only [low,high,Fin.cons_succ,Fin.snoc_castSucc]
    exact Nat.lt_succ_of_le (pair.property i)
def readBand {u v : Nat} (band : TightBand u v) : Nested u v := by
  let p := band.val
  let a (i : Fin v) := (p.val i.succ).1
  let b (i : Fin v) := (p.val i.castSucc).2 - 1
  have ma : Monotone a := fun _ _ h => p.property.1.1 (Fin.succ_le_succ_iff.mpr h)
  have mb : Monotone b := fun _ _ h => Nat.sub_le_sub_right (p.property.1.2 (Fin.castSucc_le_castSucc_iff.mpr h)) 1
  refine ⟨(⟨a,ma,?_⟩,⟨b,mb,?_⟩),?_⟩
  · intro j
    exact Nat.le_of_lt_succ ((p.property.2.1 j.succ).1.trans_le (p.property.2.1 j.succ).2)
  · intro j
    have hi := (p.property.2.1 j.castSucc).2
    dsimp [b]
    omega
  · intro j
    have hi := p.property.2.2 j.val (Nat.succ_lt_succ j.isLt)
    change (p.val j.succ).1 < (p.val j.castSucc).2 at hi
    change (p.val j.succ).1 ≤ (p.val j.castSucc).2 - 1
    omega
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def nestedBandEquiv (u v : Nat) : Nested u v ≃ TightBand u v where
  toFun := buildBand
  invFun := readBand
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext j
      rfl
    · apply Subtype.ext
      funext j
      simp [readBand,buildBand,Fin.snoc_castSucc]
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    apply Prod.ext
    · refine Fin.cases ?_ (fun i => ?_) j
      · exact p.property.1.symm
      · rfl
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [buildBand] using p.property.2.symm
      · have positive := (p.val.property.2.1 i.castSucc).1
        simp [buildBand,readBand,Fin.snoc_castSucc]
        omega
theorem tightBandCard (u v : Nat) : Nat.card (TightBand u v) = Nat.card (Nested u v) :=
  Nat.card_congr (nestedBandEquiv u v).symm
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def zChoose (t : Nat) : Int → Int
  | .ofNat k => Nat.choose t k
  | .negSucc _ => 0
theorem zChoosePascal (t : Nat) (k : Int) :
    zChoose (t+1) k = zChoose t k + zChoose t (k-1) := by
  cases k with
  | negSucc k => rfl
  | ofNat k =>
    cases k with
    | zero => rw [show Int.ofNat 0 - 1 = Int.negSucc 0 by decide]
              simp [zChoose]
    | succ k =>
      rw [show Int.ofNat (k+1) - 1 = Int.ofNat k by change (↑(k+1) : Int) - 1 = ↑k; push_cast; omega]
      change ((t+1).choose (k+1) : Int) = (t.choose (k+1) : Int) + (t.choose k : Int)
      rw [Nat.choose_succ_succ',Nat.cast_add,add_comm]
def ballotDet (t : Nat) (a b : Int) :=
  zChoose t a * zChoose t b - zChoose t (a+1) * zChoose t (b-1)
theorem ballotFence (t : Nat) (a b : Int) (h : b=a+1) : ballotDet t a b=0 := by
  subst b
  simp [ballotDet,mul_comm]
theorem ballotStep (t : Nat) (a b : Int) :
    ballotDet (t+1) a b = ballotDet t a b + ballotDet t (a-1) b +
      ballotDet t a (b-1) + ballotDet t (a-1) (b-1) := by
  simp only [ballotDet,zChoosePascal t,add_sub_cancel_right,sub_add_cancel]
  ring
def ballotCount : Nat → Int → Int → Int
  | 0, a, b => if a=0 ∧ b=0 then 1 else 0
  | t+1, a, b => if b≤a then ballotCount t a b + ballotCount t (a-1) b +
      ballotCount t a (b-1) + ballotCount t (a-1) (b-1) else 0
theorem zChooseZero (k : Int) : zChoose 0 k = if k=0 then 1 else 0 := by
  cases k with
  | negSucc k => rfl
  | ofNat k => cases k <;> rfl
theorem ballotClosed (t : Nat) (a b : Int) (domain : b≤a+1) :
    ballotCount t a b = ballotDet t a b := by
  induction t generalizing a b with
  | zero =>
    simp only [ballotCount,ballotDet,zChooseZero]
    split_ifs <;> omega
  | succ t ih =>
    by_cases h : b≤a
    · rw [ballotCount,if_pos h,ballotStep,ih a b (by omega),ih (a-1) b (by omega),
        ih a (b-1) (by omega),ih (a-1) (b-1) (by omega)]
    · rw [ballotCount,if_neg h,ballotFence t.succ a b (by omega)]
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
theorem ballotProduct (u v : Nat) :
  ((u+v+1 : Nat) : Int) * ballotDet (u+v) v v =
    (((u+v+1).choose u : Nat) : Int) * ((u+v+1).choose v : Int) := by
  let t := u+v
  let n : Int := (t+1 : Nat)
  let c := zChoose t v
  let A := zChoose (t+1) ((v : Int)+1)
  let B := zChoose (t+1) v
  have sym : (t+1).choose u = (t+1).choose (v+1) := Nat.choose_symm_of_eq_add (by dsimp [t]; omega)
  have sym' : t.choose u = t.choose v := Nat.choose_symm_of_eq_add rfl
  have ha : n*c = A*((v : Int)+1) := by
    change ((t+1 : Nat) : Int) * (t.choose v : Int) = ((t+1).choose (v+1) : Int) * ((v+1:Nat):Int)
    exact_mod_cast Nat.add_one_mul_choose_eq t v
  have hb : n*c = B*((u : Int)+1) := by
    have hv : (t+1).choose (u+1) = (t+1).choose v := Nat.choose_symm_of_eq_add (by dsimp [t]; omega)
    have e := Nat.add_one_mul_choose_eq t u
    rw [hv,sym'] at e
    change ((t+1 : Nat) : Int) * (t.choose v : Int) = ((t+1).choose v : Int) * ((u+1:Nat):Int)
    exact_mod_cast e
  have pa : zChoose t ((v : Int)+1) = A-c := by
    dsimp [A,c]
    rw [zChoosePascal,add_sub_cancel_right]
    ring
  have pb : zChoose t ((v : Int)-1) = B-c := by
    dsimp [B,c]
    rw [zChoosePascal]
    ring
  have hn : n = (u : Int) + v + 1 := by simp [n,t]
  change n * ballotDet t v v = ((t+1).choose u : Int) * B
  rw [sym]
  change n * ballotDet t v v = A * B
  simp only [ballotDet,pa,pb]
  change n * (c*c - (A-c)*(B-c)) = A*B
  linear_combination A * hb + B * ha - A * B * hn
theorem ballotValue (u v : Nat) :
    (ballotCount (u+v) v v).toNat =
      (u+v+1).choose u * (u+v+1).choose v / (u+v+1) := by
  rw [ballotClosed _ _ _ (by omega)]
  have e := ballotProduct u v
  have hpos : 0 ≤ ballotDet (u+v) v v := by
    by_contra! neg
    have prod := mul_neg_of_pos_of_neg (by positivity : (0:Int) < ((u+v+1:Nat):Int)) neg
    rw [e] at prod
    exact (not_lt_of_ge (mul_nonneg (by positivity) (by positivity))) prod
  have e' : (u+v+1) * (ballotDet (u+v) v v).toNat =
      (u+v+1).choose u * (u+v+1).choose v := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hpos]
    simpa using e
  rw [← e',Nat.mul_div_cancel_left _ (by omega)]
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
abbrev Steps (t : Nat) := Fin t → Bool × Bool
def stepVal (x : Bool) : Int := if x then 1 else 0
def goodPrefix : (t : Nat) → Int → Int → Steps t → Prop
  | 0,a,b,_ => a=0 ∧ b=0
  | t+1,a,b,f => b≤a ∧ goodPrefix t (a-stepVal (f (Fin.last t)).1)
      (b-stepVal (f (Fin.last t)).2) (fun j => f j.castSucc)
abbrev GoodWords (t : Nat) (a b : Int) := {f : Steps t // goodPrefix t a b f}
def snocWords {t : Nat} {a b : Int} (h : b≤a) :
    GoodWords (t+1) a b ≃
      (Σ s : Bool × Bool, GoodWords t (a-stepVal s.1) (b-stepVal s.2)) where
  toFun f := ⟨f.val (Fin.last t),⟨fun j => f.val j.castSucc, f.property.2⟩⟩
  invFun z := ⟨Fin.snoc z.2.val z.1,by
    simp only [goodPrefix,Fin.snoc_last,Fin.snoc_castSucc]
    exact ⟨h,z.2.property⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv z := by
    rcases z with ⟨s,w⟩
    apply Sigma.ext
    · change (Fin.snoc w.val s : Steps (t+1)) (Fin.last t) = s
      simp
    · apply (Subtype.heq_iff_coe_eq ?_).2
      · funext j
        change (Fin.snoc w.val s : Steps (t+1)) j.castSucc = w.val j
        simp
      · simp [Fin.snoc_last]
theorem goodWordCount (t : Nat) (a b : Int) :
    (Nat.card (GoodWords t a b) : Int) = ballotCount t a b := by
  classical
  induction t generalizing a b with
  | zero =>
    by_cases h : a=0 ∧ b=0
    · let e : GoodWords 0 a b ≃ Steps 0 :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x,h⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e]
      simp [Steps,ballotCount,h]
    · haveI : IsEmpty (GoodWords 0 a b) := ⟨fun z => h z.property⟩
      simp [ballotCount,h]
  | succ t ih =>
    by_cases h : b≤a
    · rw [Nat.card_congr (snocWords (t:=t) h),Nat.card_sigma]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool,stepVal,Bool.false_eq_true,ite_false,ite_true,sub_zero,Nat.cast_add]
      simp only [ih,ballotCount,if_pos h]
      ring
    · haveI : IsEmpty (GoodWords (t+1) a b) := ⟨fun z => h z.property.1⟩
      simp [ballotCount,h]
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def rankBefore {t : Nat} (f : Fin t → Bool) (k : Nat) : Int :=
  ∑ j : Fin t, if j.val < k then stepVal (f j) else 0
theorem rankRestrict {t : Nat} (f : Fin (t+1) → Bool) (k : Nat) (hk : k≤t) :
    rankBefore f k = rankBefore (fun j : Fin t => f j.castSucc) k := by
  unfold rankBefore
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_last,Nat.not_lt_of_ge hk]
theorem rankTotal {t : Nat} (f : Fin (t+1) → Bool) :
    rankBefore f (t+1) = rankBefore (fun j : Fin t => f j.castSucc) t + stepVal (f (Fin.last t)) := by
  unfold rankBefore
  rw [Fin.sum_univ_castSucc]
  simp [Fin.isLt,Nat.lt_succ_of_lt]
theorem goodRank (t : Nat) (a b : Int) (f : Steps t) :
    goodPrefix t a b f ↔
      rankBefore (fun j => (f j).1) t = a ∧ rankBefore (fun j => (f j).2) t = b ∧
      ∀ k ≤ t, rankBefore (fun j => (f j).2) k ≤ rankBefore (fun j => (f j).1) k := by
  induction t generalizing a b with
  | zero => simp [goodPrefix,rankBefore,eq_comm]
  | succ t ih =>
    rw [goodPrefix,ih,rankTotal,rankTotal]
    constructor
    · rintro ⟨hab,la,lb,dom⟩
      refine ⟨by omega,by omega,?_⟩
      intro k hk
      by_cases h : k ≤ t
      · rw [rankRestrict _ _ h,rankRestrict _ _ h]
        exact dom k h
      · rw [show k=t+1 by omega,rankTotal,rankTotal]
        omega
    · rintro ⟨la,lb,dom⟩
      have e := dom (t+1) le_rfl
      rw [rankTotal,rankTotal] at e
      refine ⟨by omega,by omega,by omega,?_⟩
      intro k hk
      have d := dom k (by omega)
      rwa [rankRestrict _ _ hk,rankRestrict _ _ hk] at d
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def pickBit {u v : Nat} (p : Pick u v) (i : Fin (u+v)) : Bool := decide (i ∉ p.val)
def hitCount {t : Nat} (f : Fin t → Bool) (k : Nat) :=
  (Finset.univ.filter (fun i => i.val < k ∧ f i = true)).card
theorem hitRank {t : Nat} (f : Fin t → Bool) (k : Nat) :
    rankBefore f k = (hitCount f k : Int) := by
  unfold rankBefore hitCount
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < k <;> simp [hj,stepVal]
theorem hitPick {u v : Nat} (p : Pick u v) (k : Nat) :
    hitCount (pickBit p) k = (Finset.univ.filter (fun j : Fin v => (rightSeq p j).val < k)).card := by
  have eq : Finset.univ.filter (fun i : Fin (u+v) => i.val < k ∧ pickBit p i = true) =
      (Finset.univ.filter (fun j : Fin v => (rightSeq p j).val < k)).image (rightSeq p) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,pickBit,decide_eq_true_eq]
    constructor
    · rintro ⟨hk,hx⟩
      have hm : x ∈ Finset.univ.image (rightSeq p) := by
        rw [show Finset.univ.image (rightSeq p) = p.valᶜ from Finset.image_orderEmbOfFin_univ _ _]
        exact Finset.mem_compl.mpr hx
      rcases Finset.mem_image.mp hm with ⟨i,_,rfl⟩
      exact ⟨i,hk,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨hj,by
        have hm : rightSeq p j ∈ Finset.univ.image (rightSeq p) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rw [show Finset.univ.image (rightSeq p) = p.valᶜ from Finset.image_orderEmbOfFin_univ _ _] at hm
        exact Finset.mem_compl.mp hm⟩
  unfold hitCount
  rw [eq,Finset.card_image_of_injective _ (rightSeq p).injective]
theorem ranksOrdered {u v : Nat} (x y : Levels u v) :
    (∀ j, x.val j ≤ y.val j) ↔ ∀ k ≤ u+v, rankBefore (pickBit (pickLevels y)) k ≤
        rankBefore (pickBit (pickLevels x)) k := by
  simp only [hitRank,hitPick,← restoreRight, Nat.cast_le]
  constructor
  · intro le k _
    apply Finset.card_le_card
    intro j hj
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(Nat.add_le_add_right (le j) j.val).trans_lt (Finset.mem_filter.mp hj).2⟩
  · intro le j
    by_contra! bad
    let z := rightAt x j
    have h := le z.val (Nat.le_of_lt z.isLt)
    change rank (rightAt y) z ≤ rank (rightAt x) z at h
    have hy : rightAt y j < z := Nat.add_lt_add_right bad j.val
    have hi := (beforeRank _ (rightAtStrict y) z j).mp hy
    rw [show rank (rightAt x) z = j.val from rankSelf _ (rightAtStrict x) j] at h
    omega
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
theorem fullPickRank {u v : Nat} (p : Pick u v) :
    rankBefore (pickBit p) (u+v) = v := by
  rw [hitRank,hitPick]
  simp [(rightSeq p _).isLt]
def bitsPick {u v : Nat} (f : Fin (u+v) → Bool) (h : rankBefore f (u+v) = v) : Pick u v :=
  ⟨(Finset.univ.filter (fun j => f j = true))ᶜ, by
    rw [hitRank] at h
    simp [hitCount,Fin.isLt] at h
    rw [Finset.card_compl]
    simp [h]⟩
theorem pickBitsBack {u v : Nat} (f : Fin (u+v) → Bool) (h : rankBefore f (u+v)=v) :
    pickBit (bitsPick f h) = f := by
  funext j
  cases eq : f j <;> simp [pickBit,bitsPick,eq]
theorem bitsPickBack {u v : Nat} (p : Pick u v) :
    bitsPick (pickBit p) (fullPickRank p) = p := by
  apply Subtype.ext
  ext i
  simp [bitsPick,pickBit]
def wordsOfNested {u v : Nat} (p : Nested u v) : GoodWords (u+v) v v :=
  ⟨fun j => (pickBit (pickLevels p.val.1) j,pickBit (pickLevels p.val.2) j),
   (goodRank _ _ _ _).mpr ⟨fullPickRank _,fullPickRank _,(ranksOrdered _ _).mp p.property⟩⟩
def nestedOfWords {u v : Nat} (w : GoodWords (u+v) v v) : Nested u v := by
  have h := (goodRank _ _ _ _).mp w.property
  let p := bitsPick (fun j => (w.val j).1) h.1
  let q := bitsPick (fun j => (w.val j).2) h.2.1
  let e := axisLevels u v
  refine ⟨(e p,e q),(ranksOrdered _ _).mpr ?_⟩
  change ∀ k ≤ u+v, rankBefore (pickBit (e.symm (e q))) k ≤ rankBefore (pickBit (e.symm (e p))) k
  simpa only [Equiv.symm_apply_apply,p,q,pickBitsBack] using h.2.2
def nestedWordsEquiv (u v : Nat) : Nested u v ≃ GoodWords (u+v) v v where
  toFun := wordsOfNested
  invFun := nestedOfWords
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change axisLevels u v (bitsPick (pickBit (pickLevels p.val.1)) _) = p.val.1
      rw [bitsPickBack]
      exact (axisLevels u v).apply_symm_apply _
    · change axisLevels u v (bitsPick (pickBit (pickLevels p.val.2)) _) = p.val.2
      rw [bitsPickBack]
      exact (axisLevels u v).apply_symm_apply _
  right_inv w := by
    apply Subtype.ext
    funext j
    apply Prod.ext
    · change pickBit ((axisLevels u v).symm ((axisLevels u v) (bitsPick (fun i => (w.val i).1) _))) j = _
      rw [Equiv.symm_apply_apply,pickBitsBack]
    · change pickBit ((axisLevels u v).symm ((axisLevels u v) (bitsPick (fun i => (w.val i).2) _))) j = _
      rw [Equiv.symm_apply_apply,pickBitsBack]
theorem bandNarayana (u v : Nat) : Nat.card (TightBand u v) =
    (u+v+1).choose u * (u+v+1).choose v / (u+v+1) := by
  rw [tightBandCard,Nat.card_congr (nestedWordsEquiv u v),← ballotValue,
      ← goodWordCount]
  simp
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def apartRel {A B : Type} (r : A → A → Prop) (s : B → B → Prop) : A ⊕ B → A ⊕ B → Prop
  | .inl a,.inl b => r a b
  | .inr a,.inr b => s a b
  | _,_ => False
def apartQuot {A B : Type} (r : A → A → Prop) (s : B → B → Prop) :
    Quot (apartRel r s) ≃ (Quot r ⊕ Quot s) := by
  let f : A ⊕ B → Quot r ⊕ Quot s := Sum.elim (fun a => .inl (Quot.mk _ a)) (fun b => .inr (Quot.mk _ b))
  have hf (x y) (h : apartRel r s x y) : f x = f y := by
    cases x <;> cases y
    · exact congrArg Sum.inl (Quot.sound h)
    · exact False.elim h
    · exact False.elim h
    · exact congrArg Sum.inr (Quot.sound h)
  let L : Quot r → Quot (apartRel r s) := Quot.lift (fun a => Quot.mk _ (.inl a))
    (fun a b h => Quot.sound (show apartRel r s (.inl a) (.inl b) from h))
  let R : Quot s → Quot (apartRel r s) := Quot.lift (fun b => Quot.mk _ (.inr b))
    (fun a b h => Quot.sound (show apartRel r s (.inr a) (.inr b) from h))
  refine ⟨Quot.lift f hf,Sum.elim L R,?_,?_⟩
  · intro q
    induction q using Quot.inductionOn with
    | h x => cases x <;> rfl
  · intro z
    cases z with
    | inl q => induction q using Quot.inductionOn with | h a => rfl
    | inr q => induction q using Quot.inductionOn with | h b => rfl
theorem separateSizes {m n a b c d : Nat} {P : Fin m × Fin n → Prop}
    {Q : Fin a × Fin b → Prop} {R : Fin c × Fin d → Prop}
    (e : ({x // Q x} ⊕ {x // R x}) ≃ {x // P x})
    (h : ∀ x y, apartRel (@Touch _ _ Q) (@Touch _ _ R) x y ↔ Touch (e x) (e y)) :
    compSize P = compSize Q + compSize R := by
  change Nat.card (Quot (@Touch _ _ P)) = Nat.card (Quot (@Touch _ _ Q)) + Nat.card (Quot (@Touch _ _ R))
  rw [← Nat.card_congr (Quot.congr e h),Nat.card_congr (apartQuot (@Touch _ _ Q) (@Touch _ _ R)),Nat.card_sum]
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def colLow (p : Column) := min p.1 p.2
def colHigh (p : Column) := max p.1 p.2
theorem coveredIff {m n : Nat} (p : Profile m n) (e : Fin m × Fin n) :
    covered p e ↔ colLow (cellAt m p.val e.2.val) ≤ e.1.val ∧ e.1.val < colHigh (cellAt m p.val e.2.val) := by
  unfold covered Cross colLow colHigh
  dsimp
  omega
theorem overlapSign {p q : Column} (order : p≤q) (overlap : colLow q < colHigh p) :
    (p.1< p.2 ∧ q.1<q.2) ∨ (p.2<p.1 ∧ q.2<q.1) := by
  rcases order with ⟨a,b⟩
  unfold colLow colHigh at overlap
  omega
theorem colLowMono : Monotone colLow := fun _ _ h => min_le_min h.1 h.2
theorem colHighMono : Monotone colHigh := fun _ _ h => max_le_max h.1 h.2
theorem separatedRows {x p q y : Column} (left : x≤p) (cut : colHigh p ≤ colLow q) (right : q≤y)
    {i j : Nat} (hi : i<colHigh x) (lo : colLow y≤j) : i<j :=
  (((hi.trans_le (colHighMono left)).trans_le cut).trans_le (colLowMono right)).trans_le lo
theorem runSign {h : Nat} (f : Fin (h+1) → Column) (ord : Monotone f)
    (nonempty : (f 0).1 ≠ (f 0).2)
    (run : ∀ i : Fin h, colLow (f i.succ) < colHigh (f i.castSucc)) :
    (∀ j, (f j).1 < (f j).2) ∨ (∀ j, (f j).2 < (f j).1) := by
  have prop (j : Fin (h+1)) : ((f j).1 < (f j).2 ↔ (f 0).1 < (f 0).2) ∧ (f j).1 ≠ (f j).2 := by
    induction j using Fin.induction with
    | zero => exact ⟨Iff.rfl,nonempty⟩
    | succ i ih =>
      have sign := overlapSign (ord (Fin.castSucc_le_succ i)) (run i)
      rcases sign with s|s <;> obtain ⟨a,b⟩ := s <;> obtain ⟨eq,ne⟩ := ih <;> constructor <;> omega
  by_cases pos : (f 0).1 < (f 0).2
  · exact Or.inl fun j => (prop j).1.mpr pos
  · exact Or.inr fun j => by have z := prop j; omega
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
theorem firstRun {m n : Nat} (p : Profile m n) (inh : ∃ e, covered p e) :
    let f := cellAt m p.val
    ∃ start stop : Nat, start < stop ∧ stop ≤ n ∧
      (∀ j < start, (f j).1=(f j).2) ∧ (f start).1 ≠ (f start).2 ∧
      (∀ j, start ≤ j → j+1 < stop → colLow (f (j+1)) < colHigh (f j)) ∧
      colHigh (f (stop-1)) ≤ colLow (f stop) := by
  classical
  let f := cellAt m p.val
  have any : ∃ j, (f j).1 ≠ (f j).2 := by
    obtain ⟨e,he⟩ := inh
    have h := (coveredIff _ _).mp he
    refine ⟨e.2.val,?_⟩
    change colLow (f e.2.val) ≤ e.1.val ∧ e.1.val < colHigh (f e.2.val) at h
    unfold colLow colHigh at h
    omega
  let start := Nat.find any
  have first : (f start).1 ≠ (f start).2 := Nat.find_spec any
  have beyond (j : Nat) (hj : n≤j) : f j = (m,m) := by
    have bound : p.val.length ≤ j := by rw [p.property.1]; exact hj
    simp [f,cellAt,List.getD_eq_getElem?_getD,List.getElem?_eq_none bound]
  have sn : start<n := by
    by_contra! no
    exact first (by rw [beyond _ no])
  have cut : ∃ stop, start < stop ∧ colHigh (f (stop-1)) ≤ colLow (f stop) := by
    refine ⟨n,sn,?_⟩
    have b := cellBound p.property.2 (n-1)
    change (f (n-1)).1 ≤ m ∧ (f (n-1)).2 ≤ m at b
    rw [beyond n le_rfl,show colLow (m,m) = m by simp [colLow]]
    exact max_le b.1 b.2
  let stop := Nat.find cut
  have last : start < stop ∧ colHigh (f (stop-1)) ≤ colLow (f stop) := Nat.find_spec cut
  have bound : stop ≤ n := Nat.find_min' cut (by
    refine ⟨sn,?_⟩
    rw [beyond n le_rfl,show colLow (m,m) = m by simp [colLow]]
    exact max_le (cellBound p.property.2 (n-1)).1 (cellBound p.property.2 (n-1)).2)
  refine ⟨start,stop,last.1,bound,fun j hj => not_not.mp (Nat.find_min any hj),first,?_,last.2⟩
  intro j hj hjs
  have h := Nat.find_min cut hjs
  simp only [Nat.add_sub_cancel] at h
  exact lt_of_not_ge (fun bad => h ⟨by omega,bad⟩)
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def Shape (m n : Nat) := {f : Nat → Column // Monotone f ∧ (∀ j, n≤j → f j=(m,m)) ∧
  ∀ j, (f j).1=(f j).2 → (f j).1=colLow (f (j+1))}
theorem clearCells (m : Nat) (xs : List Column) : clear m xs ↔
    ∀ j, (cellAt m xs j).1=(cellAt m xs j).2 → (cellAt m xs j).1=colLow (cellAt m xs (j+1)) := by
  induction xs with
  | nil => simp [clear,cellAt,colLow]
  | cons p xs ih =>
    have tail (j : Nat) : cellAt m (p::xs) (j+1) = cellAt m xs j := rfl
    have zero : cellAt m (p::xs) 0=p := rfl
    have first : cellAt m xs 0=firstCol m xs := by cases xs <;> rfl
    constructor
    · intro h j
      cases j with
      | zero => simpa only [tail,zero,first,colLow] using h.1
      | succ j => simpa only [tail] using (ih.mp h.2 j)
    · intro h
      exact ⟨by simpa only [tail,zero,first,colLow] using h 0, ih.mpr (fun j => h (j+1))⟩
def readShape {m n : Nat} (p : ClearProfile m n) : Shape m n :=
  ⟨cellAt m p.val.val,monotone_nat_of_le_succ ((stepsValid _ _).mp p.val.property.2),by
    intro j bound
    rw [← p.val.property.1] at bound
    simp [cellAt,List.getD_eq_getElem?_getD,List.getElem?_eq_none bound],
    (clearCells _ _).mp p.property⟩
def shapeList {m n : Nat} (s : Shape m n) := List.ofFn (fun j : Fin n => s.val j.val)
theorem readShapeList {m n : Nat} (s : Shape m n) (j : Nat) :
    cellAt m (shapeList s) j = s.val j := by
  by_cases h : j<n
  · simp [cellAt,shapeList,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]
  · have b := s.property.2.1 j (by omega)
    simp [cellAt,shapeList,List.getD_eq_getElem?_getD,List.getElem?_eq_none,h,b]
def putShape {m n : Nat} (s : Shape m n) : ClearProfile m n :=
  ⟨⟨shapeList s,by simp [shapeList],(stepsValid _ _).mpr (by
    intro j
    simpa only [readShapeList] using (show s.val j ≤ s.val (j+1) from s.property.1 (Nat.le_succ _)))⟩,
    (clearCells _ _).mpr (by simpa only [readShapeList] using s.property.2.2)⟩
def shapeEquiv (m n : Nat) : ClearProfile m n ≃ Shape m n where
  toFun := readShape
  invFun := putShape
  right_inv s := Subtype.ext (funext (readShapeList s))
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply List.ext_getElem
    · simp [putShape,shapeList,p.val.property.1]
    · intro j h i
      change (shapeList (readShape p))[j] = p.val.val[j]
      simp [shapeList,readShape,cellAt,List.getD_eq_getElem?_getD,i]
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def moveCol (r : Nat) (p : Column) : Column := (r+p.1,r+p.2)
def face (rev : Bool) (p : Column) : Column := if rev then (p.2,p.1) else p
theorem moveMono (r : Nat) : Monotone (moveCol r) := fun _ _ h => ⟨Nat.add_le_add_left h.1 _,Nat.add_le_add_left h.2 _⟩
theorem faceMono (s : Bool) : Monotone (face s) := by
  intro x y h
  cases s
  · exact h
  · exact ⟨h.2,h.1⟩
theorem moveLow (r : Nat) (p : Column) : colLow (moveCol r p) = r+colLow p := by
  simp [colLow,moveCol,Nat.add_min_add_left]
theorem moveHigh (r : Nat) (p : Column) : colHigh (moveCol r p) = r+colHigh p := by
  simp [colHigh,moveCol,Nat.add_max_add_left]
theorem faceLow (s : Bool) (p : Column) : colLow (face s p)=colLow p := by cases s <;> simp [face,colLow,min_comm]
theorem faceHigh (s : Bool) (p : Column) : colHigh (face s p)=colHigh p := by cases s <;> simp [face,colHigh,max_comm]
def bandCol {u v : Nat} (b : TightBand u v) (k : Nat) := b.val.val ⟨min k v,by omega⟩
theorem bandColOrd {u v : Nat} (b : TightBand u v) : Monotone (bandCol b) := by
  intro i j h
  have le : (⟨min i v,by omega⟩ : Fin (v+1)) ≤ ⟨min j v,by omega⟩ := min_le_min h le_rfl
  exact ⟨b.val.property.1.1 le,b.val.property.1.2 le⟩
theorem bandColLo {u v : Nat} (b : TightBand u v) (k : Nat) : (bandCol b k).1 < (bandCol b k).2 :=
  (b.val.property.2.1 _).1
theorem bandColHi {u v : Nat} (b : TightBand u v) (k : Nat) : (bandCol b k).2 ≤ u+1 :=
  (b.val.property.2.1 _).2
def spliceFn {u v i j : Nat} (r t : Nat) (s : Bool) (b : TightBand u v) (p : Shape i j) (z : Nat) : Column :=
  if z<t then (r,r) else if z<t+v+1 then moveCol r (face s (bandCol b (z-t))) else moveCol (r+u+1) (p.val (z-(t+v+1)))
theorem spliceMono {u v i j : Nat} (r t : Nat) (s : Bool) (b : TightBand u v) (p : Shape i j) :
    Monotone (spliceFn r t s b p) := by
  intro x y h
  have lo (k : Nat) : (r,r) ≤ moveCol r (face s (bandCol b k)) := ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  have hi (k : Nat) : moveCol r (face s (bandCol b k)) ≤ (r+u+1,r+u+1) := by
    have a := bandColLo b k
    have d := bandColHi b k
    cases s <;> change _ ≤ _ ∧ _ ≤ _ <;> simp only [face,moveCol,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have bot (k : Nat) : (r+u+1,r+u+1) ≤ moveCol (r+u+1) (p.val k) := ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  unfold spliceFn
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals first
    | exact le_rfl
    | exact lo _
    | exact (by exact le_trans (by exact lo 0) ((hi 0).trans (bot _)))
    | exact (hi _).trans (bot _)
    | exact (moveMono r) (faceMono s ((bandColOrd b) (Nat.sub_le_sub_right h _)))
    | exact (moveMono _) (p.property.1 (Nat.sub_le_sub_right h _))
    | omega
theorem spliceClear {u v i j : Nat} (r t : Nat) (s : Bool) (b : TightBand u v) (p : Shape i j) :
    ∀ z, (spliceFn r t s b p z).1=(spliceFn r t s b p z).2 →
      (spliceFn r t s b p z).1=colLow (spliceFn r t s b p (z+1)) := by
  intro z
  by_cases h : z<t
  · rw [spliceFn,if_pos h]
    intro _
    by_cases h' : z+1<t
    · simp [spliceFn,h',colLow]
    · have ht : z+1=t := by omega
      have e : bandCol b 0 = b.val.val 0 := rfl
      simp only [ht,spliceFn,lt_irrefl,if_false,show t<t+v+1 by omega,if_true,Nat.sub_self,moveLow,faceLow,e]
      simp [colLow,b.property.1]
  · by_cases hn : z<t+v+1
    · rw [spliceFn,if_neg h,if_pos hn]
      have le := bandColLo b (z-t)
      cases s <;> simp [moveCol,face] <;> omega
    · have h' : ¬z+1<t := by omega
      have hn' : ¬z+1<t+v+1 := by omega
      simp only [spliceFn,if_neg h,if_neg hn,if_neg h',if_neg hn']
      rw [moveLow]
      simp only [moveCol,Nat.add_left_cancel_iff]
      have eq : z+1-(t+v+1)=(z-(t+v+1))+1 := by omega
      rw [eq]
      exact p.property.2.2 _
def spliceShape {m n u v i j : Nat} (r t : Nat) (hm : r+u+1+i=m) (hn : t+v+1+j=n)
    (s : Bool) (b : TightBand u v) (p : Shape i j) : Shape m n :=
  ⟨spliceFn r t s b p,spliceMono _ _ _ _ _,by
    intro z hz
    have tail := p.property.2.1 (z-(t+v+1)) (by omega)
    simp [spliceFn,show ¬z<t by omega,show ¬z<t+v+1 by omega,tail,moveCol,hm],spliceClear _ _ _ _ _⟩
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def ink {m n : Nat} (p : Shape m n) (e : Fin m × Fin n) : Prop :=
  colLow (p.val e.2.val) ≤ e.1.val ∧ e.1.val < colHigh (p.val e.2.val)
theorem shapeInk {m n : Nat} (p : ClearProfile m n) : ink (readShape p) = covered p.val :=
  funext fun e => propext (coveredIff _ e).symm
def shiftPoint {a b m n : Nat} (r t : Nat) (hr : r+a ≤ m) (ht : t+b ≤ n) (z : Fin a × Fin b) : Fin m × Fin n :=
  (⟨r+z.1.val,by have := z.1.isLt; omega⟩,⟨t+z.2.val,by have := z.2.isLt; omega⟩)
theorem shiftInj {a b m n : Nat} (r t : Nat) (hr : r+a ≤ m) (ht : t+b ≤ n) : Function.Injective (shiftPoint r t hr ht) := by
  intro x y h
  apply Prod.ext <;> apply Fin.ext
  · exact Nat.add_left_cancel (congrArg (fun p => p.1.val) h)
  · exact Nat.add_left_cancel (congrArg (fun p => p.2.val) h)
theorem shiftTouch {a b m n : Nat} (r t : Nat) (hr : r+a ≤ m) (ht : t+b ≤ n) (x y : Fin a × Fin b) :
    ((shiftPoint r t hr ht x).1=(shiftPoint r t hr ht y).1 ∨ (shiftPoint r t hr ht x).2=(shiftPoint r t hr ht y).2)
      ↔ (x.1=y.1 ∨ x.2=y.2) := by simp [shiftPoint,Fin.ext_iff]
theorem rectComponents {a b i j m n : Nat} (r t : Nat) (hr : r+a+i=m) (ht : t+b+j=n)
    (P : Fin m × Fin n → Prop) (Q : Fin a × Fin b → Prop) (R : Fin i × Fin j → Prop)
    (h : ∀ e, P e ↔
      (∃ x, Q x ∧ shiftPoint r t (by omega) (by omega) x = e) ∨
      (∃ y, R y ∧ shiftPoint (r+a) (t+b) (by omega) (by omega) y = e)) :
    compSize P = compSize Q + compSize R := by
  let l := @shiftPoint a b m n r t (by omega) (by omega)
  let g := @shiftPoint i j m n (r+a) (t+b) (by omega) (by omega)
  have away (x y) : (l x).1 ≠ (g y).1 ∧ (l x).2 ≠ (g y).2 := by
    have first := x.1.isLt
    have second := x.2.isLt
    constructor <;> intro h
    · have h' : r+x.1.val=r+a+y.1.val := congrArg Fin.val h
      omega
    · have h' : t+x.2.val=t+b+y.2.val := congrArg Fin.val h
      omega
  let L (x : {e // Q e}) : {e // P e} := ⟨l x.val,(h _).mpr (.inl ⟨x.val,x.property,rfl⟩)⟩
  let G (y : {e // R e}) : {e // P e} := ⟨g y.val,(h _).mpr (.inr ⟨y.val,y.property,rfl⟩)⟩
  let f := Sum.elim L G
  have inj : Function.Injective f := by
    intro x y e
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext (shiftInj (m:=m) (n:=n) r t (by omega) (by omega) (congrArg Subtype.val e)))
      | inr y => exact False.elim ((away x.val y.val).1 (congrArg (fun z => z.val.1) e))
    | inr x =>
      cases y with
      | inl y => exact False.elim ((away y.val x.val).1 (congrArg (fun z => z.val.1) e.symm))
      | inr y => exact congrArg Sum.inr (Subtype.ext (shiftInj (m:=m) (n:=n) (r+a) (t+b) (by omega) (by omega) (congrArg Subtype.val e)))
  have onto : Function.Surjective f := by
    intro e
    rcases (h _).mp e.property with ⟨x,hx,he⟩ | ⟨y,hy,he⟩
    · exact ⟨Sum.inl ⟨x,hx⟩,Subtype.ext he⟩
    · exact ⟨Sum.inr ⟨y,hy⟩,Subtype.ext he⟩
  let eq := Equiv.ofBijective f ⟨inj,onto⟩
  apply separateSizes eq
  intro x y
  cases x with
  | inl x =>
    cases y with
    | inl y => exact (shiftTouch (m:=m) (n:=n) r t (by omega) (by omega) x.val y.val).symm
    | inr y => exact ⟨False.elim,fun h => h.elim (away _ _).1 (away _ _).2⟩
  | inr x =>
    cases y with
    | inl y => exact ⟨False.elim,fun h => h.elim (Ne.symm (away _ _).1) (Ne.symm (away _ _).2)⟩
    | inr y => exact (shiftTouch (m:=m) (n:=n) (r+a) (t+b) (by omega) (by omega) x.val y.val).symm
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
theorem shiftExists {a b m n : Nat} {r t : Nat} (hr : r+a ≤ m) (ht : t+b ≤ n) (e : Fin m × Fin n)
    (h1 : r ≤ e.1.val) (h2 : e.1.val < r+a) (h3 : t ≤ e.2.val) (h4 : e.2.val < t+b) :
    ∃ z, shiftPoint r t hr ht z=e := by
  refine ⟨(⟨e.1.val-r,by omega⟩,⟨e.2.val-t,by omega⟩),Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
    simp only [shiftPoint] <;> omega
theorem spliceComponents {m n u v i j : Nat} (r t : Nat) (hm : r+u+1+i=m) (hn : t+v+1+j=n)
    (s : Bool) (b : TightBand u v) (p : Shape i j) : compSize (ink (spliceShape r t hm hn s b p)) =
    1 + compSize (ink p) := by
  let P := ink (spliceShape r t hm hn s b p)
  let l := @shiftPoint (u+1) (v+1) m n r t (by omega) (by omega)
  let g := @shiftPoint i j m n (r+(u+1)) (t+(v+1)) (by omega) (by omega)
  have middle (z : Fin (u+1) × Fin (v+1)) : P (l z) ↔ bandPixels b.val z := by
    have h := z.2.isLt
    have off : t+z.2.val-t=z.2.val := by omega
    have mn : min z.2.val v=z.2.val := by omega
    have e : bandCol b z.2.val=b.val.val z.2 := congrArg b.val.val (Fin.ext mn)
    have lt := (b.val.property.2.1 z.2).1
    change colLow (spliceFn r t s b p (t+z.2.val)) ≤ r+z.1.val ∧
      r+z.1.val < colHigh (spliceFn r t s b p (t+z.2.val)) ↔ _
    simp only [spliceFn,if_neg (show ¬t+z.2.val<t by omega),if_pos (show t+z.2.val<t+v+1 by omega),off,e,
      moveLow,moveHigh,faceLow,faceHigh]
    simp [colLow,colHigh,min_eq_left lt.le,max_eq_right lt.le,bandPixels]
  have right (z : Fin i × Fin j) : P (g z) ↔ ink p z := by
    have eq : t+(v+1)+z.2.val-(t+v+1)=z.2.val := by omega
    change colLow (spliceFn r t s b p (t+(v+1)+z.2.val)) ≤ r+(u+1)+z.1.val ∧
      r+(u+1)+z.1.val < colHigh (spliceFn r t s b p (t+(v+1)+z.2.val)) ↔ _
    simp only [spliceFn,if_neg (show ¬t+(v+1)+z.2.val<t by omega),
      if_neg (show ¬t+(v+1)+z.2.val<t+v+1 by omega),eq,moveLow,moveHigh,ink]
    omega
  rw [← bandOne b.val]
  apply rectComponents r t (by omega) (by omega)
  intro e
  change P e ↔ (∃ z, bandPixels b.val z ∧ l z=e) ∨ ∃ z, ink p z ∧ g z=e
  constructor
  · intro he
    have orig : P e := he
    change colLow (spliceFn r t s b p e.2.val) ≤ e.1.val ∧ e.1.val < colHigh (spliceFn r t s b p e.2.val) at he
    by_cases before : e.2.val<t
    · simp [spliceFn,before,colLow,colHigh] at he
      omega
    · by_cases mid : e.2.val<t+v+1
      · simp only [spliceFn,if_neg before,if_pos mid,moveLow,moveHigh,faceLow,faceHigh] at he
        have hh := bandColHi b (e.2.val-t)
        have hl := bandColLo b (e.2.val-t)
        unfold colHigh at he
        obtain ⟨z,equal⟩ := shiftExists (a:=u+1) (b:=v+1) (r:=r) (t:=t) (by omega) (by omega) e (by omega) (by omega) (by omega) (by omega)
        change l z=e at equal
        exact Or.inl ⟨z,(middle z).mp (equal.symm ▸ orig),equal⟩
      · have bounds := he
        simp only [spliceFn,if_neg before,if_neg mid,moveLow,moveHigh] at bounds
        have er := e.1.isLt
        have ec := e.2.isLt
        obtain ⟨z,equal⟩ := shiftExists (a:=i) (b:=j) (r:=r+(u+1)) (t:=t+(v+1)) (by omega) (by omega) e (by omega) (by omega) (by omega) (by omega)
        change g z=e at equal
        exact Or.inr ⟨z,(right z).mp (equal.symm ▸ orig),equal⟩
  · rintro (⟨z,h,rfl⟩|⟨z,h,rfl⟩)
    · exact (middle z).mpr h
    · exact (right z).mpr h
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
def marker (f : Nat → Column) (t stop : Nat) : Prop :=
  t<stop ∧ (∀ z<t, (f z).1=(f z).2) ∧ (f t).1≠(f t).2 ∧
  (∀ z, t≤z → z+1<stop → colLow (f (z+1)) < colHigh (f z)) ∧ colHigh (f (stop-1)) ≤ colLow (f stop)
theorem markerUnique {f : Nat → Column} {t a t' a' : Nat} (h : marker f t a) (g : marker f t' a') :
    t=t' ∧ a=a' := by
  obtain ⟨ht,pre,active,ov,cut⟩ := h
  obtain ⟨ht',pre',active',ov',cut'⟩ := g
  have et : t=t' := by
    rcases lt_trichotomy t t' with lt|eq|gt
    · exact False.elim (active (pre' _ lt))
    · exact eq
    · exact False.elim (active' (pre _ gt))
  refine ⟨et,?_⟩
  rcases lt_trichotomy a a' with lt|eq|gt
  · have clash := ov' (a-1) (by omega) (by omega)
    rw [show a-1+1=a by omega] at clash
    omega
  · exact eq
  · have clash := ov (a'-1) (by omega) (by omega)
    rw [show a'-1+1=a' by omega] at clash
    omega
theorem spliceAt {u v i j : Nat} (r t : Nat) (s : Bool) (b : TightBand u v) (p : Shape i j) (k : Nat) (h : k≤v) :
    spliceFn r t s b p (t+k) = moveCol r (face s (b.val.val ⟨k,by omega⟩)) := by
  simp [spliceFn,show ¬t+k<t by omega,show t+k<t+v+1 by omega,bandCol,min_eq_left h]
theorem spliceAfter {u v i j : Nat} (r t : Nat) (s : Bool) (b : TightBand u v) (p : Shape i j) (k : Nat) :
    spliceFn r t s b p (t+v+1+k) = moveCol (r+u+1) (p.val k) := by
  simp [spliceFn,show ¬t+v+1+k<t by omega,show ¬t+v+1+k<t+v+1 by omega]
theorem spliceMarker {u v i j : Nat} (r t : Nat) (s : Bool) (b : TightBand u v) (p : Shape i j) :
    marker (spliceFn r t s b p) t (t+v+1) := by
  refine ⟨by omega,fun z hz => by simp [spliceFn,hz],?_,?_,?_⟩
  · have f := spliceAt r t s b p 0 (Nat.zero_le _)
    rw [Nat.add_zero] at f
    rw [f]
    have lt := (b.val.property.2.1 0).1
    cases s <;> simp [moveCol,face] <;> omega
  · intro z lo hi
    let k := z-t
    have eq : z=t+k := by dsimp [k]; omega
    have hk : k+1<v+1 := by omega
    have o := b.val.property.2.2 k hk
    rw [eq,Nat.add_assoc,spliceAt _ _ _ _ _ _ (by omega),spliceAt _ _ _ _ _ _ (by omega),moveLow,moveHigh,faceLow,faceHigh]
    unfold colLow colHigh
    omega
  · rw [show t+v+1-1=t+v by omega,spliceAt _ _ _ _ _ _ le_rfl]
    have eq := spliceAfter r t s b p 0
    rw [Nat.add_zero] at eq
    rw [eq,moveHigh,moveLow,faceHigh]
    have hi := bandColHi b v
    have lo := bandColLo b v
    have e : bandCol b v = b.val.val ⟨v,Nat.lt_succ_self v⟩ := congrArg _ (Fin.ext (min_self v))
    rw [e] at hi lo
    unfold colHigh
    omega
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
abbrev ShapeLayer (m n k : Nat) := {p : Shape m n // compSize (ink p)=k}
def layerShapes (m n k : Nat) : Stratum m n k ≃ ShapeLayer m n k where
  toFun p := ⟨readShape p.val,by rw [shapeInk]; exact p.property⟩
  invFun s := ⟨putShape s.val,by
    rw [← shapeInk,show readShape (putShape s.val)=s.val from (shapeEquiv m n).apply_symm_apply _]
    exact s.property⟩
  left_inv p := Subtype.ext ((shapeEquiv m n).symm_apply_apply _)
  right_inv s := Subtype.ext ((shapeEquiv m n).apply_symm_apply _)
abbrev Blocks (m n k : Nat) := Σ (u : Fin m) (v : Fin n) (i : Fin (m-u.val)) (j : Fin (n-v.val)),
    Bool × TightBand u.val v.val × ShapeLayer i.val j.val k
def glueLayer {m n k : Nat} (z : Blocks m n k) : ShapeLayer m n (k+1) := by
  obtain ⟨u,v,i,j,s,b,p⟩ := z
  let r := m-(u.val+1+i.val)
  let t := n-(v.val+1+j.val)
  have hm : r+u.val+1+i.val=m := by dsimp [r]; have := i.isLt; omega
  have hn : t+v.val+1+j.val=n := by dsimp [t]; have := j.isLt; omega
  exact ⟨spliceShape r t hm hn s b p.val,by rw [spliceComponents,p.property,Nat.add_comm]⟩
theorem glueValue {m n k : Nat} (u : Fin m) (v : Fin n) (i : Fin (m-u.val)) (j : Fin (n-v.val))
    (s : Bool) (b : TightBand u.val v.val) (p : ShapeLayer i.val j.val k) :
    (glueLayer (⟨u,v,i,j,s,b,p⟩ : Blocks m n k)).val.val =
      spliceFn (m-(u.val+1+i.val)) (n-(v.val+1+j.val)) s b p.val := rfl
theorem spliceEndpoints {u v i j : Nat} (r t : Nat) (s : Bool) (b : TightBand u v) (p : Shape i j) :
    colLow (spliceFn r t s b p t)=r ∧ colHigh (spliceFn r t s b p (t+v))=r+u+1 := by
  have a := spliceAt r t s b p 0 (Nat.zero_le _)
  rw [Nat.add_zero] at a
  have h0 := (b.val.property.2.1 0).1
  have he := (b.val.property.2.1 (Fin.last v)).1
  rw [a,spliceAt _ _ _ _ _ _ le_rfl,moveLow,moveHigh,faceLow,faceHigh]
  change r+min (b.val.val 0).1 (b.val.val 0).2=r ∧
    r+max (b.val.val (Fin.last v)).1 (b.val.val (Fin.last v)).2=r+u+1
  rw [min_eq_left h0.le,max_eq_right he.le,b.property.1,b.property.2]
  omega
theorem spliceOrientation {u v i j : Nat} (r t : Nat) (s : Bool) (b : TightBand u v) (p : Shape i j) :
    (spliceFn r t s b p t).2 < (spliceFn r t s b p t).1 ↔ s=true := by
  have a := spliceAt r t s b p 0 (Nat.zero_le _)
  rw [Nat.add_zero] at a
  rw [a]
  have h := (b.val.property.2.1 0).1
  cases s <;> simp [moveCol,face] <;> omega
theorem spliceContent {u v i j : Nat} {r t : Nat} {s : Bool} {b c : TightBand u v} {p q : Shape i j}
    (eq : spliceFn r t s b p = spliceFn r t s c q) : b=c ∧ p=q := by
  constructor
  · apply Subtype.ext
    apply Subtype.ext
    funext x
    have same := congrFun eq (t+x.val)
    rw [spliceAt _ _ _ _ _ _ (by have := x.isLt; omega),spliceAt _ _ _ _ _ _ (by have := x.isLt; omega)] at same
    have hx := congrArg Prod.fst same
    have hy := congrArg Prod.snd same
    cases s <;> apply Prod.ext <;> dsimp [moveCol,face] at * <;> omega
  · apply Subtype.ext
    funext k
    have same := congrFun eq (t+v+1+k)
    rw [spliceAfter,spliceAfter] at same
    have hx := congrArg Prod.fst same
    have hy := congrArg Prod.snd same
    apply Prod.ext <;> dsimp [moveCol] at * <;> omega
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
theorem unpackBand {u v : Nat} (r : Nat) (f : Fin (v+1) → Column) (mono : Monotone f)
    (head : colLow (f 0)=r) (last : colHigh (f (Fin.last v))=r+u+1)
    (active : (f 0).1 ≠ (f 0).2) (overlap : ∀ j : Fin v, colLow (f j.succ) < colHigh (f j.castSucc)) :
    ∃ (s : Bool) (b : TightBand u v), ∀ j, moveCol r (face s (b.val.val j)) = f j := by
  let low := fun j => colLow (f j)
  let high := fun j => colHigh (f j)
  have lm : Monotone low := colLowMono.comp mono
  have hm : Monotone high := colHighMono.comp mono
  have lower (j) : r≤low j := head ▸ (lm (Fin.zero_le j))
  have upper (j) : high j≤r+u+1 := last ▸ (hm (Fin.le_last j))
  have sign := runSign f mono active overlap
  have pos (j) : low j < high j := by
    rcases sign with h|h <;> have hh := h j <;> dsimp [low,high,colLow,colHigh] <;> omega
  let g (j) : Column := (low j-r,high j-r)
  let b : TightBand u v := ⟨⟨g,⟨fun _ _ h => Nat.sub_le_sub_right (lm h) _,fun _ _ h => Nat.sub_le_sub_right (hm h) _⟩,
    fun j => by have := lower j; have := upper j; have := pos j; dsimp [g]; constructor <;> omega,
    fun k hk => by
      let j : Fin v := ⟨k,by omega⟩
      have hh := overlap j
      change low j.succ < high j.castSucc at hh
      change low j.succ-r < high j.castSucc-r
      have := lower j.succ
      omega⟩,by change low 0-r=0; rw [show low 0=r from head]; omega,
    by change high (Fin.last v)-r=u+1; rw [show high (Fin.last v)=r+u+1 from last]; omega⟩
  rcases sign with h|h
  · refine ⟨false,b,fun j => Prod.ext ?_ ?_⟩ <;> have hh := h j <;> have l := lower j <;>
      dsimp [b,g,moveCol,face,low,high,colLow,colHigh] at * <;> omega
  · refine ⟨true,b,fun j => Prod.ext ?_ ?_⟩ <;> have hh := h j <;> have l := lower j <;>
      dsimp [b,g,moveCol,face,low,high,colLow,colHigh] at * <;> omega
def suffixShape {m n i j : Nat} (top stop : Nat) (hm : top+i=m) (hn : stop+j=n)
    (p : Shape m n) (bound : top ≤ colLow (p.val stop)) : Shape i j := by
  let f (z : Nat) : Column := ((p.val (stop+z)).1-top,(p.val (stop+z)).2-top)
  have low (z : Nat) : top ≤ colLow (p.val (stop+z)) := bound.trans (colLowMono (p.property.1 (Nat.le_add_right _ _)))
  refine ⟨f,fun _ _ h => ⟨Nat.sub_le_sub_right (p.property.1 (Nat.add_le_add_left h stop)).1 _,
    Nat.sub_le_sub_right (p.property.1 (Nat.add_le_add_left h stop)).2 _⟩,?_,?_⟩
  · intro z hz
    have eq := p.property.2.1 (stop+z) (by omega)
    dsimp [f]
    rw [eq]
    congr 1 <;> omega
  · intro z hz
    have h := low z
    have hn' := low (z+1)
    dsimp [f] at hz ⊢
    unfold colLow at h hn' ⊢
    have same : (p.val (stop+z)).1=(p.val (stop+z)).2 := by omega
    have key := p.property.2.2 (stop+z) same
    unfold colLow at key
    rw [Nat.add_assoc] at key
    omega
theorem suffixBack {m n i j : Nat} (top stop : Nat) (hm : top+i=m) (hn : stop+j=n)
    (p : Shape m n) (bound : top ≤ colLow (p.val stop)) (z : Nat) :
    moveCol top ((suffixShape top stop hm hn p bound).val z) = p.val (stop+z) := by
  have h := bound.trans (colLowMono (p.property.1 (Nat.le_add_right stop z)))
  unfold colLow at h
  apply Prod.ext <;> dsimp [moveCol,suffixShape] <;> omega
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
theorem spliceDims {u v i j U V I J : Nat} {r t R T : Nat} {s S : Bool} {b : TightBand u v} {c : TightBand U V}
    {p : Shape i j} {q : Shape I J} (eq : spliceFn r t s b p=spliceFn R T S c q) :
    t=T ∧ v=V ∧ r=R ∧ u=U ∧ s=S := by
  have first := spliceMarker r t s b p
  rw [eq] at first
  obtain ⟨et,hv⟩ := markerUnique first (spliceMarker R T S c q)
  subst T
  obtain rfl : v=V := by omega
  obtain ⟨hl,hh⟩ := spliceEndpoints r t s b p
  rw [eq] at hl hh
  obtain ⟨el,eh⟩ := spliceEndpoints R t S c q
  have eo := spliceOrientation r t s b p
  rw [eq] at eo
  have fo := spliceOrientation R t S c q
  have es : s=S := by cases s <;> cases S <;> simp_all <;> omega
  exact ⟨rfl,rfl,by omega,by omega,es⟩
theorem glueInj (m n k : Nat) : Function.Injective (@glueLayer m n k) := by
  intro x y h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨i,hi⟩,⟨j,hj⟩,s,b,p⟩ := x
  obtain ⟨⟨U,hU⟩,⟨V,hV⟩,⟨I,hI⟩,⟨J,hJ⟩,S,c,q⟩ := y
  change i < m-u at hi
  change I < m-U at hI
  change j < n-v at hj
  change J < n-V at hJ
  have same := congrArg (fun z : ShapeLayer m n (k+1) => z.val.val) h
  change spliceFn (m-(u+1+i)) (n-(v+1+j)) s b p.val =
    spliceFn (m-(U+1+I)) (n-(V+1+J)) S c q.val at same
  obtain ⟨ht,hv',hr,hu',hs⟩ := spliceDims same
  change u=U at hu'
  change v=V at hv'
  subst U
  subst V
  have iEq : i=I := by omega
  have jEq : j=J := by omega
  subst I
  subst J
  subst S
  obtain ⟨hb,hp⟩ := spliceContent same
  subst c
  have peq : p=q := Subtype.ext hp
  subst q
  rfl
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
theorem prefixFlat {m n : Nat} (p : Shape m n) (t : Nat)
    (before : ∀ z < t, (p.val z).1=(p.val z).2) {z : Nat} (hz : z < t) :
    p.val z = (colLow (p.val t),colLow (p.val t)) := by
  have eq (k d : Nat) (h : k+d=t) : colLow (p.val k)=colLow (p.val t) := by
    induction d generalizing k with
    | zero => simp_all
    | succ d ih =>
      have a := before k (by omega)
      have b := p.property.2.2 k a
      have e := ih (k+1) (by omega)
      have low : colLow (p.val k)=(p.val k).1 := by simp [colLow,a]
      exact low.trans (b.trans e)
  have e := eq z (t-z) (by omega)
  have a := before z hz
  apply Prod.ext <;> unfold colLow at * <;> dsimp <;> omega
theorem splitShape {m n k : Nat} (p : ShapeLayer m n (k+1)) : ∃ x : Blocks m n k, glueLayer x = p := by
  let f := p.val.val
  let clearP := putShape p.val
  have fn : cellAt m clearP.val.val = f := funext (readShapeList p.val)
  have inkEq : covered clearP.val=ink p.val := by
    rw [← shapeInk]
    exact congrArg ink ((shapeEquiv m n).apply_symm_apply p.val)
  have nonempty : ∃ e, covered clearP.val e := by
    by_contra! h
    have empty := (compZero _).mpr h
    rw [inkEq,p.property] at empty
    omega
  obtain ⟨t,stop,ts,sn,pre,first,run,cut⟩ := firstRun clearP.val nonempty
  change (∀ z < t, (cellAt m clearP.val.val z).1=(cellAt m clearP.val.val z).2) at pre
  rw [fn] at pre first run cut
  let r := colLow (f t)
  let top := colHigh (f (stop-1))
  let v := stop-t-1
  let u := top-r-1
  have ht : t+v+1=stop := by dsimp [v]; omega
  have mF : Monotone f := p.val.property.1
  have rtop : r < top := by
    have pos : colLow (f t) < colHigh (f t) := by unfold colLow colHigh; omega
    exact pos.trans_le (colHighMono (mF (show t ≤ stop-1 by omega)))
  have hr : r+u+1=top := by dsimp [u]; omega
  have topm : top ≤ m := by
    have le := colHighMono (mF (show stop-1 ≤ n by omega))
    rw [show f n=(m,m) from p.val.property.2.1 n le_rfl] at le
    simpa [top,colHigh] using le
  let i := m-top
  let j := n-stop
  have hm : r+u+1+i=m := by dsimp [i]; omega
  have hn : t+v+1+j=n := by dsimp [j]; omega
  have inM : i < m-u := by omega
  have inN : j < n-v := by omega
  let localF (h : Fin (v+1)) := f (t+h.val)
  have order : Monotone localF := fun _ _ h => mF (Nat.add_le_add_left h _)
  have firstLo : colLow (localF 0)=r := by simp [localF,r]
  have lastHi : colHigh (localF (Fin.last v))=r+u+1 := by
    change colHigh (f (t+v)) = _
    rw [show t+v=stop-1 by omega]
    exact hr.symm
  have active : (localF 0).1 ≠ (localF 0).2 := by simpa [localF] using first
  have ol (a : Fin v) : colLow (localF a.succ) < colHigh (localF a.castSucc) := by
    have al := a.isLt
    have key := run (t+a.val) (by omega) (by omega)
    simpa [localF,Nat.add_assoc] using key
  obtain ⟨s,b,eb⟩ := unpackBand r localF order firstLo lastHi active ol
  have cut' : r+u+1 ≤ colLow (p.val.val (t+v+1)) := by rw [ht,hr]; exact cut
  let tail := suffixShape (r+u+1) (t+v+1) hm hn p.val cut'
  have rebuild : spliceShape r t hm hn s b tail = p.val := by
    apply Subtype.ext
    funext z
    change spliceFn r t s b tail z = f z
    by_cases small : z < t
    · rw [spliceFn,if_pos small]
      exact (prefixFlat p.val t pre small).symm
    · by_cases mid : z < t+v+1
      · let a : Fin (v+1) := ⟨z-t,by omega⟩
        have eq : z=t+a.val := by dsimp [a]; omega
        rw [eq,spliceAt _ _ _ _ _ _ (by have := a.isLt; omega)]
        exact eb a
      · have eq : z=t+v+1+(z-(t+v+1)) := by omega
        conv_lhs => rw [eq]
        rw [spliceAfter,suffixBack]
        exact congrArg f eq.symm
  have ck : compSize (ink tail)=k := by
    have h := spliceComponents r t hm hn s b tail
    rw [rebuild,p.property] at h
    omega
  let x : Blocks m n k := ⟨⟨u,by omega⟩,⟨v,by omega⟩,⟨i,inM⟩,⟨j,inN⟩,s,b,tail,ck⟩
  refine ⟨x,Subtype.ext (Subtype.ext ?_)⟩
  change spliceFn (m-(u+1+i)) (n-(v+1+j)) s b tail = f
  rw [show m-(u+1+i)=r by omega,show n-(v+1+j)=t by omega]
  exact congrArg Subtype.val rebuild
end PEqualNP.Outside.L_lib_2517

namespace PEqualNP.Outside.L_lib_2517
theorem stratumRec (m n k : Nat) : Nat.card (Stratum m n (k+1)) =
    ∑ u ∈ Finset.range m, ∑ v ∈ Finset.range n,
      2 * ((u+v+1).choose u * (u+v+1).choose v / (u+v+1)) *
       (∑ i ∈ Finset.range (m-u), ∑ j ∈ Finset.range (n-v), Nat.card (Stratum i j k)) := by
  classical
  letI (a b : Nat) : Finite (ClearProfile a b) := Finite.of_surjective _ (canonSurj a b)
  letI (a b : Nat) : Finite (Shape a b) := Finite.of_surjective _ (shapeEquiv a b).surjective
  letI (a b : Nat) : Finite (Nested a b) := Finite.of_injective _ (nestedWordsEquiv a b).injective
  letI (a b : Nat) : Finite (TightBand a b) := Finite.of_surjective _ (nestedBandEquiv a b).surjective
  have e := Equiv.ofBijective (@glueLayer m n k) ⟨glueInj m n k,splitShape⟩
  rw [Nat.card_congr (layerShapes m n (k+1)),← Nat.card_congr e]
  unfold Blocks
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro u _
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro v _
  rw [Nat.card_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.card_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.card_prod,Nat.card_prod,bandNarayana,Nat.card_congr (layerShapes i.val j.val k)]
  simp [Nat.mul_assoc]
end PEqualNP.Outside.L_lib_2517

open PEqualNP.Outside.L_lib_2517 in
theorem PEqualNP.Outside.L_lib_2517 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ b l : ℕ, 0 < b → 2 ≤ l →
  let count := fun (m n k : ℕ) =>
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
    let G := (I → F) × (J → F)
    let present := fun (g : G) (e : I × J) =>
      ((g.1 e.1).1 < (g.2 e.2).1 ∧ (g.2 e.2).2 < (g.1 e.1).2) ∨
      ((g.2 e.2).1 < (g.1 e.1).1 ∧ (g.1 e.1).2 < (g.2 e.2).2)
    let comps := fun (g : G) =>
      let E := {e : I × J // present g e}
      Nat.card (Quot (fun e f : E => e.val.1 = f.val.1 ∨ e.val.2 = f.val.2))
    let layouts := (Finset.univ : Finset G).filter (fun g => good g.1 g.2 ∧ comps g = k)
    let relations := layouts.image (fun g =>
      ({w : (I → ℤ) × (J → ℤ) | realizes g.1 g.2 w.1 w.2} : Set ((I → ℤ) × (J → ℤ))))
    relations.card
  let pieces := fun (u v : ℕ) =>
    Nat.choose (u+v+1) u * Nat.choose (u+v+1) v / (u+v+1)
  (∀ m n, count m n 0 = 1) ∧ ∀ m n k,
    count m n (k+1) = ∑ u ∈ Finset.range m, ∑ v ∈ Finset.range n,
      2 * pieces u v * (∑ i ∈ Finset.range (m-u), ∑ j ∈ Finset.range (n-v), count i j k)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro b l hb hl
  refine ⟨?_,?_⟩
  · intro m n
    exact zeroLayer m n b l hb hl
  · intro m n k
    change layerCount b l m n (k+1) = ∑ u ∈ Finset.range m, ∑ v ∈ Finset.range n,
      2 * (Nat.choose (u+v+1) u * Nat.choose (u+v+1) v / (u+v+1)) *
        (∑ i ∈ Finset.range (m-u), ∑ j ∈ Finset.range (n-v), layerCount b l i j k)
    simp only [layerCard hb hl]
    exact stratumRec m n k
