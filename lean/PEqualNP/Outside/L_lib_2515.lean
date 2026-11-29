import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Fin.Rotate

namespace PEqualNP.Outside.L_lib_2515

namespace PNP2515Geometry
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

def mesh (p b x y : ℕ) := x%p≤ b ∨ y%p≤ b
def legal (D p b : ℕ) (f : Coloring) := ∀ x≤ D, ∀ y≤ D, mesh p b x y →
    (x<D → mesh p b (x+1) y → f x y≠f (x+1) y) ∧
    (y<D → mesh p b x (y+1) → f x y≠f x (y+1))
def rim (D : ℕ) (f : Coloring) := ∀ x≤ D, ∀ y≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val=(x+y)%3

theorem square : ∀ a b c d : Fin 3, a≠b → b≠c → d≠c → a≠d →
    step a b + step b c - step d c - step a d=0 := by decide

theorem solid {D p b} {f : Coloring} (law : legal D p b f) {x y w h : ℕ}
    (bx : x+w≤ D) (by' : y+h≤ D)
    (cells : ∀ i≤ w, ∀ j≤ h, mesh p b (x+i) (y+j)) : circ f x y w h=0 := by
  have unit (i j : ℕ) (hi : i<w) (hj : j<h) : circ f (x+i) (y+j) 1 1=0 := by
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

theorem xstrip {D p b} {f : Coloring} (law : legal D p b f) (bp : b<p)
    {i y h : ℕ} (bx : i*p+b≤ D) (by' : y+h≤ D) : circ f (i*p) y b h=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inl (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hu bp)] using hu)

theorem ystrip {D p b} {f : Coloring} (law : legal D p b f) (bp : b<p)
    {x j w : ℕ} (bx : x+w≤ D) (by' : j*p+b≤ D) : circ f x (j*p) w b=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inr (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hv bp)] using hv)

theorem coarse {D p b l} {f : Coloring} (law : legal D p b f) (bp : b<p)
    (hp : p=b+l) {i j : ℕ} (bx : i*p+p≤ D) (by' : j*p+p≤ D) :
    circ f (i*p) (j*p) p p=circ f (i*p+b) (j*p+b) l l := by
  rw [show circ f (i*p) (j*p) p p=circ f (i*p) (j*p) b p+circ f (i*p+b) (j*p) l p
    from hp ▸ splitX f (i*p) (j*p) b l p]
  rw [xstrip law bp (by omega) by',zero_add]
  calc
    circ f (i*p+b) (j*p) l p = circ f (i*p+b) (j*p) l b + circ f (i*p+b) (j*p+b) l l := by
      conv_lhs => arg 5; rw [hp]
      exact splitY ..
    _ = _ := by rw [ystrip law bp (by omega) (by omega),zero_add]

theorem path_bounds (v : ℕ → Fin 3) (x n : ℕ) : -(n:ℤ)≤ path v x n ∧ path v x n≤ n := by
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
    (aff : ∀ i≤ n, (v (x+i)).val=(x+i+o)%3) : path v x n=n := by
  have unit (i : ℕ) (hi : i<n) : step (v (x+i)) (v (x+i+1))=1 := by
    have a:=aff i (by omega)
    have c:=aff (i+1) (by omega)
    simp only [← Nat.add_assoc] at c
    unfold step
    rw [a,c]
    split <;> omega
  simp [path,sum_congr rfl (fun i hi => unit i (mem_range.mp hi))]

theorem dim_bound {s i : ℕ} (p b : ℕ) (hi : i<s) : i*p+p≤ s*p+b := by
  have h:=Nat.mul_le_mul_right p (show i+1≤ s by omega)
  rw [Nat.succ_mul] at h
  omega

theorem row_sum {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (bp : b<p) (hp : p=b+l) {j : ℕ} (hj : j<s) :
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
    (bx : x+n≤ D) (by' : y≤ D) (edge : y=0 ∨ y=D) : east f x y n=n := by
  apply affine_path _ y
  intro i hi
  exact pin (x+i) (by omega) y by' (Or.inr (Or.inr edge))

theorem north_rim {D : ℕ} {f : Coloring} (pin : rim D f) {x y n : ℕ}
    (bx : x≤ D) (by' : y+n≤ D) (edge : x=0 ∨ x=D) : north f x y n=n := by
  apply affine_path _ x
  intro i hi
  have v:=pin x bx (y+i) (by omega) (by tauto)
  simpa [Nat.add_comm] using v

theorem row_transport {D : ℕ} {f : Coloring} (pin : rim D f) {y h : ℕ}
    (by' : y+h≤ D) (zero : circ f 0 y D h=0) : east f 0 y D=east f 0 (y+h) D := by
  simp only [circ,Nat.zero_add] at zero
  rw [north_rim pin (le_refl D) by' (Or.inr rfl),
      north_rim pin (Nat.zero_le D) by' (Or.inl rfl)] at zero
  omega

abbrev Cell (s : ℕ) := Fin s × Fin s

theorem full_run {f : Coloring} {y h D : ℕ} (pin : rim D f) (bound : y+h≤ D) :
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

theorem prefix_max (v : ℕ→Fin 3) {n D : ℕ} (hn : n≤ D) (full : path v 0 D=D) : path v 0 n=n := by
  have eq : D=n+(D-n) := by omega
  rw [eq,path_add,Nat.zero_add,Nat.cast_add] at full
  have upper:=path_bounds v 0 n
  have rest:=path_bounds v n (D-n)
  omega

noncomputable def mark (q : Prop) : ℤ := @ite ℤ q (Classical.propDecidable q) 1 0
@[simp] theorem mark_true (q : Prop) (h : q) : mark q=1 := ite_eq_left h
@[simp] theorem mark_false (q : Prop) (h : ¬q) : mark q=0 := ite_eq_right h
theorem mark_le (q : Prop) : 0≤ mark q ∧ mark q≤1 := by by_cases h : q <;> simp [h]
theorem mark_succ (a x : ℕ) : mark (a<x+1)-mark (a<x)=mark (x=a) := by
  rcases lt_trichotomy a x with h|h|h
  · simp [h,show a<x+1 by omega,show x≠a by omega]
  · subst x; simp
  · simp [show ¬a<x+1 by omega,show ¬a<x by omega,show x≠a by omega]

theorem interval_diff {a b y : ℕ} (h : a≤ b) :
    mark (a<y)-mark (b<y)=mark (a<y ∧ y≤ b) := by
  by_cases ha : a<y <;> by_cases hb : b<y <;> by_cases hc : y≤ b <;> simp_all <;> omega

theorem mark_mul (P Q : Prop) : mark P*mark Q=mark (P∧Q) := by
  by_cases h : P <;> by_cases h' : Q <;> simp [h,h']

structure Route where
  start : ℕ
  bend : ℕ
  stop : ℕ
  lo : ℕ
  hi : ℕ

noncomputable def Route.potential (r : Route) (x y : ℕ) : ℤ :=
  mark (r.start<x)*mark (r.hi<y) + mark (r.bend<x)*(mark (r.lo<y)-mark (r.hi<y)) -
    mark (r.stop<x)*mark (r.lo<y)
def Route.crossX (r : Route) (x y : ℕ) := x=r.bend ∧ r.lo<y ∧ y≤ r.hi
def Route.crossY (r : Route) (x y : ℕ) :=
  (y=r.hi ∧ r.start<x ∧ x≤ r.bend) ∨ (y=r.lo ∧ r.bend<x ∧ x≤ r.stop)

theorem Route.dx (r : Route) (x y : ℕ) (h : r.lo≤ r.hi) :
    r.potential (x+1) y-r.potential x y =
      mark (r.crossX x y)+mark (x=r.start)*mark (r.hi<y) -mark (x=r.stop)*mark (r.lo<y) := by
  simp only [Route.potential,Route.crossX,←mark_mul,←interval_diff h,←mark_succ]
  ring

theorem Route.dy (r : Route) (x y : ℕ) (a : r.start≤ r.bend) (b : r.bend≤ r.stop) :
    r.potential x (y+1)-r.potential x y=mark (r.crossY x y) := by
  have add (P Q : Prop) (ex : ¬(P∧Q)) : mark (P∨Q)=mark P+mark Q := by
    by_cases h : P <;> by_cases h' : Q <;> simp_all
  rw [Route.crossY,add _ _ (by rintro ⟨⟨_,_,l⟩,⟨_,u,_⟩⟩; omega)]
  simp only [Route.potential,←mark_mul,←interval_diff a,←interval_diff b,←mark_succ]
  ring

noncomputable def cutValue (start stop sy ey x y : ℕ) : ℤ :=
  mark (start<x)*mark (sy≤ y)-mark (stop<x)*mark (ey≤ y)
theorem cut_dx (start stop sy ey x y : ℕ) :
    cutValue start stop sy ey (x+1) y - cutValue start stop sy ey x y =
        mark (x=start)*mark (sy≤ y)-mark (x=stop)*mark (ey≤ y) := by
  simp only [cutValue,←mark_succ]
  ring

theorem cut_mixed (start stop sy ey x y w h : ℕ) :
    cutValue start stop sy ey (x+w) y - cutValue start stop sy ey x y -
    cutValue start stop sy ey (x+w) (y+h) + cutValue start stop sy ey x (y+h) =
    mark (x≤ stop ∧ stop<x+w)*mark (y<ey ∧ ey≤ y+h) -
    mark (x≤ start ∧ start<x+w)*mark (y<sy ∧ sy≤ y+h) := by
  have hor (a : ℕ) : mark (a<x+w)-mark (a<x)=mark (x≤ a ∧ a<x+w) := by
    by_cases left : x≤ a <;> by_cases right : a<x+w <;> by_cases lower : a<x <;> simp_all <;> omega
  have ver (a : ℕ) : mark (a≤ y+h)-mark (a≤ y)=mark (y<a ∧ a≤ y+h) := by
    by_cases low : y<a <;> by_cases high : a≤ y+h <;> by_cases lower : a≤ y <;> simp_all <;> omega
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
    (edges : ∀ i<w, step (v (x+i)) (v (x+i+1))=P (x+i+1)-P (x+i)) :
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

theorem block_index {a c p x : ℕ} (ax : a*p≤ x) (xa : x<a*p+p) (cx : c*p≤ x) (xc : x<c*p+p) :
    a=c := by
  rcases lt_trichotomy a c with h|h|h
  · have v:=Nat.mul_le_mul_right p (show a+1≤ c by omega)
    rw [Nat.succ_mul] at v; omega
  · exact h
  · have v:=Nat.mul_le_mul_right p (show c+1≤ a by omega)
    rw [Nat.succ_mul] at v; omega

theorem rem_interior {a p b x : ℕ} (low : a*p+b<x) (high : x<a*p+p) : b<x%p := by
  have eq : x=a*p+(x-a*p) := by omega
  have h : x-a*p<p := by omega
  conv_rhs => rw [eq,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt h]
  omega

theorem threshold_at_gap {a p b t y : ℕ} (lo : a*p+b≤ t) (hi : t<a*p+p) (gap : y%p≤ b) :
    (t<y) ↔ a*p+p≤ y := by
  constructor
  · intro above
    by_contra h
    have := rem_interior (a:=a) (p:=p) (b:=b) (x:=y) (by omega) (by omega)
    omega
  · omega

theorem vertical_gap {a j p b x : ℕ} (bp : b+1<p) (low : j*p+b<x) (high : x<j*p+p)
    (legal' : mesh p b x (a*p+b+1)) : False := by
  have remx:=rem_interior low high
  have remy : (a*p+b+1)%p=b+1 := by
    rw [Nat.add_assoc,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt bp]
  rcases legal' with h|h <;> omega

theorem normalize_ite {α : Sort u} {q : Prop} [d : Decidable q] (a b : α) :
    @ite α q d a b = @ite α q (Classical.propDecidable q) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable q)]

end PNP2515Geometry

namespace PNP2515Geometry.General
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

end PNP2515Geometry.General

namespace PNP2515Geometry.Several
open Finset General

theorem conservation {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (pin : rim (s*p+b) f) (bp : b<p) (hp : p=b+l) {w : Cell s→ℤ}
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
    (left : F 0=0) (pos : ∀ i≤ n, 0≤ F i) (down : ∀ i<n, taking (i+1) → taking i) :
    (∑ i ∈ range n, if taking i then F i-F (i+1) else 0)≤0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F i-F (i+1) else 0) ≤ G i-G (i+1) := by
    have p:=pos (i+1) (by omega)
    have d:=down i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub' G] at sum
  have start : G 0=0 := by simp [G,left]
  have finish : 0≤ G n := by by_cases h : taking n <;> simp [G,h,pos n (le_refl n)]
  omega

theorem suffix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (top : F n=0) (pos : ∀ i≤ n, 0≤ F i) (up : ∀ i<n, taking i → taking (i+1)) :
    (∑ i ∈ range n, if taking i then F (i+1)-F i else 0)≤0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F (i+1)-F i else 0) ≤ G (i+1)-G i := by
    have p:=pos (i+1) (by omega)
    have u:=up i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub G] at sum
  have finish : G n=0 := by simp [G,top]
  have start : 0≤ G 0 := by by_cases h : taking 0 <;> simp [G,h,pos 0 (by omega)]
  omega

def Before {s : ℕ} (a h : Cell s) := a.1≤ h.1 ∧ h.2≤ a.2

theorem ideals {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f) (pin : rim (s*p+b) f)
    (bp : b<p) (hp : p=b+l) {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q)
    (I : Finset (Cell s)) (closed : ∀ h∈I, ∀ a, Before a h → a∈I) : (∑ h∈I, w h)≤0 := by
  classical
  let D:=s*p+b
  let U:=fun i j : ℕ => (p:ℤ)-east f (i*p) (j*p) p
  let R:=fun i j : ℕ => (p:ℤ)-north f (i*p) (j*p) p
  have un (i j : ℕ) : 0≤ U i j := sub_nonneg.mpr (path_bounds _ _ _).2
  have rn (i j : ℕ) : 0≤ R i j := sub_nonneg.mpr (path_bounds _ _ _).2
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
    have monotone (t : ℕ) (lt : t<s) : yes (t+1) → yes t := by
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
    have monotone (t : ℕ) (lt : t<s) : yes t → yes (t+1) := by
      rintro (eq|⟨j,eq,inside⟩)
      · omega
      · by_cases last : t+1=s
        · exact Or.inl last
        · have smaller : t+1<s := by omega
          exact Or.inr ⟨⟨t+1,smaller⟩,rfl,closed _ inside _ ⟨le_refl _,by change j.val≤ t+1; omega⟩⟩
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
    w (src net j)<0 ∧ 0<w (dst j) := by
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
    r.start≤ r.bend ∧ r.bend≤ r.stop ∧ ybase p (src net u.1)+b≤ r.hi ∧ r.hi<ceilingY p (src net u.1) ∧
    ybase p (dst u.1)+b≤ r.lo ∧ r.lo<ceilingY p (dst u.1) ∧ r.lo≤ r.hi := by
  obtain ⟨x,y⟩:=strict_order net sep u.1
  have left:=Nat.mul_le_mul_right p (show (src net u.1).1.val+1≤(dst u.1).1.val from x)
  have up:=Nat.mul_le_mul_right p (show (dst u.1).2.val+1≤(src net u.1).2.val from y)
  rw [Nat.succ_mul] at left up
  change xbase p (src net u.1)+p≤ xbase p (dst u.1) at left
  change ybase p (dst u.1)+p≤ ybase p (src net u.1) at up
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
    (by change xbase p (terminal net r u)≤ x; omega) (by change x<xbase p (terminal net r u)+p; omega)
    (by change xbase p (terminal net t v)≤ x; omega) (by change x<xbase p (terminal net t v)+p; omega)
  have same:=separate_x sep (nonzero net r u) (nonzero net t v) index
  rw [same] at xu
  apply identify net u v r t (fun eq => by simpa [r,t] using eq) same
  exact Fin.ext (by omega)

theorem level {s l p b} {w : Cell s→ℤ} (net : Network w l) (hl : 2≤ l) (hp : p=b+l)
    (x y : ℕ) (allowed : mesh p b x (y+1)) (u : Threads w) (cross : (layout net p b u).crossY x y) :
    y=ybase p (terminal net (net.direction u) u)+b+(lane net (net.direction u) u).val := by
  have bp : b+1<p := by omega
  cases flag : net.direction u
  · rcases cross with ⟨hit,lo,hi⟩|c
    · simp [layout,flag,terminal,lane,beginX] at hit lo hi
      subst y
      have n:=(net.laneS u).isLt
      exact False.elim (vertical_gap (a:=(src net u.1).2.val) (j:=(src net u.1).1.val) bp lo
        (by change x<xbase p (src net u.1)+p; omega) allowed)
    · simpa [layout,flag,terminal,lane] using c.1
  · rcases cross with c|⟨hit,lo,hi⟩
    · simpa [layout,flag,terminal,lane] using c.1
    · simp [layout,flag,terminal,lane,finishX] at hit lo hi
      subst y
      exact False.elim (vertical_gap (a:=(dst u.1).2.val) (j:=(dst u.1).1.val) bp
        (by change xbase p (dst u.1)+b<x; omega) (by change x<xbase p (dst u.1)+p; omega) allowed)

theorem unique_v {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤ l) (hp : p=b+l)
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
    (by change ybase p (terminal net r u)≤ y; omega) (by change y<ybase p (terminal net r u)+p; omega)
    (by change ybase p (terminal net t v)≤ y; omega) (by change y<ybase p (terminal net t v)+p; omega)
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

theorem corrected {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤ l)
    (hp : p=b+l) {x y : ℕ} (at0 : mesh p b x y) (at1 : mesh p b (x+1) y) (u : Threads w) :
    let r:=layout net p b u
    r.potential (x+1) y-r.potential x y=mark (r.crossX x y) +
      (jump p b (src net u.1) (dst u.1) (x+1) y-jump p b (src net u.1) (dst u.1) x y) := by
  let r:=layout net p b u
  let a:=src net u.1
  let t:=dst u.1
  obtain ⟨_,_,shi,thi,slo,tlo,order⟩:=margins net sep hp u
  have hstart : mark (x=r.start)*mark (r.hi<y)=mark (x=beginX p b a)*mark (ceilingY p a≤ y) := by
    change mark (x=beginX p b a)*_=_
    by_cases eq : x=beginX p b a
    · subst x
      have away:=rem_interior (a:=a.1.val) (p:=p) (b:=b) (x:=beginX p b a+1)
        (by dsimp [beginX,xbase]; omega) (by dsimp [beginX,xbase]; omega)
      have gap : y%p≤ b := at1.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=a.2.val) (p:=p) (b:=b) (t:=r.hi) shi thi gap
      change (r.hi<y) ↔ ceilingY p a≤ y at cut
      rw [cut]
    · simp [eq]
  have hstop : mark (x=r.stop)*mark (r.lo<y)=mark (x=finishX p t)*mark (ceilingY p t≤ y) := by
    change mark (x=finishX p t)*_=_
    by_cases eq : x=finishX p t
    · subst x
      have away:=rem_interior (a:=t.1.val) (p:=p) (b:=b) (x:=finishX p t)
        (by dsimp [finishX,xbase]; omega) (by dsimp [finishX,xbase]; omega)
      have gap : y%p≤ b := at0.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=t.2.val) (p:=p) (b:=b) (t:=r.lo) slo tlo gap
      change (r.lo<y) ↔ ceilingY p t≤ y at cut
      rw [cut]
    · simp [eq]
  change r.potential (x+1) y-r.potential x y=_
  rw [Route.dx _ _ _ order,hstart,hstop,jump,jump,cut_dx]
  ring

theorem dx {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤ l) (hp : p=b+l)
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

theorem dy {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤ l) (hp : p=b+l)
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

theorem legal_net {s l p b D} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤ l) (hp : p=b+l) :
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
      have end' : (layout net p b u).stop<D := by
        have v:=dim_bound p b (dst u.1).1.isLt
        change xbase p (dst u.1)+p≤ D at v
        change xbase p (dst u.1)+p-1<D
        have pos:=(net.laneT u).isLt
        omega
      have lim:=margins net sep hp u
      have bend : (layout net p b u).bend<D := by omega
      have start : (layout net p b u).start<D := by omega
      simp [Route.potential,end',bend,start]
    exact ⟨0,by change height net p b D y=_; simp [height,vanish,D]⟩
  · exact ⟨0,by simp [height,Route.potential]⟩
  · have top (u : Threads w) : (layout net p b u).potential x D =
        mark (beginX p b (src net u.1)<x)-mark (finishX p (dst u.1)<x) := by
      have lim:=margins net sep hp u
      have by':=dim_bound p b (src net u.1).2.isLt
      change ceilingY p (src net u.1)≤ D at by'
      have h : (layout net p b u).hi<D := by omega
      have low : (layout net p b u).lo<D := by omega
      simp only [Route.potential,mark_true _ h,mark_true _ low,mul_one,sub_self,mul_zero,add_zero]
      rfl
    refine ⟨-2*∑ j : Jobs w, (mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x)),?_⟩
    change height net p b x D=_
    simp only [height,top,three (fun j : Jobs w => mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x))]
    ring

theorem corners {s l p b : ℕ} (a t z : Cell s) (hl : 2≤ l) (hp : p=b+l) :
    let x:=z.1.val*p+b
    let y:=z.2.val*p+b
    jump p b a t (x+l) y-jump p b a t x y-jump p b a t (x+l) (y+l)+jump p b a t x (y+l)=
      mark (z=t)-mark (z=a) := by
  let x:=z.1.val*p+b
  let y:=z.2.val*p+b
  have bump (r t : ℕ) : (r*p+b<t*p+p ∧ t*p+p≤ r*p+b+l) ↔ r=t := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=t*p+p-1) <;> omega
    · rintro rfl; omega
  have west (t : Cell s) : (x≤ beginX p b t ∧ beginX p b t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=beginX p b t)
      all_goals dsimp [x,beginX,xbase] at *; omega
    · intro eq; simp only [x,beginX,xbase,eq]; omega
  have east (t : Cell s) : (x≤ finishX p t ∧ finishX p t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=finishX p t)
      all_goals dsimp [x,finishX,xbase] at *; omega
    · intro eq; simp only [x,finishX,xbase,eq]; omega
  have row (t : Cell s) : (y<ceilingY p t ∧ ceilingY p t≤ y+l) ↔ z.2.val=t.2.val :=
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

theorem wound {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤ l)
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
  have low (i : ℕ) : (i*p+b)%p≤ b := by simp [Nat.add_mod,Nat.mod_eq_of_lt (show b<p by omega)]
  have high (i : ℕ) : (i*p+b+l)%p≤ b := by rw [Nat.add_assoc,←hp]; simp
  have horizont (x y n : ℕ) (line : y%p≤ b) :
      east (coloring net p b) x y n=topHeight net p b (x+n) y-topHeight net p b x y := by
    apply integral (P:=fun i => topHeight net p b i y)
    intro i hi; exact (dx net sep hl hp (Or.inr line) (Or.inr line)).2
  have vert (x y n : ℕ) (line : x%p≤ b) :
      north (coloring net p b) x y n=height net p b x (y+n)-height net p b x y := by
    apply integral (P:=fun j => height net p b x j)
    intro i hi; exact (dy net sep hl hp (Or.inl line)).2
  change circ (coloring net p b) x y l l=_
  rw [circ,horizont x y l (low _),vert (x+l) y l (high _),horizont x (y+l) l (high _),vert x y l (low _)]
  simp only [topHeight]
  linarith

theorem characterization {s l b : ℕ} (hl : 2≤ l) (w : Cell s→ℤ) (sep : Separate w) :
    possible b l w ↔ (∑ h,w h)=0 ∧ (∀ h,3*(w h).natAbs≤2*l) ∧
      ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h)≤0 := by
  let p:=b+l
  have bp : b<p := by dsimp [p]; omega
  constructor
  · rintro ⟨f,law,pin,wind⟩
    exact ⟨conservation law pin bp rfl wind,individual wind,ideals law pin bp rfl wind⟩
  · rintro ⟨total,cap,cuts⟩
    obtain ⟨net⟩:=network_exists w total cap cuts
    exact ⟨coloring net p b,legal_net net sep hl rfl,rim_net net sep rfl,wound net sep hl rfl⟩

end PNP2515Geometry.Several

namespace PNP2515Geometry.Queries
open PNP2515Geometry PNP2515Geometry.General PNP2515Geometry.Several Finset
open scoped Classical

def placed {s} {ι : Type*} [Fintype ι] (p : ι→Cell s) (z : ι→ℤ) (h : Cell s) :=
  ∑ i, if p i=h then z i else 0

theorem before_refl {s} (a : Cell s) : Before a a := ⟨le_refl _,le_refl _⟩
theorem before_trans {s} {a b c : Cell s} (h : Before a b) (g : Before b c) : Before a c :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

theorem at_site {s} {ι : Type*} [Fintype ι] {p : ι→Cell s} (pi : Function.Injective p) (z : ι→ℤ) (i : ι) :
    placed p z (p i)=z i := by simp [placed,pi.eq_iff]

theorem outside_site {s} {ι : Type*} [Fintype ι] (p : ι→Cell s) (z : ι→ℤ) {v : Cell s} (h : ∀ i, p i≠v) :
    placed p z v=0 := by simp [placed,h]

theorem sum_placed {s} {ι : Type*} [Fintype ι] (p : ι→Cell s) (z : ι→ℤ) (I : Finset (Cell s)) :
    (∑ h∈I,placed p z h) = ∑ i : ι, if p i∈I then z i else 0 := by
  classical
  rw [show (∑ h∈I,placed p z h)=∑ h∈I, ∑ i : ι, if p i=h then z i else 0 by rfl,sum_comm]
  apply sum_congr rfl
  intro i _
  simp

def cutCondition {s} {ι : Type*} [Fintype ι] (p : ι→Cell s) (z : ι→ℤ) :=
  ∀ U : Finset (ι), (∀ j∈U, ∀ i, Before (p i) (p j) → i∈U) → (∑ i∈U,z i) ≤ 0

theorem site_characterization {s b l} {ι : Type*} [Fintype ι] (hl : 2 ≤ l) (p : ι→Cell s)
    (xi : Function.Injective (fun i => (p i).1)) (yi : Function.Injective (fun i => (p i).2)) (z : ι→ℤ) :
    possible b l (placed p z) ↔ (∑ i,z i)=0 ∧ (∀ i,3*(z i).natAbs ≤ 2*l) ∧ cutCondition p z := by
  classical
  have pi : Function.Injective p := fun _ _ h => xi (congrArg Prod.fst h)
  have support (h : Cell s) (hn : placed p z h≠0) : ∃ i, p i=h := by
    by_contra! no
    exact hn (outside_site p z no)
  have sep : Separate (placed p z) := by
    intro a v ha hv dif
    obtain ⟨i,rfl⟩:=support a ha
    obtain ⟨j,rfl⟩:=support v hv
    exact ⟨fun e => dif (congrArg p (xi e)),fun e => dif (congrArg p (yi e))⟩
  rw [characterization hl _ sep,sum_placed]
  simp only [mem_univ,ite_true]
  constructor
  · rintro ⟨total,cap,cuts⟩
    refine ⟨total,fun i => by simpa only [at_site pi] using cap (p i),?_⟩
    intro U closed
    let I:=univ.filter (fun a : Cell s => ∃ j∈U, Before a (p j))
    have mem (a : Cell s) : a∈I ↔ ∃ j∈U, Before a (p j) := by simp [I]
    have atI (i : ι) : p i∈I ↔ i∈U := by
      constructor
      · intro h
        obtain ⟨j,hj,ij⟩:=(mem _).mp h
        exact closed j hj i ij
      · exact fun h => (mem _).mpr ⟨i,h,before_refl _⟩
    have down : ∀ v∈I, ∀ a, Before a v → a∈I := by
      intro v hv a av
      obtain ⟨j,hj,vj⟩:=(mem _).mp hv
      exact (mem _).mpr ⟨j,hj,before_trans av vj⟩
    have le:=cuts I down
    rw [sum_placed] at le
    simpa only [atI,←sum_filter,filter_mem_eq_inter,univ_inter] using le
  · rintro ⟨total,cap,cuts⟩
    refine ⟨total,?_,?_⟩
    · intro a
      by_cases h : ∃i,p i=a
      · obtain ⟨i,rfl⟩:=h
        simpa only [at_site pi] using cap i
      · push Not at h
        simp [outside_site p z h]
    · intro I closed
      let U:=univ.filter (fun i => p i∈I)
      have mem (i : ι) : i∈U ↔ p i∈I := by simp [U]
      have down : ∀ j∈U, ∀ i, Before (p i) (p j) → i∈U :=
        fun j hj i ij => (mem i).mpr (closed _ ((mem j).mp hj) _ ij)
      have le:=cuts U down
      rw [sum_placed,←sum_filter]
      exact le

end PNP2515Geometry.Queries

namespace PNP2515

abbrev Tag (m n : ℕ) := Fin m ⊕ Fin n
abbrev Pt (m n : ℕ) := Fin (m+n) × Fin (m+n)

def Good {m n : ℕ} (a : Fin m → Pt m n) (c : Fin n → Pt m n) :=
    Function.Injective (fun t : Tag m n => ((Sum.elim a c) t).1) ∧
    Function.Injective (fun t : Tag m n => ((Sum.elim a c) t).2) ∧
    StrictMono (fun i => (a i).1) ∧ StrictMono (fun i => (a i).2) ∧
    StrictMono (fun j => (c j).1) ∧ StrictMono (fun j => (c j).2)

abbrev Place (m n : ℕ) := {q : (Fin m → Pt m n) × (Fin n → Pt m n) // Good q.1 q.2}
abbrev xy {m n} (g : Place m n) : Tag m n → Pt m n := Sum.elim g.val.1 g.val.2

def Forward {m n} (g : Place m n) (e : Fin m × Fin n) :=
    (g.val.1 e.1).1 < (g.val.2 e.2).1 ∧ (g.val.2 e.2).2 < (g.val.1 e.1).2

def Reverse {m n} (g : Place m n) (e : Fin m × Fin n) :=
    (g.val.2 e.2).1 < (g.val.1 e.1).1 ∧ (g.val.1 e.1).2 < (g.val.2 e.2).2

def Present {m n} (g : Place m n) (e : Fin m × Fin n) := Forward g e ∨ Reverse g e

def before {m n} (g : Place m n) (u v : Tag m n) :=
    (xy g u).1 ≤ (xy g v).1 ∧ (xy g v).2 ≤ (xy g u).2

abbrev Edge {m n} (g : Place m n) := {e : Fin m × Fin n // Present g e}
def Adj {m n} {g : Place m n} (e f : Edge g) := e.val.1=f.val.1 ∨ e.val.2=f.val.2
abbrev Comp {m n} (g : Place m n) := Quot (@Adj m n g)
abbrev edgeComp {m n} {g : Place m n} (e : Edge g) : Comp g := Quot.mk Adj e
abbrev Config {m n} (g : Place m n) := {h : Place m n // ∀ e, Present h e ↔ Present g e}

theorem forward_reverse_false {m n} {g : Place m n} {e : Fin m × Fin n}
    (a : Forward g e) (b : Reverse g e) : False := lt_asymm a.1 b.1

theorem adjacent_no_opposite {m n} {g : Place m n} {e f : Fin m × Fin n}
    (adj : e.1=f.1 ∨ e.2=f.2) (a : Forward g e) (b : Reverse g f) : False := by
  obtain ⟨i,j⟩ := e
  obtain ⟨k,t⟩ := f
  change i=k ∨ j=t at adj
  rcases adj with rfl | rfl
  · have x := b.1.trans a.1
    have jt : t<j := (g.property.2.2.2.2.1.lt_iff_lt).mp x
    have y := g.property.2.2.2.2.2 jt
    exact lt_asymm y (a.2.trans b.2)
  · have x := a.1.trans b.1
    have ik : i<k := (g.property.2.2.1.lt_iff_lt).mp x
    have y := g.property.2.2.2.1 ik
    exact lt_asymm y (b.2.trans a.2)

theorem adjacent_forward {m n} {g : Place m n} (h : Config g) (e f : Edge g)
    (adj : Adj e f) : Forward h.val e.val ↔ Forward h.val f.val := by
  have pe := (h.property e.val).mpr e.property
  have pf := (h.property f.val).mpr f.property
  constructor
  · intro fe
    exact pf.elim id (fun rf => (adjacent_no_opposite adj fe rf).elim)
  · intro ff
    have revAdj := (show f.val.1=e.val.1 ∨ f.val.2=e.val.2 from
      adj.elim (fun z => Or.inl z.symm) (fun z => Or.inr z.symm))
    exact pe.elim id (fun re => (adjacent_no_opposite revAdj ff re).elim)

noncomputable def orientation {m n} (g : Place m n) (h : Config g) : Comp g → Bool := by
  classical
  exact Quot.lift (fun e : Edge g => decide (Forward h.val e.val)) fun e f ad =>
    by
      have eq := adjacent_forward h e f ad
      by_cases he : Forward h.val e.val
      · simp [he, eq.mp he]
      · simp [he, mt eq.mpr he]

theorem orientation_edge {m n} (g : Place m n) (h : Config g) (e : Edge g) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    orientation g h (edgeComp e) = decide (Forward h.val e.val) := by
  rfl

def Incident {m n} {g : Place m n} (u : Tag m n) (e : Edge g) :=
    u=Sum.inl e.val.1 ∨ u=Sum.inr e.val.2

theorem incident_adj {m n} {g : Place m n} {u : Tag m n} {e f : Edge g}
    (he : Incident u e) (hf : Incident u f) : Adj e f := by
  rcases he with h | h <;> rcases hf with h' | h' <;> rw [h] at h'
  · exact Or.inl (Sum.inl.inj h')
  · cases h'
  · cases h'
  · exact Or.inr (Sum.inr.inj h')

noncomputable def vertexComp {m n} (g : Place m n) (u : Tag m n) : Option (Comp g) := by
  classical
  exact if h : ∃ e : Edge g, Incident u e then some (edgeComp (Classical.choose h)) else none

theorem vertexComp_incident {m n} {g : Place m n} {u : Tag m n} {e : Edge g}
    (he : Incident u e) : vertexComp g u = some (edgeComp e) := by
  classical
  unfold vertexComp
  rw [dite_eq_left ⟨e,he⟩]
  apply congrArg some
  exact Quot.sound (incident_adj (Classical.choose_spec _) he)

theorem leftComp {m n} {g : Place m n} (e : Edge g) :
    vertexComp g (Sum.inl e.val.1) = some (edgeComp e) := vertexComp_incident (Or.inl rfl)

theorem rightComp {m n} {g : Place m n} (e : Edge g) :
    vertexComp g (Sum.inr e.val.2) = some (edgeComp e) := vertexComp_incident (Or.inr rfl)

theorem vertexComp_none {m n} {g : Place m n} {u : Tag m n} :
    vertexComp g u = none ↔ ¬ ∃ e : Edge g, Incident u e := by
  classical
  unfold vertexComp
  by_cases h : ∃ e : Edge g, Incident u e <;> simp [h]

def Inverted {α : Type*} {s} (x y : α → Fin s) (u v : α) :=
    (x u<x v ∧ y v<y u) ∨ (x v<x u ∧ y u<y v)

theorem no_mono_inversion {α : Type*} [LinearOrder α] {s} {x y : α → Fin s}
    (mx : StrictMono x) (my : StrictMono y) (u v : α) : ¬ Inverted x y u v := by
  rintro (h|h)
  · exact lt_asymm (my (mx.lt_iff_lt.mp h.1)) h.2
  · exact lt_asymm (my (mx.lt_iff_lt.mp h.1)) h.2

theorem inversion_has_edge {m n} {g : Place m n} (h : Config g) {u v : Tag m n}
    (inv : Inverted (fun t => (xy h.val t).1) (fun t => (xy h.val t).2) u v) :
    ∃ e : Edge g, Incident u e ∧ Incident v e := by
  cases u with
  | inl i =>
    cases v with
    | inl j => exact (no_mono_inversion h.val.property.2.2.1 h.val.property.2.2.2.1 i j inv).elim
    | inr j =>
      exact ⟨⟨(i,j), (h.property (i,j)).mp inv⟩, Or.inl rfl, Or.inr rfl⟩
  | inr i =>
    cases v with
    | inl j =>
      exact ⟨⟨(j,i), (h.property (j,i)).mp inv.symm⟩, Or.inr rfl, Or.inl rfl⟩
    | inr j => exact (no_mono_inversion h.val.property.2.2.2.2.1 h.val.property.2.2.2.2.2 i j inv).elim

theorem inversion_comp {m n} {g : Place m n} (h : Config g) {u v : Tag m n}
    (inv : Inverted (fun t => (xy h.val t).1) (fun t => (xy h.val t).2) u v) :
    vertexComp g u = vertexComp g v := by
  obtain ⟨e,hu,hv⟩ := inversion_has_edge h inv
  rw [vertexComp_incident hu, vertexComp_incident hv]

theorem before_strict {m n} {g : Place m n} {u v : Tag m n} (ne : u≠v) :
    before g u v ↔ (xy g u).1 < (xy g v).1 ∧ (xy g v).2 < (xy g u).2 := by
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨lt_of_le_of_ne hx (fun eq => ne (g.property.1 eq)),
      lt_of_le_of_ne hy (fun eq => ne (g.property.2.1 eq.symm))⟩
  · rintro ⟨hx,hy⟩
    exact ⟨hx.le,hy.le⟩

theorem before_comp {m n} {g : Place m n} (h : Config g) {u v : Tag m n}
    (r : before h.val u v) : vertexComp g u = vertexComp g v := by
  by_cases ne : u≠v
  · exact inversion_comp h (Or.inl ((before_strict ne).mp r))
  · exact congrArg _ (not_ne_iff.mp ne)

theorem concordant {α : Type*} {s} {x y : α → Fin s} {f : α → Bool}
    (xi : Function.Injective x) (yi : Function.Injective y)
    (stable : ∀ {u v}, Inverted x y u v → f u=f v) :
    ∀ u v, f u≠f v → (x u<x v ↔ y u<y v) := by
  intro u v flags
  have uv : u≠v := fun e => flags (congrArg f e)
  constructor
  · intro xx
    rcases lt_or_gt_of_ne (fun q => uv (yi q)) with yy | yy
    · exact yy
    · exact (flags (stable (Or.inl ⟨xx,yy⟩))).elim
  · intro yy
    rcases lt_or_gt_of_ne (fun q => uv (xi q)) with xx | xx
    · exact xx
    · exact (flags (stable (Or.inr ⟨xx,yy⟩))).elim

theorem cross_axis {α : Type*} {s} {x y : α → Fin s} {f : α → Bool}
    (xe : α ≃ Fin s) (hex : ∀ u, xe u=x u) (yi : Function.Injective y)
    (agree : ∀ u v, f u≠f v → (x u<x v ↔ y u<y v))
    {u v : α} (flags : f u≠f v) (lt : x u<x v) : (x u).val<(y v).val := by
  classical
  have near (w : α) (le : x w ≤ x u) : y w<y v := by
    by_cases eq : f w=f u
    · exact (agree w v (eq ▸ flags)).mp (le.trans_lt lt)
    · have lt' : x w<x u := lt_of_le_of_ne le (fun h => eq (congrArg f (xe.injective (by rwa [hex,hex]))))
      exact ((agree w u eq).mp lt').trans ((agree u v flags).mp lt)
  let emb : Fin ((x u).val+1) → Fin ((y v).val) := fun i =>
    let j : Fin s := ⟨i.val, i.isLt.trans_le (x u).isLt⟩
    let w := xe.symm j
    have hval : (x w).val=i.val := by rw [←hex, Equiv.apply_symm_apply]
    ⟨(y w).val, near w (show (x w).val≤(x u).val by rw [hval]; omega)⟩
  have ei : Function.Injective emb := by
    intro i j hij
    apply Fin.ext
    have hh := congrArg Fin.val hij
    change (y (xe.symm _)).val=(y (xe.symm _)).val at hh
    exact congrArg (fun p : Fin s => p.val) (xe.symm.injective (yi (Fin.ext hh)))
  have bc := Fintype.card_le_of_injective emb ei
  simpa using bc

def switch {m n} (g : Place m n) (f : Tag m n → Bool) (u : Tag m n) : Pt m n :=
    if f u then (xy g u).swap else xy g u

theorem switched_order {m n} (g : Place m n) (f : Tag m n → Bool)
    (stable : ∀ {u v}, Inverted (fun t => (xy g t).1) (fun t => (xy g t).2) u v → f u=f v)
    {u v : Tag m n} (hx : (xy g u).1 < (xy g v).1) (hy : (xy g u).2 < (xy g v).2) :
    (switch g f u).1 < (switch g f v).1 ∧ (switch g f u).2 < (switch g f v).2 := by
  have a := concordant g.property.1 g.property.2.1 stable
  let x : Tag m n → Fin (m+n) := fun t => (xy g t).1
  let y : Tag m n → Fin (m+n) := fun t => (xy g t).2
  have bs (q : Tag m n → Fin (m+n)) (qi : Function.Injective q) : Function.Bijective q :=
    (Fintype.bijective_iff_injective_and_card q).2 ⟨qi, by simp⟩
  let ex := Equiv.ofBijective x (bs x g.property.1)
  let ey := Equiv.ofBijective y (bs y g.property.2.1)
  by_cases eq : f u=f v
  · cases hv : f v <;> simp [switch,hv,eq.trans hv,hx,hy]
  · have l : (xy g u).1 < (xy g v).2 := cross_axis ex (fun _ => rfl) g.property.2.1 a eq hx
    have r : (xy g u).2 < (xy g v).1 := cross_axis ey (fun _ => rfl) g.property.1
      (fun i j h => (a i j h).symm) eq hy
    cases hu : f u <;> cases hv : f v <;> simp [hu,hv] at eq
    · simpa [switch,hu,hv] using And.intro l r
    · simpa [switch,hu,hv] using And.intro r l

noncomputable def flipped {m n} (g : Place m n) (f : Tag m n → Bool)
    (stable : ∀ {u v}, Inverted (fun t => (xy g t).1) (fun t => (xy g t).2) u v → f u=f v) :
    Place m n := by
  let q : (Fin m → Pt m n) × (Fin n → Pt m n) :=
    (fun i => switch g f (Sum.inl i), fun j => switch g f (Sum.inr j))
  have rew (u : Tag m n) : Sum.elim q.1 q.2 u = switch g f u := by cases u <;> rfl
  have agree := concordant g.property.1 g.property.2.1 stable
  have inj (d : Pt m n → Fin (m+n)) (hi : Function.Injective (d ∘ xy g))
      (hj : Function.Injective (d ∘ Prod.swap ∘ xy g))
      (mono : ∀ {u v : Pt m n}, u.1<v.1 → u.2<v.2 → d u<d v) :
      Function.Injective (d ∘ switch g f) := by
    intro u v eq
    by_contra ne
    have nfx : (xy g u).1 ≠ (xy g v).1 := fun e => ne (g.property.1 e)
    by_cases e : f u=f v
    · cases h : f v
      · exact ne (hi (by simpa only [Function.comp_apply, switch, e.trans h, h,
          Bool.false_eq_true, ite_false] using eq))
      · exact ne (hj (by simpa only [Function.comp_apply, switch, e.trans h, h, ite_true] using eq))
    · rcases lt_or_gt_of_ne nfx with lt | lt
      · obtain ⟨a,b⟩ := switched_order g f stable lt ((agree u v e).mp lt)
        exact (mono a b).ne eq
      · obtain ⟨a,b⟩ := switched_order g f stable lt ((agree v u (Ne.symm e)).mp lt)
        exact (mono a b).ne eq.symm
  refine ⟨q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v eq
    apply inj Prod.fst g.property.1 g.property.2.1 (fun a _ => a)
    simpa only [Function.comp_apply,rew] using eq
  · intro u v eq
    apply inj Prod.snd g.property.2.1 g.property.1 (fun _ a => a)
    simpa only [Function.comp_apply,rew] using eq
  · intro i j lt
    exact (switched_order g f stable (u:=Sum.inl i) (v:=Sum.inl j) (g.property.2.2.1 lt) (g.property.2.2.2.1 lt)).1
  · intro i j lt
    exact (switched_order g f stable (u:=Sum.inl i) (v:=Sum.inl j) (g.property.2.2.1 lt) (g.property.2.2.2.1 lt)).2
  · intro i j lt
    exact (switched_order g f stable (u:=Sum.inr i) (v:=Sum.inr j) (g.property.2.2.2.2.1 lt) (g.property.2.2.2.2.2 lt)).1
  · intro i j lt
    exact (switched_order g f stable (u:=Sum.inr i) (v:=Sum.inr j) (g.property.2.2.2.2.1 lt) (g.property.2.2.2.2.2 lt)).2

theorem flipped_xy {m n} (g : Place m n) (f : Tag m n → Bool) (stable) (u : Tag m n) :
    xy (flipped g f stable) u = switch g f u := by cases u <;> rfl

theorem flipped_directions {m n} (g : Place m n) (f : Tag m n → Bool) (stable)
    (e : Fin m × Fin n) :
    (Forward (flipped g f stable) e ↔ if f (Sum.inl e.1) then Reverse g e else Forward g e) ∧
    (Reverse (flipped g f stable) e ↔ if f (Sum.inl e.1) then Forward g e else Reverse g e) := by
  let u : Tag m n := Sum.inl e.1
  let v : Tag m n := Sum.inr e.2
  let h := flipped g f stable
  have L : h.val.1 e.1 = switch g f u := rfl
  have R : h.val.2 e.2 = switch g f v := rfl
  change (Forward h e ↔ if f u then Reverse g e else Forward g e) ∧
    (Reverse h e ↔ if f u then Forward g e else Reverse g e)
  by_cases eq : f u=f v
  · cases hu : f u
    · have hv := eq.symm.trans hu
      simp only [Forward, Reverse, L, R, switch, hu, hv, Bool.false_eq_true, ite_false]
      exact ⟨Iff.rfl,Iff.rfl⟩
    · have hv := eq.symm.trans hu
      simp only [Forward, Reverse, L, R, switch, hu, hv, ite_true, Prod.fst_swap, Prod.snd_swap]
      exact ⟨and_comm, and_comm⟩
  · have agree := concordant g.property.1 g.property.2.1 stable
    have different : u≠v := fun e => eq (congrArg f e)
    have ne : (xy g u).1 ≠ (xy g v).1 := fun e => different (g.property.1 e)
    have impossible {a b : Pt m n} (hx : a.1<b.1) (hy : a.2<b.2) :
        ¬ (a.1<b.1 ∧ b.2<a.2) ∧ ¬ (b.1<a.1 ∧ a.2<b.2) :=
      ⟨fun p => lt_asymm hy p.2, fun p => lt_asymm hx p.1⟩
    have both : (¬ Forward g e ∧ ¬ Reverse g e) ∧ (¬ Forward h e ∧ ¬ Reverse h e) := by
      rcases lt_or_gt_of_ne ne with uv|vu
      · have yy := (agree u v eq).mp uv
        obtain ⟨a,b⟩ := switched_order g f stable uv yy
        exact ⟨impossible uv yy, by simpa only [Forward,Reverse,L,R] using impossible a b⟩
      · have yy := (agree v u (Ne.symm eq)).mp vu
        obtain ⟨a,b⟩ := switched_order g f stable vu yy
        refine ⟨(impossible vu yy).symm, ?_⟩
        simpa only [Forward,Reverse,L,R] using (impossible a b).symm
    cases f u <;> simp [both.1.1,both.1.2,both.2.1,both.2.2]

noncomputable def base {m n} (g : Place m n) : Config g := ⟨g,fun _ => Iff.rfl⟩

theorem forward_eq_orientation {m n} {g : Place m n} (h : Config g) (e : Edge g) :
    Forward h.val e.val ↔ orientation g h (edgeComp e) = true := by
  classical
  rw [orientation_edge]
  simp

theorem reverse_eq_orientation {m n} {g : Place m n} (h : Config g) (e : Edge g) :
    Reverse h.val e.val ↔ orientation g h (edgeComp e) = false := by
  classical
  rw [orientation_edge]
  simp only [decide_eq_false_iff_not]
  exact ⟨fun r f => forward_reverse_false f r,
    fun f => ((h.property e.val).mpr e.property).elim (fun ff => (f ff).elim) id⟩

theorem orientation_surjective {m n} (g : Place m n) : Function.Surjective (orientation g) := by
  classical
  intro z
  let f : Tag m n → Bool := fun t =>
    (vertexComp g t).elim false (fun k => z k != orientation g (base g) k)
  have stable {u v} (inv : Inverted (fun t => (xy g t).1) (fun t => (xy g t).2) u v) :
      f u=f v := by
    unfold f
    rw [inversion_comp (base g) inv]
  let h := flipped g f stable
  have hd (e : Fin m × Fin n) := flipped_directions g f stable e
  have same (e : Fin m × Fin n) : Present h e ↔ Present g e := by
    obtain ⟨F,R⟩ := hd e
    change Forward h e ∨ Reverse h e ↔ Forward g e ∨ Reverse g e
    rw [F,R]
    cases f (Sum.inl e.1) <;> simp [or_comm]
  let h' : Config g := ⟨h,same⟩
  refine ⟨h',funext (fun k => Quot.inductionOn k ?_)⟩
  intro e
  change orientation g h' (edgeComp e) = z (edgeComp e)
  have bit : f (Sum.inl e.val.1) = (z (edgeComp e) != orientation g (base g) (edgeComp e)) := by
    simp only [f,leftComp,Option.elim_some]
  obtain ⟨go,back⟩ := hd e.val
  rcases bz : z (edgeComp e) with _|_
  · apply (reverse_eq_orientation h' e).mp
    change Reverse h e.val
    rw [back,bit,bz]
    rcases bo : orientation g (base g) (edgeComp e) with _|_
    · simpa [base] using (reverse_eq_orientation (base g) e).mpr bo
    · simpa [base] using (forward_eq_orientation (base g) e).mpr bo
  · apply (forward_eq_orientation h' e).mp
    change Forward h e.val
    rw [go,bit,bz]
    rcases bo : orientation g (base g) (edgeComp e) with _|_
    · simpa [base] using (reverse_eq_orientation (base g) e).mpr bo
    · simpa [base] using (forward_eq_orientation (base g) e).mpr bo

theorem before_refl {m n} (g : Place m n) (t : Tag m n) : before g t t :=
  ⟨le_rfl,le_rfl⟩

theorem before_trans {m n} (g : Place m n) {u v w : Tag m n}
    (uv : before g u v) (vw : before g v w) : before g u w :=
  ⟨uv.1.trans vw.1,vw.2.trans uv.2⟩

theorem left_right_before {m n} (g : Place m n) (i : Fin m) (j : Fin n) :
    before g (Sum.inl i) (Sum.inr j) ↔ Forward g (i,j) :=
  before_strict Sum.inl_ne_inr

theorem right_left_before {m n} (g : Place m n) (i : Fin m) (j : Fin n) :
    before g (Sum.inr j) (Sum.inl i) ↔ Reverse g (i,j) :=
  before_strict Sum.inr_ne_inl

theorem before_of_orientation {m n} {g : Place m n} (h h' : Config g) {u v : Tag m n}
    (signs : ∀ c, vertexComp g u = some c → orientation g h c = orientation g h' c)
    (r : before h.val u v) : before h'.val u v := by
  by_cases hEq : u=v
  · subst v
    exact before_refl h'.val u
  have strict := (before_strict hEq).mp r
  obtain ⟨e,hu,hv⟩ := inversion_has_edge h (Or.inl strict)
  have eq := signs _ (vertexComp_incident hu)
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact (hEq (hu.trans hv.symm)).elim
  · rw [hu,hv] at r ⊢
    apply (left_right_before h'.val _ _).mpr
    apply (forward_eq_orientation h' e).mpr
    rw [←eq]
    exact (forward_eq_orientation h e).mp ((left_right_before h.val _ _).mp r)
  · rw [hu,hv] at r ⊢
    apply (right_left_before h'.val _ _).mpr
    apply (reverse_eq_orientation h' e).mpr
    rw [←eq]
    exact (reverse_eq_orientation h e).mp ((right_left_before h.val _ _).mp r)
  · exact (hEq (hu.trans hv.symm)).elim

end PNP2515

namespace PNP2515Components

open scoped BigOperators

variable {V K : Type*} [Fintype V]

noncomputable def block (comp : V → K) (c : K) : Finset V :=
  by classical exact Finset.univ.filter (fun x => comp x = c)

@[simp] theorem mem_block (comp : V → K) (c : K) (x : V) :
    x ∈ block comp c ↔ comp x = c := by
  classical
  simp [block]

def Down (r : V → V → Prop) (U : Finset V) : Prop :=
  ∀ y ∈ U, ∀ x, r x y → x ∈ U

def DownWithin (r : V → V → Prop) (B U : Finset V) : Prop :=
  ∀ y ∈ U, ∀ x ∈ B, r x y → x ∈ U

def Feasible (r : V → V → Prop) (cap : ℤ → Prop) (w : V → ℤ) : Prop :=
  (∑ x, w x) = 0 ∧ (∀ x, cap (w x)) ∧
    ∀ U, Down r U → (∑ x ∈ U, w x) ≤ 0

def Local (r : V → V → Prop) (comp : V → K) (cap : ℤ → Prop) (c : K)
    (w : V → ℤ) : Prop :=
  (∑ x ∈ block comp c, w x) = 0 ∧ (∀ x ∈ block comp c, cap (w x)) ∧
    ∀ U ⊆ block comp c, DownWithin r (block comp c) U → (∑ x ∈ U, w x) ≤ 0

theorem feasible_factors {r : V → V → Prop} {comp : V → K} {cap : ℤ → Prop}
    {w : V → ℤ} (within : ∀ x y, r x y → comp x = comp y) :
    Feasible r cap w ↔ ∀ c, Local r comp cap c w := by
  classical
  constructor
  · rintro ⟨htotal, hcap, hcut⟩ c
    let B := block comp c
    have hB : Down r B := by
      intro y hy x hxy
      exact (mem_block comp c x).mpr ((within x y hxy).trans ((mem_block comp c y).mp hy))
    have hBc : Down r (Finset.univ \ B) := by
      intro y hy x hxy
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx => ?_⟩
      exact (Finset.mem_sdiff.mp hy).2 ((mem_block comp c y).mpr
        ((within x y hxy).symm.trans ((mem_block comp c x).mp hx)))
    have hs := Finset.sum_sdiff (Finset.subset_univ B) (f := w)
    have h₁ := hcut B hB
    have h₂ := hcut (Finset.univ \ B) hBc
    refine ⟨?_, fun x _ => hcap x, ?_⟩
    · change (∑ x ∈ B, w x) = 0
      omega
    · intro U hU hdown
      apply hcut U
      intro y hy x hxy
      exact hdown y hy x (hB y (hU hy) x hxy) hxy
  · intro hl
    have decomp (U : Finset V) :
        (∑ x ∈ U, w x) = ∑ c ∈ U.image comp, ∑ x ∈ U.filter (fun x => comp x = c), w x := by
      exact (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem comp hx) w).symm
    refine ⟨?_, fun x => (hl (comp x)).2.1 _ ((mem_block comp (comp x) x).mpr rfl), ?_⟩
    · rw [decomp Finset.univ]
      apply Finset.sum_eq_zero
      intro c _
      exact (hl c).1
    · intro U hU
      rw [decomp U]
      apply Finset.sum_nonpos
      intro c _
      apply (hl c).2.2
      · intro x hx
        exact (mem_block comp c x).mpr (Finset.mem_filter.mp hx).2
      · intro y hy x hx hxy
        exact Finset.mem_filter.mpr ⟨hU y (Finset.mem_filter.mp hy).1 x hxy,
          (mem_block comp c x).mp hx⟩

theorem local_congr {r s : V → V → Prop} {comp : V → K} {cap : ℤ → Prop}
    {c : K} {w w' : V → ℤ}
    (hr : ∀ x ∈ block comp c, ∀ y ∈ block comp c, r x y ↔ s x y)
    (hw : ∀ x ∈ block comp c, w x = w' x) :
    Local r comp cap c w ↔ Local s comp cap c w' := by
  have forward {p q : V → V → Prop} {u v : V → ℤ}
      (hp : ∀ x ∈ block comp c, ∀ y ∈ block comp c, p x y → q x y)
      (hu : ∀ x ∈ block comp c, u x = v x)
      (h : Local p comp cap c u) : Local q comp cap c v := by
    obtain ⟨ht, hc, hd⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.sum_congr rfl hu]
      exact ht
    · intro x hx
      rw [← hu x hx]
      exact hc x hx
    · intro U hU hdown
      have heq : (∑ x ∈ U, u x) = ∑ x ∈ U, v x :=
        Finset.sum_congr rfl (fun x hx => hu x (hU hx))
      rw [← heq]
      exact hd U hU (fun y hy x hx hxy => hdown y hy x hx (hp x hx y (hU hy) hxy))
  exact ⟨forward (fun x hx y hy => (hr x hx y hy).mp) hw,
    forward (fun x hx y hy => (hr x hx y hy).mpr) (fun x hx => (hw x hx).symm)⟩

def MenuFits (r : V → V → Prop) (cap : ℤ → Prop) (menu : V → Set ℤ) : Prop :=
  ∃ w, Feasible r cap w ∧ ∀ x, w x ∈ menu x

def LocalMenu (r : V → V → Prop) (comp : V → K) (cap : ℤ → Prop) (c : K)
    (menu : V → Set ℤ) : Prop :=
  ∃ w, Local r comp cap c w ∧ ∀ x ∈ block comp c, w x ∈ menu x

theorem menu_factors {r : V → V → Prop} {comp : V → K} {cap : ℤ → Prop}
    {menu : V → Set ℤ} (within : ∀ x y, r x y → comp x = comp y) :
    MenuFits r cap menu ↔ ∀ c, LocalMenu r comp cap c menu := by
  constructor
  · rintro ⟨w, hw, hm⟩ c
    exact ⟨w, (feasible_factors within).mp hw c, fun x _ => hm x⟩
  · intro h
    classical
    let w : K → V → ℤ := fun c => Classical.choose (h c)
    have hw (c : K) := Classical.choose_spec (h c)
    refine ⟨fun x => w (comp x) x, (feasible_factors within).mpr ?_,
      fun x => (hw (comp x)).2 x ((mem_block comp (comp x) x).mpr rfl)⟩
    intro c
    apply (local_congr (fun _ _ _ _ => Iff.rfl) ?_).mp (hw c).1
    intro x hx
    change w c x = w (comp x) x
    rw [(mem_block comp c x).mp hx]

theorem menu_local_iff {r : V → V → Prop} {comp : V → K} {cap : ℤ → Prop}
    {menu : V → Set ℤ} (localR : K → V → V → Prop)
    (within : ∀ x y, r x y → comp x = comp y)
    (agree : ∀ c x y, comp x = c → comp y = c → (r x y ↔ localR c x y)) :
    MenuFits r cap menu ↔ ∀ c, LocalMenu (localR c) comp cap c menu := by
  rw [menu_factors within]
  apply forall_congr'
  intro c
  unfold LocalMenu
  apply exists_congr
  intro w
  exact and_congr
    (local_congr (fun x hx y hy => agree c x y ((mem_block comp c x).mp hx)
      ((mem_block comp c y).mp hy)) (fun _ _ => rfl)) Iff.rfl

def Pins (pin : K → Option Bool) (z : K → Bool) : Prop :=
  ∀ c v, pin c = some v → z c = v

theorem boolean_choices (A : K → Bool → Prop) :
    (∀ z : K → Bool, ¬ ∀ c, A c (z c)) ∨
      ∃ pin : K → Option Bool, ∀ z, (∀ c, A c (z c)) ↔ Pins pin z := by
  classical
  by_cases h : ∀ c, A c false ∨ A c true
  · right
    let pin (c : K) : Option Bool :=
      if A c false then if A c true then none else some false else some true
    refine ⟨pin, fun z => ?_⟩
    change (∀ c, A c (z c)) ↔ ∀ c v, pin c = some v → z c = v
    apply forall_congr'
    intro c
    have hc := h c
    by_cases hfalse : A c false <;> by_cases htrue : A c true <;>
      cases hz : z c <;> simp_all [pin]
  · left
    intro z hz
    apply h
    intro c
    cases hb : z c
    · exact Or.inl (hb ▸ hz c)
    · exact Or.inr (hb ▸ hz c)

def optionSign (z : K → Bool) : Option K → Bool
  | none => false
  | some c => z c

theorem option_boolean_choices (A : Option K → Bool → Prop) :
    (∀ z : K → Bool, ¬ ∀ c, A c (optionSign z c)) ∨
      ∃ pin : K → Option Bool, ∀ z, (∀ c, A c (optionSign z c)) ↔ Pins pin z := by
  classical
  by_cases hnone : A none false
  · have reduce (z : K → Bool) :
        (∀ c, A c (optionSign z c)) ↔ ∀ c, A (some c) (z c) := by
      constructor
      · intro h c
        exact h (some c)
      · intro h c
        cases c with
        | none => exact hnone
        | some c => exact h c
    rcases boolean_choices (fun c t => A (some c) t) with h | ⟨pin, h⟩
    · exact Or.inl (fun z hz => h z ((reduce z).mp hz))
    · exact Or.inr ⟨pin, fun z => (reduce z).trans (h z)⟩
  · exact Or.inl (fun z hz => hnone (hz none))

theorem menu_option_pins (r : (K → Bool) → V → V → Prop) (comp : V → Option K)
    (cap : ℤ → Prop) (menu : V → Set ℤ) (localR : Option K → Bool → V → V → Prop)
    (within : ∀ z x y, r z x y → comp x = comp y)
    (agree : ∀ z c x y, comp x = c → comp y = c →
      (r z x y ↔ localR c (optionSign z c) x y)) :
    (∀ z, ¬ MenuFits (r z) cap menu) ∨
      ∃ pin : K → Option Bool, ∀ z, MenuFits (r z) cap menu ↔ Pins pin z := by
  have reduce (z : K → Bool) :
      MenuFits (r z) cap menu ↔
        ∀ c, LocalMenu (localR c (optionSign z c)) comp cap c menu :=
    menu_local_iff (fun c => localR c (optionSign z c)) (within z) (agree z)
  rcases option_boolean_choices (fun c t => LocalMenu (localR c t) comp cap c menu)
    with h | ⟨pin, h⟩
  · exact Or.inl (fun z hz => h z ((reduce z).mp hz))
  · exact Or.inr ⟨pin, fun z => (reduce z).trans (h z)⟩

end PNP2515Components

namespace PNP2515PinIdeal

open scoped BigOperators

variable {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq α]

noncomputable def term (source sink : κ → α) (used : κ → Prop) (c : κ) (x : α) : ℤ := by
  classical
  exact if used c then (if x = sink c then 1 else 0) - (if x = source c then 1 else 0) else 0

noncomputable def profile (source sink : κ → α) (used : κ → Prop) (x : α) : ℤ :=
  ∑ c, term source sink used c x

omit [Fintype α] [Fintype κ] in
theorem termZero (source sink : κ → α) (used : κ → Prop) (comp : α → Option κ)
    (hs : ∀ c, comp (source c) = some c) (hd : ∀ c, comp (sink c) = some c)
    {c : κ} {x : α} (ne : comp x ≠ some c) : term source sink used c x = 0 := by
  have noS : x ≠ source c := by intro e; apply ne; rw [e,hs]
  have noD : x ≠ sink c := by intro e; apply ne; rw [e,hd]
  simp [term,noS,noD]

omit [Fintype α] in
theorem magnitude (source sink : κ → α) (used : κ → Prop) (comp : α → Option κ)
    (hs : ∀ c, comp (source c) = some c) (hd : ∀ c, comp (sink c) = some c) :
    ∀ x, (profile source sink used x).natAbs ≤ 1 := by
  classical
  intro x
  cases h : comp x with
  | none =>
    have zero : profile source sink used x = 0 := by
      unfold profile
      apply Finset.sum_eq_zero
      intro c _
      apply termZero source sink used comp hs hd
      simp [h]
    simp [zero]
  | some c =>
    have same : profile source sink used x = term source sink used c x := by
      unfold profile
      refine Finset.sum_eq_single c ?_ (by simp)
      intro d _ ne
      apply termZero source sink used comp hs hd
      rw [h]
      exact fun eq => ne (Option.some.inj eq).symm
    rw [same]
    unfold term
    split_ifs <;> decide

noncomputable def contribution (source sink : κ → α) (used : κ → Prop)
    (I : Finset α) (c : κ) : ℤ := by
  classical
  exact if used c then (if sink c ∈ I then 1 else 0) - (if source c ∈ I then 1 else 0) else 0

omit [Fintype α] [Fintype κ] in
theorem termSum (source sink : κ → α) (used : κ → Prop) (I : Finset α) (c : κ) :
    (∑ x ∈ I, term source sink used c x) = contribution source sink used I c := by
  classical
  by_cases u : used c
  · simp [term,contribution,u,Finset.sum_sub_distrib,Finset.sum_ite_eq']
  · simp [term,contribution,u]

omit [Fintype α] in
theorem sumOn (source sink : κ → α) (used : κ → Prop) (I : Finset α) :
    (∑ x ∈ I, profile source sink used x) = ∑ c, contribution source sink used I c := by
  unfold profile
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => termSum _ _ _ _ _

theorem balanced (source sink : κ → α) (used : κ → Prop) :
    (∑ x, profile source sink used x) = 0 := by
  rw [sumOn]
  apply Finset.sum_eq_zero
  intro c _
  simp [contribution]

def Down (r : α → α → Prop) (I : Finset α) : Prop :=
  ∀ x ∈ I, ∀ y, r y x → y ∈ I

theorem cutIff (r : α → α → Prop) (refl : ∀ a, r a a)
    (trans : ∀ {a b c}, r a b → r b c → r a c)
    (comp : α → Option κ) (same : ∀ {a b}, r a b → comp a = comp b)
    (source sink : κ → α) (used : κ → Prop)
    (hs : ∀ c, comp (source c) = some c) (hd : ∀ c, comp (sink c) = some c) :
    (∀ I : Finset α, Down r I → (∑ x ∈ I, profile source sink used x) ≤ 0) ↔
      ∀ c, used c → r (source c) (sink c) := by
  classical
  constructor
  · intro holds c uc
    by_contra hnot
    let I := Finset.univ.filter fun x => r x (sink c)
    have ideal : Down r I := by
      intro x hx y h
      have hx' : r x (sink c) := by simpa [I] using hx
      simpa [I] using trans h hx'
    have entry : sink c ∈ I := by simpa [I] using refl (sink c)
    have absent : source c ∉ I := by simpa [I] using hnot
    have other (d : κ) (neq : d ≠ c) : contribution source sink used I d = 0 := by
      have noS : source d ∉ I := by
        intro hI
        have precedes : r (source d) (sink c) := by simpa [I] using hI
        have eq := same precedes
        rw [hs,hd] at eq
        exact neq (Option.some.inj eq)
      have noD : sink d ∉ I := by
        intro hI
        have precedes : r (sink d) (sink c) := by simpa [I] using hI
        have eq := same precedes
        rw [hd,hd] at eq
        exact neq (Option.some.inj eq)
      simp [contribution,noS,noD]
    have positive : (∑ x ∈ I, profile source sink used x) = 1 := by
      rw [sumOn,Finset.sum_eq_single c]
      · simp [contribution,uc,entry,absent]
      · intro d _ neq
        exact other d neq
      · simp
    have tooLarge := holds I ideal
    omega
  · intro edges I ideal
    rw [sumOn]
    refine Finset.sum_nonpos ?_
    intro c _
    by_cases h : used c
    · by_cases xin : sink c ∈ I
      · have yin := ideal _ xin _ (edges c h)
        simp [contribution,h,xin,yin]
      · unfold contribution
        simp only [h,ite_true,xin,ite_false]
        split <;> decide
    · simp [contribution,h]

end PNP2515PinIdeal

namespace PNP2515

open PNP2515Geometry.General (possible)
open PNP2515Geometry.Queries (placed site_characterization)
open PNP2515Components (Feasible MenuFits Pins optionSign)

abbrev Menus (m n : ℕ) := (Fin m → Set ℤ) × (Fin n → Set ℤ)

def Cap (l : ℕ) (z : ℤ) := 3*z.natAbs ≤ 2*l

def Realizes {m n} (b l : ℕ) (h : Place m n) (u : Fin m → ℤ) (v : Fin n → ℤ) :=
  possible b l (placed (xy h) (Sum.elim u v))

def Accepts {m n} (b l : ℕ) (h : Place m n) (Q : Menus m n) :=
  ∃ u v, Realizes b l h u v ∧ (∀ i, u i ∈ Q.1 i) ∧ ∀ j, v j ∈ Q.2 j

theorem sum_banks {m n} (h : Place m n) (u : Fin m → ℤ) (v : Fin n → ℤ) (p : Pt m n) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    placed (xy h) (Sum.elim u v) p =
      (∑ i, if h.val.1 i=p then u i else 0) + ∑ j, if h.val.2 j=p then v j else 0 := by
  classical
  simp only [placed,Fintype.sum_sum_type,xy,Sum.elim_inl,Sum.elim_inr]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hEq : h.val.1 i=p <;> simp [hEq]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hEq : h.val.2 j=p <;> simp [hEq]

theorem winding_feasible {m n b l} (hl : 2 ≤ l) (h : Place m n) (w : Tag m n → ℤ) :
    possible b l (placed (xy h) w) ↔ Feasible (before h) (Cap l) w :=
  site_characterization hl (xy h) h.property.1 h.property.2.1 w

theorem realizes_iff {m n b l} (hl : 2 ≤ l) (h : Place m n) (u : Fin m → ℤ) (v : Fin n → ℤ) :
    Realizes b l h u v ↔ Feasible (before h) (Cap l) (Sum.elim u v) :=
  winding_feasible hl h (Sum.elim u v)

theorem accepts_iff {m n b l} (hl : 2 ≤ l) (h : Place m n) (Q : Menus m n) :
    Accepts b l h Q ↔ MenuFits (before h) (Cap l) (Sum.elim Q.1 Q.2) := by
  constructor
  · rintro ⟨u,v,fit,hu,hv⟩
    refine ⟨Sum.elim u v,(realizes_iff hl h u v).mp fit,?_⟩
    rintro (i|j)
    · exact hu i
    · exact hv j
  · rintro ⟨w,fit,mem⟩
    let u : Fin m → ℤ := fun i => w (Sum.inl i)
    let v : Fin n → ℤ := fun j => w (Sum.inr j)
    have eq : Sum.elim u v = w := by funext x; cases x <;> rfl
    refine ⟨u,v,(realizes_iff hl h u v).mpr (eq ▸ fit),
      fun i => mem (Sum.inl i),fun j => mem (Sum.inr j)⟩

theorem before_ext {m n} {g : Place m n} (h h' : Config g)
    (eq : orientation g h = orientation g h') : before h.val = before h'.val := by
  funext x y
  apply propext
  exact ⟨before_of_orientation h h' (fun c _ => congrFun eq c),
    before_of_orientation h' h (fun c _ => congrFun eq.symm c)⟩

theorem option_before {m n} {g : Place m n} (h h' : Config g) {c : Option (Comp g)}
    (sign : optionSign (orientation g h) c = optionSign (orientation g h') c)
    {x y : Tag m n} (hx : vertexComp g x=c) : before h.val x y ↔ before h'.val x y := by
  have component (d : Comp g) (hd : vertexComp g x=some d) :
      orientation g h d = orientation g h' d := by
    have hc := hx.symm.trans hd
    rw [hc] at sign
    exact sign
  exact ⟨before_of_orientation h h' component,
    before_of_orientation h' h (fun d hd => (component d hd).symm)⟩

theorem menu_pins {m n b l} (hl : 2 ≤ l) (g : Place m n) (Q : Menus m n) :
    (∀ h : Config g, ¬ Accepts b l h.val Q) ∨
    ∃ pin : Comp g → Option Bool, ∀ h : Config g, Accepts b l h.val Q ↔ Pins pin (orientation g h) := by
  classical

  let reference : (Comp g → Bool) → Config g := fun z => Classical.choose (orientation_surjective g z)
  have ref_sign (z : Comp g → Bool) : orientation g (reference z)=z :=
    Classical.choose_spec (orientation_surjective g z)
  let r (z : Comp g → Bool) := before (reference z).val
  let localR (_ : Option (Comp g)) (t : Bool) := r (fun _ => t)
  have within (z : Comp g → Bool) (x y) (hxy : r z x y) : vertexComp g x=vertexComp g y :=
    before_comp (reference z) hxy
  have agree (z : Comp g → Bool) (c) (x y) (hx : vertexComp g x=c) (_ : vertexComp g y=c) :
     r z x y ↔ localR c (optionSign z c) x y := by
    apply option_before (reference z) (reference (fun _ => optionSign z c)) ?_ hx
    rw [ref_sign,ref_sign]
    cases c <;> rfl
  have options := PNP2515Components.menu_option_pins r (vertexComp g) (Cap l)
    (Sum.elim Q.1 Q.2) localR within agree
  have impl (h : Config g) :
      Accepts b l h.val Q ↔ MenuFits (r (orientation g h)) (Cap l) (Sum.elim Q.1 Q.2) := by
    change Accepts b l h.val Q ↔
      MenuFits (before (reference (orientation g h)).val) (Cap l) (Sum.elim Q.1 Q.2)
    rw [accepts_iff hl, before_ext h (reference (orientation g h)) (ref_sign _).symm]
  rcases options with impossible | ⟨pin,hpin⟩
  · exact Or.inl fun h fit => impossible _ ((impl h).mp fit)
  · exact Or.inr ⟨pin,fun h => (impl h).trans (hpin _)⟩

theorem signed_profile {m n b l} (hl : 2 ≤ l) (g : Place m n) (pin : Comp g → Option Bool) :
    ∃ (u : Fin m → ℤ) (v : Fin n → ℤ),
      (∀ i, (u i).natAbs ≤ 1) ∧ (∀ j, (v j).natAbs ≤ 1) ∧
      ∀ h : Config g, Realizes b l h.val u v ↔ Pins pin (orientation g h) := by
  classical
  let _ : Fintype (Comp g) := Fintype.ofFinite _

  let rep (c : Comp g) : Edge g := Quot.out c
  have rep_eq (c : Comp g) : edgeComp (rep c)=c := Quot.out_eq c
  let a (c : Comp g) : Tag m n := Sum.inl (rep c).val.1
  let d (c : Comp g) : Tag m n := Sum.inr (rep c).val.2
  let src (c : Comp g) : Tag m n := if pin c=some true then a c else d c
  let dst (c : Comp g) : Tag m n := if pin c=some true then d c else a c
  have ac (c : Comp g) : vertexComp g (a c)=some c := (leftComp (rep c)).trans (congrArg some (rep_eq c))
  have dc (c : Comp g) : vertexComp g (d c)=some c := (rightComp (rep c)).trans (congrArg some (rep_eq c))
  have sc (c : Comp g) : vertexComp g (src c)=some c := by
    by_cases h : pin c=some true <;> simp [src,h,ac,dc]
  have tc (c : Comp g) : vertexComp g (dst c)=some c := by
    by_cases h : pin c=some true <;> simp [dst,h,ac,dc]
  let used (c : Comp g) := ∃ t, pin c = some t
  let w := PNP2515PinIdeal.profile src dst used
  have mag := PNP2515PinIdeal.magnitude src dst used (vertexComp g) sc tc
  let u : Fin m → ℤ := fun i => w (Sum.inl i)
  let v : Fin n → ℤ := fun j => w (Sum.inr j)
  have eq : Sum.elim u v = w := by funext x; cases x <;> rfl
  have step (h : Config g) (c : Comp g) (sign : Bool) (hs : pin c=some sign) :
      before h.val (src c) (dst c) ↔ orientation g h c=sign := by
    cases sign
    · simpa only [src,dst,hs,Option.some.injEq,Bool.false_eq_true,ite_false,a,d,
          right_left_before,rep_eq] using (reverse_eq_orientation h (rep c))
    · simpa only [src,dst,hs,ite_true,a,d,left_right_before,rep_eq] using
        (forward_eq_orientation h (rep c))
  refine ⟨u,v,fun i => mag (Sum.inl i),fun j => mag (Sum.inr j),?_⟩
  intro h
  rw [realizes_iff hl,eq]
  have cut := PNP2515PinIdeal.cutIff (before h.val) (before_refl h.val) (before_trans h.val)
    (vertexComp g) (before_comp h) src dst used sc tc
  have total : (∑ x, w x)=0 := PNP2515PinIdeal.balanced src dst used
  have capw (x : Tag m n) : Cap l (w x) := by
    unfold Cap
    have mx := mag x
    change (w x).natAbs ≤ 1 at mx
    omega
  constructor
  · intro fit c t ht
    exact (step h c t ht).mp (cut.mp fit.2.2 c ⟨t,ht⟩)
  · intro pins
    refine ⟨total,capw,cut.mpr ?_⟩
    rintro c ⟨t,ht⟩
    exact (step h c t ht).mpr (pins c t ht)

theorem orientation_same {m n b l} (hl : 2 ≤ l) (g : Place m n) (h h' : Config g) :
    orientation g h = orientation g h' ↔ ∀ u v, Realizes b l h.val u v ↔ Realizes b l h'.val u v := by
  classical
  constructor
  · intro eq u v
    rw [realizes_iff hl,realizes_iff hl,before_ext h h' eq]
  · intro same
    funext c
    let pin (d : Comp g) : Option Bool := if d=c then some (orientation g h c) else none
    have hlft : Pins pin (orientation g h) := by
      intro d s hpin
      by_cases eq : d=c
      · simpa [pin,eq] using hpin
      · simp [pin,eq] at hpin
    obtain ⟨u,v,_,_,fit⟩ := signed_profile (b:=b) hl g pin
    have hr : Pins pin (orientation g h') := (fit h').mp ((same u v).mp ((fit h).mpr hlft))
    exact (hr c (orientation g h c) (by simp [pin])).symm

end PNP2515

end PEqualNP.Outside.L_lib_2515

open PEqualNP.Outside.L_lib_2515

theorem PEqualNP.Outside.L_lib_2515 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n b l : ℕ, 0 < m → 0 < n → 0 < b → 2 ≤ l →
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
  let P := {g : (I → F) × (J → F) // good g.1 g.2}
  let Menu := (I → Set ℤ) × (J → Set ℤ)
  let same := fun (g h : P) => ∀ u v,
    realizes g.val.1 g.val.2 u v ↔ realizes h.val.1 h.val.2 u v
  let yes := fun (g : P) (Q : Menu) => ∃ u v, realizes g.val.1 g.val.2 u v ∧
    (∀ i, u i ∈ Q.1 i) ∧ ∀ j, v j ∈ Q.2 j
  let forward := fun (g : P) (e : I × J) =>
    (g.val.1 e.1).1 < (g.val.2 e.2).1 ∧ (g.val.2 e.2).2 < (g.val.1 e.1).2
  let present := fun (g : P) (e : I × J) => forward g e ∨
    ((g.val.2 e.2).1 < (g.val.1 e.1).1 ∧ (g.val.1 e.1).2 < (g.val.2 e.2).2)
  ∀ g : P,
    let E := {e : I × J // present g e}
    let adj := fun (e f : E) => e.val.1 = f.val.1 ∨ e.val.2 = f.val.2
    let B := Quot adj
    let H := {h : P // ∀ e, present h e ↔ present g e}
    let pins := fun (pin : B → Option Bool) (z : B → Bool) => ∀ c v, pin c = some v → z c = v
    ∃ orient : H → B → Bool,
      (∀ h e, orient h (Quot.mk adj e) = decide (forward h.val e.val)) ∧
      Function.Surjective orient ∧ (∀ h h', orient h = orient h' ↔ same h.val h'.val) ∧
      (∀ Q : Menu, (∀ h : H, ¬ yes h.val Q) ∨
        ∃ pin : B → Option Bool, ∀ h : H, yes h.val Q ↔ pins pin (orient h)) ∧
      ∀ pin : B → Option Bool, ∃ (u : I → ℤ) (v : J → ℤ),
        (∀ i, (u i).natAbs ≤ 1) ∧ (∀ j, (v j).natAbs ≤ 1) ∧
        ∀ h : H, realizes h.val.val.1 h.val.val.2 u v ↔ pins pin (orient h)) := by
  intro m n b l _hm _hn _hb hl s p D mesh' C legal' rim' step' hx vy around F V fits I J good
    realizes P Menu same yes forward present g E adj B H pins
  classical
  open PNP2515 PNP2515Geometry in
  have fits_eq (w : V) : fits w ↔ General.possible b l w := by
    simp only [fits, General.possible, legal', mesh', rim', around, hx, vy, step', circ, east, north, path,
      step, legal, mesh, rim, normalize_ite, s, p, D, F, C]
  have realize_eq (h : PNP2515.Place m n) (u : I → ℤ) (v : J → ℤ) :
      realizes h.val.1 h.val.2 u v ↔ PNP2515.Realizes b l h u v := by
    rw [PNP2515.Realizes]
    rw [funext (PNP2515.sum_banks h u v)]
    exact fits_eq _
  have yes_eq (h : PNP2515.Config g) (Q : Menu) :
      yes h.val Q ↔ PNP2515.Accepts b l h.val Q :=
    exists_congr fun u => exists_congr fun v => and_congr (realize_eq h.val u v) Iff.rfl
  refine ⟨PNP2515.orientation g, PNP2515.orientation_edge g, PNP2515.orientation_surjective g, ?_, ?_, ?_⟩
  · intro h h'
    refine (PNP2515.orientation_same (b:=b) hl g h h').trans ?_
    exact forall_congr' (fun u => forall_congr' (fun v => iff_congr (realize_eq h.val u v).symm
      (realize_eq h'.val u v).symm))
  · intro Q
    rcases PNP2515.menu_pins (b:=b) hl g Q with none | ⟨pin,hpin⟩
    · exact Or.inl fun h hy => none h ((yes_eq h Q).mp hy)
    · exact Or.inr ⟨pin,fun h => (yes_eq h Q).trans (hpin h)⟩
  · intro pin
    obtain ⟨u,v,hu,hv,judge⟩ := PNP2515.signed_profile (b:=b) hl g pin
    exact ⟨u,v,hu,hv,fun h => (realize_eq h.val u v).trans (judge h)⟩
