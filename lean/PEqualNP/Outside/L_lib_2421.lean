import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace PEqualNP.Outside.L_lib_2421_aux.Mesh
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

def mesh (p b x y : ℕ) := x%p≤b ∨ y%p≤b
def legal (D p b : ℕ) (f : Coloring) := ∀ x≤D, ∀ y≤D, mesh p b x y →
    (x<D → mesh p b (x+1) y → f x y≠f (x+1) y) ∧
    (y<D → mesh p b x (y+1) → f x y≠f x (y+1))
def rim (D : ℕ) (f : Coloring) := ∀ x≤D, ∀ y≤D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val=(x+y)%3

theorem square : ∀ a b c d : Fin 3, a≠b → b≠c → d≠c → a≠d →
    step a b + step b c - step d c - step a d=0 := by decide

theorem solid {D p b} {f : Coloring} (law : legal D p b f) {x y w h : ℕ}
    (bx : x+w≤D) (by' : y+h≤D)
    (cells : ∀ i≤w, ∀ j≤h, mesh p b (x+i) (y+j)) : circ f x y w h=0 := by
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
    {i y h : ℕ} (bx : i*p+b≤D) (by' : y+h≤D) : circ f (i*p) y b h=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inl (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hu bp)] using hu)

theorem ystrip {D p b} {f : Coloring} (law : legal D p b f) (bp : b<p)
    {x j w : ℕ} (bx : x+w≤D) (by' : j*p+b≤D) : circ f x (j*p) w b=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inr (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hv bp)] using hv)

theorem coarse {D p b l} {f : Coloring} (law : legal D p b f) (bp : b<p)
    (hp : p=b+l) {i j : ℕ} (bx : i*p+p≤D) (by' : j*p+p≤D) :
    circ f (i*p) (j*p) p p=circ f (i*p+b) (j*p+b) l l := by
  rw [show circ f (i*p) (j*p) p p=circ f (i*p) (j*p) b p+circ f (i*p+b) (j*p) l p
    from hp ▸ splitX f (i*p) (j*p) b l p]
  rw [xstrip law bp (by omega) by',zero_add]
  calc
    circ f (i*p+b) (j*p) l p = circ f (i*p+b) (j*p) l b + circ f (i*p+b) (j*p+b) l l := by
      conv_lhs => arg 5; rw [hp]
      exact splitY ..
    _ = _ := by rw [ystrip law bp (by omega) (by omega),zero_add]

theorem path_bounds (v : ℕ → Fin 3) (x n : ℕ) : -(n:ℤ)≤path v x n ∧ path v x n≤n := by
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
    (aff : ∀ i≤n, (v (x+i)).val=(x+i+o)%3) : path v x n=n := by
  have unit (i : ℕ) (hi : i<n) : step (v (x+i)) (v (x+i+1))=1 := by
    have a:=aff i (by omega)
    have c:=aff (i+1) (by omega)
    simp only [← Nat.add_assoc] at c
    unfold step
    rw [a,c]
    split <;> omega
  simp [path,sum_congr rfl (fun i hi => unit i (mem_range.mp hi))]

theorem dim_bound {s i : ℕ} (p b : ℕ) (hi : i<s) : i*p+p≤s*p+b := by
  have h:=Nat.mul_le_mul_right p (show i+1≤s by omega)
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
    (bx : x+n≤D) (by' : y≤D) (edge : y=0 ∨ y=D) : east f x y n=n := by
  apply affine_path _ y
  intro i hi
  exact pin (x+i) (by omega) y by' (Or.inr (Or.inr edge))

theorem north_rim {D : ℕ} {f : Coloring} (pin : rim D f) {x y n : ℕ}
    (bx : x≤D) (by' : y+n≤D) (edge : x=0 ∨ x=D) : north f x y n=n := by
  apply affine_path _ x
  intro i hi
  have v:=pin x bx (y+i) (by omega) (by tauto)
  simpa [Nat.add_comm] using v

theorem row_transport {D : ℕ} {f : Coloring} (pin : rim D f) {y h : ℕ}
    (by' : y+h≤D) (zero : circ f 0 y D h=0) : east f 0 y D=east f 0 (y+h) D := by
  simp only [circ,Nat.zero_add] at zero
  rw [north_rim pin (le_refl D) by' (Or.inr rfl),
      north_rim pin (Nat.zero_le D) by' (Or.inl rfl)] at zero
  omega

abbrev Cell (s : ℕ) := Fin s × Fin s

theorem full_run {f : Coloring} {y h D : ℕ} (pin : rim D f) (bound : y+h≤D) :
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

theorem prefix_max (v : ℕ→Fin 3) {n D : ℕ} (hn : n≤D) (full : path v 0 D=D) : path v 0 n=n := by
  have eq : D=n+(D-n) := by omega
  rw [eq,path_add,Nat.zero_add,Nat.cast_add] at full
  have upper:=path_bounds v 0 n
  have rest:=path_bounds v n (D-n)
  omega

noncomputable def mark (q : Prop) : ℤ := @ite ℤ q (Classical.propDecidable q) 1 0
@[simp] theorem mark_true (q : Prop) (h : q) : mark q=1 := ite_eq_left h
@[simp] theorem mark_false (q : Prop) (h : ¬q) : mark q=0 := ite_eq_right h
theorem mark_le (q : Prop) : 0≤mark q ∧ mark q≤1 := by by_cases h : q <;> simp [h]
theorem mark_succ (a x : ℕ) : mark (a<x+1)-mark (a<x)=mark (x=a) := by
  rcases lt_trichotomy a x with h|h|h
  · simp [h,show a<x+1 by omega,show x≠a by omega]
  · subst x; simp
  · simp [show ¬a<x+1 by omega,show ¬a<x by omega,show x≠a by omega]

theorem interval_diff {a b y : ℕ} (h : a≤b) :
    mark (a<y)-mark (b<y)=mark (a<y ∧ y≤b) := by
  by_cases ha : a<y <;> by_cases hb : b<y <;> by_cases hc : y≤b <;> simp_all <;> omega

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
def Route.crossX (r : Route) (x y : ℕ) := x=r.bend ∧ r.lo<y ∧ y≤r.hi
def Route.crossY (r : Route) (x y : ℕ) :=
  (y=r.hi ∧ r.start<x ∧ x≤r.bend) ∨ (y=r.lo ∧ r.bend<x ∧ x≤r.stop)

theorem Route.dx (r : Route) (x y : ℕ) (h : r.lo≤r.hi) :
    r.potential (x+1) y-r.potential x y =
      mark (r.crossX x y)+mark (x=r.start)*mark (r.hi<y) -mark (x=r.stop)*mark (r.lo<y) := by
  simp only [Route.potential,Route.crossX,←mark_mul,←interval_diff h,←mark_succ]
  ring

theorem Route.dy (r : Route) (x y : ℕ) (a : r.start≤r.bend) (b : r.bend≤r.stop) :
    r.potential x (y+1)-r.potential x y=mark (r.crossY x y) := by
  have add (P Q : Prop) (ex : ¬(P∧Q)) : mark (P∨Q)=mark P+mark Q := by
    by_cases h : P <;> by_cases h' : Q <;> simp_all
  rw [Route.crossY,add _ _ (by rintro ⟨⟨_,_,l⟩,⟨_,u,_⟩⟩; omega)]
  simp only [Route.potential,←mark_mul,←interval_diff a,←interval_diff b,←mark_succ]
  ring

noncomputable def cutValue (start stop sy ey x y : ℕ) : ℤ :=
  mark (start<x)*mark (sy≤y)-mark (stop<x)*mark (ey≤y)
theorem cut_dx (start stop sy ey x y : ℕ) :
    cutValue start stop sy ey (x+1) y - cutValue start stop sy ey x y =
        mark (x=start)*mark (sy≤y)-mark (x=stop)*mark (ey≤y) := by
  simp only [cutValue,←mark_succ]
  ring

theorem cut_mixed (start stop sy ey x y w h : ℕ) :
    cutValue start stop sy ey (x+w) y - cutValue start stop sy ey x y -
    cutValue start stop sy ey (x+w) (y+h) + cutValue start stop sy ey x (y+h) =
    mark (x≤stop ∧ stop<x+w)*mark (y<ey ∧ ey≤y+h) -
    mark (x≤start ∧ start<x+w)*mark (y<sy ∧ sy≤y+h) := by
  have hor (a : ℕ) : mark (a<x+w)-mark (a<x)=mark (x≤a ∧ a<x+w) := by
    by_cases left : x≤a <;> by_cases right : a<x+w <;> by_cases lower : a<x <;> simp_all <;> omega
  have ver (a : ℕ) : mark (a≤y+h)-mark (a≤y)=mark (y<a ∧ a≤y+h) := by
    by_cases low : y<a <;> by_cases high : a≤y+h <;> by_cases lower : a≤y <;> simp_all <;> omega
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

theorem block_index {a c p x : ℕ} (ax : a*p≤x) (xa : x<a*p+p) (cx : c*p≤x) (xc : x<c*p+p) :
    a=c := by
  rcases lt_trichotomy a c with h|h|h
  · have v:=Nat.mul_le_mul_right p (show a+1≤c by omega)
    rw [Nat.succ_mul] at v; omega
  · exact h
  · have v:=Nat.mul_le_mul_right p (show c+1≤a by omega)
    rw [Nat.succ_mul] at v; omega

theorem rem_interior {a p b x : ℕ} (low : a*p+b<x) (high : x<a*p+p) : b<x%p := by
  have eq : x=a*p+(x-a*p) := by omega
  have h : x-a*p<p := by omega
  conv_rhs => rw [eq,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt h]
  omega

theorem threshold_at_gap {a p b t y : ℕ} (lo : a*p+b≤t) (hi : t<a*p+p) (gap : y%p≤b) :
    (t<y) ↔ a*p+p≤y := by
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

end PEqualNP.Outside.L_lib_2421_aux.Mesh

namespace PEqualNP.Outside.L_lib_2421_aux.Mesh.General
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

end PEqualNP.Outside.L_lib_2421_aux.Mesh.General

namespace PEqualNP.Outside.L_lib_2421_aux.Mesh.Several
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
    (left : F 0=0) (pos : ∀ i≤n, 0≤F i) (down : ∀ i<n, taking (i+1) → taking i) :
    (∑ i ∈ range n, if taking i then F i-F (i+1) else 0)≤0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F i-F (i+1) else 0) ≤ G i-G (i+1) := by
    have p:=pos (i+1) (by omega)
    have d:=down i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub' G] at sum
  have start : G 0=0 := by simp [G,left]
  have finish : 0≤G n := by by_cases h : taking n <;> simp [G,h,pos n (le_refl n)]
  omega

theorem suffix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (top : F n=0) (pos : ∀ i≤n, 0≤F i) (up : ∀ i<n, taking i → taking (i+1)) :
    (∑ i ∈ range n, if taking i then F (i+1)-F i else 0)≤0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F (i+1)-F i else 0) ≤ G (i+1)-G i := by
    have p:=pos (i+1) (by omega)
    have u:=up i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub G] at sum
  have finish : G n=0 := by simp [G,top]
  have start : 0≤G 0 := by by_cases h : taking 0 <;> simp [G,h,pos 0 (by omega)]
  omega

def Before {s : ℕ} (a h : Cell s) := a.1≤h.1 ∧ h.2≤a.2

theorem ideals {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f) (pin : rim (s*p+b) f)
    (bp : b<p) (hp : p=b+l) {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q)
    (I : Finset (Cell s)) (closed : ∀ h∈I, ∀ a, Before a h → a∈I) : (∑ h∈I, w h)≤0 := by
  classical
  let D:=s*p+b
  let U:=fun i j : ℕ => (p:ℤ)-east f (i*p) (j*p) p
  let R:=fun i j : ℕ => (p:ℤ)-north f (i*p) (j*p) p
  have un (i j : ℕ) : 0≤U i j := sub_nonneg.mpr (path_bounds _ _ _).2
  have rn (i j : ℕ) : 0≤R i j := sub_nonneg.mpr (path_bounds _ _ _).2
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
          exact Or.inr ⟨⟨t+1,smaller⟩,rfl,closed _ inside _ ⟨le_refl _,by change j.val≤t+1; omega⟩⟩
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
    r.start≤r.bend ∧ r.bend≤r.stop ∧ ybase p (src net u.1)+b≤r.hi ∧ r.hi<ceilingY p (src net u.1) ∧
    ybase p (dst u.1)+b≤r.lo ∧ r.lo<ceilingY p (dst u.1) ∧ r.lo≤r.hi := by
  obtain ⟨x,y⟩:=strict_order net sep u.1
  have left:=Nat.mul_le_mul_right p (show (src net u.1).1.val+1≤(dst u.1).1.val from x)
  have up:=Nat.mul_le_mul_right p (show (dst u.1).2.val+1≤(src net u.1).2.val from y)
  rw [Nat.succ_mul] at left up
  change xbase p (src net u.1)+p≤xbase p (dst u.1) at left
  change ybase p (dst u.1)+p≤ybase p (src net u.1) at up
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
    (by change xbase p (terminal net r u)≤x; omega) (by change x<xbase p (terminal net r u)+p; omega)
    (by change xbase p (terminal net t v)≤x; omega) (by change x<xbase p (terminal net t v)+p; omega)
  have same:=separate_x sep (nonzero net r u) (nonzero net t v) index
  rw [same] at xu
  apply identify net u v r t (fun eq => by simpa [r,t] using eq) same
  exact Fin.ext (by omega)

theorem level {s l p b} {w : Cell s→ℤ} (net : Network w l) (hl : 2≤l) (hp : p=b+l)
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

theorem unique_v {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l)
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
    (by change ybase p (terminal net r u)≤y; omega) (by change y<ybase p (terminal net r u)+p; omega)
    (by change ybase p (terminal net t v)≤y; omega) (by change y<ybase p (terminal net t v)+p; omega)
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

theorem corrected {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l)
    (hp : p=b+l) {x y : ℕ} (at0 : mesh p b x y) (at1 : mesh p b (x+1) y) (u : Threads w) :
    let r:=layout net p b u
    r.potential (x+1) y-r.potential x y=mark (r.crossX x y) +
      (jump p b (src net u.1) (dst u.1) (x+1) y-jump p b (src net u.1) (dst u.1) x y) := by
  let r:=layout net p b u
  let a:=src net u.1
  let t:=dst u.1
  obtain ⟨_,_,shi,thi,slo,tlo,order⟩:=margins net sep hp u
  have hstart : mark (x=r.start)*mark (r.hi<y)=mark (x=beginX p b a)*mark (ceilingY p a≤y) := by
    change mark (x=beginX p b a)*_=_
    by_cases eq : x=beginX p b a
    · subst x
      have away:=rem_interior (a:=a.1.val) (p:=p) (b:=b) (x:=beginX p b a+1)
        (by dsimp [beginX,xbase]; omega) (by dsimp [beginX,xbase]; omega)
      have gap : y%p≤b := at1.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=a.2.val) (p:=p) (b:=b) (t:=r.hi) shi thi gap
      change (r.hi<y) ↔ ceilingY p a≤y at cut
      rw [cut]
    · simp [eq]
  have hstop : mark (x=r.stop)*mark (r.lo<y)=mark (x=finishX p t)*mark (ceilingY p t≤y) := by
    change mark (x=finishX p t)*_=_
    by_cases eq : x=finishX p t
    · subst x
      have away:=rem_interior (a:=t.1.val) (p:=p) (b:=b) (x:=finishX p t)
        (by dsimp [finishX,xbase]; omega) (by dsimp [finishX,xbase]; omega)
      have gap : y%p≤b := at0.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=t.2.val) (p:=p) (b:=b) (t:=r.lo) slo tlo gap
      change (r.lo<y) ↔ ceilingY p t≤y at cut
      rw [cut]
    · simp [eq]
  change r.potential (x+1) y-r.potential x y=_
  rw [Route.dx _ _ _ order,hstart,hstop,jump,jump,cut_dx]
  ring

theorem dx {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l)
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

theorem dy {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l)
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

theorem legal_net {s l p b D} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l) (hp : p=b+l) :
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
        change xbase p (dst u.1)+p≤D at v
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
      change ceilingY p (src net u.1)≤D at by'
      have h : (layout net p b u).hi<D := by omega
      have low : (layout net p b u).lo<D := by omega
      simp only [Route.potential,mark_true _ h,mark_true _ low,mul_one,sub_self,mul_zero,add_zero]
      rfl
    refine ⟨-2*∑ j : Jobs w, (mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x)),?_⟩
    change height net p b x D=_
    simp only [height,top,three (fun j : Jobs w => mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x))]
    ring

theorem corners {s l p b : ℕ} (a t z : Cell s) (hl : 2≤l) (hp : p=b+l) :
    let x:=z.1.val*p+b
    let y:=z.2.val*p+b
    jump p b a t (x+l) y-jump p b a t x y-jump p b a t (x+l) (y+l)+jump p b a t x (y+l)=
      mark (z=t)-mark (z=a) := by
  let x:=z.1.val*p+b
  let y:=z.2.val*p+b
  have bump (r t : ℕ) : (r*p+b<t*p+p ∧ t*p+p≤r*p+b+l) ↔ r=t := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=t*p+p-1) <;> omega
    · rintro rfl; omega
  have west (t : Cell s) : (x≤beginX p b t ∧ beginX p b t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=beginX p b t)
      all_goals dsimp [x,beginX,xbase] at *; omega
    · intro eq; simp only [x,beginX,xbase,eq]; omega
  have east (t : Cell s) : (x≤finishX p t ∧ finishX p t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=finishX p t)
      all_goals dsimp [x,finishX,xbase] at *; omega
    · intro eq; simp only [x,finishX,xbase,eq]; omega
  have row (t : Cell s) : (y<ceilingY p t ∧ ceilingY p t≤y+l) ↔ z.2.val=t.2.val :=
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

theorem wound {s l p b} {w : Cell s→ℤ} (net : Network w l) (sep : Separate w) (hl : 2≤l)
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
  have low (i : ℕ) : (i*p+b)%p≤b := by simp [Nat.add_mod,Nat.mod_eq_of_lt (show b<p by omega)]
  have high (i : ℕ) : (i*p+b+l)%p≤b := by rw [Nat.add_assoc,←hp]; simp
  have horizont (x y n : ℕ) (line : y%p≤b) :
      east (coloring net p b) x y n=topHeight net p b (x+n) y-topHeight net p b x y := by
    apply integral (P:=fun i => topHeight net p b i y)
    intro i hi; exact (dx net sep hl hp (Or.inr line) (Or.inr line)).2
  have vert (x y n : ℕ) (line : x%p≤b) :
      north (coloring net p b) x y n=height net p b x (y+n)-height net p b x y := by
    apply integral (P:=fun j => height net p b x j)
    intro i hi; exact (dy net sep hl hp (Or.inl line)).2
  change circ (coloring net p b) x y l l=_
  rw [circ,horizont x y l (low _),vert (x+l) y l (high _),horizont x (y+l) l (high _),vert x y l (low _)]
  simp only [topHeight]
  linarith

theorem characterization {s l b : ℕ} (hl : 2≤l) (w : Cell s→ℤ) (sep : Separate w) :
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

end PEqualNP.Outside.L_lib_2421_aux.Mesh.Several


namespace PEqualNP.Outside.L_lib_2421_aux.Part1

open PEqualNP.Outside.L_lib_2421_aux.Mesh
open PEqualNP.Outside.L_lib_2421_aux.Mesh.General
open PEqualNP.Outside.L_lib_2421_aux.Mesh.Several

def prof (k : ℕ) (z : Fin (2 * k) → ℤ) (h : Cell (4 * k)) : ℤ :=
  if h.1.val < k - 1 ∧ h.2.val = 3 * k + h.1.val then (-1 : ℤ)
  else if h.2.val < k - 1 ∧ h.1.val = 3 * k + h.2.val then 1
  else if h.1.val = h.2.val then
    ∑ i : Fin (2 * k), if h.1.val = k + i.val then z i else 0
  else 0

def negCell {k : ℕ} (r : Fin (k - 1)) : Cell (4 * k) :=
  (⟨r.val, by omega⟩, ⟨3 * k + r.val, by omega⟩)

def posCell {k : ℕ} (r : Fin (k - 1)) : Cell (4 * k) :=
  (⟨3 * k + r.val, by omega⟩, ⟨r.val, by omega⟩)

def diagCell {k : ℕ} (i : Fin (2 * k)) : Cell (4 * k) :=
  (⟨k + i.val, by omega⟩, ⟨k + i.val, by omega⟩)

lemma prof_negCell {k : ℕ} (r : Fin (k - 1)) (z : Fin (2 * k) → ℤ) :
    prof k z (negCell r) = -1 := by
  simp only [prof, negCell, r.isLt, true_and, ↓reduceIte]

lemma prof_posCell {k : ℕ} (r : Fin (k - 1)) (z : Fin (2 * k) → ℤ) :
    prof k z (posCell r) = 1 := by
  have h1 : ¬ (3 * k + r.val < k - 1 ∧ r.val = 3 * k + (3 * k + r.val)) := by omega
  simp only [prof, posCell, h1, ↓reduceIte, r.isLt, true_and]

lemma prof_diagCell {k : ℕ} (i : Fin (2 * k)) (z : Fin (2 * k) → ℤ) :
    prof k z (diagCell i) = z i := by
  have h1 : ¬ (k + i.val < k - 1 ∧ k + i.val = 3 * k + (k + i.val)) := by omega
  simp only [prof, diagCell, h1, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : k + i.val ≠ k + j.val := by
      intro h; exact hji (Fin.ext (by omega))
    exact if_neg hne
  · intro h; exact absurd (Finset.mem_univ i) h

lemma prof_ne_zero_cases {k : ℕ} {z : Fin (2 * k) → ℤ} {h : Cell (4 * k)} (hnz : prof k z h ≠ 0) :
    (∃ r : Fin (k - 1), h = negCell r) ∨
    (∃ r : Fin (k - 1), h = posCell r) ∨
    (∃ i : Fin (2 * k), h = diagCell i) := by
  unfold prof at hnz
  split_ifs at hnz with h1 h2 h3
  · exact Or.inl ⟨⟨h.1.val, h1.1⟩, Prod.ext (Fin.ext rfl) (Fin.ext h1.2)⟩
  · exact Or.inr (Or.inl ⟨⟨h.2.val, h2.1⟩, Prod.ext (Fin.ext h2.2) (Fin.ext rfl)⟩)
  · by_cases hlt : k ≤ h.1.val ∧ h.1.val < 3 * k
    · refine Or.inr (Or.inr ⟨⟨h.1.val - k, by omega⟩, Prod.ext (Fin.ext (by dsimp [diagCell]; omega))
        (Fin.ext (by dsimp [diagCell]; omega))⟩)
    · exfalso; apply hnz
      apply Finset.sum_eq_zero
      intro i _
      have : h.1.val ≠ k + i.val := by omega
      simp [this]
  · exact absurd rfl hnz

lemma prof_separate {k : ℕ} (z : Fin (2 * k) → ℤ) : Separate (prof k z) := by
  intro a h ha hh hne
  rcases prof_ne_zero_cases ha with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases prof_ne_zero_cases hh with ⟨r', rfl⟩ | ⟨r', rfl⟩ | ⟨i', rfl⟩
  · have := r.isLt; have := r'.isLt
    exact ⟨fun he => hne (by have hv := congrArg Fin.val he; dsimp [negCell] at hv; exact congrArg negCell (Fin.ext hv)),
           fun he => hne (by have hv := congrArg Fin.val he; dsimp [negCell] at hv; exact congrArg negCell (Fin.ext (by omega)))⟩
  · have := r.isLt; have := r'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [negCell, posCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [negCell, posCell] at hv; omega⟩
  · have := r.isLt; have := i'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [negCell, diagCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [negCell, diagCell] at hv; omega⟩
  · have := r.isLt; have := r'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [posCell, negCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [posCell, negCell] at hv; omega⟩
  · have := r.isLt; have := r'.isLt
    exact ⟨fun he => hne (by have hv := congrArg Fin.val he; dsimp [posCell] at hv; exact congrArg posCell (Fin.ext (by omega))),
           fun he => hne (by have hv := congrArg Fin.val he; dsimp [posCell] at hv; exact congrArg posCell (Fin.ext hv))⟩
  · have := r.isLt; have := i'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [posCell, diagCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [posCell, diagCell] at hv; omega⟩
  · have := i.isLt; have := r'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [diagCell, negCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [diagCell, negCell] at hv; omega⟩
  · have := i.isLt; have := r'.isLt
    exact ⟨fun he => by have hv := congrArg Fin.val he; dsimp [diagCell, posCell] at hv; omega,
           fun he => by have hv := congrArg Fin.val he; dsimp [diagCell, posCell] at hv; omega⟩
  · have := i.isLt; have := i'.isLt
    exact ⟨fun he => hne (by have hv := congrArg Fin.val he; dsimp [diagCell] at hv; exact congrArg diagCell (Fin.ext (by omega))),
           fun he => hne (by have hv := congrArg Fin.val he; dsimp [diagCell] at hv; exact congrArg diagCell (Fin.ext (by omega)))⟩

lemma negCell_inj {k : ℕ} : Function.Injective (@negCell k) := by
  intro a b h
  have := congrArg (fun p => p.1.val) h
  dsimp [negCell] at this
  exact Fin.ext this

lemma posCell_inj {k : ℕ} : Function.Injective (@posCell k) := by
  intro a b h
  have := congrArg (fun p => p.2.val) h
  dsimp [posCell] at this
  exact Fin.ext this

lemma diagCell_inj {k : ℕ} : Function.Injective (@diagCell k) := by
  intro a b h
  have := congrArg (fun p => p.1.val) h
  dsimp [diagCell] at this
  exact Fin.ext (by omega)

lemma prof_sum_univ {k : ℕ} (z : Fin (2 * k) → ℤ) :
    (∑ h : Cell (4 * k), prof k z h) = ∑ i : Fin (2 * k), z i := by
  let Sneg : Finset (Cell (4 * k)) := Finset.univ.image negCell
  let Spos : Finset (Cell (4 * k)) := Finset.univ.image posCell
  let Sdiag : Finset (Cell (4 * k)) := Finset.univ.image diagCell
  have hd12 : Disjoint Sneg Spos := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [negCell, posCell] at this; omega
  have hd13 : Disjoint Sneg Sdiag := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [negCell, diagCell] at this; omega
  have hd23 : Disjoint Spos Sdiag := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [posCell, diagCell] at this; omega
  have hsupp : ∀ h : Cell (4 * k), h ∉ Sneg ∪ Spos ∪ Sdiag → prof k z h = 0 := by
    intro h hnot
    by_contra hnz
    apply hnot
    rcases prof_ne_zero_cases hnz with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨i, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (Sneg ∪ Spos ∪ Sdiag)) (fun h _ hn => hsupp h hn)]
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩)]
  rw [Finset.sum_union hd12]
  have s1 : (∑ h ∈ Sneg, prof k z h) = -((k - 1 : ℕ) : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h => negCell_inj h)]
    simp [prof_negCell]
  have s2 : (∑ h ∈ Spos, prof k z h) = ((k - 1 : ℕ) : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h => posCell_inj h)]
    simp [prof_posCell]
  have s3 : (∑ h ∈ Sdiag, prof k z h) = ∑ i : Fin (2 * k), z i := by
    rw [Finset.sum_image (fun a _ b _ h => diagCell_inj h)]
    exact Finset.sum_congr rfl (fun i _ => prof_diagCell i z)
  rw [s1, s2, s3]
  omega

lemma prof_cap_iff {k : ℕ} (z : Fin (2 * k) → ℤ) :
    (∀ h : Cell (4 * k), 3 * (prof k z h).natAbs ≤ 2 * 2) ↔ ∀ i : Fin (2 * k), (z i).natAbs ≤ 1 := by
  constructor
  · intro h i
    have hi := h (diagCell i)
    rw [prof_diagCell] at hi
    omega
  · intro hz h
    by_cases hnz : prof k z h = 0
    · rw [hnz]; simp
    · rcases prof_ne_zero_cases hnz with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨i, rfl⟩
      · rw [prof_negCell]; norm_num
      · rw [prof_posCell]; norm_num
      · rw [prof_diagCell]; have := hz i; omega

lemma prof_ideals_iff {k : ℕ} (hk : 2 ≤ k) (z : Fin (2 * k) → ℤ)
    (htot : (∑ i : Fin (2 * k), z i) = 0)
    (hcube : ∀ i : Fin (2 * k), (z i).natAbs ≤ 1) :
    (∀ I : Finset (Cell (4 * k)), (∀ h ∈ I, ∀ a, Before a h → a ∈ I) →
      (∑ h ∈ I, prof k z h) ≤ 0) ↔
    (Finset.univ.filter (fun i : Fin (2 * k) => z i = 1)).card < k := by
  classical
  let Sneg : Finset (Cell (4 * k)) := Finset.univ.image negCell
  let Spos : Finset (Cell (4 * k)) := Finset.univ.image posCell
  let Sdiag : Finset (Cell (4 * k)) := Finset.univ.image diagCell
  let P : Finset (Fin (2 * k)) := Finset.univ.filter (fun i : Fin (2 * k) => z i = 1)
  have hd12 : Disjoint Sneg Spos := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨r2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [negCell, posCell] at this; omega
  have hd13 : Disjoint Sneg Sdiag := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [negCell, diagCell] at this; omega
  have hd23 : Disjoint Spos Sdiag := by
    rw [Finset.disjoint_left]; intro x h1 h2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i2, _, h2'⟩ := Finset.mem_image.mp h2
    have := congrArg (fun p => p.1.val) h2'; dsimp [posCell, diagCell] at this; omega
  have hsum_split : ∀ I : Finset (Cell (4 * k)),
      (∑ h ∈ I, prof k z h) =
        -((I ∩ Sneg).card : ℤ) + ((I ∩ Spos).card : ℤ) + ∑ h ∈ I ∩ Sdiag, prof k z h := by
    intro I
    have hsub : I ∩ (Sneg ∪ Spos ∪ Sdiag) ⊆ I := Finset.inter_subset_left
    have hzero : ∀ h ∈ I, h ∉ I ∩ (Sneg ∪ Spos ∪ Sdiag) → prof k z h = 0 := by
      intro h hI hn
      by_contra hnz
      apply hn
      refine Finset.mem_inter.mpr ⟨hI, ?_⟩
      rcases prof_ne_zero_cases hnz with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨i, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [← Finset.sum_subset hsub hzero]
    have heq : I ∩ (Sneg ∪ Spos ∪ Sdiag) = (I ∩ Sneg) ∪ (I ∩ Spos) ∪ (I ∩ Sdiag) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    rw [heq]
    have hd12' : Disjoint (I ∩ Sneg) (I ∩ Spos) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd12
    have hd13' : Disjoint (I ∩ Sneg) (I ∩ Sdiag) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd13
    have hd23' : Disjoint (I ∩ Spos) (I ∩ Sdiag) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd23
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13', hd23'⟩), Finset.sum_union hd12']
    have s1 : (∑ h ∈ I ∩ Sneg, prof k z h) = -((I ∩ Sneg).card : ℤ) := by
      have : ∀ h ∈ I ∩ Sneg, prof k z h = -1 := by
        intro h hh; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hh).2; exact prof_negCell r z
      rw [Finset.sum_congr rfl this]; simp
    have s2 : (∑ h ∈ I ∩ Spos, prof k z h) = ((I ∩ Spos).card : ℤ) := by
      have : ∀ h ∈ I ∩ Spos, prof k z h = 1 := by
        intro h hh; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hh).2; exact prof_posCell r z
      rw [Finset.sum_congr rfl this]; simp
    rw [s1, s2]
  constructor
  · intro hI
    let T : Finset (Cell (4 * k)) := Sneg ∪ P.image diagCell
    let I : Finset (Cell (4 * k)) := Finset.univ.filter (fun a => ∃ h ∈ T, Before a h)
    have hI_closed : ∀ h ∈ I, ∀ a, Before a h → a ∈ I := by
      intro h hh a hah
      obtain ⟨h0, hh0, hh0'⟩ := (Finset.mem_filter.mp hh).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hh0, ?_⟩
      exact ⟨le_trans hah.1 hh0'.1, le_trans hh0'.2 hah.2⟩
    have hle := hI I hI_closed
    rw [hsum_split I] at hle
    have hneg_eq : I ∩ Sneg = Sneg := by
      apply Finset.inter_eq_right.mpr
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Finset.mem_union_left _ hx, le_rfl, le_rfl⟩
    have hpos_eq : I ∩ Spos = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxI, hxP⟩ := Finset.mem_inter.mp hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxP
      obtain ⟨h0, hh0, hbef⟩ := (Finset.mem_filter.mp hxI).2
      have h1 : 3 * k + r.val ≤ h0.1.val := hbef.1
      rcases Finset.mem_union.mp hh0 with hN | hD
      · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hN; dsimp [negCell] at h1; omega
      · obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hD; dsimp [diagCell] at h1; omega
    have hdiag_eq : I ∩ Sdiag = P.image diagCell := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Sdiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxI, i, rfl⟩
        obtain ⟨h0, hh0, hbef⟩ := (Finset.mem_filter.mp hxI).2
        rcases Finset.mem_union.mp hh0 with hN | hD
        · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hN
          have h1 : k + i.val ≤ r'.val := hbef.1; omega
        · obtain ⟨i', hi'P, rfl⟩ := Finset.mem_image.mp hD
          have h1 : k + i.val ≤ k + i'.val := hbef.1
          have h2 : k + i'.val ≤ k + i.val := hbef.2
          have : i = i' := Fin.ext (by omega)
          exact ⟨i', hi'P, by rw [this]⟩
      · rintro ⟨i, hiP, rfl⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, diagCell i,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiP, rfl⟩), le_rfl, le_rfl⟩, i, rfl⟩
    rw [hneg_eq, hpos_eq, hdiag_eq] at hle
    have hcneg : Sneg.card = k - 1 := by
      rw [Finset.card_image_of_injective _ negCell_inj]; simp
    have hsdiag : (∑ h ∈ P.image diagCell, prof k z h) = (P.card : ℤ) := by
      rw [Finset.sum_image (fun a _ b _ h => diagCell_inj h)]
      have : ∀ i ∈ P, prof k z (diagCell i) = 1 := by
        intro i hi; rw [prof_diagCell]; exact (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl this]; simp
    rw [hcneg, hsdiag] at hle
    simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hle
    change P.card < k
    omega
  · intro hPk I hI_closed
    rw [hsum_split I]
    by_cases hpos_ne : (I ∩ Spos).Nonempty
    · obtain ⟨x0, hx0⟩ := hpos_ne
      obtain ⟨hx0I, hx0P⟩ := Finset.mem_inter.mp hx0
      obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp hx0P
      have hneg_eq : I ∩ Sneg = Sneg := by
        apply Finset.inter_eq_right.mpr
        intro x hx
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        have := r.isLt; have := r0.isLt
        exact hI_closed (posCell r0) hx0I (negCell r)
          ⟨Fin.le_def.mpr (by dsimp [negCell, posCell]; omega), Fin.le_def.mpr (by dsimp [negCell, posCell]; omega)⟩
      have hdiag_eq : I ∩ Sdiag = Sdiag := by
        apply Finset.inter_eq_right.mpr
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have := i.isLt; have := r0.isLt
        exact hI_closed (posCell r0) hx0I (diagCell i)
          ⟨Fin.le_def.mpr (by dsimp [diagCell, posCell]; omega), Fin.le_def.mpr (by dsimp [diagCell, posCell]; omega)⟩
      rw [hneg_eq, hdiag_eq]
      have hcneg : Sneg.card = k - 1 := by
        rw [Finset.card_image_of_injective _ negCell_inj]; simp
      have hcpos : (I ∩ Spos).card ≤ k - 1 := by
        calc (I ∩ Spos).card ≤ Spos.card := Finset.card_le_card Finset.inter_subset_right
          _ = k - 1 := by rw [Finset.card_image_of_injective _ posCell_inj]; simp
      have hsdiag : (∑ h ∈ Sdiag, prof k z h) = 0 := by
        rw [Finset.sum_image (fun a _ b _ h => diagCell_inj h)]
        rw [Finset.sum_congr rfl (fun i _ => prof_diagCell i z), htot]
      rw [hcneg, hsdiag]
      omega
    · have hpos_emp : I ∩ Spos = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpos_ne
      rw [hpos_emp, Finset.card_empty, Nat.cast_zero, add_zero]
      by_cases hdiag_ne : (I ∩ Sdiag).Nonempty
      · obtain ⟨x0, hx0⟩ := hdiag_ne
        obtain ⟨hx0I, hx0D⟩ := Finset.mem_inter.mp hx0
        obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hx0D
        have hneg_eq : I ∩ Sneg = Sneg := by
          apply Finset.inter_eq_right.mpr
          intro x hx
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
          have := r.isLt; have := i0.isLt
          exact hI_closed (diagCell i0) hx0I (negCell r)
            ⟨Fin.le_def.mpr (by dsimp [negCell, diagCell]; omega), Fin.le_def.mpr (by dsimp [negCell, diagCell]; omega)⟩
        rw [hneg_eq]
        have hcneg : Sneg.card = k - 1 := by
          rw [Finset.card_image_of_injective _ negCell_inj]; simp
        have hsdiag_le : (∑ h ∈ I ∩ Sdiag, prof k z h) ≤ (P.card : ℤ) := by
          have h1 : (∑ h ∈ I ∩ Sdiag, prof k z h) ≤ ∑ h ∈ I ∩ Sdiag, if h ∈ P.image diagCell then (1 : ℤ) else 0 := by
            apply Finset.sum_le_sum
            intro h hh
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hh).2
            rw [prof_diagCell]
            have hzi := hcube i
            by_cases hi1 : z i = 1
            · have hm : diagCell i ∈ P.image diagCell :=
                Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩, rfl⟩
              rw [if_pos hm, hi1]
            · split_ifs <;> omega
          have h2 : (∑ h ∈ I ∩ Sdiag, if h ∈ P.image diagCell then (1 : ℤ) else 0) ≤
              ∑ h ∈ P.image diagCell, (1 : ℤ) := by
            rw [← Finset.sum_filter]
            have hsub : (I ∩ Sdiag).filter (fun h => h ∈ P.image diagCell) ⊆ P.image diagCell :=
              fun x hx => (Finset.mem_filter.mp hx).2
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
          have h3 : (∑ h ∈ P.image diagCell, (1 : ℤ)) = (P.card : ℤ) := by
            simp [Finset.card_image_of_injective _ diagCell_inj]
          linarith
        rw [hcneg]
        have hPk' : P.card < k := hPk
        omega
      · have hdiag_emp : I ∩ Sdiag = ∅ := Finset.not_nonempty_iff_eq_empty.mp hdiag_ne
        rw [hdiag_emp, Finset.sum_empty]
        omega

lemma possible_prof_iff {k b : ℕ} (hk : 2 ≤ k) (z : Fin (2 * k) → ℤ) :
    possible b 2 (prof k z) ↔
      (∀ i : Fin (2 * k), (z i).natAbs ≤ 1) ∧
      (∑ i : Fin (2 * k), z i) = 0 ∧
      (Finset.univ.filter (fun i : Fin (2 * k) => z i = 1)).card < k := by
  rw [characterization (b := b) (le_refl 2) (prof k z) (prof_separate z)]
  rw [prof_sum_univ, prof_cap_iff]
  constructor
  · rintro ⟨htot, hcube, hideals⟩
    exact ⟨hcube, htot, (prof_ideals_iff hk z htot hcube).mp hideals⟩
  · rintro ⟨hcube, htot, hpk⟩
    exact ⟨htot, hcube, (prof_ideals_iff hk z htot hcube).mpr hpk⟩

end PEqualNP.Outside.L_lib_2421_aux.Part1


namespace PEqualNP.Outside.L_lib_2421_aux.Part2

def arcDef {k : ℕ} (order : Fin (2 * k) ≃ Fin (2 * k)) (start : Fin (2 * k)) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun i : Fin (2 * k) => ((order.symm i).val + 2 * k - start.val) % (2 * k) < k)

def coversDef (k q : ℕ) : Prop :=
  ∃ orders : Fin q → (Fin (2 * k) ≃ Fin (2 * k)),
    ∀ S : Finset (Fin (2 * k)), S.card = k → ∃ j t, arcDef (orders j) t = S

lemma arcDef_card {k : ℕ} (hk : 1 ≤ k) (order : Fin (2 * k) ≃ Fin (2 * k)) (start : Fin (2 * k)) :
    (arcDef order start).card = k := by
  have hbij : (Finset.univ : Finset (Fin k)).card = (arcDef order start).card := by
    apply Finset.card_bij (fun r _ => order ⟨(start.val + r.val) % (2 * k), Nat.mod_lt _ (by omega)⟩)
    · intro r _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.symm_apply_apply]
      dsimp only
      have h1 : ((start.val + r.val) % (2 * k) + 2 * k - start.val) % (2 * k) = r.val := by
        have hs := start.isLt
        have hr := r.isLt
        by_cases hsum : start.val + r.val < 2 * k
        · rw [Nat.mod_eq_of_lt hsum]
          have : start.val + r.val + 2 * k - start.val = r.val + 2 * k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show r.val < 2 * k by omega)]
        · have hmod : (start.val + r.val) % (2 * k) = start.val + r.val - 2 * k := by
            have hlt2 : start.val + r.val - 2 * k < 2 * k := by omega
            have heq : start.val + r.val = (start.val + r.val - 2 * k) + 2 * k := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          rw [hmod]
          have : start.val + r.val - 2 * k + 2 * k - start.val = r.val := by omega
          rw [this, Nat.mod_eq_of_lt (show r.val < 2 * k by omega)]
      rw [h1]
      exact r.isLt
    · intro r1 _ r2 _ heq
      have h1 := order.injective heq
      have hv := congrArg Fin.val h1
      dsimp only at hv
      have hs := start.isLt
      have hr1 := r1.isLt
      have hr2 := r2.isLt
      have hmod_eq : ∀ r : Fin k, (start.val + r.val) % (2 * k) =
          if start.val + r.val < 2 * k then start.val + r.val else start.val + r.val - 2 * k := by
        intro r
        have hr := r.isLt
        by_cases hlt : start.val + r.val < 2 * k
        · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
        · rw [if_neg hlt]
          have hlt2 : start.val + r.val - 2 * k < 2 * k := by omega
          have heq' : start.val + r.val = (start.val + r.val - 2 * k) + 2 * k := by omega
          conv_lhs => rw [heq']
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      rw [hmod_eq r1, hmod_eq r2] at hv
      split_ifs at hv <;> exact Fin.ext (by omega)
    · intro i hi
      have hcond := (Finset.mem_filter.mp hi).2
      let rval := ((order.symm i).val + 2 * k - start.val) % (2 * k)
      refine ⟨⟨rval, hcond⟩, Finset.mem_univ _, ?_⟩
      apply order.symm.injective
      rw [Equiv.symm_apply_apply]
      apply Fin.ext
      dsimp only [rval]
      have hs := start.isLt
      have hx := (order.symm i).isLt
      by_cases hge : start.val ≤ (order.symm i).val
      · have h1 : ((order.symm i).val + 2 * k - start.val) % (2 * k) = (order.symm i).val - start.val := by
          have heq : (order.symm i).val + 2 * k - start.val = ((order.symm i).val - start.val) + 2 * k := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : start.val + ((order.symm i).val - start.val) = (order.symm i).val := by omega
        rw [this, Nat.mod_eq_of_lt hx]
      · have h1 : ((order.symm i).val + 2 * k - start.val) % (2 * k) = (order.symm i).val + 2 * k - start.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have heq : start.val + ((order.symm i).val + 2 * k - start.val) = (order.symm i).val + 2 * k := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  rw [← hbij]; simp

lemma arcDef_compl {k : ℕ} (hk : 1 ≤ k) (order : Fin (2 * k) ≃ Fin (2 * k)) (start : Fin (2 * k)) :
    arcDef order ⟨(start.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ = Finset.univ \ arcDef order start := by
  ext i
  simp only [arcDef, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  have hs := start.isLt
  have hx := (order.symm i).isLt
  set x := (order.symm i).val
  set t := start.val
  have hmod1 : ∀ a b : ℕ, a < 2 * k → b < 2 * k →
      (a + 2 * k - b) % (2 * k) = if b ≤ a then a - b else a + 2 * k - b := by
    intro a b ha hb
    by_cases hle : b ≤ a
    · rw [if_pos hle]
      have heq : a + 2 * k - b = (a - b) + 2 * k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hle, Nat.mod_eq_of_lt (by omega)]
  have ht' : (t + k) % (2 * k) = if t < k then t + k else t - k := by
    by_cases hlt : t < k
    · rw [if_pos hlt, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hlt]
      have heq : t + k = (t - k) + 2 * k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod1 x ((t + k) % (2 * k)) hx (Nat.mod_lt _ (by omega)), hmod1 x t hx hs, ht']
  split_ifs <;> omega

lemma arcDef_inj {k : ℕ} (hk : 1 ≤ k) (order : Fin (2 * k) ≃ Fin (2 * k)) :
    Function.Injective (arcDef order) := by
  intro t1 t2 heq
  have hmem : order t2 ∈ arcDef order t1 := by
    rw [heq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]
    have h1 : (t2.val + 2 * k - t2.val) % (2 * k) = 0 := by
      have : t2.val + 2 * k - t2.val = 2 * k := by omega
      rw [this, Nat.mod_self]
    rw [h1]; omega
  let prev : Fin (2 * k) := ⟨(t2.val + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  have hnot : order prev ∉ arcDef order t1 := by
    rw [heq]
    intro hc
    have hcond := (Finset.mem_filter.mp hc).2
    rw [Equiv.symm_apply_apply] at hcond
    dsimp only [prev] at hcond
    have h2 : t2.val < 2 * k := t2.isLt
    by_cases hz : t2.val = 0
    · rw [hz] at hcond
      have h01 : (0 + 2 * k - 1) % (2 * k) = 2 * k - 1 := by
        simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h01] at hcond
      have h3 : (2 * k - 1 + 2 * k - 0) % (2 * k) = 2 * k - 1 := by
        have heq' : 2 * k - 1 + 2 * k - 0 = (2 * k - 1) + 2 * k := by omega
        rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (show 2 * k - 1 < 2 * k by omega)]
      rw [h3] at hcond; omega
    · have h1 : (t2.val + 2 * k - 1) % (2 * k) = t2.val - 1 := by
        have heq' : t2.val + 2 * k - 1 = (t2.val - 1) + 2 * k := by omega
        rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (show t2.val - 1 < 2 * k by omega)]
      rw [h1] at hcond
      have h3 : (t2.val - 1 + 2 * k - t2.val) % (2 * k) = 2 * k - 1 := by
        have heq' : t2.val - 1 + 2 * k - t2.val = 2 * k - 1 := by omega
        rw [heq', Nat.mod_eq_of_lt (show 2 * k - 1 < 2 * k by omega)]
      rw [h3] at hcond; omega
  have hcond1 := (Finset.mem_filter.mp hmem).2
  rw [Equiv.symm_apply_apply] at hcond1
  have hcond2 : ¬ (((prev.val + 2 * k - t1.val) % (2 * k)) < k) := by
    intro hc
    apply hnot
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]; exact hc
  have hmod1 : ∀ a b : ℕ, a < 2 * k → b < 2 * k →
      (a + 2 * k - b) % (2 * k) = if b ≤ a then a - b else a + 2 * k - b := by
    intro a b ha hb
    by_cases hle : b ≤ a
    · rw [if_pos hle]
      have heq' : a + 2 * k - b = (a - b) + 2 * k := by omega
      rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (show a - b < 2 * k by omega)]
    · rw [if_neg hle, Nat.mod_eq_of_lt (show a + 2 * k - b < 2 * k by omega)]
  have hprev_val : prev.val = if t2.val = 0 then 2 * k - 1 else t2.val - 1 := by
    dsimp only [prev]
    by_cases hz : t2.val = 0
    · rw [if_pos hz, hz]; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg hz]
      have heq' : t2.val + 2 * k - 1 = (t2.val - 1) + 2 * k := by omega
      rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (show t2.val - 1 < 2 * k by omega)]
  rw [hmod1 t2.val t1.val t2.isLt t1.isLt] at hcond1
  rw [hmod1 prev.val t1.val prev.isLt t1.isLt, hprev_val] at hcond2
  have ht1 := t1.isLt
  have ht2 := t2.isLt
  apply Fin.ext
  split_ifs at hcond1 hcond2 <;> omega

lemma arcDef_comp {k : ℕ} (order σ : Fin (2 * k) ≃ Fin (2 * k)) (t : Fin (2 * k)) :
    arcDef (order.trans σ) t = (arcDef order t).map σ.toEmbedding := by
  ext i
  simp only [arcDef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h
    refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
    simpa [Equiv.symm_trans_apply] using h
  · rintro ⟨j, hj, rfl⟩
    simpa [Equiv.symm_trans_apply] using hj

lemma exists_perm_map_set {k : ℕ} {S1 S2 : Finset (Fin (2 * k))}
    (h1 : S1.card = k) (h2 : S2.card = k) :
    ∃ σ : Fin (2 * k) ≃ Fin (2 * k), S1.map σ.toEmbedding = S2 := by
  classical
  have hc1 : Fintype.card {x : Fin (2 * k) // x ∈ S1} = Fintype.card {x : Fin (2 * k) // x ∈ S2} := by
    simp [h1, h2]
  have hc2 : Fintype.card {x : Fin (2 * k) // x ∉ S1} = Fintype.card {x : Fin (2 * k) // x ∉ S2} := by
    have ha : Fintype.card {x : Fin (2 * k) // x ∉ S1} = (Finset.univ \ S1).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    have hb : Fintype.card {x : Fin (2 * k) // x ∉ S2} = (Finset.univ \ S2).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [ha, hb, Finset.card_sdiff, Finset.card_sdiff]
    simp [Finset.inter_eq_left.mpr (Finset.subset_univ _), h1, h2]
  let e1 : {x : Fin (2 * k) // x ∈ S1} ≃ {x : Fin (2 * k) // x ∈ S2} := Fintype.equivOfCardEq hc1
  let e2 : {x : Fin (2 * k) // x ∉ S1} ≃ {x : Fin (2 * k) // x ∉ S2} := Fintype.equivOfCardEq hc2
  let σ : Fin (2 * k) ≃ Fin (2 * k) :=
    { toFun := fun x => if hx : x ∈ S1 then (e1 ⟨x, hx⟩).val else (e2 ⟨x, hx⟩).val
      invFun := fun y => if hy : y ∈ S2 then (e1.symm ⟨y, hy⟩).val else (e2.symm ⟨y, hy⟩).val
      left_inv := fun x => by
        dsimp only
        by_cases hx : x ∈ S1
        · rw [dif_pos hx, dif_pos (e1 ⟨x, hx⟩).property]
          simp
        · rw [dif_neg hx, dif_neg (e2 ⟨x, hx⟩).property]
          simp
      right_inv := fun y => by
        dsimp only
        by_cases hy : y ∈ S2
        · rw [dif_pos hy, dif_pos (e1.symm ⟨y, hy⟩).property]
          simp
        · rw [dif_neg hy, dif_neg (e2.symm ⟨y, hy⟩).property]
          simp }
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [σ, hx]
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).property, ?_⟩
    simp [σ]

lemma greedy_harmonic {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    (P : Finset β) (C : α → Finset β) (k : ℕ)
    (hsub : ∀ a, C a ⊆ P)
    (hcard : ∀ a, (C a).card = k)
    (hcov : ∀ x ∈ P, ∃ a, x ∈ C a) :
    ∃ (g : ℕ) (seq : Fin g → α) (w : β → ℚ),
      (∀ x ∈ P, ∃ j : Fin g, x ∈ C (seq j)) ∧
      (∑ x ∈ P, w x) = (g : ℚ) ∧
      ∀ a : α, (∑ x ∈ C a, w x) ≤ ∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ) := by
  classical
  have hind : ∀ m : ℕ, ∀ U : Finset β, U ⊆ P → U.card = m →
      ∃ (g : ℕ) (seq : Fin g → α) (w : β → ℚ),
        (∀ x ∈ U, ∃ j : Fin g, x ∈ C (seq j)) ∧
        (∀ x ∉ U, w x = 0) ∧
        (∑ x ∈ U, w x) = (g : ℚ) ∧
        ∀ a : α, (∑ x ∈ C a ∩ U, w x) ≤
          ∑ j ∈ Finset.range (C a ∩ U).card, (1 : ℚ) / ((j + 1 : ℕ) : ℚ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro U hUP hUcard
      by_cases hUemp : U = ∅
      · subst hUemp
        refine ⟨0, Fin.elim0, fun _ => 0, fun _ h => by simp at h, fun _ _ => rfl, by simp, fun a => by simp⟩
      · have hUne : U.Nonempty := Finset.nonempty_of_ne_empty hUemp
        obtain ⟨a0, _, ha0max⟩ := Finset.exists_max_image (Finset.univ : Finset α) (fun a => (C a ∩ U).card)
          Finset.univ_nonempty
        let d := (C a0 ∩ U).card
        have hd_pos : 0 < d := by
          obtain ⟨x0, hx0⟩ := hUne
          obtain ⟨a1, ha1⟩ := hcov x0 (hUP hx0)
          have h1 : 1 ≤ (C a1 ∩ U).card := Finset.card_pos.mpr ⟨x0, Finset.mem_inter.mpr ⟨ha1, hx0⟩⟩
          have h2 : (C a1 ∩ U).card ≤ d := ha0max a1 (Finset.mem_univ _)
          omega
        let U' := U \ C a0
        have hU'P : U' ⊆ P := Finset.Subset.trans Finset.sdiff_subset hUP
        have hU'card : U'.card + d = U.card := by
          have := Finset.card_sdiff_add_card_inter U (C a0)
          rwa [Finset.inter_comm] at this
        have hlt : U'.card < m := by omega
        obtain ⟨g', seq', w', hcov', hw'0, hsum', hbound'⟩ := ih U'.card hlt U' hU'P rfl
        let w : β → ℚ := fun x => if x ∈ C a0 ∩ U then (1 : ℚ) / (d : ℚ) else w' x
        refine ⟨g' + 1, Fin.cons a0 seq', w, ?_, ?_, ?_, ?_⟩
        · intro x hx
          by_cases hxa : x ∈ C a0
          · exact ⟨0, by simpa using hxa⟩
          · obtain ⟨j, hj⟩ := hcov' x (Finset.mem_sdiff.mpr ⟨hx, hxa⟩)
            refine ⟨j.succ, ?_⟩
            rw [Fin.cons_succ]
            exact hj
        · intro x hx
          have hn1 : x ∉ C a0 ∩ U := fun h => hx (Finset.mem_inter.mp h).2
          have hn2 : x ∉ U' := fun h => hx (Finset.mem_sdiff.mp h).1
          dsimp only [w]
          rw [if_neg hn1]
          exact hw'0 x hn2
        · have hunion : (C a0 ∩ U) ∪ U' = U := by
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, U']; tauto
          have hdisj : Disjoint (C a0 ∩ U) U' := by
            rw [Finset.disjoint_left]; intro x h1 h2
            exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
          rw [← hunion, Finset.sum_union hdisj]
          have s1 : (∑ x ∈ C a0 ∩ U, w x) = 1 := by
            have : ∀ x ∈ C a0 ∩ U, w x = (1 : ℚ) / (d : ℚ) := fun x hx => if_pos hx
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
            have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            change (d : ℚ) * (1 / (d : ℚ)) = 1
            field_simp [hd0]
          have s2 : (∑ x ∈ U', w x) = (g' : ℚ) := by
            have : ∀ x ∈ U', w x = w' x := by
              intro x hx
              have hn : x ∉ C a0 ∩ U := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).1
              exact if_neg hn
            rw [Finset.sum_congr rfl this, hsum']
          rw [s1, s2, Nat.cast_add, Nat.cast_one]
          ring
        · intro a
          let A1 := C a ∩ (C a0 ∩ U)
          let A2 := C a ∩ U'
          have hunion : A1 ∪ A2 = C a ∩ U := by
            ext x; simp only [A1, A2, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, U']; tauto
          have hdisj : Disjoint A1 A2 := by
            rw [Finset.disjoint_left]; intro x h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).1
          conv_lhs => rw [← hunion, Finset.sum_union hdisj]
          have hs1 : (∑ x ∈ A1, w x) = (A1.card : ℚ) * ((1 : ℚ) / (d : ℚ)) := by
            have : ∀ x ∈ A1, w x = (1 : ℚ) / (d : ℚ) := fun x hx => if_pos (Finset.mem_inter.mp hx).2
            rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
          have hs2 : (∑ x ∈ A2, w x) = ∑ x ∈ A2, w' x := by
            apply Finset.sum_congr rfl
            intro x hx
            have hn : x ∉ C a0 ∩ U := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 (Finset.mem_inter.mp h).1
            exact if_neg hn
          rw [hs1, hs2]
          set n := (C a ∩ U).card
          set n' := A2.card
          have hcard_eq : A1.card + n' = n := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hle_d : n ≤ d := ha0max a (Finset.mem_univ _)
          have hb2 : (∑ x ∈ A2, w' x) ≤ ∑ j ∈ Finset.range n', (1 : ℚ) / ((j + 1 : ℕ) : ℚ) := hbound' a
          have hsplit_range : (∑ j ∈ Finset.range n, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) =
              (∑ j ∈ Finset.range n', (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) +
              (∑ j ∈ Finset.Ico n' n, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) := by
            have h1 := Finset.sum_range_add_sum_Ico (fun j => (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) (by omega : n' ≤ n)
            exact h1.symm
          rw [hsplit_range]
          have hico : (A1.card : ℚ) * ((1 : ℚ) / (d : ℚ)) ≤
              ∑ j ∈ Finset.Ico n' n, (1 : ℚ) / ((j + 1 : ℕ) : ℚ) := by
            have hcard_ico : (Finset.Ico n' n).card = A1.card := by
              rw [Nat.card_Ico]; omega
            have h1 : (A1.card : ℚ) * ((1 : ℚ) / (d : ℚ)) = ∑ _j ∈ Finset.Ico n' n, (1 : ℚ) / (d : ℚ) := by
              rw [Finset.sum_const, hcard_ico, nsmul_eq_mul]
            rw [h1]
            apply Finset.sum_le_sum
            intro j hj
            have hjlt : j < n := (Finset.mem_Ico.mp hj).2
            have hjd : (j + 1 : ℕ) ≤ d := by omega
            have hpos1 : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
            have hpos2 : (0 : ℚ) < (d : ℚ) := by positivity
            exact one_div_le_one_div_of_le hpos1 (Nat.cast_le.mpr hjd)
          linarith
  obtain ⟨g, seq, w, hcovP, _, hsumP, hbP⟩ := hind P.card P Finset.Subset.rfl rfl
  refine ⟨g, seq, w, hcovP, hsumP, fun a => ?_⟩
  have h1 := hbP a
  rw [Finset.inter_eq_left.mpr (hsub a), hcard a] at h1
  exact h1

lemma exists_h_bounds (k : ℕ) (hk : 2 ≤ k) :
    ∃ h : ℕ, coversDef k h ∧ (∀ q, coversDef k q → h ≤ q) ∧
      Nat.choose (2 * k) k ≤ 2 * k * h ∧
      ((2 * k * h : ℕ) : ℚ) ≤ ((Nat.choose (2 * k) k : ℕ) : ℚ) *
        (∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) := by
  classical
  let I := Fin (2 * k)
  let z0 : I := ⟨0, by omega⟩
  let AllK : Finset (Finset I) := (Finset.univ : Finset I).powersetCard k
  let P : Finset (Finset I) := AllK.filter (fun S => z0 ∈ S)
  let covSet : (I ≃ I) → Finset (Finset I) := fun o => P.filter (fun S => ∃ t : I, arcDef o t = S)
  have hcov_sub : ∀ o : I ≃ I, covSet o ⊆ P := fun o => Finset.filter_subset _ _
  have hcov_card : ∀ o : I ≃ I, (covSet o).card = k := by
    intro o
    let a0 := (o.symm z0).val
    have hbij : (Finset.univ : Finset (Fin k)).card = (covSet o).card := by
      apply Finset.card_bij (fun r _ =>
        arcDef o ⟨(a0 + 2 * k - r.val) % (2 * k), Nat.mod_lt _ (by omega)⟩)
      · intro r _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, arcDef_card (by omega) o _⟩, ?_⟩,
          ⟨⟨(a0 + 2 * k - r.val) % (2 * k), Nat.mod_lt _ (by omega)⟩, rfl⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change (a0 + 2 * k - (a0 + 2 * k - r.val) % (2 * k)) % (2 * k) < k
        have ha : a0 < 2 * k := (o.symm z0).isLt
        have hr : r.val < k := r.isLt
        have hm : (a0 + 2 * k - (a0 + 2 * k - r.val) % (2 * k)) % (2 * k) = r.val := by
          by_cases hle : r.val ≤ a0
          · have h1 : (a0 + 2 * k - r.val) % (2 * k) = a0 - r.val := by
              have heq : a0 + 2 * k - r.val = (a0 - r.val) + 2 * k := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1]
            have heq : a0 + 2 * k - (a0 - r.val) = r.val + 2 * k := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have h1 : (a0 + 2 * k - r.val) % (2 * k) = a0 + 2 * k - r.val := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have heq : a0 + 2 * k - (a0 + 2 * k - r.val) = r.val := by omega
            rw [heq, Nat.mod_eq_of_lt (by omega)]
        rw [hm]; exact hr
      · intro r1 _ r2 _ heq
        have ht := arcDef_inj (by omega) o heq
        have hv := congrArg Fin.val ht
        dsimp only at hv
        have ha : a0 < 2 * k := (o.symm z0).isLt
        have hr1 : r1.val < k := r1.isLt
        have hr2 : r2.val < k := r2.isLt
        have hmod : ∀ r : Fin k, (a0 + 2 * k - r.val) % (2 * k) =
            if r.val ≤ a0 then a0 - r.val else a0 + 2 * k - r.val := by
          intro r
          by_cases hle : r.val ≤ a0
          · rw [if_pos hle]
            have heq' : a0 + 2 * k - r.val = (a0 - r.val) + 2 * k := by omega
            rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hle, Nat.mod_eq_of_lt (by omega)]
        rw [hmod r1, hmod r2] at hv
        split_ifs at hv <;> exact Fin.ext (by omega)
      · intro S hS
        obtain ⟨hSP, t, rfl⟩ := Finset.mem_filter.mp hS
        have hz_mem : z0 ∈ arcDef o t := (Finset.mem_filter.mp hSP).2
        have hcond : (a0 + 2 * k - t.val) % (2 * k) < k := (Finset.mem_filter.mp hz_mem).2
        refine ⟨⟨(a0 + 2 * k - t.val) % (2 * k), hcond⟩, Finset.mem_univ _, ?_⟩
        congr 1
        apply Fin.ext
        dsimp only
        have ha : a0 < 2 * k := (o.symm z0).isLt
        have ht : t.val < 2 * k := t.isLt
        by_cases hle : t.val ≤ a0
        · have h1 : (a0 + 2 * k - t.val) % (2 * k) = a0 - t.val := by
            have heq' : a0 + 2 * k - t.val = (a0 - t.val) + 2 * k := by omega
            rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have heq' : a0 + 2 * k - (a0 - t.val) = t.val + 2 * k := by omega
          rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt ht]
        · have h1 : (a0 + 2 * k - t.val) % (2 * k) = a0 + 2 * k - t.val := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have heq' : a0 + 2 * k - (a0 + 2 * k - t.val) = t.val := by omega
          rw [heq', Nat.mod_eq_of_lt ht]
    rw [← hbij]; simp
  have hcov_every : ∀ S ∈ P, ∃ o : I ≃ I, S ∈ covSet o := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    let S0 : Finset I := arcDef (Equiv.refl I) z0
    have hS0card : S0.card = k := arcDef_card (by omega) (Equiv.refl I) z0
    obtain ⟨σ, hσ⟩ := exists_perm_map_set hS0card hScard
    refine ⟨σ, Finset.mem_filter.mpr ⟨hS, z0, ?_⟩⟩
    have h1 := arcDef_comp (Equiv.refl I) σ z0
    rw [Equiv.refl_trans] at h1
    simpa [S0, hσ] using h1
  have hP_card : 2 * P.card = Nat.choose (2 * k) k := by
    have hAll : AllK.card = Nat.choose (2 * k) k := by
      simp [AllK, I]
    have hcomp_card : (AllK \ P).card = P.card := by
      apply Finset.card_bij (fun S _ => Finset.univ \ S)
      · intro S hS
        have h1 := Finset.mem_sdiff.mp hS
        have hScard : S.card = k := (Finset.mem_powersetCard.mp h1.1).2
        have hnot : z0 ∉ S := fun hz => h1.2 (Finset.mem_filter.mpr ⟨h1.1, hz⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
        simp [I, hScard]; omega
      · intro S1 _ S2 _ heq
        have h1 : Finset.univ \ (Finset.univ \ S1) = Finset.univ \ (Finset.univ \ S2) := congrArg (Finset.univ \ ·) heq
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h1
      · intro S hS
        have h1 := Finset.mem_filter.mp hS
        have hScard : S.card = k := (Finset.mem_powersetCard.mp h1.1).2
        refine ⟨Finset.univ \ S, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩,
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)⟩
        · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
          simp [I, hScard]; omega
        · intro hc
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).2).2 h1.2
    have hsub : P ⊆ AllK := Finset.filter_subset _ _
    have hsum := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨g, seq, w, hseq_cov, hsum_w, hbound_w⟩ := greedy_harmonic P covSet k hcov_sub hcov_card hcov_every
  have hcov_g : coversDef k g := by
    refine ⟨seq, fun S hScard => ?_⟩
    by_cases hz : z0 ∈ S
    · have hSP : S ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, hz⟩
      obtain ⟨j, hj⟩ := hseq_cov S hSP
      obtain ⟨_, t, ht⟩ := Finset.mem_filter.mp hj
      exact ⟨j, t, ht⟩
    · let S' := Finset.univ \ S
      have hS'card : S'.card = k := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
        simp [I, hScard]; omega
      have hS'P : S' ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'card⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩
      obtain ⟨j, hj⟩ := hseq_cov S' hS'P
      obtain ⟨_, t, ht⟩ := Finset.mem_filter.mp hj
      refine ⟨j, ⟨(t.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩, ?_⟩
      rw [arcDef_compl (by omega), ht]
      exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
  have hex : ∃ q, coversDef k q := ⟨g, hcov_g⟩
  let h := Nat.find hex
  have hh_cov : coversDef k h := Nat.find_spec hex
  have hh_min : ∀ q, coversDef k q → h ≤ q := fun q hq => Nat.find_min' hex hq
  have hlb : Nat.choose (2 * k) k ≤ 2 * k * h := by
    obtain ⟨orders, hord⟩ := hh_cov
    have hsub : AllK ⊆ (Finset.univ : Finset (Fin h × I)).image (fun p => arcDef (orders p.1) p.2) := by
      intro S hS
      obtain ⟨j, t, hjt⟩ := hord S (Finset.mem_powersetCard.mp hS).2
      exact Finset.mem_image.mpr ⟨(j, t), Finset.mem_univ _, hjt⟩
    calc Nat.choose (2 * k) k = AllK.card := by simp [AllK, I]
      _ ≤ ((Finset.univ : Finset (Fin h × I)).image (fun p => arcDef (orders p.1) p.2)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin h × I)).card := Finset.card_image_le
      _ = 2 * k * h := by simp [I]; ring
  have hub : ((2 * k * h : ℕ) : ℚ) ≤ ((Nat.choose (2 * k) k : ℕ) : ℚ) *
      (∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) := by
    have hPne : P.Nonempty := by
      let S0 := arcDef (Equiv.refl I) z0
      have hz0 : z0 ∈ S0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change (0 + 2 * k - 0) % (2 * k) < k
        simp; omega
      exact ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, arcDef_card (by omega) _ _⟩, hz0⟩⟩
    obtain ⟨Sref, hSref⟩ := hPne
    let freq : Finset I → ℕ := fun S => (Finset.univ.filter (fun o : I ≃ I => S ∈ covSet o)).card
    have hfreq_eq : ∀ S ∈ P, freq S = freq Sref := by
      intro S hS
      have hSc : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      have hRc : Sref.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSref).1).2
      obtain ⟨σ, hσ⟩ := exists_perm_map_set hSc hRc
      apply Finset.card_bij (fun o _ => o.trans σ)
      · intro o ho
        obtain ⟨_, t, ht⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ho).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hSref, t, ?_⟩⟩
        rw [arcDef_comp, ht, hσ]
      · intro o1 _ o2 _ heq
        exact Equiv.ext fun x => σ.injective (Equiv.congr_fun heq x)
      · intro o ho
        obtain ⟨_, t, ht⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ho).2
        refine ⟨o.trans σ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hS, t, ?_⟩⟩, ?_⟩
        · rw [arcDef_comp, ht]
          ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨y, hy, rfl⟩
            rw [← hσ] at hy
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
            simpa using hz
          · intro hx
            exact ⟨σ x, by rw [← hσ]; exact Finset.mem_map.mpr ⟨x, hx, rfl⟩, σ.symm_apply_apply x⟩
        · ext x; simp
    let c0 := freq Sref
    let Nperm := Fintype.card (I ≃ I)
    have hdc1 : c0 * P.card = Nperm * k := by
      have h1 : (∑ o : I ≃ I, ∑ S ∈ P, if S ∈ covSet o then (1 : ℕ) else 0) = Nperm * k := by
        have hinner : ∀ o : I ≃ I, (∑ S ∈ P, if S ∈ covSet o then (1 : ℕ) else 0) = k := by
          intro o
          rw [← Finset.sum_filter]
          have : P.filter (fun S => S ∈ covSet o) = covSet o := by
            ext S; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hcov_sub o h, h⟩⟩
          rw [this, Finset.sum_const, smul_eq_mul, mul_one, hcov_card o]
        simp [hinner, Nperm]
      have h2 : (∑ o : I ≃ I, ∑ S ∈ P, if S ∈ covSet o then (1 : ℕ) else 0) = P.card * c0 := by
        rw [Finset.sum_comm]
        have hinner : ∀ S ∈ P, (∑ o : I ≃ I, if S ∈ covSet o then (1 : ℕ) else 0) = c0 := by
          intro S hS
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          exact hfreq_eq S hS
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
      rw [Nat.mul_comm c0 P.card]
      linarith
    have hdc2 : (c0 : ℚ) * (g : ℚ) ≤ (Nperm : ℚ) * (∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) := by
      have h1 : (∑ o : I ≃ I, ∑ S ∈ covSet o, w S) ≤
          (Nperm : ℚ) * (∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) := by
        calc (∑ o : I ≃ I, ∑ S ∈ covSet o, w S)
            ≤ ∑ _o : I ≃ I, ∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ) :=
              Finset.sum_le_sum (fun o _ => hbound_w o)
          _ = (Nperm : ℚ) * (∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h2 : (∑ o : I ≃ I, ∑ S ∈ covSet o, w S) = (c0 : ℚ) * (g : ℚ) := by
        have hrew : ∀ o : I ≃ I, (∑ S ∈ covSet o, w S) = ∑ S ∈ P, if S ∈ covSet o then w S else 0 := by
          intro o
          rw [← Finset.sum_filter]
          congr 1; ext S
          exact ⟨fun h => Finset.mem_filter.mpr ⟨hcov_sub o h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
        simp_rw [hrew]
        rw [Finset.sum_comm]
        have hinner : ∀ S ∈ P, (∑ o : I ≃ I, if S ∈ covSet o then w S else 0) = (c0 : ℚ) * w S := by
          intro S hS
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1; exact Nat.cast_inj.mpr (hfreq_eq S hS)
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hsum_w]
      linarith
    have hhg : h ≤ g := hh_min g hcov_g
    have hNpos : (0 : ℚ) < (Nperm : ℚ) := by
      have : 0 < Nperm := Fintype.card_pos_iff.mpr ⟨Equiv.refl I⟩
      exact Nat.cast_pos.mpr this
    have hmul : (Nperm : ℚ) * ((2 * k * g : ℕ) : ℚ) ≤
        (Nperm : ℚ) * (((Nat.choose (2 * k) k : ℕ) : ℚ) * (∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ))) := by
      have hM : ((Nat.choose (2 * k) k : ℕ) : ℚ) = 2 * (P.card : ℚ) := by
        have := congrArg (fun n : ℕ => (n : ℚ)) hP_card
        push_cast at this
        exact this.symm
      have hC : (c0 : ℚ) * (P.card : ℚ) = (Nperm : ℚ) * (k : ℚ) := by
        have := congrArg (fun n : ℕ => (n : ℚ)) hdc1
        push_cast at this
        exact this
      have hP0 : (0 : ℚ) ≤ (2 * (P.card : ℚ)) := by positivity
      have hstep := mul_le_mul_of_nonneg_left hdc2 hP0
      have hlhs : 2 * (P.card : ℚ) * ((c0 : ℚ) * (g : ℚ)) = (Nperm : ℚ) * ((2 * k * g : ℕ) : ℚ) := by
        push_cast
        calc 2 * (P.card : ℚ) * ((c0 : ℚ) * (g : ℚ))
            = 2 * ((c0 : ℚ) * (P.card : ℚ)) * (g : ℚ) := by ring
          _ = 2 * ((Nperm : ℚ) * (k : ℚ)) * (g : ℚ) := by rw [hC]
          _ = (Nperm : ℚ) * (2 * (k : ℚ) * (g : ℚ)) := by ring
      have hrhs : 2 * (P.card : ℚ) * ((Nperm : ℚ) * (∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ))) =
          (Nperm : ℚ) * (((Nat.choose (2 * k) k : ℕ) : ℚ) * (∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ))) := by
        rw [hM]; ring
      linarith
    have hg_bound : ((2 * k * g : ℕ) : ℚ) ≤ ((Nat.choose (2 * k) k : ℕ) : ℚ) *
        (∑ j ∈ Finset.range k, (1 : ℚ) / ((j + 1 : ℕ) : ℚ)) := le_of_mul_le_mul_left hmul hNpos
    have hle_cast : ((2 * k * h : ℕ) : ℚ) ≤ ((2 * k * g : ℕ) : ℚ) := by
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left (2 * k) hhg)
    linarith
  exact ⟨h, hh_cov, hh_min, hlb, hub⟩

end PEqualNP.Outside.L_lib_2421_aux.Part2


namespace PEqualNP.Outside.L_lib_2421_aux.Part3

open PEqualNP.Outside.L_lib_2421_aux.Part2

def cubeDef {k : ℕ} (z : Fin (2 * k) → ℤ) : Prop :=
  ∀ i : Fin (2 * k), (z i).natAbs ≤ 1

def totalDef {k : ℕ} (z : Fin (2 * k) → ℤ) : ℤ :=
  ∑ i : Fin (2 * k), z i

def validVec {k : ℕ} (z : Fin (2 * k) → ℤ) : Prop :=
  cubeDef z ∧ totalDef z = 0 ∧ (Finset.univ.filter (fun i : Fin (2 * k) => z i = 1)).card < k

def Feas {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H : Fin N → ℤ) : Prop :=
  ∀ u v c, bound u v = some c → H v - H u ≤ c

def singleDef {k : ℕ} (A : (Fin (2 * k) → ℤ) → Prop) : Prop :=
  ∃ (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
    (src dst : Fin (2 * k) → Fin N) (shift : Fin (2 * k) → ℤ), ∀ z, A z ↔
      ∃ H : Fin N → ℤ, Feas bound H ∧ ∀ i, z i = shift i + H (dst i) - H (src i)

lemma feas_shift {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H : Fin N → ℤ)
    (hH : Feas bound H) (c : ℤ) : Feas bound (fun v => H v + c) := by
  intro u v d hd; have := hH u v d hd; show H v + c - (H u + c) ≤ d; omega

lemma feas_inf {N : ℕ} {ι : Type} (bound : Fin N → Fin N → Option ℤ)
    (s : Finset ι) (hs : s.Nonempty) (G : ι → Fin N → ℤ) (hG : ∀ j ∈ s, Feas bound (G j)) :
    Feas bound (fun v => s.inf' hs (fun j => G j v)) := by
  intro u v d hd
  obtain ⟨j0, hj0, he⟩ := Finset.exists_mem_eq_inf' hs (fun j => G j u)
  have h1 : s.inf' hs (fun j => G j v) ≤ G j0 v := Finset.inf'_le (fun j => G j v) hj0
  have h2 := hG j0 hj0 u v d hd
  show s.inf' hs (fun j => G j v) - s.inf' hs (fun j => G j u) ≤ d
  rw [he]; linarith

lemma feas_sup {N : ℕ} {ι : Type} (bound : Fin N → Fin N → Option ℤ)
    (s : Finset ι) (hs : s.Nonempty) (G : ι → Fin N → ℤ) (hG : ∀ j ∈ s, Feas bound (G j)) :
    Feas bound (fun v => s.sup' hs (fun j => G j v)) := by
  intro u v d hd
  obtain ⟨j0, hj0, he⟩ := Finset.exists_mem_eq_sup' hs (fun j => G j v)
  have h1 : G j0 u ≤ s.sup' hs (fun j => G j u) := Finset.le_sup' (fun j => G j u) hj0
  have h2 := hG j0 hj0 u v d hd
  show s.sup' hs (fun j => G j v) - s.sup' hs (fun j => G j u) ≤ d
  rw [he]; linarith

lemma lattice {N n : ℕ} (hn : 0 < n) (bound : Fin N → Fin N → Option ℤ)
    (a : Fin n → Fin N) (g : Fin n → ℤ)
    (h : ∀ i j : Fin n, ∃ H : Fin N → ℤ, Feas bound H ∧ H (a j) - H (a i) ≤ g j - g i) :
    ∃ H : Fin N → ℤ, Feas bound H ∧ ∀ j, H (a j) = g j := by
  choose G hG1 hG2 using h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨G', hG', e1, e2⟩ : ∃ G' : Fin n → Fin n → Fin N → ℤ,
      (∀ i j, Feas bound (G' i j)) ∧ (∀ i j, G' i j (a i) = g i) ∧
      (∀ i j, G' i j (a j) ≤ g j) := by
    refine ⟨fun i j v => G i j v + (g i - G i j (a i)),
      fun i j => feas_shift bound _ (hG1 i j) _, ?_, ?_⟩
    · intro i j; show G i j (a i) + (g i - G i j (a i)) = g i; omega
    · intro i j; have := hG2 i j; show G i j (a j) + (g i - G i j (a i)) ≤ g j; omega
  obtain ⟨K, hK, k1, k2⟩ : ∃ K : Fin n → Fin N → ℤ,
      (∀ i, Feas bound (K i)) ∧ (∀ i, K i (a i) = g i) ∧ (∀ i j, K i (a j) ≤ g j) := by
    refine ⟨fun i v => Finset.univ.inf' hne (fun j => G' i j v),
      fun i => feas_inf bound _ hne _ (fun j _ => hG' i j), ?_, ?_⟩
    · intro i
      apply le_antisymm
      · exact (Finset.inf'_le (fun j => G' i j (a i)) (Finset.mem_univ i)).trans (le_of_eq (e1 i i))
      · apply Finset.le_inf'; intro j _; exact le_of_eq (e1 i j).symm
    · intro i j
      exact (Finset.inf'_le (fun j' => G' i j' (a j)) (Finset.mem_univ j)).trans (e2 i j)
  refine ⟨fun v => Finset.univ.sup' hne (fun i => K i v),
    feas_sup bound _ hne _ (fun i _ => hK i), ?_⟩
  intro j
  apply le_antisymm
  · apply Finset.sup'_le; intro i _; exact k2 i j
  · exact (le_of_eq (k1 j).symm).trans (Finset.le_sup' (fun i => K i (a j)) (Finset.mem_univ j))

lemma raise {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H0 : Fin N → ℤ)
    (h0 : Feas bound H0) (χ : Fin N → ℤ) (h01 : ∀ v, χ v = 0 ∨ χ v = 1)
    (hc : ∀ u v c, bound u v = some c → H0 v - H0 u = c → χ v = 1 → χ u = 1) :
    Feas bound (fun v => H0 v + χ v) := by
  intro u v c hb
  have h1 := h0 u v c hb
  have h2 := hc u v c hb
  show H0 v + χ v - (H0 u + χ u) ≤ c
  by_cases ht : H0 v - H0 u = c
  · have h3 := h2 ht
    rcases h01 u with hu | hu <;> rcases h01 v with hv | hv <;> first | omega | (have := h3 hv; omega)
  · rcases h01 u with hu | hu <;> rcases h01 v with hv | hv <;> omega

def Tight {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H0 : Fin N → ℤ) (u v : Fin N) : Prop :=
  ∃ c, bound u v = some c ∧ H0 v - H0 u = c

lemma tight_path {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H0 H : Fin N → ℤ)
    (hH : Feas bound H) {u w : Fin N}
    (h : Relation.ReflTransGen (Tight bound H0) u w) : H w - H u ≤ H0 w - H0 u := by
  induction h with
  | refl => omega
  | tail _ hbc ih =>
    obtain ⟨c, hc1, hc2⟩ := hbc
    have := hH _ _ c hc1
    omega

lemma walk_sum {n N : ℕ} (src dst : Fin n → Fin N) (shift : Fin n → ℤ)
    (o : ℕ → Fin n) (κ : ℕ → ℤ) (H : Fin N → ℤ)
    (hκ : ∀ k, H (dst (o k)) - H (src (o (k + 1))) = κ k) (j : ℕ) :
    (∑ k ∈ Finset.range j, (shift (o k) + H (dst (o k)) - H (src (o k)))) =
      (∑ k ∈ Finset.range j, (shift (o k) + κ k)) + H (src (o j)) - H (src (o 0)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have := hκ j
    omega

lemma cycle_exists {α : Type} [Finite α] [Nonempty α] (f : α → α) :
    ∃ (p : α) (m : ℕ), 0 < m ∧ f^[m] p = p ∧
      ∀ a b, a < m → b < m → f^[a] p = f^[b] p → a = b := by
  obtain ⟨i0⟩ := ‹Nonempty α›
  obtain ⟨a, b, hab, hne⟩ : ∃ a b : ℕ, f^[a] i0 = f^[b] i0 ∧ a ≠ b := by
    by_contra hc
    apply not_injective_infinite_finite (fun k : ℕ => f^[k] i0)
    intro a b hab
    by_contra hne
    exact hc ⟨a, b, hab, hne⟩
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (by omega)
  have hper : Function.IsPeriodicPt f (b - a) (f^[a] i0) := by
    show f^[b - a] (f^[a] i0) = f^[a] i0
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, ← hab]
  refine ⟨f^[a] i0, Function.minimalPeriod f (f^[a] i0),
    hper.minimalPeriod_pos (by omega), Function.iterate_minimalPeriod, ?_⟩
  intro x y hx hy hxy
  exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hx) (Set.mem_Iio.2 hy) hxy

lemma next_exists_cube {k N : ℕ} (bound : Fin N → Fin N → Option ℤ)
    (src dst : Fin (2 * k) → Fin N) (shift : Fin (2 * k) → ℤ)
    (A : (Fin (2 * k) → ℤ) → Prop)
    (hA : ∀ z, A z ↔ ∃ H : Fin N → ℤ, Feas bound H ∧ ∀ i, z i = shift i + H (dst i) - H (src i))
    (hbal : ∀ z, cubeDef z → A z → totalDef z = 0)
    (H0 : Fin N → ℤ) (h0 : Feas bound H0) (h0z : ∀ i, shift i + H0 (dst i) - H0 (src i) = 0)
    (i : Fin (2 * k)) :
    ∃ j, ∀ H, Feas bound H → H (dst i) - H (src j) = H0 (dst i) - H0 (src j) := by
  classical
  have key : ∀ χ : Fin N → ℤ, (∀ v, χ v = 0 ∨ χ v = 1) →
      (∀ u v c, bound u v = some c → H0 v - H0 u = c → χ v = 1 → χ u = 1) →
      (∑ t : Fin (2 * k), χ (dst t)) = ∑ t : Fin (2 * k), χ (src t) := by
    intro χ h01 hc
    have hf := raise bound H0 h0 χ h01 hc
    let z' : Fin (2 * k) → ℤ := fun t => shift t + (H0 (dst t) + χ (dst t)) - (H0 (src t) + χ (src t))
    have hz'_eq : ∀ t, z' t = χ (dst t) - χ (src t) := by
      intro t; have := h0z t; dsimp only [z']; omega
    have hz'_cube : cubeDef z' := by
      intro t; rw [hz'_eq t]
      rcases h01 (dst t) with h1 | h1 <;> rcases h01 (src t) with h2 | h2 <;> simp [h1, h2]
    have hz'_A : A z' := (hA z').mpr ⟨_, hf, fun _ => rfl⟩
    have htot := hbal z' hz'_cube hz'_A
    unfold totalDef at htot
    simp_rw [hz'_eq] at htot
    rw [Finset.sum_sub_distrib] at htot
    linarith
  obtain ⟨R, hR⟩ : ∃ R : Fin N → Fin N → Prop,
      ∀ u v, R u v ↔ Relation.ReflTransGen (Tight bound H0) u v := ⟨_, fun _ _ => Iff.rfl⟩
  have hhead : ∀ u v w c, bound u v = some c → H0 v - H0 u = c → R v w → R u w := by
    intro u v w c hb ht hvw; rw [hR] at hvw ⊢; exact Relation.ReflTransGen.head ⟨c, hb, ht⟩ hvw
  have htail : ∀ u v w c, bound u v = some c → H0 v - H0 u = c → R w u → R w v := by
    intro u v w c hb ht hwu; rw [hR] at hwu ⊢; exact Relation.ReflTransGen.tail hwu ⟨c, hb, ht⟩
  have hrefl : ∀ u, R u u := fun u => (hR u u).2 Relation.ReflTransGen.refl
  have k1 := key (fun v => if R v (dst i) then 1 else 0)
    (fun v => by show (if R v (dst i) then (1 : ℤ) else 0) = 0 ∨ _; split_ifs; exact Or.inr rfl; exact Or.inl rfl)
    (fun u v c hb ht hv => by
      have hv' : (if R v (dst i) then (1 : ℤ) else 0) = 1 := hv
      show (if R u (dst i) then (1 : ℤ) else 0) = 1
      have hRv : R v (dst i) := by by_contra hno; rw [if_neg hno] at hv'; omega
      rw [if_pos (hhead u v _ c hb ht hRv)])
  have k2 := key (fun v => if R v (dst i) ∧ ¬ R (dst i) v then 1 else 0)
    (fun v => by show (if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) = 0 ∨ _; split_ifs; exact Or.inr rfl; exact Or.inl rfl)
    (fun u v c hb ht hv => by
      have hv' : (if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) = 1 := hv
      show (if R u (dst i) ∧ ¬ R (dst i) u then (1 : ℤ) else 0) = 1
      have hRv : R v (dst i) ∧ ¬ R (dst i) v := by by_contra hno; rw [if_neg hno] at hv'; omega
      rw [if_pos ⟨hhead u v _ c hb ht hRv.1, fun hwu => hRv.2 (htail u v _ c hb ht hwu)⟩])
  by_contra hno
  have hsrc : ∀ j, ¬ (R (src j) (dst i) ∧ R (dst i) (src j)) := by
    intro j hj; apply hno
    refine ⟨j, fun H hH => ?_⟩
    have a1 := tight_path bound H0 H hH ((hR _ _).1 hj.1)
    have a2 := tight_path bound H0 H hH ((hR _ _).1 hj.2)
    omega
  have e1 : (∑ t : Fin (2 * k), (fun v => if R v (dst i) then (1 : ℤ) else 0) (src t))
      = ∑ t : Fin (2 * k), (fun v => if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) (src t) := by
    apply Finset.sum_congr rfl; intro t _
    show (if R (src t) (dst i) then (1 : ℤ) else 0) = (if R (src t) (dst i) ∧ ¬ R (dst i) (src t) then (1 : ℤ) else 0)
    have := hsrc t
    by_cases hA' : R (src t) (dst i)
    · rw [if_pos hA', if_pos ⟨hA', fun hB => this ⟨hA', hB⟩⟩]
    · rw [if_neg hA', if_neg (fun h => hA' h.1)]
  have e2 : (∑ t : Fin (2 * k), (fun v => if R v (dst i) ∧ ¬ R (dst i) v then (1 : ℤ) else 0) (dst t))
      < ∑ t : Fin (2 * k), (fun v => if R v (dst i) then (1 : ℤ) else 0) (dst t) := by
    apply Finset.sum_lt_sum
    · intro t _
      show (if R (dst t) (dst i) ∧ ¬ R (dst i) (dst t) then (1 : ℤ) else 0) ≤ (if R (dst t) (dst i) then (1 : ℤ) else 0)
      by_cases hA' : R (dst t) (dst i)
      · rw [if_pos hA']; split_ifs <;> omega
      · rw [if_neg hA', if_neg (fun h => hA' h.1)]
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      show (if R (dst i) (dst i) ∧ ¬ R (dst i) (dst i) then (1 : ℤ) else 0) < (if R (dst i) (dst i) then (1 : ℤ) else 0)
      rw [if_pos (hrefl _), if_neg (fun h => h.2 (hrefl _))]; omega
  linarith

def signVec {k : ℕ} (S : Finset (Fin (2 * k))) : Fin (2 * k) → ℤ :=
  fun i => if i ∈ S then 1 else -1

lemma balanced_single_covers {k : ℕ} (hk : 2 ≤ k) (A : (Fin (2 * k) → ℤ) → Prop)
    (hsing : singleDef A)
    (hsub : ∀ z, validVec z → A z)
    (hbal : ∀ z, cubeDef z → A z → totalDef z = 0) :
    ∃ order : Fin (2 * k) ≃ Fin (2 * k),
      ∀ S : Finset (Fin (2 * k)), S.card = k → ¬ A (signVec S) → ∃ t, arcDef order t = S := by
  classical
  obtain ⟨N, bound, src, dst, shift, hA⟩ := hsing
  have h0valid : validVec (fun _ : Fin (2 * k) => (0 : ℤ)) := by
    refine ⟨fun _ => by simp, by simp [totalDef], ?_⟩
    have : (Finset.univ.filter (fun _ : Fin (2 * k) => (0 : ℤ) = 1)) = ∅ := by ext x; simp
    rw [this]; simp; omega
  obtain ⟨H0, h0, h0z⟩ := (hA _).mp (hsub _ h0valid)
  have h0z' : ∀ i, shift i + H0 (dst i) - H0 (src i) = 0 := fun i => (h0z i).symm
  have hnext := next_exists_cube bound src dst shift A hA hbal H0 h0 h0z'
  choose f hf using hnext
  haveI : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p, m, hm, hper, hinj⟩ := cycle_exists f
  let o : ℕ → Fin (2 * k) := fun r => f^[r] p
  have hos : ∀ r, o (r + 1) = f (o r) := fun r => Function.iterate_succ_apply' f r p
  have hom : o m = o 0 := hper
  let κ : ℕ → ℤ := fun r => H0 (dst (o r)) - H0 (src (f (o r)))
  have hκ : ∀ H, Feas bound H → ∀ r, H (dst (o r)) - H (src (o (r + 1))) = κ r := by
    intro H hH r; rw [hos r]; exact hf (o r) H hH
  let Sσ : ℕ → ℤ := fun j => ∑ r ∈ Finset.range j, (shift (o r) + κ r)
  have hW : ∀ x, A x → ∃ H : Fin N → ℤ, Feas bound H ∧
      (∀ i, x i = shift i + H (dst i) - H (src i)) ∧
      ∀ j, (∑ r ∈ Finset.range j, x (o r)) = Sσ j + H (src (o j)) - H (src (o 0)) := by
    intro x hx
    obtain ⟨H, hH, hxe⟩ := (hA x).mp hx
    refine ⟨H, hH, hxe, fun j => ?_⟩
    rw [← walk_sum src dst shift o κ H (hκ H hH) j]
    exact Finset.sum_congr rfl (fun r _ => hxe (o r))
  have hSu : (Finset.range m).image o = Finset.univ := by
    by_contra hne
    have hne_sub : ∃ b : Fin (2 * k), b ∉ (Finset.range m).image o := by
      by_contra hall; push_neg at hall; apply hne
      ext x; simp [hall x]
    obtain ⟨b, hb⟩ := hne_sub
    let a := o 0
    have ha : a ∈ (Finset.range m).image o := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    let x : Fin (2 * k) → ℤ := fun i => if i = a then 1 else if i = b then -1 else 0
    have hx_valid : validVec x := by
      refine ⟨fun i => by dsimp [x]; split_ifs <;> simp, ?_, ?_⟩
      · unfold totalDef
        have : (∑ i : Fin (2 * k), x i) = x a + x b := by
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin (2 * k))))]
          · rw [Finset.sum_pair hab]
          · intro i _ hi
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [x, hi.1, hi.2]
        rw [this]; simp [x, hab, hab.symm]
      · have hfilt : Finset.univ.filter (fun i : Fin (2 * k) => x i = 1) = {a} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x]
          by_cases h1 : i = a
          · simp [h1]
          · by_cases h2 : i = b <;> simp [h1, h2]
        rw [hfilt, Finset.card_singleton]; omega
    have inj' : ∀ r1 ∈ Finset.range m, ∀ r2 ∈ Finset.range m, o r1 = o r2 → r1 = r2 :=
      fun r1 h1 r2 h2 he => hinj r1 r2 (Finset.mem_range.mp h1) (Finset.mem_range.mp h2) he
    have hsum_eq : (∑ i ∈ (Finset.range m).image o, x i) = ∑ i ∈ (Finset.range m).image o, (0 : ℤ) := by
      rw [Finset.sum_image inj', Finset.sum_image inj']
      obtain ⟨H1, _, _, e1⟩ := hW x (hsub x hx_valid)
      obtain ⟨H2, _, _, e2⟩ := hW (fun _ => 0) (hsub _ h0valid)
      rw [e1 m, e2 m, hom]; ring
    have hsum_x : (∑ i ∈ (Finset.range m).image o, x i) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp [x]
      · intro i hi hia
        have hib : i ≠ b := fun h => hb (h ▸ hi)
        simp [x, hia, hib]
      · intro h; exact absurd ha h
    rw [hsum_x, Finset.sum_const_zero] at hsum_eq
    omega
  have hmn : m = 2 * k := by
    have c1 : ((Finset.range m).image o).card = m := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb h
      exact hinj a b (Finset.mem_range.mp (Finset.mem_coe.mp ha))
        (Finset.mem_range.mp (Finset.mem_coe.mp hb)) h
    rw [hSu, Finset.card_univ, Fintype.card_fin] at c1
    exact c1.symm
  have hsurj : ∀ i : Fin (2 * k), ∃ r, r < 2 * k ∧ o r = i := by
    intro i
    have : i ∈ (Finset.range m).image o := by rw [hSu]; exact Finset.mem_univ _
    obtain ⟨r, hr, hri⟩ := Finset.mem_image.mp this
    exact ⟨r, by rw [← hmn]; exact Finset.mem_range.mp hr, hri⟩
  let order : Fin (2 * k) ≃ Fin (2 * k) :=
    Equiv.ofBijective (fun t : Fin (2 * k) => o t.val) ⟨
      fun s t hst => Fin.ext (hinj s.val t.val (by omega) (by omega) hst),
      fun i => let ⟨r, hr, hri⟩ := hsurj i; ⟨⟨r, hr⟩, hri⟩⟩
  have hord : ∀ t : Fin (2 * k), order t = o t.val := fun _ => rfl
  have htot_o : ∀ z : Fin (2 * k) → ℤ, totalDef z = ∑ r ∈ Finset.range (2 * k), z (o r) := by
    intro z
    unfold totalDef
    rw [← Equiv.sum_comp order z, ← Fin.sum_univ_eq_sum_range (fun r => z (o r)) (2 * k)]
    rfl
  have hS0 : Sσ 0 = 0 := by simp [Sσ]
  have hSm : Sσ (2 * k) = 0 := by
    obtain ⟨H, _, _, e⟩ := hW (fun _ => 0) (hsub _ h0valid)
    have h1 := e (2 * k)
    have ho2k : o (2 * k) = o 0 := (congrArg o hmn.symm).trans hom
    rw [ho2k] at h1
    simp only [Finset.sum_const_zero] at h1
    linarith
  have hA_tot0 : ∀ z, A z → totalDef z = 0 := by
    intro z hz
    obtain ⟨H, _, _, e⟩ := hW z hz
    have ho2k : o (2 * k) = o 0 := (congrArg o hmn.symm).trans hom
    rw [htot_o z, e (2 * k), ho2k, hSm]
    ring
  refine ⟨order, fun S hScard hnotA => ?_⟩
  by_contra hno_arc
  push_neg at hno_arc
  apply hnotA
  let z := signVec S
  have hz_tot : totalDef z = 0 := by
    unfold totalDef
    dsimp only [z, signVec]
    have h1 : (∑ i : Fin (2 * k), if i ∈ S then (1 : ℤ) else -1) =
        (S.card : ℤ) - ((Finset.univ \ S).card : ℤ) := by
      have hu : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      conv_lhs => rw [← hu]
      rw [Finset.sum_union Finset.disjoint_sdiff]
      have s1 : (∑ i ∈ S, if i ∈ S then (1 : ℤ) else -1) = (S.card : ℤ) := by
        have h : ∀ i ∈ S, (if i ∈ S then (1 : ℤ) else -1) = 1 := fun i hi => if_pos hi
        rw [Finset.sum_congr rfl h]; simp
      have s2 : (∑ i ∈ Finset.univ \ S, if i ∈ S then (1 : ℤ) else -1) = -((Finset.univ \ S).card : ℤ) := by
        have h : ∀ i ∈ Finset.univ \ S, (if i ∈ S then (1 : ℤ) else -1) = -1 :=
          fun i hi => if_neg (Finset.mem_sdiff.mp hi).2
        rw [Finset.sum_congr rfl h]; simp
      rw [s1, s2]; ring
    have hcomp : (Finset.univ \ S).card = k := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
      simp [hScard]; omega
    rw [h1, hScard, hcomp]; ring
  let Psum : (Fin (2 * k) → ℤ) → Fin (2 * k) → ℤ := fun w j => ∑ r ∈ Finset.range j.val, w (o r)
  have hpair : ∀ i j : Fin (2 * k), ∃ x : Fin (2 * k) → ℤ, validVec x ∧
      Psum x j - Psum x i ≤ Psum z j - Psum z i := by
    intro i j
    have hex_min : ∀ B : Finset (Fin (2 * k)),
        (B.card = k → B ≠ Finset.univ \ S) →
        ∃ x : Fin (2 * k) → ℤ, validVec x ∧ (∑ u ∈ B, x u) ≤ ∑ u ∈ B, z u := by
      intro B hBne
      let Bc := Finset.univ \ B
      have hB_Bc : B.card + Bc.card = 2 * k := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        change Bc.card + B.card = 2 * k at this
        omega
      let t := min (min B.card Bc.card) (k - 1)
      have htB : t ≤ B.card := le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
      have htBc : t ≤ Bc.card := le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      have htk : t < k := by have := Nat.min_le_right (min B.card Bc.card) (k - 1); omega
      obtain ⟨E1, hE1B, hE1c⟩ := Finset.exists_subset_card_eq htB
      obtain ⟨E2, hE2Bc, hE2c⟩ := Finset.exists_subset_card_eq htBc
      have hdisj : Disjoint E1 E2 :=
        Disjoint.mono hE1B hE2Bc Finset.disjoint_sdiff
      let x : Fin (2 * k) → ℤ := fun u => if u ∈ E2 then 1 else if u ∈ E1 then -1 else 0
      have hx_valid : validVec x := by
        refine ⟨fun u => by dsimp [x]; split_ifs <;> simp, ?_, ?_⟩
        · unfold totalDef
          have hsub' : E1 ∪ E2 ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub']
          · rw [Finset.sum_union hdisj]
            have s1 : (∑ u ∈ E1, x u) = -(E1.card : ℤ) := by
              have : ∀ u ∈ E1, x u = -1 := fun u hu => by
                have hn2 : u ∉ E2 := Finset.disjoint_left.mp hdisj hu
                simp [x, hu, hn2]
              rw [Finset.sum_congr rfl this]; simp
            have s2 : (∑ u ∈ E2, x u) = (E2.card : ℤ) := by
              have : ∀ u ∈ E2, x u = 1 := fun u hu => by simp [x, hu]
              rw [Finset.sum_congr rfl this]; simp
            rw [s1, s2, hE1c, hE2c]; ring
          · intro u _ hu
            simp only [Finset.mem_union, not_or] at hu
            simp [x, hu.1, hu.2]
        · have hfilt : Finset.univ.filter (fun u : Fin (2 * k) => x u = 1) = E2 := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
            by_cases h2 : u ∈ E2
            · simp [h2]
            · by_cases h1 : u ∈ E1 <;> simp [h1, h2]
          rw [hfilt, hE2c]; exact htk
      have hx_sum : (∑ u ∈ B, x u) = -(t : ℤ) := by
        rw [← Finset.sum_subset hE1B]
        · have : ∀ u ∈ E1, x u = -1 := fun u hu => by
            have hn2 : u ∉ E2 := Finset.disjoint_left.mp hdisj hu
            simp [x, hu, hn2]
          rw [Finset.sum_congr rfl this]; simp [hE1c]
        · intro u huB huE1
          have hn2 : u ∉ E2 := fun h => (Finset.mem_sdiff.mp (hE2Bc h)).2 huB
          simp [x, huE1, hn2]
      refine ⟨x, hx_valid, ?_⟩
      rw [hx_sum]
      rcases lt_trichotomy B.card k with hlt | heq | hgt
      · have ht_eq : t = B.card := by omega
        rw [ht_eq]
        have : ∑ u ∈ B, (-1 : ℤ) ≤ ∑ u ∈ B, z u :=
          Finset.sum_le_sum (fun u _ => by simp only [z, signVec]; split_ifs <;> omega)
        simpa using this
      · have ht_eq : t = k - 1 := by omega
        rw [ht_eq]
        have hex_pos : ∃ u ∈ B, u ∈ S := by
          by_contra hall; push_neg at hall
          apply hBne heq
          have hsub' : B ⊆ Finset.univ \ S := fun u hu => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hall u hu⟩
          have hcc : (Finset.univ \ S).card = k := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]; simp [hScard]; omega
          exact Finset.eq_of_subset_of_card_le hsub' (by omega)
        obtain ⟨u0, hu0B, hu0S⟩ := hex_pos
        have h1 : (∑ u ∈ B, z u) = z u0 + ∑ u ∈ B.erase u0, z u := (Finset.add_sum_erase B z hu0B).symm
        have h2 : ∑ u ∈ B.erase u0, (-1 : ℤ) ≤ ∑ u ∈ B.erase u0, z u :=
          Finset.sum_le_sum (fun u _ => by simp only [z, signVec]; split_ifs <;> omega)
        have h3 : (B.erase u0).card = k - 1 := by rw [Finset.card_erase_of_mem hu0B, heq]
        have hz0 : z u0 = 1 := by simp [z, signVec, hu0S]
        simp only [Finset.sum_const, nsmul_eq_mul, h3] at h2
        omega
      · have ht_eq : t = Bc.card := by omega
        rw [ht_eq]
        have htot_split : (∑ u ∈ B, z u) + (∑ u ∈ Bc, z u) = 0 := by
          have hu : B ∪ Bc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B)
          rw [← Finset.sum_union Finset.disjoint_sdiff, hu]; exact hz_tot
        have hbc_le : (∑ u ∈ Bc, z u) ≤ (Bc.card : ℤ) := by
          have : ∑ u ∈ Bc, z u ≤ ∑ u ∈ Bc, (1 : ℤ) :=
            Finset.sum_le_sum (fun u _ => by simp only [z, signVec]; split_ifs <;> omega)
          simpa using this
        omega
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · let B : Finset (Fin (2 * k)) := (Finset.Ico i.val j.val).image o
      have hinj_ico : ∀ r1 ∈ Finset.Ico i.val j.val, ∀ r2 ∈ Finset.Ico i.val j.val, o r1 = o r2 → r1 = r2 :=
        fun r1 h1 r2 h2 he => hinj r1 r2 (by have := (Finset.mem_Ico.mp h1).2; omega)
          (by have := (Finset.mem_Ico.mp h2).2; omega) he
      have hdiff : ∀ w : Fin (2 * k) → ℤ, Psum w j - Psum w i = ∑ u ∈ B, w u := by
        intro w
        rw [Finset.sum_image hinj_ico]
        have := Finset.sum_range_add_sum_Ico (fun r => w (o r)) (le_of_lt hij)
        dsimp only [Psum]; linarith
      have hBcard : B.card = j.val - i.val := by
        rw [Finset.card_image_of_injOn (fun r1 h1 r2 h2 he => hinj_ico r1 h1 r2 h2 he), Nat.card_Ico]
      have hBne : B.card = k → B ≠ Finset.univ \ S := by
        intro hcard hBeq
        have hj_eq : j.val = i.val + k := by omega
        have hBarc : B = arcDef order i := by
          ext u
          simp only [B, Finset.mem_image, Finset.mem_Ico, arcDef, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
            have hsym : order.symm (o r) = ⟨r, by omega⟩ := by
              apply order.injective; rw [order.apply_symm_apply]; rfl
            rw [hsym]; dsimp only
            have heq' : r + 2 * k - i.val = (r - i.val) + 2 * k := by omega
            rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (show r - i.val < 2 * k by omega)]; omega
          · intro hcond
            set x := (order.symm u).val
            have hx : x < 2 * k := (order.symm u).isLt
            have hi : i.val < k := by omega
            have hxrange : i.val ≤ x ∧ x < j.val := by
              by_cases hle : i.val ≤ x
              · have heq' : x + 2 * k - i.val = (x - i.val) + 2 * k := by omega
                rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hcond; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hcond; omega
            refine ⟨x, hxrange, ?_⟩
            have : o x = order (order.symm u) := rfl
            rw [this, Equiv.apply_symm_apply]
        have hcomp_arc : arcDef order j = S := by
          have hjmod : j = ⟨(i.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; rw [← hj_eq, Nat.mod_eq_of_lt j.isLt]
          rw [hjmod, arcDef_compl (by omega), ← hBarc, hBeq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
        exact hno_arc j hcomp_arc
      obtain ⟨x, hxv, hxle⟩ := hex_min B hBne
      refine ⟨x, hxv, ?_⟩
      rw [hdiff x, hdiff z]; exact hxle
    · refine ⟨fun _ => 0, h0valid, ?_⟩
      have heq : i = j := Fin.ext hij; subst heq; simp
    · let Aji : Finset (Fin (2 * k)) := (Finset.Ico j.val i.val).image o
      let B : Finset (Fin (2 * k)) := Finset.univ \ Aji
      have hinj_ico : ∀ r1 ∈ Finset.Ico j.val i.val, ∀ r2 ∈ Finset.Ico j.val i.val, o r1 = o r2 → r1 = r2 :=
        fun r1 h1 r2 h2 he => hinj r1 r2 (by have := (Finset.mem_Ico.mp h1).2; omega)
          (by have := (Finset.mem_Ico.mp h2).2; omega) he
      have hdiff : ∀ w : Fin (2 * k) → ℤ, totalDef w = 0 → Psum w j - Psum w i = ∑ u ∈ B, w u := by
        intro w hwt
        have h1 : Psum w i - Psum w j = ∑ u ∈ Aji, w u := by
          rw [Finset.sum_image hinj_ico]
          have := Finset.sum_range_add_sum_Ico (fun r => w (o r)) (le_of_lt hji)
          dsimp only [Psum]; linarith
        have h2 : (∑ u ∈ Aji, w u) + (∑ u ∈ B, w u) = 0 := by
          have hu : Aji ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Aji)
          rw [← Finset.sum_union Finset.disjoint_sdiff, hu]; exact hwt
        linarith
      have hAjic : Aji.card = i.val - j.val := by
        rw [Finset.card_image_of_injOn (fun r1 h1 r2 h2 he => hinj_ico r1 h1 r2 h2 he), Nat.card_Ico]
      have hBne : B.card = k → B ≠ Finset.univ \ S := by
        intro hcard hBeq
        have hcardA : Aji.card = k := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Aji)
          simp only [Finset.card_univ, Fintype.card_fin] at this
          change B.card + Aji.card = 2 * k at this
          omega
        have hi_eq : i.val = j.val + k := by omega
        have hAarc : Aji = arcDef order j := by
          ext u
          simp only [Aji, Finset.mem_image, Finset.mem_Ico, arcDef, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
            have hsym : order.symm (o r) = ⟨r, by omega⟩ := by
              apply order.injective; rw [order.apply_symm_apply]; rfl
            rw [hsym]; dsimp only
            have heq' : r + 2 * k - j.val = (r - j.val) + 2 * k := by omega
            rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (show r - j.val < 2 * k by omega)]; omega
          · intro hcond
            set x := (order.symm u).val
            have hx : x < 2 * k := (order.symm u).isLt
            have hj : j.val < k := by omega
            have hxrange : j.val ≤ x ∧ x < i.val := by
              by_cases hle : j.val ≤ x
              · have heq' : x + 2 * k - j.val = (x - j.val) + 2 * k := by omega
                rw [heq', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hcond; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hcond; omega
            refine ⟨x, hxrange, ?_⟩
            have : o x = order (order.symm u) := rfl
            rw [this, Equiv.apply_symm_apply]
        have hSeq : Aji = S := by
          have h1 : Finset.univ \ B = Finset.univ \ (Finset.univ \ S) := congrArg (Finset.univ \ ·) hBeq
          simpa [B, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h1
        exact hno_arc j (hAarc.symm.trans hSeq)
      obtain ⟨x, hxv, hxle⟩ := hex_min B hBne
      refine ⟨x, hxv, ?_⟩
      rw [hdiff x hxv.2.1, hdiff z hz_tot]; exact hxle
  have hlat := lattice (by omega : 0 < 2 * k) bound (fun j : Fin (2 * k) => src (o j.val))
    (fun j => Psum z j - Sσ j.val) (by
      intro i j
      obtain ⟨x, hxv, hle⟩ := hpair i j
      obtain ⟨H, hH, _, e⟩ := hW x (hsub x hxv)
      refine ⟨H, hH, ?_⟩
      have ei := e i.val
      have ej := e j.val
      dsimp only [Psum] at hle ⊢
      linarith)
  obtain ⟨H, hH, hHg⟩ := hlat
  have hxA : A (fun i => shift i + H (dst i) - H (src i)) := (hA _).mpr ⟨H, hH, fun _ => rfl⟩
  rw [hA]
  refine ⟨H, hH, ?_⟩
  have hw := walk_sum src dst shift o κ H (hκ H hH)
  have hP : ∀ j, j ≤ 2 * k → (∑ r ∈ Finset.range j, (shift (o r) + H (dst (o r)) - H (src (o r))))
      = ∑ r ∈ Finset.range j, z (o r) := by
    intro j hj
    rcases Nat.lt_or_ge j (2 * k) with hlt | hge
    · rw [hw j]
      have a1 : H (src (o j)) = Psum z ⟨j, hlt⟩ - Sσ j := hHg ⟨j, hlt⟩
      have a0 : H (src (o 0)) = Psum z ⟨0, by omega⟩ - Sσ 0 := hHg ⟨0, by omega⟩
      dsimp only [Psum] at a1 a0
      simp only [Finset.range_zero, Finset.sum_empty, hS0] at a0
      change Sσ j + H (src (o j)) - H (src (o 0)) = _
      linarith
    · have hjm : j = 2 * k := by omega
      subst hjm
      have := hA_tot0 _ hxA
      rw [htot_o] at this
      rw [← htot_o z, hz_tot]
      exact this
  intro i
  obtain ⟨r, hr, rfl⟩ := hsurj i
  have a1 := hP (r + 1) (by omega)
  have a2 := hP r (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at a1
  linarith

lemma cycle_telescope {k : ℕ} (hk : 1 ≤ k) (order : Fin (2 * k) ≃ Fin (2 * k))
    (z : Fin (2 * k) → ℤ) (H : Fin (2 * k) → ℤ)
    (hstep : ∀ u : Fin (2 * k), H ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ - H u = z (order u)) :
    ∀ (u : Fin (2 * k)) (m : ℕ),
      H ⟨(u.val + m) % (2 * k), Nat.mod_lt _ (by omega)⟩ - H u =
        ∑ r ∈ Finset.range m, z (order ⟨(u.val + r) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
  intro u m
  induction m with
  | zero =>
    simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty]
    have : (⟨u.val % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
    rw [this]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ]
    let v : Fin (2 * k) := ⟨(u.val + m) % (2 * k), Nat.mod_lt _ (by omega)⟩
    have hv : (⟨(v.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
        ⟨(u.val + (m + 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only [v]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hs := hstep v
    rw [hv] at hs
    linarith

lemma arc_sum_eq {k : ℕ} (hk : 1 ≤ k) (order : Fin (2 * k) ≃ Fin (2 * k))
    (z : Fin (2 * k) → ℤ) (u : Fin (2 * k)) :
    (∑ r ∈ Finset.range k, z (order ⟨(u.val + r) % (2 * k), Nat.mod_lt _ (by omega)⟩)) =
      ∑ i ∈ arcDef order u, z i := by
  apply Finset.sum_bij (fun r hr => order ⟨(u.val + r) % (2 * k), Nat.mod_lt _ (by omega)⟩)
  · intro r hr
    rw [Finset.mem_range] at hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]; dsimp only
    have hu := u.isLt
    by_cases hsum : u.val + r < 2 * k
    · rw [Nat.mod_eq_of_lt hsum]
      have heq : u.val + r + 2 * k - u.val = r + 2 * k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (show r < 2 * k by omega)]; exact hr
    · have hmod : (u.val + r) % (2 * k) = u.val + r - 2 * k := by
        have heq : u.val + r = (u.val + r - 2 * k) + 2 * k := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show u.val + r - 2 * k < 2 * k by omega)]
      rw [hmod]
      have heq : u.val + r - 2 * k + 2 * k - u.val = r := by omega
      rw [heq, Nat.mod_eq_of_lt (show r < 2 * k by omega)]; exact hr
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_range] at hr1 hr2
    have h1 := congrArg Fin.val (order.injective heq); dsimp only at h1
    have hu := u.isLt
    have hmod : ∀ r, r < k → (u.val + r) % (2 * k) = if u.val + r < 2 * k then u.val + r else u.val + r - 2 * k := by
      intro r hr
      by_cases hlt : u.val + r < 2 * k
      · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
      · rw [if_neg hlt]
        have heq' : u.val + r = (u.val + r - 2 * k) + 2 * k := by omega
        conv_lhs => rw [heq']
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show u.val + r - 2 * k < 2 * k by omega)]
    rw [hmod r1 hr1, hmod r2 hr2] at h1
    split_ifs at h1 <;> omega
  · intro i hi
    have hcond := (Finset.mem_filter.mp hi).2
    let r := ((order.symm i).val + 2 * k - u.val) % (2 * k)
    refine ⟨r, Finset.mem_range.mpr hcond, ?_⟩
    apply order.symm.injective; rw [Equiv.symm_apply_apply]; apply Fin.ext; dsimp only [r]
    have hu := u.isLt; have hx := (order.symm i).isLt
    by_cases hle : u.val ≤ (order.symm i).val
    · have h1 : ((order.symm i).val + 2 * k - u.val) % (2 * k) = (order.symm i).val - u.val := by
        have heq : (order.symm i).val + 2 * k - u.val = ((order.symm i).val - u.val) + 2 * k := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : u.val + ((order.symm i).val - u.val) = (order.symm i).val := by omega
      rw [this, Nat.mod_eq_of_lt hx]
    · have h1 : ((order.symm i).val + 2 * k - u.val) % (2 * k) = (order.symm i).val + 2 * k - u.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have heq : u.val + ((order.symm i).val + 2 * k - u.val) = (order.symm i).val + 2 * k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · intro _ _; rfl

lemma single_cycle_arc {k : ℕ} (hk : 2 ≤ k) (order : Fin (2 * k) ≃ Fin (2 * k)) :
    ∃ A : (Fin (2 * k) → ℤ) → Prop,
      singleDef A ∧
      (∀ z, A z ↔ cubeDef z ∧ totalDef z = 0 ∧ ∀ t : Fin (2 * k), (∑ i ∈ arcDef order t, z i) ≤ (k : ℤ) - 1) := by
  let bound : Fin (2 * k) → Fin (2 * k) → Option ℤ := fun u v =>
    if v.val = (u.val + 1) % (2 * k) then some 1
    else if u.val = (v.val + 1) % (2 * k) then some 1
    else if v.val = (u.val + k) % (2 * k) then some ((k : ℤ) - 1)
    else none
  let src : Fin (2 * k) → Fin (2 * k) := fun i => order.symm i
  let dst : Fin (2 * k) → Fin (2 * k) := fun i => ⟨((order.symm i).val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let shift : Fin (2 * k) → ℤ := fun _ => 0
  let A : (Fin (2 * k) → ℤ) → Prop := fun z =>
    ∃ H : Fin (2 * k) → ℤ, Feas bound H ∧ ∀ i, z i = shift i + H (dst i) - H (src i)
  refine ⟨A, ⟨2 * k, bound, src, dst, shift, fun _ => Iff.rfl⟩, ?_⟩
  intro z
  constructor
  · rintro ⟨H, hH, hz⟩
    have hstep : ∀ u : Fin (2 * k), H ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ - H u = z (order u) := by
      intro u
      have h1 := hz (order u)
      simp only [shift, src, dst, Equiv.symm_apply_apply, zero_add] at h1
      exact h1.symm
    have hcube : cubeDef z := by
      intro i
      let u := order.symm i
      let v : Fin (2 * k) := ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have hb1 : bound u v = some 1 := by simp [bound, v]
      have hne : v.val ≠ (u.val + 1) % (2 * k) → False := fun h => h rfl
      have hvu_ne : u.val ≠ (v.val + 1) % (2 * k) := by
        dsimp only [v]
        have hu := u.isLt
        intro hc
        have h2 : ((u.val + 1) % (2 * k) + 1) % (2 * k) = (u.val + 2) % (2 * k) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h2] at hc
        by_cases hlt : u.val + 2 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt] at hc; omega
        · have heq : u.val + 2 = (u.val + 2 - 2 * k) + 2 * k := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hc; omega
      have hb2 : bound v u = some 1 := by
        simp only [bound, hvu_ne, ↓reduceIte]
        have : v.val = (u.val + 1) % (2 * k) := rfl
        rw [if_pos this]
      have hle1 := hH u v 1 hb1
      have hle2 := hH v u 1 hb2
      have hzi := hz i
      simp only [shift, zero_add] at hzi
      change z i = H v - H u at hzi
      omega
    have htot : totalDef z = 0 := by
      unfold totalDef
      rw [← Equiv.sum_comp order z]
      have htel := cycle_telescope (by omega) order z H hstep ⟨0, by omega⟩ (2 * k)
      have h0 : (⟨(0 + 2 * k) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = ⟨0, by omega⟩ := by
        apply Fin.ext; simp
      rw [h0, sub_self] at htel
      have hsum : (∑ r ∈ Finset.range (2 * k), z (order ⟨(0 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩)) =
          ∑ u : Fin (2 * k), z (order u) := by
        symm
        apply Finset.sum_bij (fun (u : Fin (2 * k)) _ => u.val)
        · intro u _; exact Finset.mem_range.mpr u.isLt
        · intro u1 _ u2 _ h; exact Fin.ext h
        · intro r hr; exact ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
        · intro u _; congr 2; apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
      rw [hsum] at htel
      exact htel.symm
    refine ⟨hcube, htot, fun t => ?_⟩
    let v : Fin (2 * k) := ⟨(t.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩
    have hne1 : v.val ≠ (t.val + 1) % (2 * k) := by
      dsimp only [v]; have ht := t.isLt
      have hm1 : (t.val + 1) % (2 * k) = if t.val + 1 < 2 * k then t.val + 1 else t.val + 1 - 2 * k := by
        by_cases hlt : t.val + 1 < 2 * k
        · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
        · rw [if_neg hlt]; have heq : t.val + 1 = (t.val + 1 - 2 * k) + 2 * k := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show t.val + 1 - 2 * k < 2 * k by omega)]
      have hm2 : (t.val + k) % (2 * k) = if t.val < k then t.val + k else t.val - k := by
        by_cases hlt : t.val < k
        · rw [if_pos hlt, Nat.mod_eq_of_lt (show t.val + k < 2 * k by omega)]
        · rw [if_neg hlt]; have heq : t.val + k = (t.val - k) + 2 * k := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show t.val - k < 2 * k by omega)]
      rw [hm1, hm2]; split_ifs <;> omega
    have hne2 : t.val ≠ (v.val + 1) % (2 * k) := by
      dsimp only [v]; have ht := t.isLt
      have h2 : ((t.val + k) % (2 * k) + 1) % (2 * k) = (t.val + (k + 1)) % (2 * k) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [h2]
      by_cases hlt : t.val + (k + 1) < 2 * k
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : t.val + (k + 1) = (t.val + (k + 1) - 2 * k) + 2 * k := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (show t.val + (k + 1) - 2 * k < 2 * k by omega)]; omega
    have hb : bound t v = some ((k : ℤ) - 1) := by
      simp only [bound, hne1, hne2, ↓reduceIte]
      have : v.val = (t.val + k) % (2 * k) := rfl
      rw [if_pos this]
    have hle := hH t v ((k : ℤ) - 1) hb
    have htel := cycle_telescope (by omega) order z H hstep t k
    rw [arc_sum_eq (by omega) order z t] at htel
    linarith
  · rintro ⟨hcube, htot, harc⟩
    let fn : ℕ → ℤ := fun r => if h : r < 2 * k then z (order ⟨r, h⟩) else 0
    let H : Fin (2 * k) → ℤ := fun u => ∑ r ∈ Finset.range u.val, fn r
    have htot_o : (∑ r ∈ Finset.range (2 * k), fn r) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range fn (2 * k)]
      have h1 : (∑ u : Fin (2 * k), fn u.val) = ∑ u : Fin (2 * k), z (order u) :=
        Finset.sum_congr rfl (fun u _ => dif_pos u.isLt)
      rw [h1, Equiv.sum_comp order z]; exact htot
    have hstep : ∀ u : Fin (2 * k), H ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ - H u = z (order u) := by
      intro u
      have hu := u.isLt
      by_cases hlt : u.val + 1 < 2 * k
      · dsimp only [H]
        rw [Nat.mod_eq_of_lt hlt, Finset.sum_range_succ]
        have hf : fn u.val = z (order u) := dif_pos hu
        linarith
      · have heq : u.val + 1 = 2 * k := by omega
        dsimp only [H]
        rw [heq, Nat.mod_self, Finset.range_zero, Finset.sum_empty]
        have h1 : (∑ r ∈ Finset.range (2 * k), fn r) =
            (∑ r ∈ Finset.range u.val, fn r) + fn u.val := by
          have : 2 * k = u.val + 1 := heq.symm
          conv_lhs => rw [this, Finset.sum_range_succ]
        have hf : fn u.val = z (order u) := dif_pos hu
        linarith
    refine ⟨H, ?_, ?_⟩
    · intro u v c hb
      unfold bound at hb
      split_ifs at hb with h1 h2 h3
      · injection hb with hc; subst hc
        have hv : v = ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h1
        rw [hv, hstep u]; have := hcube (order u); omega
      · injection hb with hc; subst hc
        have hu : u = ⟨(v.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h2
        rw [hu]; have hs := hstep v; have := hcube (order v); omega
      · injection hb with hc; subst hc
        have hv : v = ⟨(u.val + k) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h3
        rw [hv, cycle_telescope (by omega) order z H hstep u k, arc_sum_eq (by omega) order z u]
        exact harc u
    · intro i
      simp only [shift, src, dst, zero_add]
      have h1 := hstep (order.symm i)
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm

lemma single_cycle_bal {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : (Fin (2 * k) → ℤ) → Prop,
      singleDef A ∧ ∀ z, A z ↔ cubeDef z ∧ totalDef z = 0 := by
  let bound : Fin (2 * k) → Fin (2 * k) → Option ℤ := fun u v =>
    if v.val = (u.val + 1) % (2 * k) then some 1
    else if u.val = (v.val + 1) % (2 * k) then some 1
    else none
  let src : Fin (2 * k) → Fin (2 * k) := fun i => i
  let dst : Fin (2 * k) → Fin (2 * k) := fun i => ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
  let shift : Fin (2 * k) → ℤ := fun _ => 0
  let A : (Fin (2 * k) → ℤ) → Prop := fun z =>
    ∃ H : Fin (2 * k) → ℤ, Feas bound H ∧ ∀ i, z i = shift i + H (dst i) - H (src i)
  refine ⟨A, ⟨2 * k, bound, src, dst, shift, fun _ => Iff.rfl⟩, ?_⟩
  intro z
  constructor
  · rintro ⟨H, hH, hz⟩
    have hstep : ∀ u : Fin (2 * k), H ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ - H u = z u := by
      intro u; have h1 := hz u; simp only [shift, src, dst, zero_add] at h1; exact h1.symm
    refine ⟨?_, ?_⟩
    · intro i
      let v : Fin (2 * k) := ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have hb1 : bound i v = some 1 := by simp [bound, v]
      have hvu_ne : i.val ≠ (v.val + 1) % (2 * k) := by
        dsimp only [v]; have hi := i.isLt; intro hc
        have h2 : ((i.val + 1) % (2 * k) + 1) % (2 * k) = (i.val + 2) % (2 * k) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h2] at hc
        by_cases hlt : i.val + 2 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt] at hc; omega
        · have heq : i.val + 2 = (i.val + 2 - 2 * k) + 2 * k := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hc; omega
      have hb2 : bound v i = some 1 := by
        simp only [bound, hvu_ne, ↓reduceIte]
        have : v.val = (i.val + 1) % (2 * k) := rfl
        rw [if_pos this]
      have hle1 := hH i v 1 hb1
      have hle2 := hH v i 1 hb2
      have := hstep i
      change H v - H i = z i at this
      omega
    · unfold totalDef
      have htel := cycle_telescope (by omega) (Equiv.refl _) z H hstep ⟨0, by omega⟩ (2 * k)
      have h0 : (⟨(0 + 2 * k) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = ⟨0, by omega⟩ := by
        apply Fin.ext; simp
      rw [h0, sub_self] at htel
      simp only [Equiv.refl_apply] at htel
      have hsum : (∑ r ∈ Finset.range (2 * k), z ⟨(0 + r) % (2 * k), Nat.mod_lt _ (by omega)⟩) =
          ∑ u : Fin (2 * k), z u := by
        symm
        apply Finset.sum_bij (fun (u : Fin (2 * k)) _ => u.val)
        · intro u _; exact Finset.mem_range.mpr u.isLt
        · intro u1 _ u2 _ h; exact Fin.ext h
        · intro r hr; exact ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
        · intro u _; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
      rw [hsum] at htel
      exact htel.symm
  · rintro ⟨hcube, htot⟩
    let fn : ℕ → ℤ := fun r => if h : r < 2 * k then z ⟨r, h⟩ else 0
    let H : Fin (2 * k) → ℤ := fun u => ∑ r ∈ Finset.range u.val, fn r
    have htot_o : (∑ r ∈ Finset.range (2 * k), fn r) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range fn (2 * k)]
      have h1 : (∑ u : Fin (2 * k), fn u.val) = ∑ u : Fin (2 * k), z u :=
        Finset.sum_congr rfl (fun u _ => dif_pos u.isLt)
      rw [h1]; exact htot
    have hstep : ∀ u : Fin (2 * k), H ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ - H u = z u := by
      intro u; have hu := u.isLt
      by_cases hlt : u.val + 1 < 2 * k
      · dsimp only [H]; rw [Nat.mod_eq_of_lt hlt, Finset.sum_range_succ]
        have hf : fn u.val = z u := dif_pos hu; linarith
      · have heq : u.val + 1 = 2 * k := by omega
        dsimp only [H]; rw [heq, Nat.mod_self, Finset.range_zero, Finset.sum_empty]
        have h1 : (∑ r ∈ Finset.range (2 * k), fn r) =
            (∑ r ∈ Finset.range u.val, fn r) + fn u.val := by
          have : 2 * k = u.val + 1 := heq.symm
          conv_lhs => rw [this, Finset.sum_range_succ]
        have hf : fn u.val = z u := dif_pos hu
        linarith
    refine ⟨H, ?_, ?_⟩
    · intro u v c hb
      unfold bound at hb
      split_ifs at hb with h1 h2
      · injection hb with hc; subst hc
        have hv : v = ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h1
        rw [hv, hstep u]; have := hcube u; omega
      · injection hb with hc; subst hc
        have hu : u = ⟨(v.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext h2
        rw [hu]; have hs := hstep v; have := hcube v; omega
    · intro i; simp only [shift, src, dst, zero_add]; exact (hstep i).symm

lemma single_pos_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : (Fin (2 * k) → ℤ) → Prop,
      singleDef A ∧
      ∀ z, cubeDef z → (A z ↔ (Finset.univ.filter (fun i : Fin (2 * k) => z i = 1)).card < k) := by
  classical
  let N := 4 * k + 1
  let bound : Fin N → Fin N → Option ℤ := fun u v =>
    if u.val = 0 ∧ v.val = 4 * k then some ((k : ℤ) - 1)
    else if ∃ i : Fin (2 * k), u.val = 2 * i.val + 2 ∧ (v.val = 2 * i.val ∨ v.val = 2 * i.val + 1) then some 0
    else none
  let src : Fin (2 * k) → Fin N := fun i => ⟨2 * i.val, by omega⟩
  let dst : Fin (2 * k) → Fin N := fun i => ⟨2 * i.val + 1, by omega⟩
  let shift : Fin (2 * k) → ℤ := fun _ => 0
  let A : (Fin (2 * k) → ℤ) → Prop := fun z =>
    ∃ H : Fin N → ℤ, Feas bound H ∧ ∀ i, z i = shift i + H (dst i) - H (src i)
  refine ⟨A, ⟨N, bound, src, dst, shift, fun _ => Iff.rfl⟩, ?_⟩
  intro z hcube
  have hpos_sum : (∑ i : Fin (2 * k), max (0 : ℤ) (z i)) =
      ((Finset.univ.filter (fun i : Fin (2 * k) => z i = 1)).card : ℤ) := by
    have h1 : ∀ i : Fin (2 * k), max (0 : ℤ) (z i) = if z i = 1 then 1 else 0 := by
      intro i; have := hcube i
      by_cases h : z i = 1
      · rw [if_pos h, h]; decide
      · rw [if_neg h]; omega
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨H, hH, hz⟩
    have hstep : ∀ i : Fin (2 * k),
        max (0 : ℤ) (z i) ≤ H ⟨2 * i.val + 2, by omega⟩ - H ⟨2 * i.val, by omega⟩ := by
      intro i
      have hb1 : bound ⟨2 * i.val + 2, by omega⟩ ⟨2 * i.val, by omega⟩ = some 0 := by
        simp only [bound]
        rw [if_neg (by omega), if_pos ⟨i, rfl, Or.inl rfl⟩]
      have hb2 : bound ⟨2 * i.val + 2, by omega⟩ ⟨2 * i.val + 1, by omega⟩ = some 0 := by
        simp only [bound]
        rw [if_neg (by omega), if_pos ⟨i, rfl, Or.inr rfl⟩]
      have h1 := hH _ _ 0 hb1
      have h2 := hH _ _ 0 hb2
      have hzi := hz i
      simp only [shift, src, dst, zero_add] at hzi
      omega
    let fn : ℕ → ℤ := fun r => if h : r < 2 * k then max (0 : ℤ) (z ⟨r, h⟩) else 0
    have htel : ∀ m : ℕ, (hm : m ≤ 2 * k) →
        (∑ r ∈ Finset.range m, fn r) ≤
          H ⟨2 * m, by omega⟩ - H ⟨0, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ]
        have h1 := ih (by omega)
        have h2 := hstep ⟨m, by omega⟩
        dsimp only at h2
        have hfm : fn m = max (0 : ℤ) (z ⟨m, by omega⟩) := dif_pos (by omega)
        have hH' : H ⟨2 * (m + 1), by omega⟩ = H ⟨2 * m + 2, by omega⟩ :=
          congrArg H (Fin.ext (show 2 * (m + 1) = 2 * m + 2 by omega))
        rw [hH', hfm]; linarith
    have hb_top : bound ⟨0, by omega⟩ ⟨4 * k, by omega⟩ = some ((k : ℤ) - 1) := by
      simp [bound]
    have htop := hH _ _ ((k : ℤ) - 1) hb_top
    have hall := htel (2 * k) le_rfl
    have hsum_eq : (∑ r ∈ Finset.range (2 * k), fn r) =
        ∑ i : Fin (2 * k), max (0 : ℤ) (z i) := by
      rw [← Fin.sum_univ_eq_sum_range fn (2 * k)]
      exact Finset.sum_congr rfl (fun i _ => dif_pos i.isLt)
    rw [hsum_eq, hpos_sum] at hall
    have h4k : H ⟨2 * (2 * k), by omega⟩ = H ⟨4 * k, by omega⟩ :=
      congrArg H (Fin.ext (show 2 * (2 * k) = 4 * k by omega))
    rw [h4k] at hall
    omega
  · intro hlt
    let prefMax : ℕ → ℤ := fun t => ∑ r ∈ Finset.range t, if h : r < 2 * k then max (0 : ℤ) (z ⟨r, h⟩) else 0
    let H : Fin N → ℤ := fun u =>
      if u.val % 2 = 0 then prefMax (u.val / 2)
      else prefMax (u.val / 2) + if h : u.val / 2 < 2 * k then z ⟨u.val / 2, h⟩ else 0
    refine ⟨H, ?_, ?_⟩
    · intro u v c hb
      unfold bound at hb
      split_ifs at hb with htop hstep
      · injection hb with hc; subst hc
        have hu : u.val = 0 := htop.1
        have hv : v.val = 4 * k := htop.2
        have hHu : H u = 0 := by simp [H, hu, prefMax]
        have hHv : H v = ((Finset.univ.filter (fun i : Fin (2 * k) => z i = 1)).card : ℤ) := by
          have hev : v.val % 2 = 0 := by omega
          have hdiv : v.val / 2 = 2 * k := by omega
          simp only [H, hev, ↓reduceIte, hdiv, prefMax]
          have h1 : (∑ r ∈ Finset.range (2 * k), if h : r < 2 * k then max (0 : ℤ) (z ⟨r, h⟩) else 0) =
              ∑ i : Fin (2 * k), max (0 : ℤ) (z i) := by
            rw [← Fin.sum_univ_eq_sum_range (fun r => if h : r < 2 * k then max (0 : ℤ) (z ⟨r, h⟩) else 0) (2 * k)]
            exact Finset.sum_congr rfl (fun i _ => dif_pos i.isLt)
          rw [h1, hpos_sum]
        rw [hHu, hHv]; omega
      · injection hb with hc; subst hc
        obtain ⟨i, hu, hv⟩ := hstep
        have hu_ev : u.val % 2 = 0 := by omega
        have hu_div : u.val / 2 = i.val + 1 := by omega
        have hHu : H u = prefMax i.val + max (0 : ℤ) (z i) := by
          simp only [H, hu_ev, ↓reduceIte, hu_div, prefMax]
          rw [Finset.sum_range_succ, dif_pos i.isLt]
        rcases hv with hv0 | hv1
        · have hv_ev : v.val % 2 = 0 := by omega
          have hv_div : v.val / 2 = i.val := by omega
          have hHv : H v = prefMax i.val := by simp [H, hv_ev, hv_div]
          rw [hHu, hHv]; omega
        · have hv_odd : v.val % 2 ≠ 0 := by omega
          have hv_div : v.val / 2 = i.val := by omega
          have hHv : H v = prefMax i.val + z i := by
            simp only [H, hv_odd, ↓reduceIte, hv_div, dif_pos i.isLt]
          rw [hHu, hHv]; omega
    · intro i
      simp only [shift, src, dst, zero_add]
      have h1 : (2 * i.val) % 2 = 0 := by omega
      have h2 : (2 * i.val) / 2 = i.val := by omega
      have h3 : (2 * i.val + 1) % 2 ≠ 0 := by omega
      have h4 : (2 * i.val + 1) / 2 = i.val := by omega
      simp only [H, h1, h2, h3, h4, ↓reduceIte, dif_pos i.isLt]
      ring

end PEqualNP.Outside.L_lib_2421_aux.Part3


theorem PEqualNP.Outside.L_lib_2421 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k b : ℕ, 2 ≤ k → 0 < b →
  let s := 4*k
  let l := 2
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
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  let I := Fin (2*k)
  let W := I → ℤ
  let cube := fun (z : W) => ∀ i, (z i).natAbs ≤ 1
  let total := fun (z : W) => ∑ i, z i
  let single := fun (A : W → Prop) =>
    ∃ (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
      (src dst : I → Fin N) (shift : I → ℤ), ∀ z, A z ↔
        ∃ H : Fin N → ℤ, (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
          ∀ i, z i = shift i + H (dst i) - H (src i)
  let arc := fun (order : I ≃ I) (start : I) =>
    Finset.univ.filter (fun i : I =>
      ((order.symm i).val + 2*k - start.val) % (2*k) < k)
  let covers := fun (q : ℕ) => ∃ orders : Fin q → (I ≃ I),
    ∀ S : Finset I, S.card = k → ∃ j t, arc (orders j) t = S
  let bank := fun (q e : ℕ) => ∃ A : Fin q → W → Prop,
    (∀ j, single (A j)) ∧ (∀ z, fits (profile z) ↔ ∀ j, A j z) ∧
    (Finset.univ.filter (fun j : Fin q => ∃ z, cube z ∧ A j z ∧ total z ≠ 0)).card ≤ e
  let M := Nat.choose (2*k) k
  let H := ∑ j ∈ Finset.range k, (1 : ℚ) / ((j+1 : ℕ) : ℚ)
  ∃ h : ℕ, covers h ∧ (∀ q, covers q → h ≤ q) ∧
    M ≤ 2*k*h ∧ ((2*k*h : ℕ) : ℚ) ≤ (M : ℚ)*H ∧
    ∀ q e : ℕ, bank q e ↔ h ≤ q ∨ (0 < e ∧ 2 ≤ q) := by
  intro k b hk hb s l p D mesh C legal rim step hx vy around F V fits profile I W cube total single arc covers bank M H
  classical
  have hfits_iff : ∀ z : W, fits (profile z) ↔ PEqualNP.Outside.L_lib_2421_aux.Part3.validVec z := by
    intro z
    have hprof_eq : profile z = PEqualNP.Outside.L_lib_2421_aux.Part1.prof k z := by
      funext h
      dsimp only [profile, PEqualNP.Outside.L_lib_2421_aux.Part1.prof]
      simp only [PEqualNP.Outside.L_lib_2421_aux.Mesh.normalize_ite]
    have hposs : fits (profile z) ↔ PEqualNP.Outside.L_lib_2421_aux.Mesh.General.possible b 2 (PEqualNP.Outside.L_lib_2421_aux.Part1.prof k z) := by
      rw [hprof_eq]
      dsimp only [fits, PEqualNP.Outside.L_lib_2421_aux.Mesh.General.possible,
        PEqualNP.Outside.L_lib_2421_aux.Mesh.legal, PEqualNP.Outside.L_lib_2421_aux.Mesh.mesh,
        PEqualNP.Outside.L_lib_2421_aux.Mesh.rim, PEqualNP.Outside.L_lib_2421_aux.Mesh.circ,
        PEqualNP.Outside.L_lib_2421_aux.Mesh.east, PEqualNP.Outside.L_lib_2421_aux.Mesh.north,
        PEqualNP.Outside.L_lib_2421_aux.Mesh.path, PEqualNP.Outside.L_lib_2421_aux.Mesh.step,
        legal, mesh, rim, around, hx, vy, step, s, l, p, D]
      simp only [PEqualNP.Outside.L_lib_2421_aux.Mesh.normalize_ite]
      exact Iff.rfl
    rw [hposs]
    exact PEqualNP.Outside.L_lib_2421_aux.Part1.possible_prof_iff hk z
  have harc_eq : ∀ (o : I ≃ I) (t : I), arc o t = PEqualNP.Outside.L_lib_2421_aux.Part2.arcDef o t := by
    intro o t
    ext i
    simp only [arc, PEqualNP.Outside.L_lib_2421_aux.Part2.arcDef, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcovers_iff : ∀ q : ℕ, covers q ↔ PEqualNP.Outside.L_lib_2421_aux.Part2.coversDef k q := by
    intro q
    simp only [covers, PEqualNP.Outside.L_lib_2421_aux.Part2.coversDef, harc_eq]
    exact Iff.rfl
  have hsingle_iff : ∀ A : W → Prop, single A ↔ PEqualNP.Outside.L_lib_2421_aux.Part3.singleDef A := by
    intro A; rfl
  obtain ⟨h, hh_cov, hh_min, hlb, hub⟩ := PEqualNP.Outside.L_lib_2421_aux.Part2.exists_h_bounds k hk
  have hh_pos : 0 < h := by
    have hMpos : 0 < Nat.choose (2 * k) k := Nat.choose_pos (by omega)
    by_contra h0
    have : h = 0 := by omega
    rw [this, mul_zero] at hlb
    omega
  refine ⟨h, (hcovers_iff h).mpr hh_cov, fun q hq => hh_min q ((hcovers_iff q).mp hq), hlb, hub, ?_⟩
  intro q e
  constructor
  · rintro ⟨A, hAsing, hAfits, hAunb⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq0' : q = 0 := by omega
      subst hq0'
      have hv : PEqualNP.Outside.L_lib_2421_aux.Part3.validVec (fun _ : I => (2 : ℤ)) :=
        (hfits_iff _).mp ((hAfits _).mpr (fun j => j.elim0))
      have h2 := hv.1 ⟨0, by omega⟩
      simp at h2
    by_cases hcase : 0 < e ∧ 2 ≤ q
    · exact Or.inr hcase
    · left
      have hbal_all : ∀ j : Fin q, ∀ z : W, PEqualNP.Outside.L_lib_2421_aux.Part3.cubeDef z →
          A j z → PEqualNP.Outside.L_lib_2421_aux.Part3.totalDef z = 0 := by
        intro j z hcz hAjz
        by_cases he0 : e = 0
        · subst he0
          have hemp : (Finset.univ.filter (fun j : Fin q => ∃ z, cube z ∧ A j z ∧ total z ≠ 0)) = ∅ :=
            Finset.card_eq_zero.mp (Nat.le_zero.mp hAunb)
          by_contra hne
          have hmem : j ∈ Finset.univ.filter (fun j : Fin q => ∃ z, cube z ∧ A j z ∧ total z ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, z, hcz, hAjz, hne⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty j hmem
        · have hq1 : q = 1 := by omega
          have hall : ∀ j' : Fin q, A j' z := by
            intro j'
            have : j' = j := Fin.ext (by omega)
            rwa [this]
          exact ((hfits_iff z).mp ((hAfits z).mpr hall)).2.1
      have hsub_all : ∀ j : Fin q, ∀ z : W, PEqualNP.Outside.L_lib_2421_aux.Part3.validVec z → A j z :=
        fun j z hz => ((hAfits z).mp ((hfits_iff z).mpr hz)) j
      have hex_ord : ∀ j : Fin q, ∃ order : I ≃ I,
          ∀ S : Finset I, S.card = k → ¬ A j (PEqualNP.Outside.L_lib_2421_aux.Part3.signVec S) →
            ∃ t, PEqualNP.Outside.L_lib_2421_aux.Part2.arcDef order t = S :=
        fun j => PEqualNP.Outside.L_lib_2421_aux.Part3.balanced_single_covers hk (A j)
          ((hsingle_iff (A j)).mp (hAsing j)) (hsub_all j) (hbal_all j)
      choose orders horders using hex_ord
      apply hh_min q
      refine ⟨orders, fun S hScard => ?_⟩
      have hnot_valid : ¬ PEqualNP.Outside.L_lib_2421_aux.Part3.validVec
          (PEqualNP.Outside.L_lib_2421_aux.Part3.signVec S) := by
        intro hv
        have hfilt : Finset.univ.filter (fun i : I => PEqualNP.Outside.L_lib_2421_aux.Part3.signVec S i = 1) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, PEqualNP.Outside.L_lib_2421_aux.Part3.signVec]
          by_cases hi : i ∈ S <;> simp [hi]
        have hlt := hv.2.2
        rw [hfilt, hScard] at hlt
        omega
      have hnot_all : ¬ ∀ j : Fin q, A j (PEqualNP.Outside.L_lib_2421_aux.Part3.signVec S) :=
        fun hall => hnot_valid ((hfits_iff _).mp ((hAfits _).mpr hall))
      push_neg at hnot_all
      obtain ⟨j, hj⟩ := hnot_all
      obtain ⟨t, ht⟩ := horders j S hScard hj
      exact ⟨j, t, ht⟩
  · rintro (hqh | ⟨hepos, hq2⟩)
    · obtain ⟨orders0, horders0⟩ := hh_cov
      let orders : Fin q → (I ≃ I) := fun j =>
        if hj : j.val < h then orders0 ⟨j.val, hj⟩ else orders0 ⟨0, hh_pos⟩
      have hex_A : ∀ j : Fin q, ∃ Aj : W → Prop,
          PEqualNP.Outside.L_lib_2421_aux.Part3.singleDef Aj ∧
          ∀ z, Aj z ↔ PEqualNP.Outside.L_lib_2421_aux.Part3.cubeDef z ∧
            PEqualNP.Outside.L_lib_2421_aux.Part3.totalDef z = 0 ∧
            ∀ t : I, (∑ i ∈ PEqualNP.Outside.L_lib_2421_aux.Part2.arcDef (orders j) t, z i) ≤ (k : ℤ) - 1 :=
        fun j => PEqualNP.Outside.L_lib_2421_aux.Part3.single_cycle_arc hk (orders j)
      choose A hAsing hAspec using hex_A
      refine ⟨A, fun j => (hsingle_iff (A j)).mpr (hAsing j), ?_, ?_⟩
      · intro z
        rw [hfits_iff z]
        constructor
        · intro ⟨hcz, htz, hpk⟩ j
          rw [hAspec j z]
          refine ⟨hcz, htz, fun t => ?_⟩
          let P1 := Finset.univ.filter (fun i : I => z i = 1)
          have h1 : (∑ i ∈ PEqualNP.Outside.L_lib_2421_aux.Part2.arcDef (orders j) t, z i) ≤
              ∑ i ∈ PEqualNP.Outside.L_lib_2421_aux.Part2.arcDef (orders j) t, if i ∈ P1 then (1 : ℤ) else 0 := by
            apply Finset.sum_le_sum; intro i _
            have hci := hcz i
            by_cases hi : z i = 1
            · have hm : i ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              rw [if_pos hm, hi]
            · have hm : i ∉ P1 := fun h => hi (Finset.mem_filter.mp h).2
              rw [if_neg hm]; omega
          have h2 : (∑ i ∈ PEqualNP.Outside.L_lib_2421_aux.Part2.arcDef (orders j) t, if i ∈ P1 then (1 : ℤ) else 0) ≤
              (P1.card : ℤ) := by
            rw [← Finset.sum_filter]
            have hsub : (PEqualNP.Outside.L_lib_2421_aux.Part2.arcDef (orders j) t).filter (fun i => i ∈ P1) ⊆ P1 :=
              fun x hx => (Finset.mem_filter.mp hx).2
            calc (∑ _i ∈ (PEqualNP.Outside.L_lib_2421_aux.Part2.arcDef (orders j) t).filter (fun i => i ∈ P1), (1 : ℤ))
                ≤ ∑ _i ∈ P1, (1 : ℤ) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
              _ = (P1.card : ℤ) := by simp
          have hpk' : P1.card < k := hpk
          omega
        · intro hall
          have h0 := (hAspec ⟨0, by omega⟩ z).mp (hall ⟨0, by omega⟩)
          refine ⟨h0.1, h0.2.1, ?_⟩
          let P1 := Finset.univ.filter (fun i : I => z i = 1)
          let N1 := Finset.univ.filter (fun i : I => z i = -1)
          have hdisj : Disjoint P1 N1 := by
            rw [Finset.disjoint_left]; intro x h1 h2
            have a1 := (Finset.mem_filter.mp h1).2
            have a2 := (Finset.mem_filter.mp h2).2
            omega
          have htot_eq : (P1.card : ℤ) - (N1.card : ℤ) = 0 := by
            have hsub : P1 ∪ N1 ⊆ Finset.univ := Finset.subset_univ _
            have hz0 : ∀ i ∈ (Finset.univ : Finset I), i ∉ P1 ∪ N1 → z i = 0 := by
              intro i _ hi
              have hci := h0.1 i
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P1, N1, not_or] at hi
              omega
            have hs : (∑ i : I, z i) = (P1.card : ℤ) - (N1.card : ℤ) := by
              rw [← Finset.sum_subset hsub hz0, Finset.sum_union hdisj]
              have s1 : (∑ i ∈ P1, z i) = (P1.card : ℤ) := by
                have hc : ∀ i ∈ P1, z i = 1 := fun i hi => (Finset.mem_filter.mp hi).2
                rw [Finset.sum_congr rfl hc]; simp
              have s2 : (∑ i ∈ N1, z i) = -(N1.card : ℤ) := by
                have hc : ∀ i ∈ N1, z i = -1 := fun i hi => (Finset.mem_filter.mp hi).2
                rw [Finset.sum_congr rfl hc]; simp
              rw [s1, s2]; ring
            have ht := h0.2.1
            unfold PEqualNP.Outside.L_lib_2421_aux.Part3.totalDef at ht
            linarith
          have hcard_le : P1.card + N1.card ≤ 2 * k := by
            calc P1.card + N1.card = (P1 ∪ N1).card := (Finset.card_union_of_disjoint hdisj).symm
              _ ≤ (Finset.univ : Finset I).card := Finset.card_le_card (Finset.subset_univ _)
              _ = 2 * k := by simp [I]
          change P1.card < k
          by_contra hge
          have hP1k : P1.card = k := by omega
          obtain ⟨j0, t0, ht0⟩ := horders0 P1 hP1k
          let jq : Fin q := ⟨j0.val, by omega⟩
          have hord_eq : orders jq = orders0 j0 := dif_pos j0.isLt
          have hle := ((hAspec jq z).mp (hall jq)).2.2 t0
          rw [hord_eq, ht0] at hle
          have hsumP1 : (∑ i ∈ P1, z i) = (k : ℤ) := by
            have hc : ∀ i ∈ P1, z i = 1 := fun i hi => (Finset.mem_filter.mp hi).2
            rw [Finset.sum_congr rfl hc]
            simp [hP1k]
          linarith
      · have hemp : (Finset.univ.filter (fun j : Fin q => ∃ z, cube z ∧ A j z ∧ total z ≠ 0)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          obtain ⟨z, _, hAjz, hne⟩ := (Finset.mem_filter.mp hj).2
          exact hne ((hAspec j z).mp hAjz).2.1
        rw [show (Finset.univ.filter (fun j : Fin q => ∃ z, cube z ∧ A j z ∧ total z ≠ 0)) = ∅ by convert hemp]
        simp
    · obtain ⟨Abal, hAbal_s, hAbal_spec⟩ := PEqualNP.Outside.L_lib_2421_aux.Part3.single_cycle_bal hk
      obtain ⟨Apos, hApos_s, hApos_spec⟩ := PEqualNP.Outside.L_lib_2421_aux.Part3.single_pos_bound hk
      let A : Fin q → W → Prop := fun j => if j.val = 1 then Apos else Abal
      refine ⟨A, ?_, ?_, ?_⟩
      · intro j
        dsimp only [A]
        split_ifs
        · exact (hsingle_iff Apos).mpr hApos_s
        · exact (hsingle_iff Abal).mpr hAbal_s
      · intro z
        rw [hfits_iff z]
        constructor
        · intro ⟨hcz, htz, hpk⟩ j
          dsimp only [A]
          split_ifs
          · exact (hApos_spec z hcz).mpr hpk
          · exact (hAbal_spec z).mpr ⟨hcz, htz⟩
        · intro hall
          have h0 : Abal z := by
            have := hall ⟨0, by omega⟩
            simpa [A] using this
          have h1 : Apos z := by
            have := hall ⟨1, by omega⟩
            simpa [A] using this
          obtain ⟨hcz, htz⟩ := (hAbal_spec z).mp h0
          exact ⟨hcz, htz, (hApos_spec z hcz).mp h1⟩
      · have hsub : Finset.univ.filter (fun j : Fin q => ∃ z, cube z ∧ A j z ∧ total z ≠ 0) ⊆ {⟨1, by omega⟩} := by
          intro j hj
          obtain ⟨z, _, hAjz, hne⟩ := (Finset.mem_filter.mp hj).2
          rw [Finset.mem_singleton]
          by_contra hj1
          have hv1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
          have hbalz : Abal z := by simpa [A, hv1] using hAjz
          exact hne ((hAbal_spec z).mp hbalz).2
        calc (Finset.univ.filter (fun j : Fin q => ∃ z, cube z ∧ A j z ∧ total z ≠ 0)).card
            ≤ ({⟨1, by omega⟩} : Finset (Fin q)).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
          _ ≤ e := hepos
