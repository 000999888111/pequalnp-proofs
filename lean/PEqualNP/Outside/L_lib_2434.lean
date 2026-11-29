import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Fin.Rotate

namespace PEqualNP.Outside.L_lib_2434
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

end PEqualNP.Outside.L_lib_2434

namespace PEqualNP.Outside.L_lib_2434.General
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

end PEqualNP.Outside.L_lib_2434.General

namespace PEqualNP.Outside.L_lib_2434.Several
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

end PEqualNP.Outside.L_lib_2434.Several

namespace PEqualNP.Outside.L_lib_2434.Queries
open PEqualNP.Outside.L_lib_2434 PEqualNP.Outside.L_lib_2434.General PEqualNP.Outside.L_lib_2434.Several Finset
open scoped Classical

def placed {s n} (p : Fin n→Cell s) (z : Fin n→ℤ) (h : Cell s) :=
  ∑ i, if p i=h then z i else 0

theorem before_refl {s} (a : Cell s) : Before a a := ⟨le_refl _,le_refl _⟩
theorem before_trans {s} {a b c : Cell s} (h : Before a b) (g : Before b c) : Before a c :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

theorem at_site {s n} {p : Fin n→Cell s} (pi : Function.Injective p) (z : Fin n→ℤ) (i : Fin n) :
    placed p z (p i)=z i := by simp [placed,pi.eq_iff]

theorem outside_site {s n} (p : Fin n→Cell s) (z : Fin n→ℤ) {v : Cell s} (h : ∀ i, p i≠v) :
    placed p z v=0 := by simp [placed,h]

theorem sum_placed {s n} (p : Fin n→Cell s) (z : Fin n→ℤ) (I : Finset (Cell s)) :
    (∑ h∈I,placed p z h) = ∑ i : Fin n, if p i∈I then z i else 0 := by
  classical
  rw [show (∑ h∈I,placed p z h)=∑ h∈I, ∑ i : Fin n, if p i=h then z i else 0 by rfl,sum_comm]
  apply sum_congr rfl
  intro i _
  simp

def cutCondition {s n} (p : Fin n→Cell s) (z : Fin n→ℤ) :=
  ∀ U : Finset (Fin n), (∀ j∈U, ∀ i, Before (p i) (p j) → i∈U) → (∑ i∈U,z i) ≤ 0

theorem site_characterization {s n b l} (hl : 2 ≤ l) (p : Fin n→Cell s)
    (xi : Function.Injective (fun i => (p i).1)) (yi : Function.Injective (fun i => (p i).2)) (z : Fin n→ℤ) :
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
    have atI (i : Fin n) : p i∈I ↔ i∈U := by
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
      have mem (i : Fin n) : i∈U ↔ p i∈I := by simp [U]
      have down : ∀ j∈U, ∀ i, Before (p i) (p j) → i∈U :=
        fun j hj i ij => (mem i).mpr (closed _ ((mem j).mp hj) _ ij)
      have le:=cuts U down
      rw [sum_placed,←sum_filter]
      exact le

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open Finset
open scoped Classical

abbrev Edge (n : ℕ) := Fin n × Fin n
def Compatible {n} (d : Option (Edge n)) (A B : Finset (Fin n)) :=
  ∀ i j, j∈B → d≠some (i,j) → i∈A
def pairCuts {n} (d : Option (Edge n)) (a c : Fin n→ℤ) :=
  ∀ A B, Compatible d A B → (∑ j∈B,c j) ≤ ∑ i∈A,a i
def survives {n} (d : Option (Edge n)) (a c : Fin n→ℤ) :=
  ∀ e, d=some e → a e.1+c e.2 ≤ ∑ i,a i

theorem pair_cuts_iff {n} (d : Option (Edge n)) (a c : Fin n→ℤ)
    (total : ∑ i,a i=∑ j,c j) :
    pairCuts d a c ↔ (∀ i,0 ≤ a i) ∧ (∀ j,0 ≤ c j) ∧ survives d a c := by
  classical
  constructor
  · intro cuts
    refine ⟨?_,?_,?_⟩
    · intro i
      have h:=cuts {i} ∅ (fun _ _ h _ => False.elim (notMem_empty _ h))
      simpa using h
    · intro j
      have h:=cuts univ (univ.erase j) (fun i _ _ _ => mem_univ i)
      have sum:=sum_erase_add univ c (mem_univ j)
      omega
    · rintro ⟨i,j⟩ rfl
      have closed : Compatible (some (i,j)) (univ.erase i) {j} := by
        intro u v hv ne
        obtain rfl:=mem_singleton.mp hv
        exact mem_erase.mpr ⟨fun e => ne (by rw [e]),mem_univ _⟩
      have h:=cuts (univ.erase i) {j} closed
      rw [sum_singleton] at h
      have sum:=sum_erase_add univ a (mem_univ i)
      change a i+c j ≤ ∑ k,a k
      omega
  · rintro ⟨as,cs,individual⟩ A B closed
    by_cases allA : A=univ
    · rw [allA,total]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => cs j)
    by_cases empty : B=∅
    · rw [empty,sum_empty]
      exact sum_nonneg (fun i _ => as i)
    have miss : ∃ i, i∉A := by
      by_contra! h
      exact allA (eq_univ_of_forall h)
    obtain ⟨i,hi⟩:=miss
    obtain ⟨j,hj⟩:=nonempty_iff_ne_empty.mpr empty
    have forbidden (v) (hv : v∈B) : d=some (i,v) := by
      by_contra ne
      exact hi (closed i v hv ne)
    have dval:=forbidden j hj
    have single : B={j} := by
      ext v
      constructor
      · intro hv
        have h : (i,j)=(i,v) := Option.some.inj (dval.symm.trans (forbidden v hv))
        exact mem_singleton.mpr (congrArg Prod.snd h).symm
      · intro hv
        rwa [mem_singleton.mp hv]
    have full : A=univ.erase i := by
      ext u
      simp only [mem_erase,mem_univ,and_true]
      constructor
      · exact fun hu eq => hi (eq ▸ hu)
      · intro ne
        exact closed u j hj (fun h => ne (congrArg Prod.fst (Option.some.inj (h.symm.trans dval))))
    rw [single,full,sum_singleton]
    have h:=individual (i,j) dval
    change a i+c j ≤ _ at h
    have sum:=sum_erase_add univ a (mem_univ i)
    omega

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open PEqualNP.Outside.L_lib_2434 PEqualNP.Outside.L_lib_2434.Several PEqualNP.Outside.L_lib_2434.General Finset
open scoped Classical

abbrev row {n} (i : Fin n) : Fin (n+n) := Fin.castAdd n i
abbrev col {n} (i : Fin n) : Fin (n+n) := Fin.natAdd n i
def ordered {s n} (p : Fin (n+n)→Cell s) (d : Option (Edge n)) := ∀ i j,
    ((p i).1<(p j).1 ∧ (p j).2<(p i).2) ↔ i.val<n ∧ n ≤ j.val ∧
      ∀ e : Edge n, d=some e → (i.val,j.val)≠(e.1.val,n+e.2.val)

theorem before_sites {s n} (p : Fin (n+n)→Cell s) (d : Option (Edge n))
    (xi : Function.Injective (fun i => (p i).1)) (yi : Function.Injective (fun i => (p i).2))
    (ord : ordered p d) (i j : Fin (n+n)) : Before (p i) (p j) ↔
      i=j ∨ ∃ u v : Fin n, i=row u ∧ j=col v ∧ d≠some (u,v) := by
  constructor
  · intro ij
    by_cases eq : i=j
    · exact Or.inl eq
    have strict : (p i).1<(p j).1 ∧ (p j).2<(p i).2 :=
      ⟨lt_of_le_of_ne ij.1 (fun h => eq (xi h)),lt_of_le_of_ne ij.2 (fun h => eq (yi h.symm))⟩
    obtain ⟨lo,hi,allowed⟩:=(ord i j).mp strict
    let u : Fin n:=⟨i.val,lo⟩
    let v : Fin n:=⟨j.val-n,by have:=j.isLt; omega⟩
    have je : j=col v := Fin.ext (by change j.val=n+(j.val-n); omega)
    refine Or.inr ⟨u,v,Fin.ext rfl,je,?_⟩
    intro notallowed
    apply allowed (u,v) notallowed
    exact Prod.ext rfl (congrArg Fin.val je)
  · rintro (rfl|⟨u,v,rfl,rfl,ne⟩)
    · exact before_refl _
    · have strict := (ord (row u) (col v)).mpr (by
        refine ⟨u.isLt,by change n ≤ n+v.val; omega,?_⟩
        rintro ⟨i,j⟩ eq same
        have lo:=congrArg Prod.fst same
        have hi:=congrArg Prod.snd same
        change u.val=i.val at lo
        change n+v.val=n+j.val at hi
        exact ne (by rwa [Fin.ext lo,show v=j from Fin.ext (by omega)]))
      exact ⟨strict.1.le,strict.2.le⟩

theorem sum_sides {n} (z : Fin (n+n)→ℤ) (U : Finset (Fin (n+n))) :
    (∑ i∈U,z i)=(∑ i ∈ univ.filter (fun i : Fin n => row i∈U),z (row i))+
      ∑ j ∈ univ.filter (fun j : Fin n => col j∈U),z (col j) := by
  classical
  have all : (∑ i∈U,z i)=∑ i : Fin (n+n), if i∈U then z i else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [all,Fin.sum_univ_add,sum_filter,sum_filter]

theorem pair_site_cuts {s n} (p : Fin (n+n)→Cell s) (d : Option (Edge n))
    (xi : Function.Injective (fun i => (p i).1)) (yi : Function.Injective (fun i => (p i).2))
    (ord : ordered p d) (z : Fin (n+n)→ℤ) :
    cutCondition p z ↔ pairCuts d (fun i => -z (row i)) (fun j => z (col j)) := by
  classical
  constructor
  · intro cuts A B compatible
    let U:=univ.filter (Fin.addCases (fun i : Fin n => i∈A) (fun j : Fin n => j∈B))
    have left (i : Fin n) : row i∈U ↔ i∈A := by simp [U,row]
    have right (j : Fin n) : col j∈U ↔ j∈B := by
      simp only [U,mem_filter,mem_univ,true_and,col,Fin.addCases_right]
    have down : ∀ j∈U, ∀ i, Before (p i) (p j) → i∈U := by
      intro j hj i ij
      rcases (before_sites p d xi yi ord i j).mp ij with rfl|⟨u,v,rfl,rfl,allowed⟩
      · exact hj
      · exact (left _).mpr (compatible u v ((right _).mp hj) allowed)
    have h:=cuts U down
    rw [sum_sides] at h
    have aeq : univ.filter (fun i : Fin n => row i∈U)=A := by ext; simp [left]
    have beq : univ.filter (fun j : Fin n => col j∈U)=B := by ext; simp only [mem_filter,mem_univ,true_and,right]
    rw [aeq,beq] at h
    rw [sum_neg_distrib]
    change (∑ j∈B,z (col j)) ≤ -(∑ i∈A,z (row i))
    omega
  · intro cuts U closed
    let A:=univ.filter (fun i : Fin n => row i∈U)
    let B:=univ.filter (fun j : Fin n => col j∈U)
    have compatible : Compatible d A B := by
      intro i j hj allowed
      apply mem_filter.mpr
      exact ⟨mem_univ _,closed _ (mem_filter.mp hj).2 _ ((before_sites p d xi yi ord _ _).mpr
        (Or.inr ⟨i,j,rfl,rfl,allowed⟩))⟩
    have h:=cuts A B compatible
    rw [sum_neg_distrib] at h
    change (∑ j∈B,z (col j)) ≤ -(∑ i∈A,z (row i)) at h
    rw [sum_sides]
    change (∑ i∈A,z (row i))+(∑ j∈B,z (col j)) ≤ 0
    omega

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open Finset
open scoped Classical

def admissible {n} (K : ℕ) (a c : Fin n→ℤ) :=
  (∀ i,0 ≤ a i ∧ a i ≤ K) ∧ (∀ j,0 ≤ c j ∧ c j ≤ K) ∧ (∑ i,a i)=(∑ j,c j)
noncomputable def bad {n} (a c : Fin n→ℤ) : Finset (Edge n) :=
  univ.filter (fun e => (∑ i,a i)<a e.1+c e.2)
def center {n} (S : Finset (Edge n)) :=
  (∃ i, ∀ e∈S,e.1=i) ∨ (∃ j, ∀ e∈S,e.2=j)
def star {n} (K : ℕ) (S : Finset (Edge n)) := S.card ≤ K ∧ center S

theorem pairwise_star {n} (hn : 0<n) (S : Finset (Edge n))
    (meet : ∀ e∈S,∀ f∈S,e.1=f.1 ∨ e.2=f.2) : center S := by
  classical
  by_cases ne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact Or.inl ⟨⟨0,hn⟩,fun e h => (notMem_empty _ h).elim⟩
  obtain ⟨a,ha⟩:=ne
  by_cases same : ∀ e∈S,e.1=a.1
  · exact Or.inl ⟨_,same⟩
  push Not at same
  obtain ⟨b,hb,diff⟩:=same
  have eq:=(meet b hb a ha).resolve_left diff
  refine Or.inr ⟨a.2,fun u hu => ?_⟩
  by_contra no
  have a':=(meet u hu a ha).resolve_right no
  have b':=(meet u hu b hb).resolve_right (fun h => no (h.trans eq))
  exact diff (b'.symm.trans a')

theorem two_le {n} (w : Fin n→ℤ) (nz : ∀ i,0 ≤ w i) {i j} (ne : i≠j) :
    w i+w j ≤ ∑ q,w q := by
  have h:=sum_le_sum_of_subset_of_nonneg (f:=w) (subset_univ ({i,j}:Finset (Fin n))) (fun q _ _ => nz q)
  simpa [ne] using h

theorem heavy_count {α β : Type*} [Fintype β] (S : Finset α) (g : α→β) (w : β→ℤ) (x : ℤ)
    (nonneg : ∀ i,0 ≤ w i) (bounded : 0 ≤ x ∧ x ≤ ∑ i,w i)
    (inj : Set.InjOn g S) (heavy : ∀ e∈S, (∑ i,w i)<x+w (g e)) : (S.card:ℤ) ≤ x := by
  classical
  by_cases ne : S.Nonempty
  swap
  · simpa [not_nonempty_iff_eq_empty.mp ne] using bounded.1
  obtain ⟨a,ha⟩:=ne
  have whole : (∑ e∈S,w (g e)) ≤ ∑ i,w i := by
    rw [←sum_image inj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nonneg i)
  have rest : ((S.erase a).card:ℤ) ≤ ∑ e∈S.erase a,w (g e) := by
    calc
      _ = ∑ _e∈S.erase a,(1:ℤ) := by simp
      _ ≤ _ := sum_le_sum (fun e he => by have h:=heavy e (mem_of_mem_erase he); omega)
  have card:=card_erase_add_one ha
  have split:=sum_erase_add S (fun e => w (g e)) ha
  have h:=heavy a ha
  omega

theorem bad_is_star {n K} (hn : 0<n) (a c : Fin n→ℤ) (valid : admissible K a c) : star K (bad a c) := by
  classical
  obtain ⟨capA,capC,total⟩:=valid
  have fail (e) (h : e∈bad a c) := (mem_filter.mp h).2
  have axis : center (bad a c) := by
    apply pairwise_star hn
    intro e he f hf
    by_contra! apart
    have h1:=two_le a (fun i => (capA i).1) apart.1
    have h2:=two_le c (fun j => (capC j).1) apart.2
    have h3:=fail e he
    have h4:=fail f hf
    omega
  refine ⟨?_,axis⟩
  rcases axis with ⟨i,h⟩|⟨j,h⟩
  · have inj : Set.InjOn Prod.snd (bad a c : Finset (Edge n)) :=
      fun e he f hf ef => Prod.ext ((h e he).trans (h f hf).symm) ef
    have bound:=(single_le_sum (f:=a) (fun k _ => (capA k).1) (mem_univ i)).trans_eq total
    have sz:=heavy_count (bad a c) Prod.snd c (a i) (fun k => (capC k).1) ⟨(capA i).1,bound⟩ inj
      (fun e he => by have r:=fail e he; rwa [h e he,total] at r)
    have hi:=(capA i).2
    omega
  · have inj : Set.InjOn Prod.fst (bad a c : Finset (Edge n)) :=
      fun e he f hf ef => Prod.ext ef ((h e he).trans (h f hf).symm)
    have bound:=(single_le_sum (f:=c) (fun k _ => (capC k).1) (mem_univ j)).trans_eq total.symm
    have sz:=heavy_count (bad a c) Prod.fst a (c j) (fun k => (capA k).1) ⟨(capC j).1,bound⟩ inj
      (fun e he => by have r:=fail e he; rw [h e he] at r; omega)
    have hj:=(capC j).2
    omega

theorem star_subset {n K} {A B : Finset (Edge n)} (sub : A ⊆ B) (h : star K B) : star K A := by
  refine ⟨(card_le_card sub).trans h.1,?_⟩
  rcases h.2 with ⟨i,e⟩|⟨j,e⟩
  · exact Or.inl ⟨i,fun q hq => e q (sub hq)⟩
  · exact Or.inr ⟨j,fun q hq => e q (sub hq)⟩

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open PEqualNP.Outside.L_lib_2434 PEqualNP.Outside.L_lib_2434.Several PEqualNP.Outside.L_lib_2434.General Finset
open scoped Classical

def supply {n} (z : Fin (n+n)→ℤ) (i : Fin n) := -z (row i)
def demand {n} (z : Fin (n+n)→ℤ) (j : Fin n) := z (col j)
theorem supply_balance {n} (z : Fin (n+n)→ℤ) :
    (∑ i,z i)=0 ↔ (∑ i,supply z i)=∑ j,demand z j := by
  rw [Fin.sum_univ_add]
  simp only [supply,demand,sum_neg_distrib,row,col]
  omega

theorem charge_limit (v : ℤ) (l : ℕ) : 3*v.natAbs ≤ 2*l ↔
    -((2*l/3:ℕ):ℤ) ≤ v ∧ v ≤ ((2*l/3:ℕ):ℤ) := by
  cases v <;> simp [Int.natAbs] <;> omega

theorem physical_profile {s n b l} (hl : 2 ≤ l) (p : Fin (n+n)→Cell s) (d : Option (Edge n))
    (xi : Function.Injective (fun i => (p i).1)) (yi : Function.Injective (fun i => (p i).2))
    (order : ordered p d) (z : Fin (n+n)→ℤ) :
    possible b l (placed p z) ↔ admissible (2*l/3) (supply z) (demand z) ∧ survives d (supply z) (demand z) := by
  rw [site_characterization hl p xi yi z,supply_balance,pair_site_cuts p d xi yi order]
  constructor
  · rintro ⟨total,cap,cuts⟩
    obtain ⟨sa,sc,pass⟩:=(pair_cuts_iff d (supply z) (demand z) total).mp cuts
    refine ⟨⟨fun i => ⟨sa i,?_⟩,fun j => ⟨sc j,?_⟩,total⟩,pass⟩
    · have a:=((charge_limit _ _).mp (cap (row i))).1
      unfold supply
      omega
    · exact ((charge_limit _ _).mp (cap (col j))).2
  · rintro ⟨⟨as,cs,total⟩,pass⟩
    refine ⟨total,?_,(pair_cuts_iff d _ _ total).mpr ⟨fun i => (as i).1,fun j => (cs j).1,pass⟩⟩
    apply Fin.addCases
    · intro i
      apply (charge_limit _ _).mpr
      have lo:=(as i).1
      have hi:=(as i).2
      unfold supply at lo hi
      simp only [row] at lo hi
      omega
    · intro j
      apply (charge_limit _ _).mpr
      have lo:=(cs j).1
      have hi:=(cs j).2
      unfold demand at lo hi
      simp only [col] at lo hi
      omega

abbrev Menu (n : ℕ) := Fin (n+n)→Set ℤ
abbrev Family (n s : ℕ) := Option (Edge n)→Fin (n+n)→Cell s
def good {n s} (p : Family n s) := ∀ d, Function.Injective (fun i => (p d i).1) ∧
  Function.Injective (fun i => (p d i).2) ∧ ordered (p d) d
def accepts {n s} (b l : ℕ) (p : Family n s) (d : Option (Edge n)) (A : Menu n) :=
  ∃ z : Fin (n+n)→ℤ, (∀ i,z i∈A i) ∧ possible b l (placed (p d) z)
def single {n} (A : Menu n) := ∀ i,∃ z : ℤ,A i={z}
noncomputable def changes {n s} (b l : ℕ) (p : Family n s) (A : Menu n) :=
  univ.filter (fun e : Edge n => decide (accepts b l p (some e) A)≠decide (accepts b l p none A))

theorem query_star {n s b l} (hn : 0<n) (hl : 2 ≤ l) (p : Family n s) (hp : good p) (A : Menu n) :
    star (2*l/3) (changes b l p A) := by
  classical
  have char (d : Option (Edge n)) (z : Fin (n+n)→ℤ) :=
    physical_profile (b:=b) hl (p d) d (hp d).1 (hp d).2.1 (hp d).2.2 z
  have yes (z : Fin (n+n)→ℤ) (ok : admissible (2*l/3) (supply z) (demand z)) :
      possible b l (placed (p none) z) := (char none z).mpr ⟨ok,by intro e h; cases h⟩
  by_cases baseline : accepts b l p none A
  · obtain ⟨z,allowed,possibleZ⟩:=baseline
    have valid:=((char none z).mp possibleZ).1
    apply star_subset (B:=bad (supply z) (demand z)) _ (bad_is_star hn _ _ valid)
    intro e he
    have diff:=(mem_filter.mp he).2
    have initial : accepts b l p none A := ⟨z,allowed,possibleZ⟩
    have no : ¬accepts b l p (some e) A := by
      intro a
      exact diff (by simp [a,initial])
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra! safe
    apply no
    exact ⟨z,allowed,(char (some e) z).mpr ⟨valid,fun q eq => (Option.some.inj eq) ▸ safe⟩⟩
  · have empty : changes b l p A=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have diff:=(mem_filter.mp he).2
      have no : ¬accepts b l p (some e) A := by
        rintro ⟨z,allowed,fe⟩
        exact baseline ⟨z,allowed,yes z ((char (some e) z).mp fe).1⟩
      exact diff (by simp [baseline,no])
    rw [empty]
    exact ⟨by simp,Or.inl ⟨⟨0,hn⟩,fun e h => (notMem_empty _ h).elim⟩⟩

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open PEqualNP.Outside.L_lib_2434 Finset
open scoped Classical

theorem single_profile {n s b l} (hl : 2 ≤ l) (p : Family n s) (hp : good p)
    (a c : Fin n→ℤ) (ok : admissible (2*l/3) a c) :
    ∃ A : Menu n, single A ∧ changes b l p A=bad a c := by
  classical
  let z : Fin (n+n)→ℤ:=Fin.addCases (fun i => -a i) c
  let A : Menu n:=fun i => {z i}
  have sz : supply z=a := by
    funext i
    simp only [supply,z,row,Fin.addCases_left,neg_neg]
  have cz : demand z=c := by
    funext j
    simp only [demand,z,col,Fin.addCases_right]
  have ans (d) : accepts b l p d A ↔ survives d a c := by
    have char:=physical_profile (b:=b) hl (p d) d (hp d).1 (hp d).2.1 (hp d).2.2 z
    rw [sz,cz] at char
    constructor
    · rintro ⟨w,allowed,fit⟩
      have eq : w=z := funext fun i => Set.mem_singleton_iff.mp (allowed i)
      exact (char.mp (eq ▸ fit)).2
    · exact fun h => ⟨z,fun i => Set.mem_singleton _,char.mpr ⟨ok,h⟩⟩
  refine ⟨A,fun i => ⟨_,rfl⟩,?_⟩
  have no : accepts b l p none A := (ans _).mpr (fun _ e => by cases e)
  ext e
  have someAns : accepts b l p (some e) A ↔ a e.1+c e.2 ≤ ∑ i,a i := by
    rw [ans]
    exact ⟨fun h => h e rfl,fun h f eq => (Option.some.inj eq) ▸ h⟩
  simp only [changes,bad,mem_filter,mem_univ,true_and,decide_eq_true no,ne_eq]
  by_cases h : accepts b l p (some e) A
  · have v:=someAns.mp h
    simp [h]; omega
  · have v:=mt someAns.mpr h
    simp [h]; omega

theorem row_vectors {n K} (i : Fin n) (J : Finset (Fin n)) (lim : J.card ≤ K) :
    ∃ a c : Fin n→ℤ, admissible K a c ∧ ∀ e : Edge n, e∈bad a c ↔ e.1=i ∧ e.2∈J := by
  classical
  let a:=fun u : Fin n => if u=i then (J.card:ℤ) else 0
  let c:=fun v : Fin n => if v∈J then (1:ℤ) else 0
  have asum : ∑ u,a u=(J.card:ℤ) := by simp [a]
  have csum : ∑ v,c v=(J.card:ℤ) := by simp [c]
  refine ⟨a,c,⟨?_,?_,asum.trans csum.symm⟩,?_⟩
  · intro u
    by_cases h : u=i <;> simp [a,h,lim]
  · intro v
    by_cases h : v∈J
    · have pos:=card_pos.mpr (⟨v,h⟩ : J.Nonempty)
      simp only [c,ite_eq_left h]
      omega
    · simp [c,h]
  · intro e
    simp only [bad,mem_filter,mem_univ,true_and,asum,a,c]
    by_cases eq : e.1=i <;> by_cases mem : e.2∈J <;> simp [eq,mem]
    exact nonempty_iff_ne_empty.mp ⟨_,mem⟩

theorem project_center {n} (S : Finset (Edge n)) (i : Fin n) (fixed : ∀ e∈S,e.1=i) (e : Edge n) :
    e∈S ↔ e.1=i ∧ e.2∈S.image Prod.snd := by
  constructor
  · exact fun h => ⟨fixed e h,mem_image_of_mem _ h⟩
  · rintro ⟨a,b⟩
    obtain ⟨f,hf,equ⟩:=mem_image.mp b
    have eq : f=e := Prod.ext ((fixed f hf).trans a.symm) equ
    exact eq ▸ hf

theorem star_vectors {n K} (S : Finset (Edge n)) (hS : star K S) :
    ∃ a c : Fin n→ℤ, admissible K a c ∧ bad a c=S := by
  classical
  rcases hS.2 with ⟨i,axis⟩|⟨j,axis⟩
  · obtain ⟨a,c,ok,mem⟩:=row_vectors i (S.image Prod.snd) ((card_image_le).trans hS.1)
    exact ⟨a,c,ok,Finset.ext (fun e => (mem e).trans (project_center S i axis e).symm)⟩
  · obtain ⟨c,a,ok,mem⟩:=row_vectors j (S.image Prod.fst) ((card_image_le).trans hS.1)
    refine ⟨a,c,⟨ok.2.1,ok.1,ok.2.2.symm⟩,?_⟩
    ext e
    have swap : e∈bad a c ↔ (e.2,e.1)∈bad c a := by
      simp only [bad,mem_filter,mem_univ,true_and,ok.2.2,add_comm]
    rw [swap,mem]
    constructor
    · rintro ⟨y,x⟩
      obtain ⟨f,hf,equ⟩:=mem_image.mp x
      have eq : f=e := Prod.ext equ ((axis f hf).trans y.symm)
      exact eq ▸ hf
    · exact fun h => ⟨axis e h,mem_image_of_mem _ h⟩

theorem realize_star {n s b l} (hl : 2 ≤ l) (p : Family n s) (hp : good p)
    (S : Finset (Edge n)) (hs : star (2*l/3) S) : ∃ A : Menu n, single A ∧ changes b l p A=S := by
  obtain ⟨a,c,ok,eq⟩:=star_vectors S hs
  obtain ⟨A,one,changed⟩:=single_profile (b:=b) hl p hp a c ok
  exact ⟨A,one,changed.trans eq⟩

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open Finset
open scoped Classical

abbrev Tests (n t : ℕ) := Fin t→Finset (Edge n)
noncomputable def word {n t} (S : Tests n t) (e : Edge n) := univ.filter (fun j => e∈S j)
def identifies {n t} (S : Tests n t) := (∀ e,(word S e).Nonempty) ∧ Function.Injective (word S)
def available (n K t : ℕ) := ∃ S : Tests n t, (∀ j,star K (S j)) ∧ identifies S
noncomputable def doubleCount {n t} (S : Tests n t) := (univ.filter (fun e => 2 ≤ (word S e).card)).card

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open Finset
open scoped Classical

theorem response_codes {n t} (F : Option (Edge n)→Fin t→Bool) (S : Tests n t)
    (changes : ∀ e j, e∈S j ↔ F (some e) j≠F none j) :
    Function.Injective F ↔ identifies S := by
  classical
  have eq_none (e : Edge n) : F (some e)=F none ↔ word S e=∅ := by
    constructor
    · intro eq
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact ((changes e j).mp (mem_filter.mp hj).2) (congrFun eq j)
    · intro empty
      funext j
      by_contra h
      have m : j∈word S e := mem_filter.mpr ⟨mem_univ _,(changes e j).mpr h⟩
      rw [empty] at m
      exact notMem_empty _ m
  have eq_two (e f : Edge n) : F (some e)=F (some f) ↔ word S e=word S f := by
    have bool : ∀ a b c : Bool, a=b ↔ (a≠c ↔ b≠c) := by decide
    constructor
    · intro eq
      ext j
      simp only [word,mem_filter,mem_univ,true_and,changes,congrFun eq j]
    · intro eq
      funext j
      apply (bool _ _ (F none j)).mpr
      have same : j∈word S e ↔ j∈word S f := by rw [eq]
      simpa only [word,mem_filter,mem_univ,true_and,changes] using same
  constructor
  · intro inj
    refine ⟨fun e => nonempty_iff_ne_empty.mpr (fun h => Option.some_ne_none e (inj ((eq_none e).mpr h))),?_⟩
    exact fun _ _ h => Option.some.inj (inj ((eq_two _ _).mpr h))
  · rintro ⟨nonempty,inj⟩ u v eq
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some e => exact ((nonempty e).ne_empty ((eq_none e).mp eq.symm)).elim
    | some e =>
      cases v with
      | none => exact ((nonempty e).ne_empty ((eq_none e).mp eq)).elim
      | some f => exact congrArg some (inj ((eq_two e f).mp eq))

def validList {n s t} (b l : ℕ) (p : Family n s) (only : Bool) (ask : Fin t→Menu n) :=
  (∀ j,only=true → single (ask j)) ∧
    Function.Injective (fun (d : Option (Edge n)) (j : Fin t) => decide (accepts b l p d (ask j)))

theorem read_list {n s t b l} (hn : 0<n) (hl : 2 ≤ l) (p : Family n s) (hp : good p) (only : Bool)
    (ask : Fin t→Menu n) (valid : validList b l p only ask) :
    (∀ j, star (2*l/3) (changes b l p (ask j))) ∧ identifies (fun j => changes b l p (ask j)) := by
  refine ⟨fun j => query_star hn hl p hp _,?_⟩
  exact (response_codes _ _ (fun e j => by simp [changes])).mp valid.2

theorem write_list {n s t b l} (hl : 2 ≤ l) (p : Family n s) (hp : good p) (only : Bool)
    (S : Tests n t) (stars : ∀ j,star (2*l/3) (S j)) (distinct : identifies S) :
    ∃ ask : Fin t→Menu n, validList b l p only ask ∧ ∀ j, changes b l p (ask j)=S j := by
  classical
  choose ask one codes using (fun j => realize_star (b:=b) hl p hp (S j) (stars j))
  refine ⟨ask,⟨fun j _ => one j,?_⟩,codes⟩
  apply (response_codes _ S ?_).mpr distinct
  intro e j
  rw [←codes j]
  simp [changes]

theorem equivalent_lists {n s t b l} (hn : 0<n) (hl : 2 ≤ l) (p : Family n s) (hp : good p) (only : Bool) :
    (∃ ask : Fin t→Menu n, validList b l p only ask) ↔ available n (2*l/3) t := by
  constructor
  · rintro ⟨ask,h⟩
    exact ⟨_,read_list hn hl p hp only ask h⟩
  · rintro ⟨S,stars,id⟩
    obtain ⟨ask,h,_⟩:=write_list hl p hp only S stars id
    exact ⟨ask,h⟩

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open Finset
open scoped Classical

theorem one_subset {α : Type*} {A B : Finset α} (ne : A.Nonempty) (sub : A ⊆ B) (one : B.card ≤ 1) :
    A=B := eq_of_subset_of_card_le sub (by have:=card_pos.mpr ne; omega)

theorem count_nonempty {α : Type*} (U : Finset α) (f : α→ℕ) (pos : ∀ i∈U,0<f i) :
    U.card ≤ ∑ i∈U,f i := by
  calc
    _ = ∑ _i∈U,1 := by simp
    _ ≤ _ := sum_le_sum (fun i h => pos i h)

theorem count_exact {α : Type*} (U : Finset α) (f : α→ℕ) (pos : ∀ i∈U,0<f i)
    (sum : (∑ i∈U,f i)=U.card) (i : α) (hi : i∈U) : f i=1 := by
  classical
  have sub:=count_nonempty (U.erase i) f (fun k h => pos k (mem_of_mem_erase h))
  have add:=sum_erase_add U f hi
  have card:=card_erase_add_one hi
  have nz:=pos i hi
  omega

theorem rows_lower {n K t} (hn : 2 ≤ n) (short : t<2*n) (W : Edge n→Finset (Fin t))
    (R C : Fin n→Finset (Fin t)) (z : Fin n) (empty : R z=∅)
    (total : (∑ i,(R i).card)+(∑ j,(C j).card)=t)
    (support : ∀ e, W e ⊆ R e.1 ∪ C e.2) (yes : ∀ e,(W e).Nonempty) (inj : Function.Injective W)
    (loadBound : ∀ u, (univ.filter (fun e => u∈W e)).card ≤ K) :
    t=2*n-1 ∧ n ≤ K ∧ (n-1)^2 ≤ (univ.filter (fun e => 2 ≤ (W e).card)).card ∧
      (univ.filter (fun e => 2 ≤ (W e).card)).card ≤ n*(n-1) := by
  classical
  have through (i j : Fin n) (hi : R i=∅) : W (i,j) ⊆ C j := by simpa [hi] using support (i,j)
  have cpos (j : Fin n) : 0<(C j).card := card_pos.mpr ((yes (z,j)).mono (through z j empty))
  let U:=univ.erase z
  have size : U.card=n-1 := by simp [U]
  have rpos (i : Fin n) (hi : i∈U) : 0<(R i).card := by
    by_contra! bad
    have gone : R i=∅ := card_eq_zero.mp (by omega)
    have diff:=(mem_erase.mp hi).1
    have big (j : Fin n) : 2 ≤ (C j).card := by
      by_contra! small
      have a:=one_subset (yes (z,j)) (through z j empty) (by omega)
      have b:=one_subset (yes (i,j)) (through i j gone) (by omega)
      exact diff (congrArg Prod.fst (inj (b.trans a.symm)))
    have lim:=sum_le_sum (s:=univ) (fun j _ => big j)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at lim
    omega
  have sumR : (∑ i∈U,(R i).card)=∑ i,(R i).card := by
    simpa only [empty,card_empty,add_zero,U] using sum_erase_add univ (fun i => (R i).card) (mem_univ z)
  have lowR:=count_nonempty U (fun i => (R i).card) rpos
  have lowC:=count_nonempty univ (fun j => (C j).card) (fun j _ => cpos j)
  simp only [card_univ,Fintype.card_fin] at lowC
  have eqR : (∑ i∈U,(R i).card)=U.card := by omega
  have eqC : (∑ j,(C j).card)=n := by omega
  have number : t=2*n-1 := by omega
  have cone (j : Fin n) : (C j).card=1 := count_exact univ (fun j => (C j).card) (fun k _ => cpos k)
    (by simpa only [card_univ,Fintype.card_fin] using eqC) j (mem_univ j)
  have zeroCode (j : Fin n) : W (z,j)=C j :=
    one_subset (yes _) (through z j empty) (cone j).le
  have full (i : Fin n) (hi : i∈U) : ∃ u : Fin t, ∀ j : Fin n,u∈W (i,j) := by
    obtain ⟨u,ru⟩:=card_eq_one.mp (count_exact U _ rpos eqR i hi)
    refine ⟨u,fun j => ?_⟩
    by_contra miss
    have sub : W (i,j) ⊆ C j := by
      intro v hv
      rcases mem_union.mp (support (i,j) hv) with rh|ch
      · rw [ru] at rh
        exact (miss ((mem_singleton.mp rh) ▸ hv)).elim
      · exact ch
    have same:=(one_subset (yes _) sub (cone j).le).trans (zeroCode j).symm
    exact (mem_erase.mp hi).1 (congrArg Prod.fst (inj same))
  obtain ⟨i,hi⟩:=card_pos.mp (show 0<U.card by omega)
  obtain ⟨u,uses⟩:=full i hi
  have cap : n ≤ K := by
    have sub : univ.image (fun j : Fin n => (i,j)) ⊆ univ.filter (fun e => u∈W e) := by
      intro e he
      obtain ⟨j,_,rfl⟩:=mem_image.mp he
      exact mem_filter.mpr ⟨mem_univ _,uses j⟩
    have c:=card_le_card sub
    rw [card_image_of_injective _ (fun j k h => congrArg Prod.snd h),card_univ,Fintype.card_fin] at c
    exact c.trans (loadBound u)
  let twice:=fun i : Fin n => (univ.filter (fun j : Fin n => 2 ≤ (W (i,j)).card)).card
  have zeroLine : twice z=0 := by simp [twice,zeroCode,cone]
  have many (i : Fin n) (hi : i∈U) : n-1 ≤ twice i := by
    obtain ⟨u,all⟩:=full i hi
    let small:=univ.filter (fun j : Fin n => ¬2 ≤ (W (i,j)).card)
    have atMost : small.card ≤ 1 := by
      apply card_le_one.mpr
      intro j hj k hk
      have same (v : Fin n) (hv : v∈small) : W (i,v)={u} := by
        have sz:=(mem_filter.mp hv).2
        exact (one_subset (singleton_nonempty u) (singleton_subset_iff.mpr (all v)) (by omega)).symm
      exact congrArg Prod.snd (inj ((same j hj).trans (same k hk).symm))
    have partition:=card_filter_add_card_filter_not (s:=univ) (p:=fun j : Fin n => 2 ≤ (W (i,j)).card)
    change twice i+small.card=univ.card at partition
    simp only [card_univ,Fintype.card_fin] at partition
    omega
  have max (i : Fin n) : twice i ≤ n := by simpa only [Fintype.card_fin] using card_le_univ (univ.filter (fun j : Fin n => 2 ≤ (W (i,j)).card))
  have combined : (univ.filter (fun e => 2 ≤ (W e).card)).card=∑ i∈U,twice i := by
    have asRows : (univ.filter (fun e => 2 ≤ (W e).card)).card=∑ i,twice i := by
      simp only [twice,card_filter,Fintype.sum_prod_type]
    rw [asRows]
    simpa only [U,zeroLine,add_zero] using (sum_erase_add univ twice (mem_univ z)).symm
  rw [combined]
  have lo:=sum_le_sum (s:=U) many
  have up:=sum_le_sum (s:=U) (fun i _ => max i)
  simp only [sum_const,smul_eq_mul,size] at lo up
  exact ⟨number,cap,by simpa only [pow_two] using lo,by simpa only [Nat.mul_comm n] using up⟩

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open Finset
open scoped Classical

theorem swap_count {n} (P : Edge n→Prop) :
    (univ.filter (fun e : Edge n => P e.swap)).card=(univ.filter P).card := by
  classical
  simp only [card_filter,Fintype.sum_prod_type,Prod.swap_prod_mk]
  rw [sum_comm]

theorem short_lists {n K t} (hn : 2 ≤ n) (short : t<2*n) (S : Tests n t)
    (stars : ∀ j,star K (S j)) (id : identifies S) :
    t=2*n-1 ∧ n ≤ K ∧ (n-1)^2 ≤ doubleCount S ∧ doubleCount S ≤ n*(n-1) := by
  classical
  have chooseCenter (j : Fin t) : ∃ v : Fin n ⊕ Fin n,
      ∀ e∈S j, v=Sum.inl e.1 ∨ v=Sum.inr e.2 := by
    rcases (stars j).2 with ⟨i,h⟩|⟨c,h⟩
    · exact ⟨Sum.inl i,fun e he => Or.inl (congrArg Sum.inl (h e he).symm)⟩
    · exact ⟨Sum.inr c,fun e he => Or.inr (congrArg Sum.inr (h e he).symm)⟩
  choose key atKey using chooseCenter
  let slots:=fun v => univ.filter (fun j : Fin t => key j=v)
  let R:=fun i : Fin n => slots (Sum.inl i)
  let C:=fun j : Fin n => slots (Sum.inr j)
  have total : (∑ i,(R i).card)+(∑ j,(C j).card)=t := by
    change (∑ i,(slots (Sum.inl i)).card)+(∑ j,(slots (Sum.inr j)).card)=t
    rw [←Fintype.sum_sum_type (f:=fun v => (slots v).card)]
    simp only [slots,card_filter]
    rw [sum_comm]
    simp
  have cover (e : Edge n) : word S e ⊆ R e.1 ∪ C e.2 := by
    intro j hj
    rcases atKey j e (mem_filter.mp hj).2 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have load (q : Fin t) : (univ.filter (fun e => q∈word S e)).card ≤ K := by
    have same : univ.filter (fun e => q∈word S e)=S q := by ext; simp [word]
    rw [same]
    exact (stars q).1
  by_cases miss : ∃i,R i=∅
  · obtain ⟨i,hi⟩:=miss
    exact rows_lower hn short (word S) R C i hi total cover id.1 id.2 load
  push Not at miss
  have missing : ∃j,C j=∅ := by
    by_contra! full
    have x:=count_nonempty univ (fun i => (R i).card)
      (fun i _ => card_pos.mpr (miss i))
    have y:=count_nonempty univ (fun j => (C j).card)
      (fun j _ => card_pos.mpr (full j))
    simp only [card_univ,Fintype.card_fin] at x y
    omega
  obtain ⟨j,hj⟩:=missing
  have reverseCover (e : Edge n) : word S e.swap ⊆ C e.1 ∪ R e.2 := by
    rw [union_comm]
    exact cover e.swap
  have reverseLoad (q : Fin t) : (univ.filter (fun e : Edge n => q∈word S e.swap)).card ≤ K := by
    have eq : (univ.filter (fun e : Edge n => q∈word S e.swap)).card =
        (univ.filter (fun e : Edge n => q∈word S e)).card := by
      simp only [card_filter,Fintype.sum_prod_type,Prod.swap_prod_mk]
      rw [sum_comm]
    exact eq.le.trans (load q)
  have h:=rows_lower hn short (fun e : Edge n => word S e.swap) C R j hj
    ((Nat.add_comm _ _).trans total) reverseCover (fun e => id.1 _) (id.2.comp Prod.swap_injective) reverseLoad
  have eq : (univ.filter (fun e : Edge n => 2 ≤ (word S e.swap).card)).card = doubleCount S := by
    simp only [doubleCount,card_filter,Fintype.sum_prod_type,Prod.swap_prod_mk]
    rw [sum_comm]
  exact ⟨h.1,h.2.1,h.2.2.1.trans_eq eq,eq.ge.trans h.2.2.2⟩

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open Finset
open scoped Classical

theorem encode {n K t} {V : Type*} [Fintype V] (hn : 0<n) (B : Finset V) (patterns : Edge n→Finset V)
    (size : B.card ≤ t) (within : ∀ e,patterns e ⊆ B)
    (use : ∀ v∈B,star K (univ.filter (fun e => v∈patterns e)))
    (live : ∀ e,(patterns e).Nonempty) (inj : Function.Injective patterns) :
    ∃ S : Tests n t, (∀ j,star K (S j)) ∧ identifies S ∧ ∀ e,(word S e).card=(patterns e).card := by
  classical
  have ht : Fintype.card B ≤ t := by simpa using size
  let label : B ↪ Fin t := (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb ht)
  let part:=fun e : Edge n => univ.filter (fun u : B => u.1∈patterns e)
  let actual:=fun e => (part e).map label
  let S : Tests n t := fun j => univ.filter (fun e => j∈actual e)
  have decode (e : Edge n) : word S e=actual e := by ext; simp [word,S]
  have project (e : Edge n) : (part e).image Subtype.val=patterns e := by
    ext q
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩:=mem_image.mp h
      exact (mem_filter.mp hu).2
    · intro h
      exact mem_image.mpr ⟨⟨q,within e h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have count (e) : (actual e).card=(patterns e).card := by
    change ((part e).map label).card=_
    rw [card_map,←project e,card_image_of_injective _ Subtype.val_injective]
  have active (j : Fin t) : star K (S j) := by
    by_cases on : ∃ v : B,label v=j
    · obtain ⟨v,rfl⟩:=on
      have eq : S (label v)=univ.filter (fun e => v.1∈patterns e) := by
        ext e
        simp [S,actual,part]
      rw [eq]
      exact use v.1 v.2
    · have eq : S j=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e h
        obtain ⟨v,_,hj⟩:=mem_map.mp (mem_filter.mp h).2
        exact on ⟨v,hj⟩
      rw [eq]
      exact ⟨by simp,Or.inl ⟨⟨0,hn⟩,fun e h => (notMem_empty _ h).elim⟩⟩
  refine ⟨S,active,⟨fun e => card_pos.mp (by rw [decode,count]; exact card_pos.mpr (live e)),?_⟩,
    fun e => by rw [decode,count]⟩
  intro e f eq
  apply inj
  rw [decode,decode] at eq
  change (part e).map label=(part f).map label at eq
  have same:=Finset.map_injective label eq
  simpa only [project] using congrArg (Finset.image (Subtype.val : B→V)) same

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open Finset
open scoped Classical

abbrev Endpoints (n : ℕ) := Fin n ⊕ Fin n
noncomputable def pattern {n} (R C : Edge n→Prop) (e : Edge n) : Finset (Endpoints n) :=
  (if R e then {Sum.inl e.1} else ∅) ∪ (if C e then {Sum.inr e.2} else ∅)

theorem left_bit {n} (R C : Edge n→Prop) (e : Edge n) (i : Fin n) :
    Sum.inl i∈pattern R C e ↔ R e ∧ i=e.1 := by
  classical
  by_cases a : R e <;> by_cases b : C e <;> simp [pattern,a,b]
theorem right_bit {n} (R C : Edge n→Prop) (e : Edge n) (j : Fin n) :
    Sum.inr j∈pattern R C e ↔ C e ∧ j=e.2 := by
  classical
  by_cases a : R e <;> by_cases b : C e <;> simp [pattern,a,b]
theorem double_bit {n} (R C : Edge n→Prop) (e : Edge n) :
    2 ≤ (pattern R C e).card ↔ R e ∧ C e := by
  classical
  by_cases a : R e <;> by_cases b : C e <;> simp [pattern,a,b]

theorem pattern_inj {n} (R C : Edge n→Prop) (live : ∀ e,R e ∨ C e)
    (row_single : ∀ e f, ¬C e → ¬C f → e.1=f.1 → e=f)
    (col_single : ∀ e f, ¬R e → ¬R f → e.2=f.2 → e=f) : Function.Injective (pattern R C) := by
  intro e f eq
  have left (i) : (R e ∧ i=e.1) ↔ (R f ∧ i=f.1) := by rw [←left_bit,eq,left_bit R C]
  have right (j) : (C e ∧ j=e.2) ↔ (C f ∧ j=f.2) := by rw [←right_bit,eq,right_bit R C]
  by_cases re : R e
  · have rf:=(left e.1).mp ⟨re,rfl⟩
    by_cases ce : C e
    · exact Prod.ext rf.2 ((right e.2).mp ⟨ce,rfl⟩).2
    · exact row_single e f ce (fun h => ce ((right f.2).mpr ⟨h,rfl⟩).1) rf.2
  · have cf:=(right e.2).mp ⟨(live e).resolve_left re,rfl⟩
    exact col_single e f re (fun h => re ((left f.1).mpr ⟨h,rfl⟩).1) cf.2

theorem row_size {n} (R C : Edge n→Prop) (i : Fin n) :
    (univ.filter (fun e => Sum.inl i∈pattern R C e)).card=
      (univ.filter (fun j : Fin n => R (i,j))).card := by
  classical
  simp only [card_filter,Fintype.sum_prod_type,left_bit]
  rw [sum_eq_single i]
  · simp
  · intro k _ ne
    simp [Ne.symm ne]
  · simp

theorem col_size {n} (R C : Edge n→Prop) (j : Fin n) :
    (univ.filter (fun e => Sum.inr j∈pattern R C e)).card=
      (univ.filter (fun i : Fin n => C (i,j))).card := by
  classical
  simp only [card_filter,Fintype.sum_prod_type,right_bit]
  rw [sum_comm,sum_eq_single j]
  · simp
  · intro k _ ne
    simp [Ne.symm ne]
  · simp

theorem pattern_design {n K t} (hn : 0<n) (active : Finset (Endpoints n)) (size : active.card ≤ t)
    (R C : Edge n→Prop) (live : ∀ e,R e ∨ C e)
    (ar : ∀ e,R e → Sum.inl e.1∈active) (ac : ∀ e,C e → Sum.inr e.2∈active)
    (row_single : ∀ e f, ¬C e → ¬C f → e.1=f.1 → e=f)
    (col_single : ∀ e f, ¬R e → ¬R f → e.2=f.2 → e=f)
    (rlim : ∀ i,(univ.filter (fun j : Fin n => R (i,j))).card ≤ K)
    (clim : ∀ j,(univ.filter (fun i : Fin n => C (i,j))).card ≤ K) :
    ∃ S : Tests n t, (∀ j,star K (S j)) ∧ identifies S ∧
      doubleCount S=(univ.filter (fun e => R e ∧ C e)).card := by
  classical
  have within (e) : pattern R C e ⊆ active := by
    intro v hv
    cases v with
    | inl i =>
      obtain ⟨yes,rfl⟩:=(left_bit R C e i).mp hv
      exact ar e yes
    | inr j =>
      obtain ⟨yes,rfl⟩:=(right_bit R C e j).mp hv
      exact ac e yes
  have use (u : Endpoints n) (_ : u∈active) : star K (univ.filter (fun e => u∈pattern R C e)) := by
    cases u with
    | inl i => exact ⟨(row_size R C i).trans_le (rlim i),
        Or.inl ⟨i,fun e he => ((left_bit R C e i).mp (mem_filter.mp he).2).2.symm⟩⟩
    | inr j => exact ⟨(col_size R C j).trans_le (clim j),
        Or.inr ⟨j,fun e he => ((right_bit R C e j).mp (mem_filter.mp he).2).2.symm⟩⟩
  have nonempty (e) : (pattern R C e).Nonempty := by
    rcases live e with h|h
    · exact ⟨_,(left_bit R C e e.1).mpr ⟨h,rfl⟩⟩
    · exact ⟨_,(right_bit R C e e.2).mpr ⟨h,rfl⟩⟩
  obtain ⟨S,stars,id,counts⟩:=encode (K:=K) hn active (pattern R C) size within
    (fun v hv => by convert use v hv using 1; ext e; simp) nonempty
    (pattern_inj R C live row_single col_single)
  refine ⟨S,stars,id,congrArg Finset.card ?_⟩
  ext e
  simp only [mem_filter,mem_univ,true_and,counts,double_bit]

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open Finset
open scoped Classical

theorem std_filter {α : Type u} (q : α→Prop) [d : DecidablePred q] (s : Finset α) :
    @Finset.filter α q d s = @Finset.filter α q (fun x => Classical.propDecidable (q x)) s := by
  rw [Subsingleton.elim d (fun x => Classical.propDecidable (q x))]

theorem tuned {n K w} (hn : 2 ≤ n) (large : n ≤ K) (low : (n-1)^2 ≤ w) (high : w ≤ n*(n-1)) :
    ∃ S : Tests n (2*n-1), (∀ j,star K (S j)) ∧ identifies S ∧ doubleCount S=w := by
  classical
  let z : Fin n:=⟨0,by omega⟩
  let d:=n*(n-1)-w
  have split : n*(n-1)=(n-1)^2+(n-1) := by
    conv_lhs => arg 1; rw [show n=(n-1)+1 by omega]
    ring
  have amount : d ≤ (univ.erase z).card := by
    simp only [card_erase_of_mem (mem_univ z),card_univ,Fintype.card_fin]
    dsimp [d]
    omega
  obtain ⟨P,sub,cardP⟩:=exists_subset_card_eq amount
  have outside : z∉P := fun h => notMem_erase z univ (sub h)
  let B : Finset (Endpoints n):=univ.erase (Sum.inl z)
  let R:=fun e : Edge n => e.1≠z
  let C:=fun e : Edge n => ¬(e.1∈P ∧ e.2=z)
  have size : B.card ≤ 2*n-1 := by simp [B,Fintype.card_sum]; omega
  have live (e : Edge n) : R e ∨ C e := by
    by_cases h : e.1=z
    · exact Or.inr (fun v => outside (h ▸ v.1))
    · exact Or.inl h
  have ar (e) (he : R e) : Sum.inl e.1∈B := by simpa [B,R] using he
  have ac (e : Edge n) (_ : C e) : Sum.inr e.2∈B := by simp [B]
  have row_only (e f) (he : ¬C e) (hf : ¬C f) (eq : e.1=f.1) : e=f := by
    change ¬¬(_ ∧ _) at he hf
    exact Prod.ext eq ((not_not.mp he).2.trans (not_not.mp hf).2.symm)
  have col_only (e f) (he : ¬R e) (hf : ¬R f) (eq : e.2=f.2) : e=f := by
    change ¬e.1≠z at he
    change ¬f.1≠z at hf
    exact Prod.ext ((not_not.mp he).trans (not_not.mp hf).symm) eq
  have limit (F : Fin n→Prop) : (univ.filter F).card ≤ K :=
    (card_le_univ _).trans (by simpa only [Fintype.card_fin] using large)
  obtain ⟨S,stars,id,num⟩:=pattern_design (K:=K) (by omega) B size R C live ar ac row_only col_only
    (fun i => limit _) (fun j => limit _)
  refine ⟨S,stars,id,?_⟩
  let U:=(univ.erase z) ×ˢ (univ : Finset (Fin n))
  let missed:=P ×ˢ {z}
  have contained : missed ⊆ U := by
    intro e he
    exact mem_product.mpr ⟨sub (mem_product.mp he).1,mem_univ _⟩
  have eq : univ.filter (fun e : Edge n => R e ∧ C e)=U \ missed := by
    ext e
    simp only [R,C,U,missed,mem_filter,mem_univ,true_and,mem_sdiff,mem_product,mem_erase,mem_singleton,and_true]
  have eqsize : doubleCount S=(U \ missed).card := by
    apply num.trans
    simpa only [std_filter] using congrArg Finset.card eq
  rw [eqsize,card_sdiff_of_subset contained]
  change ((univ.erase z) ×ˢ (univ : Finset (Fin n))).card - (P ×ˢ ({z}:Finset (Fin n))).card=w
  simp only [card_product,card_univ,Fintype.card_fin,card_singleton,Nat.mul_one,
    card_erase_of_mem (mem_univ z),cardP]
  dsimp [d]
  rw [Nat.mul_comm (n-1) n]
  omega

theorem narrow {n K t} (hn : 2 ≤ n) (budget : K+1=n) (enough : 2*n ≤ t) : available n K t := by
  classical
  have : NeZero n:=⟨by omega⟩
  let turn:=finRotate n
  have different (i : Fin n) : turn i≠i := by
    intro h
    have e : i+(1:Fin n)=i+0 := by simpa only [turn,finRotate_apply,add_zero] using h
    have eq:=congrArg Fin.val (add_left_cancel e)
    change 1%n=0 at eq
    rw [Nat.mod_eq_of_lt (by omega)] at eq
    omega
  let R:=fun e : Edge n => e.2≠e.1
  let C:=fun e : Edge n => e.2≠turn e.1
  have live (e : Edge n) : R e ∨ C e := by
    by_cases eq : e.2=e.1
    · exact Or.inr (fun h => different e.1 (h.symm.trans eq))
    · exact Or.inl eq
  have row_only (e f) (he : ¬C e) (hf : ¬C f) (eq : e.1=f.1) : e=f :=
    Prod.ext eq ((not_not.mp he).trans ((congrArg turn eq).trans (not_not.mp hf).symm))
  have col_only (e f) (he : ¬R e) (hf : ¬R f) (eq : e.2=f.2) : e=f :=
    Prod.ext ((not_not.mp he).symm.trans (eq.trans (not_not.mp hf))) eq
  have cap (i : Fin n) : (univ.erase i).card ≤ K := by
    simp only [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  have rlim (i : Fin n) : (univ.filter (fun j : Fin n => R (i,j))).card ≤ K := by
    have eq : univ.filter (fun j : Fin n => R (i,j))=univ.erase i := by ext; simp [R]
    rw [eq]
    exact cap _
  have clim (j : Fin n) : (univ.filter (fun i : Fin n => C (i,j))).card ≤ K := by
    have eq : univ.filter (fun i : Fin n => C (i,j))=univ.erase (turn.symm j) := by
      ext i
      simp only [C,mem_filter,mem_univ,true_and,mem_erase,and_true]
      exact not_congr ⟨fun e => (turn.injective (e.symm.trans (turn.apply_symm_apply j).symm)),
        fun e => by rw [e,turn.apply_symm_apply]⟩
    rw [eq]
    exact cap _
  have size : (univ : Finset (Endpoints n)).card ≤ t := by simp [Endpoints,Fintype.card_sum]; omega
  obtain ⟨S,stars,id,_⟩:=pattern_design (K:=K) (by omega) univ size R C live
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) row_only col_only
    (fun i => by simpa only [std_filter] using rlim i) (fun j => by simpa only [std_filter] using clim j)
  exact ⟨S,stars,id⟩

end PEqualNP.Outside.L_lib_2434.Queries

namespace PEqualNP.Outside.L_lib_2434.Queries
open Finset
open scoped Classical

theorem classification {n s b l} (hn : 2 ≤ n) (hl : 2 ≤ l) (p : Family n s) (hp : good p) (only : Bool) :
    (∀ t, t<2*n → ((∃ ask : Fin t→Menu n, validList b l p only ask) ↔ t=2*n-1 ∧ n ≤ 2*l/3)) ∧
    (2*l/3+1=n → ∀ t, (∃ ask : Fin t→Menu n, validList b l p only ask) ↔ 2*n ≤ t) ∧
    (∀ w : ℕ, (∃ ask : Fin (2*n-1)→Menu n, validList b l p only ask ∧
      doubleCount (fun j => changes b l p (ask j))=w) ↔
      n ≤ 2*l/3 ∧ (n-1)^2 ≤ w ∧ w ≤ n*(n-1)) := by
  have equiv (t) := equivalent_lists (b:=b) (t:=t) (by omega) hl p hp only
  have short (t) (ht : t<2*n) :
      (∃ ask : Fin t→Menu n, validList b l p only ask) ↔ t=2*n-1 ∧ n ≤ 2*l/3 := by
    rw [equiv]
    constructor
    · rintro ⟨S,st,id⟩
      have h:=short_lists hn ht S st id
      exact ⟨h.1,h.2.1⟩
    · rintro ⟨rfl,large⟩
      have low : (n-1)^2 ≤ n*(n-1) := by
        simpa only [pow_two] using Nat.mul_le_mul_right (n-1) (Nat.sub_le n 1)
      obtain ⟨S,st,id,_⟩:=tuned hn large low (le_refl _)
      exact ⟨S,st,id⟩
  refine ⟨short,?_,?_⟩
  · intro cap t
    constructor
    · intro can
      by_contra! small
      have h:=((short t small).mp can).2
      omega
    · intro enough
      exact (equiv t).mpr (narrow hn cap enough)
  · intro w
    constructor
    · rintro ⟨ask,ok,num⟩
      obtain ⟨st,id⟩:=read_list (by omega) hl p hp only ask ok
      have h:=short_lists hn (show 2*n-1<2*n by omega) (fun j => changes b l p (ask j)) st id
      rw [num] at h
      exact h.2
    · rintro ⟨large,low,high⟩
      obtain ⟨S,st,id,num⟩:=tuned hn large low high
      obtain ⟨ask,ok,codes⟩:=write_list (b:=b) hl p hp only S st id
      exact ⟨ask,ok,(congrArg doubleCount (funext codes)).trans num⟩

theorem count_changes {n s t} (b l : ℕ) (p : Family n s) (ask : Fin t→Menu n) :
    doubleCount (fun j => changes b l p (ask j)) =
      (univ.filter (fun e : Edge n => 2 ≤ (univ.filter (fun j : Fin t =>
        decide (accepts b l p (some e) (ask j)) ≠ decide (accepts b l p none (ask j)))).card)).card := by
  classical
  simp only [doubleCount,word,changes,mem_filter,mem_univ,true_and,std_filter]

end PEqualNP.Outside.L_lib_2434.Queries

open Finset PEqualNP.Outside.L_lib_2434.Queries PEqualNP.Outside.L_lib_2434 PEqualNP.Outside.L_lib_2434.General in
theorem PEqualNP.Outside.L_lib_2434 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n b l : ℕ, 2 ≤ n → 0 < b → 2 ≤ l →
  let m := n
  let s := m+n
  let pitch := b+l
  let D := s*pitch+b
  let mesh := fun (x y : ℕ) => x % pitch ≤ b ∨ y % pitch ≤ b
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
    ∀ i : F, around f (i.1.val*pitch+b) (i.2.val*pitch+b) = 6*w i
  let J := Fin s
  let E := Fin m × Fin n
  let Family := Option E → J → F
  let good := fun (p : Family) => ∀ d : Option E,
    Function.Injective (fun i => (p d i).1) ∧ Function.Injective (fun i => (p d i).2) ∧
    ∀ i j : J, ((p d i).1 < (p d j).1 ∧ (p d j).2 < (p d i).2) ↔
      i.val < m ∧ m ≤ j.val ∧ ∀ e : E, d = some e →
        (i.val,j.val) ≠ (e.1.val,m+e.2.val)
  let Menu := J → Set ℤ
  let accepts := fun (p : Family) (d : Option E) (A : Menu) => ∃ z : J → ℤ,
    (∀ i, z i ∈ A i) ∧ fits (fun h => ∑ i : J, if p d i = h then z i else 0)
  let K := 2*l/3
  let singleton := fun (A : Menu) => ∀ i, ∃ z : ℤ, A i = {z}
  let answer := fun (p : Family) (u : Option E) (A : Menu) => decide (accepts p u A)
  ∀ (p : Family), good p → ∀ onlyProfiles : Bool,
    let valid := fun (t : ℕ) (ask : Fin t → Menu) =>
      (∀ j, onlyProfiles = true → singleton (ask j)) ∧
      Function.Injective (fun (u : Option E) (j : Fin t) => answer p u (ask j))
    let can := fun (t : ℕ) => ∃ ask : Fin t → Menu, valid t ask
    let budget := 2*n-1
    let twice := fun (ask : Fin budget → Menu) =>
      (Finset.univ.filter (fun e : E => 2 ≤ (Finset.univ.filter (fun j : Fin budget =>
        answer p (some e) (ask j) ≠ answer p none (ask j))).card)).card
    (∀ t, t < 2*n → (can t ↔ t = budget ∧ n ≤ K)) ∧
    (K+1 = n → ∀ t, can t ↔ 2*n ≤ t) ∧
    (∀ w : ℕ, (∃ ask : Fin budget → Menu, valid budget ask ∧ twice ask = w) ↔
      n ≤ K ∧ (n-1)^2 ≤ w ∧ w ≤ n*(n-1))) := by
  intro n b l hn hb hl m s pitch D mesh' C legal' rim' step' hx vy around F V fits J E Family' good' Menu' acc K single' ans p hp only valid can budget twice
  classical
  have same (u : Option E) (A : Menu') : acc p u A ↔ accepts b l p u A := by
    simp only [acc,fits,legal',rim',mesh',hx,vy,around,step',D,pitch,m,s,accepts,possible,placed,
      legal,mesh,rim,circ,east,north,path,step,normalize_ite,F,J,C,V]
  have answers : ans p = fun u A => decide (accepts b l p u A) := by
    funext u A
    change decide (acc p u A) = decide (accepts b l p u A)
    by_cases h : acc p u A
    · simp [h,(same u A).mp h]
    · have no := mt (same u A).mpr h
      simp [h,no]
  have h:=classification (b:=b) hn hl p hp only
  simpa only [can,valid,budget,twice,single',answers,validList,single,count_changes,std_filter] using h
