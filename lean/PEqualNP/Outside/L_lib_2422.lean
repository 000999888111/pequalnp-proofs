import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2422

namespace Mesh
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
    (x<D → mesh p b (x+1) y → f x y≠f (x+1) y) ∧
    (y<D → mesh p b x (y+1) → f x y≠f x (y+1))
def rim (D : ℕ) (f : Coloring) := ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val=(x+y)%3

theorem square : ∀ a b c d : Fin 3, a≠b → b≠c → d≠c → a≠d →
    step a b + step b c - step d c - step a d=0 := by decide

theorem solid {D p b} {f : Coloring} (law : legal D p b f) {x y w h : ℕ}
    (bx : x+w ≤ D) (by' : y+h ≤ D)
    (cells : ∀ i ≤ w, ∀ j ≤ h, mesh p b (x+i) (y+j)) : circ f x y w h=0 := by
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
    {i y h : ℕ} (bx : i*p+b ≤ D) (by' : y+h ≤ D) : circ f (i*p) y b h=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inl (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hu bp)] using hu)

theorem ystrip {D p b} {f : Coloring} (law : legal D p b f) (bp : b<p)
    {x j w : ℕ} (bx : x+w ≤ D) (by' : j*p+b ≤ D) : circ f x (j*p) w b=0 := by
  apply solid law bx by'
  intro u hu v hv
  exact Or.inr (by simpa [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt hv bp)] using hv)

theorem coarse {D p b l} {f : Coloring} (law : legal D p b f) (bp : b<p)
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
  have unit (i : ℕ) (hi : i<n) : step (v (x+i)) (v (x+i+1))=1 := by
    have a:=aff i (by omega)
    have c:=aff (i+1) (by omega)
    simp only [← Nat.add_assoc] at c
    unfold step
    rw [a,c]
    split <;> omega
  simp [path,sum_congr rfl (fun i hi => unit i (mem_range.mp hi))]

theorem dim_bound {s i : ℕ} (p b : ℕ) (hi : i<s) : i*p+p ≤ s*p+b := by
  have h:=Nat.mul_le_mul_right p (show i+1 ≤ s by omega)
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
theorem mark_le (q : Prop) : 0 ≤ mark q ∧ mark q ≤ 1 := by by_cases h : q <;> simp [h]
theorem mark_succ (a x : ℕ) : mark (a<x+1)-mark (a<x)=mark (x=a) := by
  rcases lt_trichotomy a x with h|h|h
  · simp [h,show a<x+1 by omega,show x≠a by omega]
  · subst x; simp
  · simp [show ¬a<x+1 by omega,show ¬a<x by omega,show x≠a by omega]

theorem interval_diff {a b y : ℕ} (h : a ≤ b) :
    mark (a<y)-mark (b<y)=mark (a<y ∧ y ≤ b) := by
  by_cases ha : a<y <;> by_cases hb : b<y <;> by_cases hc : y ≤ b <;> simp_all <;> omega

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
def Route.crossX (r : Route) (x y : ℕ) := x=r.bend ∧ r.lo<y ∧ y ≤ r.hi
def Route.crossY (r : Route) (x y : ℕ) :=
  (y=r.hi ∧ r.start<x ∧ x ≤ r.bend) ∨ (y=r.lo ∧ r.bend<x ∧ x ≤ r.stop)

theorem Route.dx (r : Route) (x y : ℕ) (h : r.lo ≤ r.hi) :
    r.potential (x+1) y-r.potential x y =
      mark (r.crossX x y)+mark (x=r.start)*mark (r.hi<y) -mark (x=r.stop)*mark (r.lo<y) := by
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
  mark (start<x)*mark (sy ≤ y)-mark (stop<x)*mark (ey ≤ y)
theorem cut_dx (start stop sy ey x y : ℕ) :
    cutValue start stop sy ey (x+1) y - cutValue start stop sy ey x y =
        mark (x=start)*mark (sy ≤ y)-mark (x=stop)*mark (ey ≤ y) := by
  simp only [cutValue,←mark_succ]
  ring

theorem cut_mixed (start stop sy ey x y w h : ℕ) :
    cutValue start stop sy ey (x+w) y - cutValue start stop sy ey x y -
    cutValue start stop sy ey (x+w) (y+h) + cutValue start stop sy ey x (y+h) =
    mark (x ≤ stop ∧ stop<x+w)*mark (y<ey ∧ ey ≤ y+h) -
    mark (x ≤ start ∧ start<x+w)*mark (y<sy ∧ sy ≤ y+h) := by
  have hor (a : ℕ) : mark (a<x+w)-mark (a<x)=mark (x ≤ a ∧ a<x+w) := by
    by_cases left : x ≤ a <;> by_cases right : a<x+w <;> by_cases lower : a<x <;> simp_all <;> omega
  have ver (a : ℕ) : mark (a ≤ y+h)-mark (a ≤ y)=mark (y<a ∧ a ≤ y+h) := by
    by_cases low : y<a <;> by_cases high : a ≤ y+h <;> by_cases lower : a ≤ y <;> simp_all <;> omega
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

theorem block_index {a c p x : ℕ} (ax : a*p ≤ x) (xa : x<a*p+p) (cx : c*p ≤ x) (xc : x<c*p+p) :
    a=c := by
  rcases lt_trichotomy a c with h|h|h
  · have v:=Nat.mul_le_mul_right p (show a+1 ≤ c by omega)
    rw [Nat.succ_mul] at v; omega
  · exact h
  · have v:=Nat.mul_le_mul_right p (show c+1 ≤ a by omega)
    rw [Nat.succ_mul] at v; omega

theorem rem_interior {a p b x : ℕ} (low : a*p+b<x) (high : x<a*p+p) : b<x%p := by
  have eq : x=a*p+(x-a*p) := by omega
  have h : x-a*p<p := by omega
  conv_rhs => rw [eq,Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt h]
  omega

theorem threshold_at_gap {a p b t y : ℕ} (lo : a*p+b ≤ t) (hi : t<a*p+p) (gap : y%p ≤ b) :
    (t<y) ↔ a*p+p ≤ y := by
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

end Mesh

namespace Mesh.General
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

end Mesh.General

namespace Mesh.Several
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
    ∀ q, 3*(w q).natAbs ≤ 2*l := by
  intro q
  let x:=q.1.val*p+b
  let y:=q.2.val*p+b
  have e:=path_bounds (fun i => f i y) x l
  have n:=path_bounds (f (x+l)) y l
  have t:=path_bounds (fun i => f i (y+l)) x l
  have v:=path_bounds (f x) y l
  have h:=winds q
  change path (fun i => f i y) x l+path (f (x+l)) y l-path (fun i => f i (y+l)) x l-path (f x) y l=6*w q at h
  have bound : 3*|w q| ≤ 2*(l:ℤ) := by
    rcases le_total 0 (w q) with pos|neg
    · rw [abs_of_nonneg pos]; omega
    · rw [abs_of_nonpos neg]; omega
  zify
  simpa only [Int.natCast_natAbs] using bound

theorem prefix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (left : F 0=0) (pos : ∀ i ≤ n, 0 ≤ F i) (down : ∀ i<n, taking (i+1) → taking i) :
    (∑ i ∈ range n, if taking i then F i-F (i+1) else 0) ≤ 0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F i-F (i+1) else 0) ≤ G i-G (i+1) := by
    have p:=pos (i+1) (by omega)
    have d:=down i hi
    by_cases a : taking i <;> by_cases b : taking (i+1) <;> simp_all [G]
  have sum:=sum_le_sum (fun i (hi : i∈range n) => bound i (mem_range.mp hi))
  rw [sum_range_sub' G] at sum
  have start : G 0=0 := by simp [G,left]
  have finish : 0 ≤ G n := by by_cases h : taking n <;> simp [G,h,pos n (le_refl n)]
  omega

theorem suffix_flux (n : ℕ) (F : ℕ→ℤ) (taking : ℕ→Prop) [DecidablePred taking]
    (top : F n=0) (pos : ∀ i ≤ n, 0 ≤ F i) (up : ∀ i<n, taking i → taking (i+1)) :
    (∑ i ∈ range n, if taking i then F (i+1)-F i else 0) ≤ 0 := by
  let G:=fun i => if taking i then F i else 0
  have bound (i : ℕ) (hi : i<n) : (if taking i then F (i+1)-F i else 0) ≤ G (i+1)-G i := by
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
    (bp : b<p) (hp : p=b+l) {w : Cell s→ℤ}
    (winds : ∀ q : Cell s, circ f (q.1.val*p+b) (q.2.val*p+b) l l=6*w q)
    (I : Finset (Cell s)) (closed : ∀ h∈I, ∀ a, Before a h → a∈I) : (∑ h∈I, w h) ≤ 0 := by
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
  have rows (j : Fin s) : (∑ i : Fin s, vd i j) ≤ 0 := by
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
  have cols (i : Fin s) : (∑ j : Fin s, hd i j) ≤ 0 := by
    let yes:=fun t : ℕ => t=s ∨ ∃ j : Fin s, j.val=t ∧ (i,j)∈I
    have monotone (t : ℕ) (lt : t<s) : yes t → yes (t+1) := by
      rintro (eq|⟨j,eq,inside⟩)
      · omega
      · by_cases last : t+1=s
        · exact Or.inl last
        · have smaller : t+1<s := by omega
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
  have full : (∑ h∈I, 6*w h) ≤ 0 := by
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
    (cuts : ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h) ≤ 0) :
    ∃ e : UnitAt (plus w) ≃ UnitAt (minus w), ∀ v, Before (e v).1 v.1 := by
  classical
  let choices:=fun v : UnitAt (plus w) => univ.filter (fun u : UnitAt (minus w) => Before u.1 v.1)
  have hall (S : Finset (UnitAt (plus w))) : S.card ≤ (S.biUnion choices).card := by
    let I:=univ.filter (fun q : Cell s => ∃ v∈S, Before q v.1)
    have mem (h : Cell s) : h∈I ↔ ∃ v∈S, Before h v.1 := by simp [I]
    have closed : ∀ h∈I, ∀ a, Before a h → a∈I := by
      intro h hh a prior
      obtain ⟨v,hv,prev⟩:=(mem h).mp hh
      exact (mem a).mpr ⟨v,hv,prior.1.trans prev.1,prev.2.trans prior.2⟩
    have le:=cuts I closed
    have when (h : Cell s) (hh : h∈I) : w h=(plus w h:ℤ)-(minus w h:ℤ) := difference w h
    rw [sum_congr rfl when,sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum] at le
    have num : (∑ q∈I,plus w q) ≤ ∑ q∈I,minus w q := by omega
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
  have hall (A : Finset G) : A.card ≤ (A.biUnion nb).card := by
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
def port {s l : ℕ} {d : Cell s→ℕ} (cap : ∀ h,3*d h ≤ 2*l) (t : Ticket d) : Group s l × Fin 2 :=
  ((t.1.1,⟨ticket_no t/2,by have h:=cap t.1.1; have a:=t.1.2.isLt; have b:=t.2.isLt; unfold ticket_no; omega⟩),
    ⟨ticket_no t%2,Nat.mod_lt _ (by decide)⟩)

theorem port_inj {s l : ℕ} {d : Cell s→ℕ} (cap : ∀ h,3*d h ≤ 2*l) : Function.Injective (port cap) := by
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
    (cap : ∀ h,3*(w h).natAbs ≤ 2*l)
    (cuts : ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h) ≤ 0) :
    Nonempty (Network w l) := by
  classical
  obtain ⟨e,he⟩:=matching w total cuts
  have split_cap (q : Cell s) : 3*plus w q ≤ 2*l ∧ 3*minus w q ≤ 2*l := by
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
    r.start ≤ r.bend ∧ r.bend ≤ r.stop ∧ ybase p (src net u.1)+b ≤ r.hi ∧ r.hi<ceilingY p (src net u.1) ∧
    ybase p (dst u.1)+b ≤ r.lo ∧ r.lo<ceilingY p (dst u.1) ∧ r.lo ≤ r.hi := by
  obtain ⟨x,y⟩:=strict_order net sep u.1
  have left:=Nat.mul_le_mul_right p (show (src net u.1).1.val+1 ≤ (dst u.1).1.val from x)
  have up:=Nat.mul_le_mul_right p (show (dst u.1).2.val+1 ≤ (src net u.1).2.val from y)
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
    (by change xbase p (terminal net r u) ≤ x; omega) (by change x<xbase p (terminal net r u)+p; omega)
    (by change xbase p (terminal net t v) ≤ x; omega) (by change x<xbase p (terminal net t v)+p; omega)
  have same:=separate_x sep (nonzero net r u) (nonzero net t v) index
  rw [same] at xu
  apply identify net u v r t (fun eq => by simpa [r,t] using eq) same
  exact Fin.ext (by omega)

theorem level {s l p b} {w : Cell s→ℤ} (net : Network w l) (hl : 2 ≤ l) (hp : p=b+l)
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
    (by change ybase p (terminal net r u) ≤ y; omega) (by change y<ybase p (terminal net r u)+p; omega)
    (by change ybase p (terminal net t v) ≤ y; omega) (by change y<ybase p (terminal net t v)+p; omega)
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
  have hstart : mark (x=r.start)*mark (r.hi<y)=mark (x=beginX p b a)*mark (ceilingY p a ≤ y) := by
    change mark (x=beginX p b a)*_=_
    by_cases eq : x=beginX p b a
    · subst x
      have away:=rem_interior (a:=a.1.val) (p:=p) (b:=b) (x:=beginX p b a+1)
        (by dsimp [beginX,xbase]; omega) (by dsimp [beginX,xbase]; omega)
      have gap : y%p ≤ b := at1.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=a.2.val) (p:=p) (b:=b) (t:=r.hi) shi thi gap
      change (r.hi<y) ↔ ceilingY p a ≤ y at cut
      rw [cut]
    · simp [eq]
  have hstop : mark (x=r.stop)*mark (r.lo<y)=mark (x=finishX p t)*mark (ceilingY p t ≤ y) := by
    change mark (x=finishX p t)*_=_
    by_cases eq : x=finishX p t
    · subst x
      have away:=rem_interior (a:=t.1.val) (p:=p) (b:=b) (x:=finishX p t)
        (by dsimp [finishX,xbase]; omega) (by dsimp [finishX,xbase]; omega)
      have gap : y%p ≤ b := at0.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=t.2.val) (p:=p) (b:=b) (t:=r.lo) slo tlo gap
      change (r.lo<y) ↔ ceilingY p t ≤ y at cut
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
      have end' : (layout net p b u).stop<D := by
        have v:=dim_bound p b (dst u.1).1.isLt
        change xbase p (dst u.1)+p ≤ D at v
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
      change ceilingY p (src net u.1) ≤ D at by'
      have h : (layout net p b u).hi<D := by omega
      have low : (layout net p b u).lo<D := by omega
      simp only [Route.potential,mark_true _ h,mark_true _ low,mul_one,sub_self,mul_zero,add_zero]
      rfl
    refine ⟨-2*∑ j : Jobs w, (mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x)),?_⟩
    change height net p b x D=_
    simp only [height,top,three (fun j : Jobs w => mark (beginX p b (src net j)<x)-mark (finishX p (dst j)<x))]
    ring

theorem corners {s l p b : ℕ} (a t z : Cell s) (hl : 2 ≤ l) (hp : p=b+l) :
    let x:=z.1.val*p+b
    let y:=z.2.val*p+b
    jump p b a t (x+l) y-jump p b a t x y-jump p b a t (x+l) (y+l)+jump p b a t x (y+l)=
      mark (z=t)-mark (z=a) := by
  let x:=z.1.val*p+b
  let y:=z.2.val*p+b
  have bump (r t : ℕ) : (r*p+b<t*p+p ∧ t*p+p ≤ r*p+b+l) ↔ r=t := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=t*p+p-1) <;> omega
    · rintro rfl; omega
  have west (t : Cell s) : (x ≤ beginX p b t ∧ beginX p b t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=beginX p b t)
      all_goals dsimp [x,beginX,xbase] at *; omega
    · intro eq; simp only [x,beginX,xbase,eq]; omega
  have east (t : Cell s) : (x ≤ finishX p t ∧ finishX p t<x+l) ↔ z.1.val=t.1.val := by
    constructor
    · rintro ⟨lo,hi⟩
      apply block_index (p:=p) (x:=finishX p t)
      all_goals dsimp [x,finishX,xbase] at *; omega
    · intro eq; simp only [x,finishX,xbase,eq]; omega
  have row (t : Cell s) : (y<ceilingY p t ∧ ceilingY p t ≤ y+l) ↔ z.2.val=t.2.val :=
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
  have low (i : ℕ) : (i*p+b)%p ≤ b := by simp [Nat.add_mod,Nat.mod_eq_of_lt (show b<p by omega)]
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
    possible b l w ↔ (∑ h,w h)=0 ∧ (∀ h,3*(w h).natAbs ≤ 2*l) ∧
      ∀ I : Finset (Cell s), (∀ h∈I, ∀ a, Before a h → a∈I) → (∑ h∈I,w h) ≤ 0 := by
  let p:=b+l
  have bp : b<p := by dsimp [p]; omega
  constructor
  · rintro ⟨f,law,pin,wind⟩
    exact ⟨conservation law pin bp rfl wind,individual wind,ideals law pin bp rfl wind⟩
  · rintro ⟨total,cap,cuts⟩
    obtain ⟨net⟩:=network_exists w total cap cuts
    exact ⟨coloring net p b,legal_net net sep hl rfl,rim_net net sep rfl,wound net sep hl rfl⟩

end Mesh.Several

namespace Acc
open Finset Mesh Mesh.General Mesh.Several

noncomputable def prof {s : ℕ} (pos : Fin s → Cell s) (z : Fin s → ℤ) (h : Cell s) : ℤ :=
  ∑ i : Fin s, @ite ℤ (pos i = h) (Classical.propDecidable _) (z i) 0

theorem prof_inner {s : ℕ} (pos : Fin s → Cell s) (z : Fin s → ℤ) (i : Fin s)
    (I : Finset (Cell s)) :
    (∑ h ∈ I, @ite ℤ (pos i = h) (Classical.propDecidable _) (z i) 0) =
      @ite ℤ (pos i ∈ I) (Classical.propDecidable _) (z i) 0 := by
  by_cases hi : pos i ∈ I
  · rw [if_pos hi, Finset.sum_eq_single_of_mem (pos i) hi]
    · rw [if_pos rfl]
    · intro h _ hne
      rw [if_neg (fun e => hne e.symm)]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro h hh
    rw [if_neg (fun (e : pos i = h) => hi (e ▸ hh))]

theorem prof_sum {s : ℕ} (pos : Fin s → Cell s) (z : Fin s → ℤ) (I : Finset (Cell s)) :
    (∑ h ∈ I, prof pos z h) = ∑ i ∈ univ.filter (fun i => pos i ∈ I), z i := by
  classical
  unfold prof
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [prof_inner]
  by_cases hi : pos i ∈ I <;> simp [hi]

theorem prof_at {s : ℕ} {pos : Fin s → Cell s} (inj : Function.Injective pos)
    (z : Fin s → ℤ) (i : Fin s) : prof pos z (pos i) = z i := by
  unfold prof
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro k _ hk
    rw [if_neg (fun e => hk (inj e))]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem prof_ne_zero {s : ℕ} {pos : Fin s → Cell s} {z : Fin s → ℤ} {h : Cell s}
    (hnz : prof pos z h ≠ 0) : ∃ i, pos i = h := by
  by_contra hno
  push_neg at hno
  apply hnz
  unfold prof
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (hno i)]

theorem prof_separate {s : ℕ} {pos : Fin s → Cell s}
    (hr : Function.Injective (fun i => (pos i).1)) (hc : Function.Injective (fun i => (pos i).2))
    (z : Fin s → ℤ) : Separate (prof pos z) := by
  intro a h ha hh hne
  obtain ⟨i, rfl⟩ := prof_ne_zero ha
  obtain ⟨k, rfl⟩ := prof_ne_zero hh
  have hik : i ≠ k := fun e => hne (e ▸ rfl)
  exact ⟨fun e => hik (hr e), fun e => hik (hc e)⟩

theorem inj_of_rows {s : ℕ} {pos : Fin s → Cell s}
    (hr : Function.Injective (fun i => (pos i).1)) : Function.Injective pos := by
  intro i k e
  exact hr (by simp only [e])

theorem possible_prof_iff {s b l : ℕ} (hl : 2 ≤ l) {pos : Fin s → Cell s}
    (hr : Function.Injective (fun i => (pos i).1)) (hc : Function.Injective (fun i => (pos i).2))
    (z : Fin s → ℤ) :
    possible b l (prof pos z) ↔ (∑ i, z i) = 0 ∧ (∀ i, 3 * (z i).natAbs ≤ 2 * l) ∧
      ∀ S : Finset (Fin s), (∀ j ∈ S, ∀ i, Before (pos i) (pos j) → i ∈ S) →
        (∑ i ∈ S, z i) ≤ 0 := by
  classical
  have inj := inj_of_rows hr
  rw [characterization hl _ (prof_separate hr hc z)]
  have htot : (∑ h, prof pos z h) = ∑ i, z i := by
    rw [prof_sum]; simp
  rw [htot]
  apply and_congr Iff.rfl
  apply and_congr
  · constructor
    · intro h i
      have := h (pos i)
      rwa [prof_at inj] at this
    · intro h q
      by_cases hq : prof pos z q = 0
      · rw [hq]; simp
      · obtain ⟨i, rfl⟩ := prof_ne_zero hq
        rw [prof_at inj]; exact h i
  · constructor
    · intro hI S hS
      let I : Finset (Cell s) := univ.filter (fun h => ∃ j ∈ S, Before h (pos j))
      have hcl : ∀ h ∈ I, ∀ a, Before a h → a ∈ I := by
        intro h hh a hah
        obtain ⟨j, hj, hb⟩ := (Finset.mem_filter.mp hh).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj,
          le_trans hah.1 hb.1, le_trans hb.2 hah.2⟩
      have hle := hI I hcl
      rw [prof_sum] at hle
      have hfil : univ.filter (fun i => pos i ∈ I) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, I]
        constructor
        · rintro ⟨j, hj, hb⟩
          exact hS j hj i hb
        · intro hi
          exact ⟨i, hi, le_refl _, le_refl _⟩
      rwa [hfil] at hle
    · intro hS I hI
      rw [prof_sum]
      apply hS
      intro j hj i hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hI (pos j) (Finset.mem_filter.mp hj).2 (pos i) hb⟩

def Edge (m n : ℕ) (d : Option (Fin m × Fin n)) (i j : Fin (m+n)) : Prop :=
  i.val < m ∧ m ≤ j.val ∧ ∀ e : Fin m × Fin n, d = some e →
    (i.val, j.val) ≠ (e.1.val, m + e.2.val)

theorem before_iff {m n : ℕ} {d : Option (Fin m × Fin n)} {pos : Fin (m+n) → Cell (m+n)}
    (hr : Function.Injective (fun i => (pos i).1)) (hc : Function.Injective (fun i => (pos i).2))
    (hx : ∀ i j : Fin (m+n), ((pos i).1 < (pos j).1 ∧ (pos j).2 < (pos i).2) ↔ Edge m n d i j)
    (i j : Fin (m+n)) : Before (pos i) (pos j) ↔ i = j ∨ Edge m n d i j := by
  rw [← hx]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr ⟨lt_of_le_of_ne h1 (fun e => hij (hr e)),
        lt_of_le_of_ne h2 (fun e => hij (hc e).symm)⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨le_refl _, le_refl _⟩
    · exact ⟨le_of_lt h1, le_of_lt h2⟩

def Base (m n l : ℕ) (z : Fin (m+n) → ℤ) : Prop :=
  (∀ i : Fin m, z (Fin.castAdd n i) ≤ 0) ∧ (∀ j : Fin n, 0 ≤ z (Fin.natAdd m j)) ∧
  (∑ i : Fin m, z (Fin.castAdd n i)) + (∑ j : Fin n, z (Fin.natAdd m j)) = 0 ∧
  ∀ k, 3 * (z k).natAbs ≤ 2 * l

def Cut (m n : ℕ) (z : Fin (m+n) → ℤ) (e : Fin m × Fin n) : Prop :=
  z (Fin.natAdd m e.2) - z (Fin.castAdd n e.1) ≤ ∑ j : Fin n, z (Fin.natAdd m j)

def Ok (m n l : ℕ) (d : Option (Fin m × Fin n)) (z : Fin (m+n) → ℤ) : Prop :=
  Base m n l z ∧ ∀ e, d = some e → Cut m n z e

theorem sum_split {m n : ℕ} (f : Fin (m+n) → ℤ) (S : Finset (Fin (m+n))) :
    (∑ k ∈ S, f k) =
      (∑ i : Fin m, if Fin.castAdd n i ∈ S then f (Fin.castAdd n i) else 0) +
      (∑ j : Fin n, if Fin.natAdd m j ∈ S then f (Fin.natAdd m j) else 0) := by
  classical
  have h : (∑ k ∈ S, f k) = ∑ k, (if k ∈ S then f k else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h, Fin.sum_univ_add]

def Te (m n : ℕ) (e : Fin m × Fin n) : Finset (Fin (m+n)) :=
  univ.filter (fun k : Fin (m+n) => (k.val < m ∧ k.val ≠ e.1.val) ∨ k.val = m + e.2.val)

theorem mem_Te {m n : ℕ} (e : Fin m × Fin n) (k : Fin (m+n)) :
    k ∈ Te m n e ↔ (k.val < m ∧ k.val ≠ e.1.val) ∨ k.val = m + e.2.val := by
  simp [Te]

theorem sum_Te {m n : ℕ} (z : Fin (m+n) → ℤ) (e : Fin m × Fin n) :
    (∑ k ∈ Te m n e, z k) =
      (∑ i : Fin m, z (Fin.castAdd n i)) - z (Fin.castAdd n e.1) + z (Fin.natAdd m e.2) := by
  classical
  rw [sum_split]
  have h1 : ∀ i : Fin m, (if Fin.castAdd n i ∈ Te m n e then z (Fin.castAdd n i) else 0) =
      z (Fin.castAdd n i) - (if i = e.1 then z (Fin.castAdd n i) else 0) := by
    intro i
    have hm : Fin.castAdd n i ∈ Te m n e ↔ i ≠ e.1 := by
      rw [mem_Te]
      simp only [Fin.coe_castAdd]
      constructor
      · rintro (⟨_, h⟩ | h)
        · exact fun e' => h (by rw [e'])
        · omega
      · intro h
        exact Or.inl ⟨i.isLt, fun h' => h (Fin.ext h')⟩
    by_cases hi : i = e.1
    · rw [if_neg (fun h => (hm.mp h) hi), if_pos hi]; ring
    · rw [if_pos (hm.mpr hi), if_neg hi]; ring
  have h2 : ∀ j : Fin n, (if Fin.natAdd m j ∈ Te m n e then z (Fin.natAdd m j) else 0) =
      (if j = e.2 then z (Fin.natAdd m j) else 0) := by
    intro j
    have hm : Fin.natAdd m j ∈ Te m n e ↔ j = e.2 := by
      rw [mem_Te]
      simp only [Fin.coe_natAdd]
      constructor
      · rintro (⟨h, _⟩ | h)
        · omega
        · exact Fin.ext (by omega)
      · intro h; right; rw [h]
    by_cases hj : j = e.2
    · rw [if_pos (hm.mpr hj), if_pos hj]
    · rw [if_neg (fun h => hj (hm.mp h)), if_neg hj]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_congr rfl (fun j _ => h2 j)]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

theorem castAdd_val {m n : ℕ} (k : Fin (m+n)) (hk : k.val < m) :
    k = Fin.castAdd n ⟨k.val, hk⟩ := Fin.ext rfl

theorem natAdd_val {m n : ℕ} (k : Fin (m+n)) (hk : m ≤ k.val) :
    k = Fin.natAdd m ⟨k.val - m, by omega⟩ := Fin.ext (by simp; omega)

theorem closed_iff {m n l : ℕ} (d : Option (Fin m × Fin n)) (z : Fin (m+n) → ℤ) :
    ((∑ k, z k) = 0 ∧ (∀ k, 3 * (z k).natAbs ≤ 2 * l) ∧
      ∀ S : Finset (Fin (m+n)), (∀ j ∈ S, ∀ i, Edge m n d i j → i ∈ S) →
        (∑ k ∈ S, z k) ≤ 0) ↔ Ok m n l d z := by
  classical
  constructor
  · rintro ⟨htot, hcap, hS⟩
    rw [Fin.sum_univ_add] at htot
    refine ⟨⟨?_, ?_, htot, hcap⟩, ?_⟩
    · intro i
      have := hS {Fin.castAdd n i} (by
        intro j hj k hk
        rw [Finset.mem_singleton] at hj
        subst hj
        have := hk.2.1
        simp only [Fin.coe_castAdd] at this
        omega)
      simpa using this
    · intro j0
      have hle := hS (univ.erase (Fin.natAdd m j0)) (by
        intro j _ k hk
        rw [Finset.mem_erase]
        refine ⟨fun h => ?_, Finset.mem_univ _⟩
        have := hk.1
        rw [h] at this
        simp only [Fin.coe_natAdd] at this
        omega)
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_add, htot] at hle
      linarith
    · intro e hd
      have hle := hS (Te m n e) (by
        intro j hj k hk
        rw [mem_Te] at hj ⊢
        obtain ⟨hk1, hk2, hk3⟩ := hk
        have hjv : j.val = m + e.2.val := by
          rcases hj with ⟨h, _⟩ | h
          · omega
          · exact h
        left
        refine ⟨hk1, fun h => hk3 e hd ?_⟩
        rw [h, hjv])
      rw [sum_Te] at hle
      unfold Cut
      linarith
  · rintro ⟨⟨hneg, hpos, htot, hcap⟩, hcut⟩
    refine ⟨by rw [Fin.sum_univ_add]; exact htot, hcap, ?_⟩
    intro S hS
    by_cases hA : ∀ k ∈ S, k.val < m
    · apply Finset.sum_nonpos
      intro k hk
      rw [castAdd_val k (hA k hk)]
      exact hneg _
    by_cases hB : ∀ k : Fin (m+n), k.val < m → k ∈ S
    · have hle : (∑ k ∈ S, z k) ≤ ∑ k, z k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        intro k _ hk
        have hkm : m ≤ k.val := by
          by_contra h
          exact hk (hB k (by omega))
        rw [natAdd_val k hkm]
        exact hpos _
      rw [Fin.sum_univ_add, htot] at hle
      exact hle
    push_neg at hA hB
    obtain ⟨j, hjS, hjm⟩ := hA
    obtain ⟨i0, hi0, hi0S⟩ := hB
    have hnotE : ¬ Edge m n d i0 j := fun h => hi0S (hS j hjS i0 h)
    have : ∃ e, d = some e ∧ i0.val = e.1.val ∧ j.val = m + e.2.val := by
      by_contra hno
      push_neg at hno
      apply hnotE
      refine ⟨hi0, hjm, fun e hd heq => ?_⟩
      simp only [Prod.mk.injEq] at heq
      exact hno e hd heq.1 heq.2
    obtain ⟨e, hd, hie, hje⟩ := this
    have hST : S = Te m n e := by
      ext k
      rw [mem_Te]
      constructor
      · intro hk
        by_cases hkm : k.val < m
        · left
          refine ⟨hkm, fun h => hi0S ?_⟩
          have : k = i0 := Fin.ext (by omega)
          rw [← this]; exact hk
        · right
          by_contra hne
          apply hi0S
          apply hS k hk i0
          refine ⟨hi0, by omega, fun e' hd' heq => ?_⟩
          rw [hd] at hd'
          cases hd'
          simp only [Prod.mk.injEq] at heq
          omega
      · rintro (⟨hkm, hke⟩ | hk)
        · apply hS j hjS k
          refine ⟨hkm, hjm, fun e' hd' heq => ?_⟩
          rw [hd] at hd'
          cases hd'
          simp only [Prod.mk.injEq] at heq
          omega
        · have : k = j := Fin.ext (by omega)
          rw [this]; exact hjS
    rw [hST, sum_Te]
    have := hcut e hd
    unfold Cut at this
    linarith

theorem ok_iff {m n b l : ℕ} (hl : 2 ≤ l) {d : Option (Fin m × Fin n)}
    {pos : Fin (m+n) → Cell (m+n)}
    (hr : Function.Injective (fun i => (pos i).1)) (hc : Function.Injective (fun i => (pos i).2))
    (hx : ∀ i j : Fin (m+n), ((pos i).1 < (pos j).1 ∧ (pos j).2 < (pos i).2) ↔ Edge m n d i j)
    (z : Fin (m+n) → ℤ) : possible b l (prof pos z) ↔ Ok m n l d z := by
  rw [possible_prof_iff hl hr hc, ← closed_iff d z]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · intro h S hS
    apply h S
    intro j hj i hb
    rcases (before_iff hr hc hx i j).mp hb with rfl | he
    · exact hj
    · exact hS j hj i he
  · intro h S hS
    apply h S
    intro j hj i he
    exact hS j hj i ((before_iff hr hc hx i j).mpr (Or.inr he))

end Acc

def StarB (m n K : ℕ) (R : Finset (Fin m × Fin n)) : Prop :=
  R.card ≤ K ∧ ((∃ i, ∀ e ∈ R, e.1 = i) ∨ (∃ j, ∀ e ∈ R, e.2 = j))

theorem StarB.mono {m n K : ℕ} {R R' : Finset (Fin m × Fin n)} (h : StarB m n K R)
    (sub : R' ⊆ R) : StarB m n K R' := by
  refine ⟨le_trans (Finset.card_le_card sub) h.1, ?_⟩
  rcases h.2 with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨i, fun e he => hi e (sub he)⟩
  · exact Or.inr ⟨j, fun e he => hj e (sub he)⟩

def V2 (m n K : ℕ) (d : Option (Fin m × Fin n)) (u : Fin m → ℤ) (v : Fin n → ℤ) : Prop :=
  (∀ i, u i ≤ 0) ∧ (∀ j, 0 ≤ v j) ∧ (∑ i, u i) + (∑ j, v j) = 0 ∧
  (∀ i, -(K:ℤ) ≤ u i) ∧ (∀ j, v j ≤ K) ∧
  ∀ e : Fin m × Fin n, d = some e → v e.2 - u e.1 ≤ ∑ j, v j

def Valid (m n K : ℕ) (d : Option (Fin m × Fin n)) (z : Fin (m+n) → ℤ) : Prop :=
  V2 m n K d (fun i => z (Fin.castAdd n i)) (fun j => z (Fin.natAdd m j))

def Rz {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (fun e => ∑ j, v j < v e.2 - u e.1)

theorem V2_none_of {m n K : ℕ} {d : Option (Fin m × Fin n)} {u : Fin m → ℤ} {v : Fin n → ℤ}
    (h : V2 m n K d u v) : V2 m n K none u v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun e he => by cases he⟩

theorem V2_some_iff {m n K : ℕ} (e : Fin m × Fin n) (u : Fin m → ℤ) (v : Fin n → ℤ) :
    V2 m n K (some e) u v ↔ V2 m n K none u v ∧ e ∉ Rz u v := by
  constructor
  · intro h
    refine ⟨V2_none_of h, ?_⟩
    have := h.2.2.2.2.2 e rfl
    simp only [Rz, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact this
  · rintro ⟨h, he⟩
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun e' he' => ?_⟩
    obtain rfl := Option.some.inj he'
    simp only [Rz, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at he
    exact he

theorem Rz_pair {m n K : ℕ} {u : Fin m → ℤ} {v : Fin n → ℤ} (h : V2 m n K none u v)
    {e f : Fin m × Fin n} (he : e ∈ Rz u v) (hf : f ∈ Rz u v) : e.1 = f.1 ∨ e.2 = f.2 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [Rz, Finset.mem_filter, Finset.mem_univ, true_and] at he hf
  have sv : v e.2 + v f.2 ≤ ∑ j, v j := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (s := {e.2, f.2}) (t := Finset.univ) (f := v)
      (Finset.subset_univ _) (fun j _ _ => h.2.1 j)
    rw [Finset.sum_pair h2] at this
    exact this
  have su : -(u e.1) + -(u f.1) ≤ ∑ i, -(u i) := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (s := {e.1, f.1}) (t := Finset.univ)
      (f := fun i => -(u i)) (Finset.subset_univ _) (fun i _ _ => by linarith [h.1 i])
    rw [Finset.sum_pair h1] at this
    exact this
  rw [Finset.sum_neg_distrib] at su
  have tot := h.2.2.1
  linarith

theorem Rz_line {m n K : ℕ} (hm : 0 < m) {u : Fin m → ℤ} {v : Fin n → ℤ}
    (h : V2 m n K none u v) :
    (∃ i, ∀ e ∈ Rz u v, e.1 = i) ∨ (∃ j, ∀ e ∈ Rz u v, e.2 = j) := by
  by_cases hrow : ∃ e0 ∈ Rz u v, ∀ e ∈ Rz u v, e.1 = e0.1
  · obtain ⟨e0, -, h0⟩ := hrow
    exact Or.inl ⟨e0.1, h0⟩
  · push Not at hrow
    by_cases hne : (Rz u v).Nonempty
    · obtain ⟨e0, he0⟩ := hne
      obtain ⟨e1, he1, h01⟩ := hrow e0 he0
      have c01 : e1.2 = e0.2 := (Rz_pair h he1 he0).resolve_left h01
      refine Or.inr ⟨e0.2, fun e he => ?_⟩
      rcases Rz_pair h he he0 with r | r
      · rcases Rz_pair h he he1 with r' | r'
        · exact absurd (r'.symm.trans r) h01
        · rw [r', c01]
      · exact r
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact Or.inl ⟨⟨0, hm⟩, by simp [hne]⟩

theorem card_bound (c r K : ℤ) (hr : 0 ≤ r) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (h : c * (r + 1) ≤ r + K) : c ≤ K := by
  by_contra hh
  push Not at hh
  have : (K + 1) * (r + 1) ≤ c * (r + 1) := by
    apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

theorem Rz_card {m n K : ℕ} {u : Fin m → ℤ} {v : Fin n → ℤ} (h : V2 m n K none u v)
    (hl : (∃ i, ∀ e ∈ Rz u v, e.1 = i) ∨ (∃ j, ∀ e ∈ Rz u v, e.2 = j)) :
    (Rz u v).card ≤ K := by
  obtain ⟨hu, hv, tot, hK1, hK2, -⟩ := h
  have svnn : ∀ T : Finset (Fin n), ∑ j ∈ T, v j ≤ ∑ j, v j := fun T =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hv j)
  have sunn : ∀ T : Finset (Fin m), ∑ i ∈ T, -(u i) ≤ ∑ i, -(u i) := fun T =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by linarith [hu i])
  rw [Finset.sum_neg_distrib] at sunn
  rcases hl with ⟨i, hi⟩ | ⟨j, hj⟩
  · set R := Rz u v with hRdef
    have inj : Set.InjOn Prod.snd (R : Set (Fin m × Fin n)) := by
      intro e he f hf hef
      exact Prod.ext ((hi e he).trans (hi f hf).symm) hef
    have hcard := Finset.card_image_of_injOn inj
    set T := R.image Prod.snd
    set r := (∑ j, v j) + u i with hr
    have r0 : 0 ≤ r := by
      have := sunn {i}
      simp only [Finset.sum_singleton] at this
      linarith
    have low : ∀ j ∈ T, r + 1 ≤ v j := by
      intro j hj
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
      have he' := he
      simp only [hRdef, Rz, Finset.mem_filter, Finset.mem_univ, true_and] at he'
      rw [hi e he] at he'
      linarith
    have s1 := Finset.card_nsmul_le_sum T v (r + 1) low
    rw [nsmul_eq_mul] at s1
    have s2 := svnn T
    have := card_bound (T.card : ℤ) r K r0 (by positivity) (by positivity)
      (by linarith [hK1 i])
    rw [← hcard]
    exact_mod_cast this
  · set R := Rz u v with hRdef
    have inj : Set.InjOn Prod.fst (R : Set (Fin m × Fin n)) := by
      intro e he f hf hef
      exact Prod.ext hef ((hj e he).trans (hj f hf).symm)
    have hcard := Finset.card_image_of_injOn inj
    set T := R.image Prod.fst
    set r := (∑ j, v j) - v j with hr
    have r0 : 0 ≤ r := by
      have := svnn {j}
      simp only [Finset.sum_singleton] at this
      linarith
    have low : ∀ i ∈ T, r + 1 ≤ -(u i) := by
      intro i hi
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
      have he' := he
      simp only [hRdef, Rz, Finset.mem_filter, Finset.mem_univ, true_and] at he'
      rw [hj e he] at he'
      linarith
    have s1 := Finset.card_nsmul_le_sum T (fun i => -(u i)) (r + 1) low
    rw [nsmul_eq_mul] at s1
    have s2 := sunn T
    rw [Finset.sum_neg_distrib] at s1 s2
    have := card_bound (T.card : ℤ) r K r0 (by positivity) (by positivity)
      (by linarith [hK2 j])
    rw [← hcard]
    exact_mod_cast this

theorem Rz_star {m n K : ℕ} (hm : 0 < m) {u : Fin m → ℤ} {v : Fin n → ℤ}
    (h : V2 m n K none u v) : StarB m n K (Rz u v) :=
  ⟨Rz_card h (Rz_line hm h), Rz_line hm h⟩

theorem real_row {m n K : ℕ} (i : Fin m) (R : Finset (Fin m × Fin n))
    (hR : ∀ e ∈ R, e.1 = i) (hc : R.card ≤ K) :
    ∃ u : Fin m → ℤ, ∃ v : Fin n → ℤ, V2 m n K none u v ∧ Rz u v = R := by
  classical
  let u : Fin m → ℤ := fun i' => if i' = i then -(R.card : ℤ) else 0
  let v : Fin n → ℤ := fun j => if (i, j) ∈ R then 1 else 0
  have hfil : Finset.univ.filter (fun j => (i, j) ∈ R) = R.image Prod.snd := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨(i, j), h, rfl⟩
    · rintro ⟨e, he, rfl⟩
      have : e = (i, e.2) := Prod.ext (hR e he) rfl
      rw [← this]; exact he
  have inj : Set.InjOn Prod.snd (R : Set (Fin m × Fin n)) := by
    intro e he f hf hef
    exact Prod.ext ((hR e he).trans (hR f hf).symm) hef
  have sv : ∑ j, v j = (R.card : ℤ) := by
    simp only [v]
    rw [Finset.sum_boole, hfil, Finset.card_image_of_injOn inj]
  have su : ∑ i', u i' = -(R.card : ℤ) := by
    simp only [u]
    rw [Finset.sum_ite_eq']
    simp
  have vle : ∀ j, v j ≤ 1 := fun j => by simp only [v]; split_ifs <;> norm_num
  have vnn : ∀ j, 0 ≤ v j := fun j => by simp only [v]; split_ifs <;> norm_num
  refine ⟨u, v, ⟨fun i' => ?_, vnn, by rw [su, sv]; ring, fun i' => ?_, fun j => ?_,
    fun e he => by cases he⟩, ?_⟩
  · simp only [u]; split_ifs <;> simp
  · simp only [u]; split_ifs
    · exact_mod_cast (neg_le_neg (by exact_mod_cast hc : (R.card : ℤ) ≤ K))
    · simp
  · simp only [v]; split_ifs with h
    · have : 1 ≤ R.card := Finset.card_pos.mpr ⟨_, h⟩
      exact_mod_cast le_trans this hc
    · simp
  · ext e
    simp only [Rz, Finset.mem_filter, Finset.mem_univ, true_and, sv]
    by_cases he1 : e.1 = i
    · have hu : u e.1 = -(R.card : ℤ) := by simp only [u, he1, ite_true]
      rw [hu]
      have ee : e = (i, e.2) := Prod.ext he1 rfl
      constructor
      · intro h
        have : 0 < v e.2 := by linarith
        simp only [v] at this
        split_ifs at this with hh
        · rw [ee]; exact hh
        · norm_num at this
      · intro h
        have : v e.2 = 1 := by simp only [v]; rw [← ee]; simp [h]
        linarith
    · have hu : u e.1 = 0 := by simp only [u, he1, ite_false]
      rw [hu]
      constructor
      · intro h
        exfalso
        have h1 := vle e.2
        have h2 : v e.2 = 1 := by linarith [vnn e.2]
        by_cases hh : (i, e.2) ∈ R
        · have : 1 ≤ R.card := Finset.card_pos.mpr ⟨_, hh⟩
          have : (1 : ℤ) ≤ R.card := by exact_mod_cast this
          linarith
        · simp [v, hh] at h2
      · intro h; exact absurd (hR e h) he1

theorem real_col {m n K : ℕ} (j : Fin n) (R : Finset (Fin m × Fin n))
    (hR : ∀ e ∈ R, e.2 = j) (hc : R.card ≤ K) :
    ∃ u : Fin m → ℤ, ∃ v : Fin n → ℤ, V2 m n K none u v ∧ Rz u v = R := by
  classical
  let u : Fin m → ℤ := fun i => if (i, j) ∈ R then -1 else 0
  let v : Fin n → ℤ := fun j' => if j' = j then (R.card : ℤ) else 0
  have hfil : Finset.univ.filter (fun i => (i, j) ∈ R) = R.image Prod.fst := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨(i, j), h, rfl⟩
    · rintro ⟨e, he, rfl⟩
      have : e = (e.1, j) := Prod.ext rfl (hR e he)
      rw [← this]; exact he
  have inj : Set.InjOn Prod.fst (R : Set (Fin m × Fin n)) := by
    intro e he f hf hef
    exact Prod.ext hef ((hR e he).trans (hR f hf).symm)
  have su : ∑ i, u i = -(R.card : ℤ) := by
    have : ∑ i, u i = -(∑ i : Fin m, if (i, j) ∈ R then (1 : ℤ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [u]; split_ifs <;> simp
    rw [this, Finset.sum_boole, hfil, Finset.card_image_of_injOn inj]
  have sv : ∑ j', v j' = (R.card : ℤ) := by
    simp only [v]
    rw [Finset.sum_ite_eq']
    simp
  have ule : ∀ i, -1 ≤ u i := fun i => by simp only [u]; split_ifs <;> norm_num
  have unp : ∀ i, u i ≤ 0 := fun i => by simp only [u]; split_ifs <;> norm_num
  refine ⟨u, v, ⟨unp, fun j' => ?_, by rw [su, sv]; ring, fun i => ?_, fun j' => ?_,
    fun e he => by cases he⟩, ?_⟩
  · simp only [v]; split_ifs <;> simp
  · simp only [u]; split_ifs with h
    · have : 1 ≤ R.card := Finset.card_pos.mpr ⟨_, h⟩
      have : (1 : ℤ) ≤ K := by exact_mod_cast le_trans this hc
      linarith
    · simp
  · simp only [v]; split_ifs
    · exact_mod_cast hc
    · simp
  · ext e
    simp only [Rz, Finset.mem_filter, Finset.mem_univ, true_and, sv]
    by_cases he2 : e.2 = j
    · have hv : v e.2 = (R.card : ℤ) := by simp only [v, he2, ite_true]
      rw [hv]
      have ee : e = (e.1, j) := Prod.ext rfl he2
      constructor
      · intro h
        have : u e.1 < 0 := by linarith
        simp only [u] at this
        split_ifs at this with hh
        · rw [ee]; exact hh
        · norm_num at this
      · intro h
        have : u e.1 = -1 := by simp only [u]; rw [← ee]; simp [h]
        linarith
    · have hv : v e.2 = 0 := by simp only [v, he2, ite_false]
      rw [hv]
      constructor
      · intro h
        exfalso
        have h1 := ule e.1
        have h2 : u e.1 = -1 := by linarith [unp e.1]
        by_cases hh : (e.1, j) ∈ R
        · have : 1 ≤ R.card := Finset.card_pos.mpr ⟨_, hh⟩
          have : (1 : ℤ) ≤ R.card := by exact_mod_cast this
          linarith
        · simp [u, hh] at h2
      · intro h; exact absurd (hR e h) he2

theorem valid_append {m n K : ℕ} (d : Option (Fin m × Fin n)) (u : Fin m → ℤ) (v : Fin n → ℤ) :
    Valid m n K d (Fin.append u v) ↔ V2 m n K d u v := by
  have h1 : (fun i => Fin.append u v (Fin.castAdd n i)) = u := funext fun i => by simp
  have h2 : (fun j => Fin.append u v (Fin.natAdd m j)) = v := funext fun j => by simp
  unfold Valid
  rw [h1, h2]

theorem star_real {m n K : ℕ} (R : Finset (Fin m × Fin n)) (hR : StarB m n K R) :
    ∃ z : Fin (m+n) → ℤ, ∀ d, Valid m n K d z ↔ ¬ ∃ e, d = some e ∧ e ∈ R := by
  obtain ⟨u, v, hv, hRz⟩ : ∃ u : Fin m → ℤ, ∃ v : Fin n → ℤ, V2 m n K none u v ∧ Rz u v = R := by
    rcases hR.2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact real_row i R hi hR.1
    · exact real_col j R hj hR.1
  refine ⟨Fin.append u v, fun d => ?_⟩
  rw [valid_append]
  cases d with
  | none => simp [hv]
  | some e =>
    rw [V2_some_iff, hRz]
    simp [hv]

theorem menu_star {m n K : ℕ} (hm : 0 < m) (S : (Fin (m+n) → ℤ) → Prop) :
    ∃ R : Finset (Fin m × Fin n), StarB m n K R ∧
      ((∀ d, ¬ ∃ z, S z ∧ Valid m n K d z) ∨
       (∀ d, (∃ z, S z ∧ Valid m n K d z) ↔ ¬ ∃ e, d = some e ∧ e ∈ R)) := by
  classical
  by_cases h : ∃ z, S z ∧ Valid m n K none z
  · obtain ⟨z0, hz0, hv0⟩ := h
    refine ⟨Finset.univ.filter (fun e => ¬ ∃ z, S z ∧ Valid m n K (some e) z), ?_, Or.inr ?_⟩
    · apply StarB.mono (Rz_star hm hv0)
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      by_contra hne
      exact he ⟨z0, hz0, (V2_some_iff e _ _).mpr ⟨hv0, hne⟩⟩
    · intro d
      cases d with
      | none => simp only [reduceCtorEq, false_and, exists_false, not_false_eq_true, iff_true]; exact ⟨z0, hz0, hv0⟩
      | some e =>
        simp only [Option.some.injEq, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro hz ⟨e', rfl, he'⟩
          exact he' hz
        · intro hn
          by_contra hz
          exact hn ⟨e, rfl, hz⟩
  · refine ⟨∅, ⟨by simp, Or.inl ⟨⟨0, hm⟩, by simp⟩⟩, Or.inl ?_⟩
    rintro d ⟨z, hz, hv⟩
    exact h ⟨z, hz, V2_none_of hv⟩

namespace Comb
open Finset

def weight (h r : ℕ) : ℕ := ∑ u ∈ range h, (r - ∑ j ∈ range u, h.choose (j+1))

def fitsBits (K h r v : ℕ) : Prop := r < 2^h ∧ (v = 0 ∨ 0 < h) ∧ weight h r + v ≤ K*h

theorem card_small {Q : Type*} [Fintype Q] [DecidableEq Q] (u : ℕ) :
    (univ.filter (fun S : Finset Q => S.Nonempty ∧ S.card ≤ u)).card =
      ∑ j ∈ range u, (Fintype.card Q).choose (j+1) := by
  induction u with
  | zero =>
    rw [Finset.sum_range_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S _ ⟨hne, hc⟩
    have := hne.card_pos
    omega
  | succ u ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsplit : univ.filter (fun S : Finset Q => S.Nonempty ∧ S.card ≤ u+1) =
        univ.filter (fun S : Finset Q => S.Nonempty ∧ S.card ≤ u) ∪ powersetCard (u+1) univ := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_powersetCard, subset_univ]
      constructor
      · rintro ⟨hne, hc⟩
        rcases Nat.lt_or_ge S.card (u+1) with h | h
        · left; exact ⟨hne, by omega⟩
        · right; omega
      · rintro (⟨hne, hc⟩ | hc)
        · exact ⟨hne, by omega⟩
        · refine ⟨?_, by omega⟩
          rw [← Finset.card_pos]; omega
    rw [hsplit, card_union_of_disjoint, card_powersetCard, card_univ]
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ] at h1 h2
    omega

theorem sum_card_layers {Q : Type*} [Fintype Q] (F : Finset (Finset Q)) :
    ∑ S ∈ F, S.card = ∑ u ∈ range (Fintype.card Q), (F.filter (fun S => u < S.card)).card := by
  have key : ∀ S : Finset Q, S.card = ∑ u ∈ range (Fintype.card Q), if u < S.card then 1 else 0 := by
    intro S
    rw [← card_filter]
    have : (range (Fintype.card Q)).filter (fun u => u < S.card) = range S.card := by
      ext u; simp only [mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (card_le_univ S), h⟩⟩
    rw [this, card_range]
  rw [sum_congr rfl (fun S _ => key S), sum_comm]
  apply sum_congr rfl; intro u _
  rw [card_filter]

theorem weight_le {Q : Type*} [Fintype Q] [DecidableEq Q] (F : Finset (Finset Q))
    (hF : ∀ S ∈ F, S.Nonempty) : weight (Fintype.card Q) F.card ≤ ∑ S ∈ F, S.card := by
  rw [sum_card_layers, weight]
  apply sum_le_sum; intro u _
  rw [← card_small (Q := Q) u]
  have h1 := card_filter_add_card_filter_not (s := F) (fun S : Finset Q => u < S.card)
  have h2 : (F.filter (fun S => ¬ u < S.card)).card ≤
      (univ.filter (fun S : Finset Q => S.Nonempty ∧ S.card ≤ u)).card := by
    apply card_le_card
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    exact ⟨hF S hS.1, by omega⟩
  omega

theorem line_lower {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q] (K : ℕ)
    (W : ι → Finset Q) (X Y : Finset ι) (hXY : Disjoint X Y) (hinj : Set.InjOn W X)
    (hne : ∀ j, j ∈ X ∨ j ∈ Y → (W j).Nonempty)
    (hload : ∀ q, (univ.filter (fun j => q ∈ W j)).card ≤ K) :
    fitsBits K (Fintype.card Q) X.card Y.card := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (X.image W).card = X.card := card_image_of_injOn hinj
    have h2 : X.image W ⊆ (univ : Finset (Finset Q)).erase ∅ := by
      intro S hS
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hS
      exact mem_erase.mpr ⟨(hne j (Or.inl hj)).ne_empty, mem_univ _⟩
    have h3 := card_le_card h2
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset] at h3
    have : 0 < 2 ^ Fintype.card Q := pow_pos (by norm_num : (0:ℕ) < 2) _
    omega
  · rcases Y.eq_empty_or_nonempty with h | ⟨j, hj⟩
    · left; simp [h]
    · right
      obtain ⟨q, _⟩ := hne j (Or.inr hj)
      exact Fintype.card_pos_iff.mpr ⟨q⟩
  · have hdc : ∑ q : Q, (univ.filter (fun j => q ∈ W j)).card = ∑ j : ι, (W j).card := by
      simp only [card_filter]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro j _
      rw [← card_filter]; congr 1; ext q; simp
    have hle : ∑ q : Q, (univ.filter (fun j => q ∈ W j)).card ≤ K * Fintype.card Q := by
      calc _ ≤ ∑ q : Q, K := sum_le_sum (fun q _ => hload q)
        _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    have hX : weight (Fintype.card Q) X.card ≤ ∑ j ∈ X, (W j).card := by
      have := weight_le (X.image W) (by
        intro S hS; obtain ⟨j, hj, rfl⟩ := mem_image.mp hS; exact hne j (Or.inl hj))
      rw [card_image_of_injOn hinj, sum_image hinj] at this
      exact this
    have hY : Y.card ≤ ∑ j ∈ Y, (W j).card := by
      rw [card_eq_sum_ones]; exact sum_le_sum (fun j hj => (hne j (Or.inr hj)).card_pos)
    have hXYsum : ∑ j ∈ X, (W j).card + ∑ j ∈ Y, (W j).card ≤ ∑ j : ι, (W j).card := by
      rw [← sum_union hXY]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega

def deg {Q : Type*} [DecidableEq Q] (F : Finset (Finset Q)) (x : Q) : ℕ :=
  (F.filter (fun S => x ∈ S)).card

theorem sum_deg {Q : Type*} [Fintype Q] [DecidableEq Q] (F : Finset (Finset Q)) :
    ∑ x, deg F x = ∑ S ∈ F, S.card := by
  simp only [deg, card_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro S _
  rw [← card_filter]; congr 1; ext q; simp

theorem deg_swap {Q : Type*} [DecidableEq Q] (F : Finset (Finset Q)) (S0 S1 : Finset Q)
    (h0 : S0 ∈ F) (h1 : S1 ∉ F.erase S0) (z : Q) :
    deg (insert S1 (F.erase S0)) z + (if z ∈ S0 then 1 else 0) =
      deg F z + (if z ∈ S1 then 1 else 0) := by
  simp only [deg, card_filter]
  rw [sum_insert h1, ← add_sum_erase F _ h0]
  ring

theorem balanced {Q : Type*} [Fintype Q] [DecidableEq Q] (r : ℕ) (hr : r < 2 ^ Fintype.card Q) :
    ∃ F : Finset (Finset Q), F.card = r ∧ (∀ S ∈ F, S.Nonempty) ∧
      ∑ S ∈ F, S.card ≤ weight (Fintype.card Q) r ∧ ∀ x y, deg F x ≤ deg F y + 1 := by
  set FF := ((univ : Finset (Finset Q)).erase ∅).powerset.filter (fun F => F.card = r) with hFF
  have hmem : ∀ G, G ∈ FF ↔ (∀ S ∈ G, S.Nonempty) ∧ G.card = r := by
    intro G
    simp only [hFF, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hsub, hc⟩
      refine ⟨fun S hS => ?_, hc⟩
      have := mem_erase.mp (hsub hS)
      exact nonempty_iff_ne_empty.mpr this.1
    · rintro ⟨hne, hc⟩
      exact ⟨fun S hS => mem_erase.mpr ⟨(hne S hS).ne_empty, mem_univ _⟩, hc⟩
  have hne : FF.Nonempty := by
    have hcard : r ≤ ((univ : Finset (Finset Q)).erase ∅).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset]; omega
    obtain ⟨G, hG, hGc⟩ := exists_subset_card_eq hcard
    exact ⟨G, mem_filter.mpr ⟨mem_powerset.mpr hG, hGc⟩⟩
  obtain ⟨F1, hF1, hmin1⟩ := FF.exists_min_image (fun F => ∑ S ∈ F, S.card) hne
  set GG := FF.filter (fun F => ∑ S ∈ F, S.card = ∑ S ∈ F1, S.card) with hGG
  have hne2 : GG.Nonempty := ⟨F1, mem_filter.mpr ⟨hF1, rfl⟩⟩
  obtain ⟨F, hF, hmin2⟩ := GG.exists_min_image (fun F => ∑ x, (deg F x)^2) hne2
  have hF' : F ∈ FF ∧ ∑ S ∈ F, S.card = ∑ S ∈ F1, S.card := mem_filter.mp hF
  obtain ⟨hFFF, hFw⟩ := hF'
  obtain ⟨hFne, hFc⟩ := (hmem F).mp hFFF
  have hrep : ∀ S0 ∈ F, ∀ S1 : Finset Q, S1.Nonempty → S1 ∉ F → insert S1 (F.erase S0) ∈ FF ∧
      ∑ S ∈ insert S1 (F.erase S0), S.card + S0.card = ∑ S ∈ F, S.card + S1.card := by
    intro S0 h0 S1 h1ne h1
    have h1' : S1 ∉ F.erase S0 := fun h => h1 (mem_of_mem_erase h)
    refine ⟨(hmem _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro S hS
      rcases mem_insert.mp hS with rfl | hS
      · exact h1ne
      · exact hFne S (mem_of_mem_erase hS)
    · rw [card_insert_of_notMem h1', card_erase_of_mem h0]
      have := card_pos.mpr ⟨S0, h0⟩
      omega
    · rw [sum_insert h1', ← add_sum_erase F _ h0]; ring
  have hinit : ∀ S ∈ F, ∀ S' : Finset Q, S'.Nonempty → S'.card < S.card → S' ∈ F := by
    intro S hS S' hne' hlt
    by_contra hS'
    obtain ⟨hG, hGw⟩ := hrep S hS S' hne' hS'
    have h := (hmin1 _ hG : ∑ S ∈ F1, S.card ≤ ∑ T ∈ insert S' (F.erase S), T.card)
    omega
  refine ⟨F, hFc, hFne, ?_, ?_⟩
  · rw [sum_card_layers, weight, hFc.symm]
    apply sum_le_sum; intro u _
    rw [← card_small (Q := Q) u]
    have h1 := card_filter_add_card_filter_not (s := F) (fun S : Finset Q => u < S.card)
    by_cases hex : ∃ S ∈ F, u < S.card
    · obtain ⟨S, hS, hu⟩ := hex
      have h2 : (univ.filter (fun S : Finset Q => S.Nonempty ∧ S.card ≤ u)).card ≤
          (F.filter (fun S => ¬ u < S.card)).card := by
        apply card_le_card
        intro S' hS'
        simp only [mem_filter, mem_univ, true_and] at hS' ⊢
        exact ⟨hinit S hS S' hS'.1 (by omega), by omega⟩
      omega
    · push_neg at hex
      have : F.filter (fun S => u < S.card) = ∅ := by
        rw [filter_eq_empty_iff]; intro S hS; have := hex S hS; omega
      rw [this, card_empty]; exact Nat.zero_le _
  · intro x y
    by_contra hxy
    push_neg at hxy
    have hne_xy : x ≠ y := by rintro rfl; omega
    have hmemσ : ∀ (S : Finset Q) (z : Q),
        z ∈ S.map (Equiv.swap x y).toEmbedding ↔ Equiv.swap x y z ∈ S := by
      intro S z; rw [Finset.mem_map_equiv, Equiv.symm_swap]
    have hex : ∃ S0 ∈ F, x ∈ S0 ∧ y ∉ S0 ∧ S0.map (Equiv.swap x y).toEmbedding ∉ F := by
      by_contra hno
      push_neg at hno
      have : deg F x ≤ deg F y := by
        apply card_le_card_of_injOn
          (fun S => if y ∈ S then S else S.map (Equiv.swap x y).toEmbedding)
        · intro S hS
          rw [Finset.mem_coe, Finset.mem_filter] at hS
          rw [Finset.mem_coe, Finset.mem_filter]
          by_cases hy : y ∈ S
          · simp only [if_pos hy]; exact ⟨hS.1, hy⟩
          · simp only [if_neg hy]
            refine ⟨hno S hS.1 hS.2 hy, ?_⟩
            rw [hmemσ, Equiv.swap_apply_right]; exact hS.2
        · intro S hS T hT hST
          rw [Finset.mem_coe, Finset.mem_filter] at hS hT
          by_cases hy : y ∈ S <;> by_cases hy' : y ∈ T <;> simp only [hy, hy', if_true, if_false] at hST
          · exact hST
          · exfalso
            have : x ∈ T.map (Equiv.swap x y).toEmbedding := hST ▸ hS.2
            rw [hmemσ, Equiv.swap_apply_left] at this; exact hy' this
          · exfalso
            have : x ∈ S.map (Equiv.swap x y).toEmbedding := hST ▸ hT.2
            rw [hmemσ, Equiv.swap_apply_left] at this; exact hy this
          · exact Finset.map_injective _ hST
      omega
    obtain ⟨S0, h0, hx0, hy0, hS1⟩ := hex
    obtain ⟨hG, hGw⟩ := hrep S0 h0 (S0.map (Equiv.swap x y).toEmbedding) ((hFne S0 h0).map) hS1
    rw [card_map] at hGw
    have hG2 : insert (S0.map (Equiv.swap x y).toEmbedding) (F.erase S0) ∈ GG :=
      mem_filter.mpr ⟨hG, by omega⟩
    have hle : ∑ z, deg F z ^ 2 ≤
        ∑ z, deg (insert (S0.map (Equiv.swap x y).toEmbedding) (F.erase S0)) z ^ 2 := hmin2 _ hG2
    have hds := deg_swap F S0 (S0.map (Equiv.swap x y).toEmbedding) h0
      (fun h => hS1 (mem_of_mem_erase h))
    have hgx := hds x
    rw [if_pos hx0, if_neg (by rw [hmemσ, Equiv.swap_apply_left]; exact hy0)] at hgx
    have hgy := hds y
    rw [if_neg hy0, if_pos (by rw [hmemσ, Equiv.swap_apply_right]; exact hx0)] at hgy
    have hyx : y ∈ univ.erase x := mem_erase.mpr ⟨hne_xy.symm, mem_univ y⟩
    rw [← add_sum_erase univ _ (mem_univ x), ← add_sum_erase _ _ hyx,
      ← add_sum_erase univ _ (mem_univ x), ← add_sum_erase _ _ hyx] at hle
    have hrest : ∑ z ∈ (univ.erase x).erase y,
        deg (insert (S0.map (Equiv.swap x y).toEmbedding) (F.erase S0)) z ^ 2 =
        ∑ z ∈ (univ.erase x).erase y, deg F z ^ 2 := by
      apply sum_congr rfl; intro z hz
      have h1 := ne_of_mem_erase hz
      have h2 := ne_of_mem_erase (mem_of_mem_erase hz)
      have := hds z
      simp only [hmemσ, Equiv.swap_apply_of_ne_of_ne h2 h1] at this
      have : deg (insert (S0.map (Equiv.swap x y).toEmbedding) (F.erase S0)) z = deg F z := by
        omega
      rw [this]
    rw [hrest] at hle
    nlinarith

theorem greedy {ι Q : Type*} [Fintype Q] [DecidableEq ι] [DecidableEq Q] (K : ℕ) (Y : Finset ι) :
    ∀ L : Q → ℕ, (∀ x, L x ≤ K) → ∑ x, L x + Y.card ≤ K * Fintype.card Q →
      ∃ g : ι → Finset Q, (∀ j ∈ Y, (g j).Nonempty) ∧ (∀ j, j ∉ Y → g j = ∅) ∧
        ∀ x, L x + (Y.filter (fun j => x ∈ g j)).card ≤ K := by
  induction Y using Finset.induction_on with
  | empty =>
    intro L hL _
    exact ⟨fun _ => ∅, fun j hj => absurd hj (notMem_empty j), fun _ _ => rfl,
      fun x => by simp [hL x]⟩
  | insert a Y ha ih =>
    intro L hL hsum
    rw [card_insert_of_notMem ha] at hsum
    obtain ⟨x0, hx0⟩ : ∃ x0, L x0 < K := by
      by_contra hno
      push_neg at hno
      have : K * Fintype.card Q ≤ ∑ x, L x := by
        calc K * Fintype.card Q = ∑ x : Q, K := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum (fun x _ => hno x)
      omega
    have hL' : ∀ x, L x + (if x = x0 then 1 else 0) ≤ K := by
      intro x
      by_cases h : x = x0
      · rw [if_pos h]; subst h; omega
      · rw [if_neg h]; have := hL x; omega
    have hs' : ∑ x, (L x + if x = x0 then 1 else 0) + Y.card ≤ K * Fintype.card Q := by
      rw [sum_add_distrib, sum_ite_eq' univ x0 (fun _ => 1)]
      simp only [mem_univ, if_true]
      omega
    obtain ⟨g, hg1, hg2, hg3⟩ := ih (fun x => L x + if x = x0 then 1 else 0) hL' hs'
    refine ⟨Function.update g a {x0}, ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]; exact singleton_nonempty _
      · rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hj))]; exact hg1 j hj
    · intro j hj
      have hja : j ≠ a := fun h => hj (h ▸ mem_insert_self _ _)
      rw [Function.update_of_ne hja]
      exact hg2 j (fun h => hj (mem_insert_of_mem h))
    · intro x
      have hfil : Y.filter (fun j => x ∈ Function.update g a {x0} j) =
          Y.filter (fun j => x ∈ g j) := by
        apply filter_congr; intro j hj
        rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hj))]
      rw [filter_insert, Function.update_self]
      have := hg3 x
      by_cases hx : x = x0
      · subst hx
        rw [if_pos (mem_singleton_self _), card_insert_of_notMem (fun h => ha (mem_filter.mp h).1),
          hfil]
        simp only [if_true] at this; omega
      · rw [if_neg (by simpa using hx), hfil]
        simp only [hx, if_false] at this; omega

theorem line_upper {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q] (K : ℕ)
    (X Y : Finset ι) (hXY : Disjoint X Y) (hb : fitsBits K (Fintype.card Q) X.card Y.card) :
    ∃ W : ι → Finset Q, Set.InjOn W X ∧ (∀ j, j ∈ X ∨ j ∈ Y → (W j).Nonempty) ∧
      ∀ q, (univ.filter (fun j => q ∈ W j)).card ≤ K := by
  obtain ⟨hr, _, hw⟩ := hb
  obtain ⟨F, hFc, hFne, hFw, hFbal⟩ := balanced (Q := Q) X.card hr
  have hsd := sum_deg F
  have hLK : ∀ x, deg F x ≤ K := by
    intro x; by_contra hx; push_neg at hx
    have hall : ∀ y, K ≤ deg F y := fun y => by have := hFbal x y; omega
    have : ∑ y : Q, K < ∑ y, deg F y :=
      sum_lt_sum (fun y _ => hall y) ⟨x, mem_univ x, hx⟩
    rw [sum_const, card_univ, smul_eq_mul] at this
    nlinarith
  obtain ⟨g, hgne, hgout, hgload⟩ := greedy K Y (deg F) hLK (by omega)
  have e : {j // j ∈ X} ≃ {S // S ∈ F} := Fintype.equivOfCardEq (by simp [hFc])
  let W : ι → Finset Q := fun j => if hj : j ∈ X then (e ⟨j, hj⟩).1 else g j
  refine ⟨W, ?_, ?_, ?_⟩
  · intro j1 h1 j2 h2 heq
    rw [Finset.mem_coe] at h1 h2
    simp only [W, dif_pos h1, dif_pos h2] at heq
    have := e.injective (Subtype.ext heq)
    exact congrArg Subtype.val this
  · rintro j (hj | hj)
    · simp only [W, dif_pos hj]; exact hFne _ (e ⟨j, hj⟩).2
    · have hjX : j ∉ X := disjoint_right.mp hXY hj
      simp only [W, dif_neg hjX]; exact hgne j hj
  · intro q
    have hsub : univ.filter (fun j => q ∈ W j) ⊆
        X.filter (fun j => q ∈ W j) ∪ Y.filter (fun j => q ∈ g j) := by
      intro j hj
      rw [mem_filter] at hj
      rw [mem_union, mem_filter, mem_filter]
      by_cases hjX : j ∈ X
      · left; exact ⟨hjX, hj.2⟩
      · right
        have hq : q ∈ g j := by simpa only [W, dif_neg hjX] using hj.2
        refine ⟨?_, hq⟩
        by_contra hjY
        rw [hgout j hjY] at hq
        exact notMem_empty q hq
    have h1 := card_le_card hsub
    have h2 := card_union_le (X.filter (fun j => q ∈ W j)) (Y.filter (fun j => q ∈ g j))
    have h3 : (X.filter (fun j => q ∈ W j)).card ≤ deg F q := by
      apply card_le_card_of_injOn W
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨?_, hj.2⟩
        simp only [W, dif_pos hj.1]; exact (e ⟨j, hj.1⟩).2
      · intro j1 h1 j2 h2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
        simp only [W, dif_pos h1.1, dif_pos h2.1] at heq
        have := e.injective (Subtype.ext heq)
        exact congrArg Subtype.val this
    have h4 := hgload q
    omega

def StarB (m n K : ℕ) (R : Finset (Fin m × Fin n)) : Prop :=
  R.card ≤ K ∧ ((∃ i, ∀ e ∈ R, e.1 = i) ∨ (∃ j, ∀ e ∈ R, e.2 = j))

def Sep {m n t : ℕ} (R : Fin t → Finset (Fin m × Fin n)) : Prop :=
  (∀ e, ∃ q, e ∈ R q) ∧ ∀ e e', (∀ q, e ∈ R q ↔ e' ∈ R q) → e = e'

def feasible (m n K t : ℕ) : Prop := ∃ (row : Fin m × Fin n → Bool) (col : Fin m × Fin n → Bool)
      (a : Fin m → ℕ) (c : Fin n → ℕ),
    (∀ e, row e = true ∨ col e = true) ∧ (∑ i, a i) + (∑ j, c j) ≤ t ∧
    (∀ i : Fin m, fitsBits K (a i)
      (univ.filter (fun j : Fin n => col (i,j) = false)).card
      (univ.filter (fun j : Fin n => row (i,j) = true ∧ col (i,j) = true)).card) ∧
    (∀ j : Fin n, fitsBits K (c j)
      (univ.filter (fun i : Fin m => row (i,j) = false)).card
      (univ.filter (fun i : Fin m => row (i,j) = true ∧ col (i,j) = true)).card)

theorem lower_comb {m n K t : ℕ} (R : Fin t → Finset (Fin m × Fin n))
    (hst : ∀ q, StarB m n K (R q)) (hsp : Sep R) : feasible m n K t := by
  classical
  obtain ⟨hcov, hsep⟩ := hsp
  have hc0 : ∀ q, ∃ c : Fin m ⊕ Fin n, ∀ e ∈ R q, c = Sum.inl e.1 ∨ c = Sum.inr e.2 := by
    intro q
    rcases (hst q).2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨Sum.inl i, fun e he => Or.inl (by rw [hi e he])⟩
    · exact ⟨Sum.inr j, fun e he => Or.inr (by rw [hj e he])⟩
  choose c hc using hc0
  obtain ⟨row, hrow⟩ : ∃ row : Fin m × Fin n → Bool,
      ∀ e, row e = true ↔ ∃ q, c q = Sum.inl e.1 ∧ e ∈ R q :=
    ⟨fun e => decide (∃ q, c q = Sum.inl e.1 ∧ e ∈ R q), fun e => by simp⟩
  obtain ⟨col, hcol⟩ : ∃ col : Fin m × Fin n → Bool,
      ∀ e, col e = true ↔ ∃ q, c q = Sum.inr e.2 ∧ e ∈ R q :=
    ⟨fun e => decide (∃ q, c q = Sum.inr e.2 ∧ e ∈ R q), fun e => by simp⟩
  refine ⟨row, col, fun i => (univ.filter (fun q => c q = Sum.inl i)).card,
    fun j => (univ.filter (fun q => c q = Sum.inr j)).card, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨q, hq⟩ := hcov e
    rcases hc q e hq with h | h
    · left; exact (hrow e).mpr ⟨q, h, hq⟩
    · right; exact (hcol e).mpr ⟨q, h, hq⟩
  · have := card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    rw [Fintype.sum_sum_type, card_univ, Fintype.card_fin] at this
    beta_reduce
    omega
  · intro i
    have hdisj : Disjoint (univ.filter (fun j : Fin n => col (i,j) = false))
        (univ.filter (fun j : Fin n => row (i,j) = true ∧ col (i,j) = true)) := by
      rw [disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2.2
    have hinj : Set.InjOn
        (fun j => univ.filter (fun q : {q // c q = Sum.inl i} => (i, j) ∈ R q.1))
        (univ.filter (fun j : Fin n => col (i,j) = false) : Finset (Fin n)) := by
      intro j1 h1 j2 h2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have key := hsep (i, j1) (i, j2) (fun q => by
        by_cases hq : c q = Sum.inl i
        · have := Finset.ext_iff.mp heq ⟨q, hq⟩
          simpa using this
        · constructor
          · intro hm
            exfalso
            rcases hc q _ hm with h | h
            · exact hq h
            · have := (hcol _).mpr ⟨q, h, hm⟩; rw [h1.2] at this; exact Bool.false_ne_true this
          · intro hm
            exfalso
            rcases hc q _ hm with h | h
            · exact hq h
            · have := (hcol _).mpr ⟨q, h, hm⟩; rw [h2.2] at this; exact Bool.false_ne_true this)
      exact (Prod.mk.inj key).2
    have hne : ∀ j, j ∈ (univ.filter (fun j : Fin n => col (i,j) = false)) ∨
        j ∈ (univ.filter (fun j : Fin n => row (i,j) = true ∧ col (i,j) = true)) →
        (univ.filter (fun q : {q // c q = Sum.inl i} => (i, j) ∈ R q.1)).Nonempty := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | hj
      · obtain ⟨q, hq⟩ := hcov (i, j)
        rcases hc q _ hq with h | h
        · exact ⟨⟨q, h⟩, by simpa using hq⟩
        · have := (hcol _).mpr ⟨q, h, hq⟩; rw [hj] at this; exact absurd this Bool.false_ne_true
      · obtain ⟨q, h, hq⟩ := (hrow _).mp hj.1
        exact ⟨⟨q, h⟩, by simpa using hq⟩
    have hload : ∀ q : {q // c q = Sum.inl i}, (univ.filter (fun j => q ∈
        univ.filter (fun q : {q // c q = Sum.inl i} => (i, j) ∈ R q.1))).card ≤ K := by
      intro q
      refine le_trans ?_ (hst q.1).1
      apply card_le_card_of_injOn (fun j => (i, j))
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        rw [Finset.mem_coe]
        simpa using hj.2
      · intro j1 _ j2 _ h; exact (Prod.mk.inj h).2
    have := line_lower K _ _ _ hdisj hinj hne hload
    rwa [Fintype.card_subtype] at this
  · intro j
    have hdisj : Disjoint (univ.filter (fun i : Fin m => row (i,j) = false))
        (univ.filter (fun i : Fin m => row (i,j) = true ∧ col (i,j) = true)) := by
      rw [disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2.1
    have hinj : Set.InjOn
        (fun i => univ.filter (fun q : {q // c q = Sum.inr j} => (i, j) ∈ R q.1))
        (univ.filter (fun i : Fin m => row (i,j) = false) : Finset (Fin m)) := by
      intro i1 h1 i2 h2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have key := hsep (i1, j) (i2, j) (fun q => by
        by_cases hq : c q = Sum.inr j
        · have := Finset.ext_iff.mp heq ⟨q, hq⟩
          simpa using this
        · constructor
          · intro hm
            exfalso
            rcases hc q _ hm with h | h
            · have := (hrow _).mpr ⟨q, h, hm⟩; rw [h1.2] at this; exact Bool.false_ne_true this
            · exact hq h
          · intro hm
            exfalso
            rcases hc q _ hm with h | h
            · have := (hrow _).mpr ⟨q, h, hm⟩; rw [h2.2] at this; exact Bool.false_ne_true this
            · exact hq h)
      exact (Prod.mk.inj key).1
    have hne : ∀ i, i ∈ (univ.filter (fun i : Fin m => row (i,j) = false)) ∨
        i ∈ (univ.filter (fun i : Fin m => row (i,j) = true ∧ col (i,j) = true)) →
        (univ.filter (fun q : {q // c q = Sum.inr j} => (i, j) ∈ R q.1)).Nonempty := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      rcases hi with hi | hi
      · obtain ⟨q, hq⟩ := hcov (i, j)
        rcases hc q _ hq with h | h
        · have := (hrow _).mpr ⟨q, h, hq⟩; rw [hi] at this; exact absurd this Bool.false_ne_true
        · exact ⟨⟨q, h⟩, by simpa using hq⟩
      · obtain ⟨q, h, hq⟩ := (hcol _).mp hi.2
        exact ⟨⟨q, h⟩, by simpa using hq⟩
    have hload : ∀ q : {q // c q = Sum.inr j}, (univ.filter (fun i => q ∈
        univ.filter (fun q : {q // c q = Sum.inr j} => (i, j) ∈ R q.1))).card ≤ K := by
      intro q
      refine le_trans ?_ (hst q.1).1
      apply card_le_card_of_injOn (fun i => (i, j))
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter] at hi
        rw [Finset.mem_coe]
        simpa using hi.2
      · intro i1 _ i2 _ h; exact (Prod.mk.inj h).1
    have := line_lower K _ _ _ hdisj hinj hne hload
    rwa [Fintype.card_subtype] at this

theorem upper_comb {m n K t : ℕ} (hm : 0 < m) (hf : feasible m n K t) :
    ∃ R : Fin t → Finset (Fin m × Fin n), (∀ q, StarB m n K (R q)) ∧ Sep R := by
  classical
  obtain ⟨row, col, a, c, hcover, hsum, hra, hcc⟩ := hf
  have hr0 : ∀ i, ∃ W : Fin n → Finset (Fin (a i)),
      Set.InjOn W (univ.filter (fun j : Fin n => col (i,j) = false) : Finset (Fin n)) ∧
      (∀ j, j ∈ univ.filter (fun j : Fin n => col (i,j) = false) ∨
        j ∈ univ.filter (fun j : Fin n => row (i,j) = true ∧ col (i,j) = true) →
          (W j).Nonempty) ∧
      ∀ x, (univ.filter (fun j => x ∈ W j)).card ≤ K := by
    intro i
    have hd : Disjoint (univ.filter (fun j : Fin n => col (i,j) = false))
        (univ.filter (fun j : Fin n => row (i,j) = true ∧ col (i,j) = true)) := by
      rw [disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2.2
    exact line_upper (Q := Fin (a i)) K _ _ hd (by rw [Fintype.card_fin]; exact hra i)
  have hc0 : ∀ j, ∃ W : Fin m → Finset (Fin (c j)),
      Set.InjOn W (univ.filter (fun i : Fin m => row (i,j) = false) : Finset (Fin m)) ∧
      (∀ i, i ∈ univ.filter (fun i : Fin m => row (i,j) = false) ∨
        i ∈ univ.filter (fun i : Fin m => row (i,j) = true ∧ col (i,j) = true) →
          (W i).Nonempty) ∧
      ∀ y, (univ.filter (fun i => y ∈ W i)).card ≤ K := by
    intro j
    have hd : Disjoint (univ.filter (fun i : Fin m => row (i,j) = false))
        (univ.filter (fun i : Fin m => row (i,j) = true ∧ col (i,j) = true)) := by
      rw [disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2.1
    exact line_upper (Q := Fin (c j)) K _ _ hd (by rw [Fintype.card_fin]; exact hcc j)
  choose Wr hWr1 hWr2 hWr3 using hr0
  choose Wc hWc1 hWc2 hWc3 using hc0
  have rowNE : ∀ i j, row (i,j) = true → (Wr i j).Nonempty := by
    intro i j h
    apply hWr2 i j
    simp only [mem_filter, mem_univ, true_and]
    cases hcj : col (i,j)
    · left; rfl
    · right; exact ⟨h, rfl⟩
  have colNE : ∀ i j, col (i,j) = true → (Wc j i).Nonempty := by
    intro i j h
    apply hWc2 j i
    simp only [mem_filter, mem_univ, true_and]
    cases hri : row (i,j)
    · left; rfl
    · right; exact ⟨rfl, h⟩
  let Rσ : ((Σ i : Fin m, Fin (a i)) ⊕ (Σ j : Fin n, Fin (c j))) → Finset (Fin m × Fin n) :=
    Sum.elim (fun p => univ.filter (fun e : Fin m × Fin n => e.1 = p.1 ∧ p.2 ∈ Wr p.1 e.2))
      (fun p => univ.filter (fun e : Fin m × Fin n => e.2 = p.1 ∧ p.2 ∈ Wc p.1 e.1))
  have hRl : ∀ i x e, e ∈ Rσ (Sum.inl ⟨i, x⟩) ↔ e.1 = i ∧ x ∈ Wr i e.2 := by
    intro i x e; simp [Rσ]
  have hRr : ∀ j y e, e ∈ Rσ (Sum.inr ⟨j, y⟩) ↔ e.2 = j ∧ y ∈ Wc j e.1 := by
    intro j y e; simp [Rσ]
  have hcardσ : Fintype.card ((Σ i : Fin m, Fin (a i)) ⊕ (Σ j : Fin n, Fin (c j))) ≤
      Fintype.card (Fin t) := by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; exact hsum
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcardσ
  let R : Fin t → Finset (Fin m × Fin n) :=
    fun q => univ.filter (fun e => ∃ s, emb s = q ∧ e ∈ Rσ s)
  have hR : ∀ s e, e ∈ R (emb s) ↔ e ∈ Rσ s := by
    intro s e
    simp only [R, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨s', hs', he⟩; rw [emb.injective hs'] at he; exact he
    · intro he; exact ⟨s, rfl, he⟩
  have rowCase : ∀ i j j', (∀ s, (i,j) ∈ Rσ s ↔ (i,j') ∈ Rσ s) → j = j' := by
    intro i j j' H
    by_cases hcj : col (i,j) = true
    · obtain ⟨y, hy⟩ := colNE i j hcj
      have := (H (Sum.inr ⟨j, y⟩)).mp ((hRr _ _ _).mpr ⟨rfl, hy⟩)
      rw [hRr] at this
      exact this.1.symm
    · by_cases hcj' : col (i,j') = true
      · obtain ⟨y, hy⟩ := colNE i j' hcj'
        have := (H (Sum.inr ⟨j', y⟩)).mpr ((hRr _ _ _).mpr ⟨rfl, hy⟩)
        rw [hRr] at this
        exact this.1
      · have heq : Wr i j = Wr i j' := by
          ext x
          have := H (Sum.inl ⟨i, x⟩)
          rw [hRl, hRl] at this
          simpa using this
        apply hWr1 i _ _ heq
        · rw [Finset.mem_coe, Finset.mem_filter]; simpa using hcj
        · rw [Finset.mem_coe, Finset.mem_filter]; simpa using hcj'
  have colCase : ∀ j i i', (∀ s, (i,j) ∈ Rσ s ↔ (i',j) ∈ Rσ s) → i = i' := by
    intro j i i' H
    by_cases hri : row (i,j) = true
    · obtain ⟨x, hx⟩ := rowNE i j hri
      have := (H (Sum.inl ⟨i, x⟩)).mp ((hRl _ _ _).mpr ⟨rfl, hx⟩)
      rw [hRl] at this
      exact this.1.symm
    · by_cases hri' : row (i',j) = true
      · obtain ⟨x, hx⟩ := rowNE i' j hri'
        have := (H (Sum.inl ⟨i', x⟩)).mpr ((hRl _ _ _).mpr ⟨rfl, hx⟩)
        rw [hRl] at this
        exact this.1
      · have heq : Wc j i = Wc j i' := by
          ext y
          have := H (Sum.inr ⟨j, y⟩)
          rw [hRr, hRr] at this
          simpa using this
        apply hWc1 j _ _ heq
        · rw [Finset.mem_coe, Finset.mem_filter]; simpa using hri
        · rw [Finset.mem_coe, Finset.mem_filter]; simpa using hri'
  refine ⟨R, ?_, ?_, ?_⟩
  · intro q
    by_cases hq : ∃ s, emb s = q
    · obtain ⟨s, rfl⟩ := hq
      have hRs : R (emb s) = Rσ s := Finset.ext (hR s)
      rw [hRs]
      rcases s with ⟨i, x⟩ | ⟨j, y⟩
      · refine ⟨?_, Or.inl ⟨i, fun e he => ((hRl _ _ _).mp he).1⟩⟩
        refine le_trans ?_ (hWr3 i x)
        apply card_le_card_of_injOn Prod.snd
        · intro e he
          rw [Finset.mem_coe, hRl] at he
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨mem_univ _, he.2⟩
        · intro e1 h1 e2 h2 h
          rw [Finset.mem_coe, hRl] at h1 h2
          exact Prod.ext (h1.1.trans h2.1.symm) h
      · refine ⟨?_, Or.inr ⟨j, fun e he => ((hRr _ _ _).mp he).1⟩⟩
        refine le_trans ?_ (hWc3 j y)
        apply card_le_card_of_injOn Prod.fst
        · intro e he
          rw [Finset.mem_coe, hRr] at he
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨mem_univ _, he.2⟩
        · intro e1 h1 e2 h2 h
          rw [Finset.mem_coe, hRr] at h1 h2
          exact Prod.ext h (h1.1.trans h2.1.symm)
    · have hRq : R q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        simp only [R, mem_filter, mem_univ, true_and] at he
        obtain ⟨s, hs, _⟩ := he
        exact hq ⟨s, hs⟩
      rw [hRq]
      exact ⟨by simp, Or.inl ⟨⟨0, hm⟩, by simp⟩⟩
  · rintro ⟨i, j⟩
    rcases hcover (i, j) with h | h
    · obtain ⟨x, hx⟩ := rowNE i j h
      exact ⟨emb (Sum.inl ⟨i, x⟩), (hR _ _).mpr ((hRl _ _ _).mpr ⟨rfl, hx⟩)⟩
    · obtain ⟨y, hy⟩ := colNE i j h
      exact ⟨emb (Sum.inr ⟨j, y⟩), (hR _ _).mpr ((hRr _ _ _).mpr ⟨rfl, hy⟩)⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ H
    have H' : ∀ s, (i,j) ∈ Rσ s ↔ (i',j') ∈ Rσ s := fun s => by
      rw [← hR, ← hR]; exact H (emb s)
    rcases hcover (i, j) with h | h
    · obtain ⟨x, hx⟩ := rowNE i j h
      have h1 := (H' (Sum.inl ⟨i, x⟩)).mp ((hRl _ _ _).mpr ⟨rfl, hx⟩)
      rw [hRl] at h1
      have hii : i' = i := h1.1
      subst hii
      rw [rowCase _ _ _ H']
    · obtain ⟨y, hy⟩ := colNE i j h
      have h1 := (H' (Sum.inr ⟨j, y⟩)).mp ((hRr _ _ _).mpr ⟨rfl, hy⟩)
      rw [hRr] at h1
      have hjj : j' = j := h1.1
      subst hjj
      rw [colCase _ _ _ H']

theorem comb_iff {m n K t : ℕ} (hm : 0 < m) :
    (∃ R : Fin t → Finset (Fin m × Fin n), (∀ q, StarB m n K (R q)) ∧ Sep R) ↔
      feasible m n K t :=
  ⟨fun ⟨R, h1, h2⟩ => lower_comb R h1 h2, upper_comb hm⟩

end Comb

namespace Comb
open Finset
theorem inj_decide_iff {α β : Type*} (P : α → β → Prop) :
    Function.Injective (fun a b => @decide (P a b) (Classical.propDecidable _)) ↔
      ∀ a a', (∀ b, P a b ↔ P a' b) → a = a' := by
  constructor
  · intro h a a' H
    apply h
    funext b
    exact decide_eq_decide.mpr (H b)
  · intro h a a' H
    apply h a a'
    intro b
    exact decide_eq_decide.mp (congrFun H b)

theorem solve_iff {m n K t : ℕ} (hm : 0 < m)
    (acc : Option (Fin m × Fin n) → (Fin (m+n) → Set ℤ) → Prop)
    (hacc : ∀ d A, acc d A ↔ ∃ z, (∀ i, z i ∈ A i) ∧ Valid m n K d z) :
    ((∃ ask : Fin t → (Fin (m+n) → Set ℤ),
        ∀ d d', (∀ j, acc d (ask j) ↔ acc d' (ask j)) → d = d') ↔ Comb.feasible m n K t) ∧
    ((∃ ask : Fin t → (Fin (m+n) → Set ℤ), (∀ j, ∀ i, ∃ z : ℤ, ask j i = {z}) ∧
        ∀ d d', (∀ j, acc d (ask j) ↔ acc d' (ask j)) → d = d') ↔ Comb.feasible m n K t) := by
  classical
  have lower : ∀ ask : Fin t → (Fin (m+n) → Set ℤ),
      (∀ d d', (∀ j, acc d (ask j) ↔ acc d' (ask j)) → d = d') → Comb.feasible m n K t := by
    intro ask hinj
    have h0 : ∀ j, ∃ R : Finset (Fin m × Fin n), StarB m n K R ∧
        ((∀ d, ¬ acc d (ask j)) ∨ (∀ d, acc d (ask j) ↔ ¬ ∃ e, d = some e ∧ e ∈ R)) := by
      intro j
      obtain ⟨R, hR, h⟩ := menu_star (K := K) hm (fun z => ∀ i, z i ∈ ask j i)
      refine ⟨R, hR, ?_⟩
      rcases h with h | h
      · left; intro d hd; rw [hacc] at hd; exact h d hd
      · right; intro d; rw [hacc]; exact h d
    choose R hRstar hR using h0
    let R' : Fin t → Finset (Fin m × Fin n) :=
      fun j => if ∀ d, ¬ acc d (ask j) then ∅ else R j
    have hst : ∀ j, Comb.StarB m n K (R' j) := by
      intro j
      by_cases h : ∀ d, ¬ acc d (ask j)
      · simp only [R', if_pos h]; exact ⟨by simp, Or.inl ⟨⟨0, hm⟩, by simp⟩⟩
      · simp only [R', if_neg h]; exact hRstar j
    refine Comb.lower_comb R' hst ⟨?_, ?_⟩
    · intro e
      by_contra hno
      push_neg at hno
      have hiff : ∀ j, acc (some e) (ask j) ↔ acc none (ask j) := by
        intro j
        by_cases h : ∀ d, ¬ acc d (ask j)
        · exact ⟨fun h1 => absurd h1 (h _), fun h1 => absurd h1 (h _)⟩
        · have hj := (hR j).resolve_left h
          have he : e ∉ R j := by have := hno j; simp only [R', if_neg h] at this; exact this
          rw [hj, hj]; simp [he]
      have := hinj _ _ hiff
      exact absurd this (by simp)
    · intro e e' hee
      have hiff : ∀ j, acc (some e) (ask j) ↔ acc (some e') (ask j) := by
        intro j
        by_cases h : ∀ d, ¬ acc d (ask j)
        · exact ⟨fun h1 => absurd h1 (h _), fun h1 => absurd h1 (h _)⟩
        · have hj := (hR j).resolve_left h
          have he := hee j
          simp only [R', if_neg h] at he
          rw [hj, hj]; simp [he]
      exact Option.some.inj (hinj _ _ hiff)
  have upper : Comb.feasible m n K t → ∃ ask : Fin t → (Fin (m+n) → Set ℤ),
      (∀ j, ∀ i, ∃ z : ℤ, ask j i = {z}) ∧
        ∀ d d', (∀ j, acc d (ask j) ↔ acc d' (ask j)) → d = d' := by
    intro hf
    obtain ⟨R, hRs, hcov, hsep⟩ := Comb.upper_comb hm hf
    have h0 : ∀ j, ∃ z : Fin (m+n) → ℤ, ∀ d, Valid m n K d z ↔ ¬ ∃ e, d = some e ∧ e ∈ R j :=
      fun j => star_real (R j) (hRs j)
    choose z hz using h0
    refine ⟨fun j i => {z j i}, fun j i => ⟨z j i, rfl⟩, ?_⟩
    have hacc' : ∀ d j, acc d (fun i => {z j i}) ↔ ¬ ∃ e, d = some e ∧ e ∈ R j := by
      intro d j
      rw [hacc, ← hz j d]
      constructor
      · rintro ⟨z', hz', hv⟩
        have : z' = z j := funext fun i => hz' i
        rw [← this]; exact hv
      · intro hv; exact ⟨z j, fun i => rfl, hv⟩
    intro d d' H
    simp only [hacc'] at H
    cases d with
    | none =>
      cases d' with
      | none => rfl
      | some e' =>
        exfalso
        obtain ⟨j, hj⟩ := hcov e'
        have := (H j).mp (by simp)
        exact this ⟨e', rfl, hj⟩
    | some e =>
      cases d' with
      | none =>
        exfalso
        obtain ⟨j, hj⟩ := hcov e
        have := (H j).mpr (by simp)
        exact this ⟨e, rfl, hj⟩
      | some e' =>
        congr 1
        apply hsep e e'
        intro q
        have := H q
        simp only [Option.some.injEq, exists_eq_left'] at this
        tauto
  refine ⟨⟨fun ⟨ask, h⟩ => lower ask h, fun hf => ?_⟩, ⟨fun ⟨ask, _, h⟩ => lower ask h, upper⟩⟩
  obtain ⟨ask, _, h⟩ := upper hf
  exact ⟨ask, h⟩

end Comb

namespace Acc

theorem cap_iff (x : ℤ) (l : ℕ) :
    3 * x.natAbs ≤ 2 * l ↔ -((2*l/3 : ℕ) : ℤ) ≤ x ∧ x ≤ ((2*l/3 : ℕ) : ℤ) := by
  have := Int.natAbs_eq x
  constructor
  · intro h; omega
  · intro h; omega

theorem ok_valid {m n l : ℕ} (d : Option (Fin m × Fin n)) (z : Fin (m+n) → ℤ) :
    Ok m n l d z ↔ Valid m n (2*l/3) d z := by
  unfold Ok Base Valid V2 Cut
  constructor
  · rintro ⟨⟨hneg, hpos, htot, hcap⟩, hcut⟩
    exact ⟨hneg, hpos, htot, fun i => ((cap_iff _ l).mp (hcap _)).1,
      fun j => ((cap_iff _ l).mp (hcap _)).2, hcut⟩
  · rintro ⟨hneg, hpos, htot, hlo, hhi, hcut⟩
    refine ⟨⟨hneg, hpos, htot, fun k => ?_⟩, hcut⟩
    rw [cap_iff]
    by_cases hk : k.val < m
    · rw [castAdd_val k hk]
      exact ⟨hlo _, le_trans (hneg _) (by omega)⟩
    · rw [natAdd_val k (by omega)]
      exact ⟨le_trans (by omega) (hpos _), hhi _⟩

end Acc
end PEqualNP.Outside.L_lib_2422

theorem PEqualNP.Outside.L_lib_2422 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n b l : ℕ, 0 < m → m ≤ n → 0 < b → 2 ≤ l →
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
  let solve := fun (p : Family) (Q : Menu → Prop) (t : ℕ) =>
    ∃ ask : Fin t → Menu, (∀ j, Q (ask j)) ∧
      Function.Injective (fun (d : Option E) (j : Fin t) => decide (accepts p d (ask j)))
  let weight := fun (h r : ℕ) => ∑ u ∈ Finset.range h,
    (r - ∑ j ∈ Finset.range u, Nat.choose h (j+1))
  let fitsBits := fun (h r v : ℕ) =>
    r < 2^h ∧ (v = 0 ∨ 0 < h) ∧ weight h r + v ≤ K*h
  let feasible := fun (t : ℕ) => ∃ (row : E → Bool) (col : E → Bool)
      (a : Fin m → ℕ) (c : Fin n → ℕ),
    (∀ e, row e = true ∨ col e = true) ∧ (∑ i, a i) + (∑ j, c j) ≤ t ∧
    (∀ i : Fin m, fitsBits (a i)
      (Finset.univ.filter (fun j : Fin n => col (i,j) = false)).card
      (Finset.univ.filter (fun j : Fin n => row (i,j) = true ∧ col (i,j) = true)).card) ∧
    (∀ j : Fin n, fitsBits (c j)
      (Finset.univ.filter (fun i : Fin m => row (i,j) = false)).card
      (Finset.univ.filter (fun i : Fin m => row (i,j) = true ∧ col (i,j) = true)).card)
  ∀ (p : Family), good p → ∀ t, (solve p (fun _ => True) t ↔ feasible t) ∧
    (solve p singleton t ↔ feasible t)) := by
  intro m n b l hm hmn hb hl s pitch D mesh C legal rim step hx vy around F V fits J E Family good Menu accepts K singleton solve weight fitsBits feasible p hp t
  have hacc : ∀ d A, accepts p d A ↔ ∃ z : Fin (m+n) → ℤ, (∀ i, z i ∈ A i) ∧
      PEqualNP.Outside.L_lib_2422.Valid m n K d z := by
    intro d A
    obtain ⟨hr, hc, hxx⟩ := hp d
    have key : ∀ z : J → ℤ, fits (fun h => ∑ i : J, @ite ℤ (p d i = h) (Classical.propDecidable _) (z i) 0) ↔
        PEqualNP.Outside.L_lib_2422.Mesh.General.possible b l
          (PEqualNP.Outside.L_lib_2422.Acc.prof (p d) z) := by
      intro z
      dsimp only [fits, PEqualNP.Outside.L_lib_2422.Acc.prof,
        PEqualNP.Outside.L_lib_2422.Mesh.General.possible,
        PEqualNP.Outside.L_lib_2422.Mesh.legal, PEqualNP.Outside.L_lib_2422.Mesh.mesh,
        PEqualNP.Outside.L_lib_2422.Mesh.rim, PEqualNP.Outside.L_lib_2422.Mesh.circ,
        PEqualNP.Outside.L_lib_2422.Mesh.east, PEqualNP.Outside.L_lib_2422.Mesh.north,
        PEqualNP.Outside.L_lib_2422.Mesh.path, PEqualNP.Outside.L_lib_2422.Mesh.step,
        legal, mesh, rim, around, hx, vy, step, s, pitch, D]
      simp only [PEqualNP.Outside.L_lib_2422.Mesh.normalize_ite]
      exact Iff.rfl
    have hok : ∀ z : J → ℤ, PEqualNP.Outside.L_lib_2422.Mesh.General.possible b l
        (PEqualNP.Outside.L_lib_2422.Acc.prof (p d) z) ↔
          PEqualNP.Outside.L_lib_2422.Valid m n K d z := by
      intro z
      rw [PEqualNP.Outside.L_lib_2422.Acc.ok_iff hl hr hc hxx z,
        PEqualNP.Outside.L_lib_2422.Acc.ok_valid]
    constructor
    · rintro ⟨z, hz, hf⟩
      exact ⟨z, hz, (hok z).mp ((key z).mp hf)⟩
    · rintro ⟨z, hz, hv⟩
      exact ⟨z, hz, (key z).mpr ((hok z).mpr hv)⟩
  have hcore := PEqualNP.Outside.L_lib_2422.Comb.solve_iff (K := K) (t := t) hm (fun d A => accepts p d A) hacc
  have hfeas : PEqualNP.Outside.L_lib_2422.Comb.feasible m n K t ↔ feasible t := by
    dsimp only [PEqualNP.Outside.L_lib_2422.Comb.feasible, PEqualNP.Outside.L_lib_2422.Comb.fitsBits, PEqualNP.Outside.L_lib_2422.Comb.weight, feasible, fitsBits, weight, K]
    constructor
    · rintro ⟨row, col, a, c, h1, h2, h3, h4⟩
      exact ⟨row, col, a, c, h1, h2, fun i => by convert h3 i, fun j => by convert h4 j⟩
    · rintro ⟨row, col, a, c, h1, h2, h3, h4⟩
      exact ⟨row, col, a, c, h1, h2, fun i => by convert h3 i, fun j => by convert h4 j⟩
  refine ⟨?_, ?_⟩
  · rw [← hfeas, ← hcore.1]
    dsimp only [solve]
    constructor
    · rintro ⟨ask, _, hinj⟩
      exact ⟨ask, (PEqualNP.Outside.L_lib_2422.Comb.inj_decide_iff _).mp hinj⟩
    · rintro ⟨ask, h⟩
      exact ⟨ask, fun _ => trivial, (PEqualNP.Outside.L_lib_2422.Comb.inj_decide_iff _).mpr h⟩
  · rw [← hfeas, ← hcore.2]
    dsimp only [solve, singleton]
    constructor
    · rintro ⟨ask, hs, hinj⟩
      exact ⟨ask, hs, (PEqualNP.Outside.L_lib_2422.Comb.inj_decide_iff _).mp hinj⟩
    · rintro ⟨ask, hs, h⟩
      exact ⟨ask, hs, (PEqualNP.Outside.L_lib_2422.Comb.inj_decide_iff _).mpr h⟩
