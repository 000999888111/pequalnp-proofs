import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite

namespace PEqualNP.Outside.L_lib_2665_aux.Geometry.Geo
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

end PEqualNP.Outside.L_lib_2665_aux.Geometry.Geo

namespace PEqualNP.Outside.L_lib_2665_aux.Geometry.Geo.General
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

end PEqualNP.Outside.L_lib_2665_aux.Geometry.Geo.General

namespace PEqualNP.Outside.L_lib_2665_aux.Geometry.Geo.Several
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
  have bound (i : ℕ) (hi : i<n) : (if taking i then F i-F (i+1) else 0)  ≤  G i-G (i+1) := by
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
  have bound (i : ℕ) (hi : i<n) : (if taking i then F (i+1)-F i else 0)  ≤  G (i+1)-G i := by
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
      change t  ≤  i.val; omega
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
      _  ≤  0 := add_nonpos (sum_nonpos (fun i _ => cols i)) (sum_nonpos (fun j _ => rows j))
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

end PEqualNP.Outside.L_lib_2665_aux.Geometry.Geo.Several

namespace PEqualNP.Outside.L_lib_2665_aux.Geometry
open PEqualNP.Outside.L_lib_2665_aux.Geometry.Geo PEqualNP.Outside.L_lib_2665_aux.Geometry.Geo.General PEqualNP.Outside.L_lib_2665_aux.Geometry.Geo.Several in
theorem fits_char : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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

end PEqualNP.Outside.L_lib_2665_aux.Geometry

namespace PEqualNP.Outside.L_lib_2665_aux.Geometry
open Finset

def Bef {s : ℕ} (a h : Fin s × Fin s) : Prop := a.1 ≤ h.1 ∧ h.2 ≤ a.2

def FitsChar {s : ℕ} (l : ℕ) (fits : (Fin s × Fin s → ℤ) → Prop) : Prop :=
  ∀ w : Fin s × Fin s → ℤ,
    (∀ a h : Fin s × Fin s, w a ≠ 0 → w h ≠ 0 → a ≠ h → a.1 ≠ h.1 ∧ a.2 ≠ h.2) →
    (fits w ↔ (∑ h : Fin s × Fin s, w h) = 0 ∧ (∀ h : Fin s × Fin s, 3*(w h).natAbs ≤ 2*l) ∧
      ∀ I : Finset (Fin s × Fin s),
        (∀ h ∈ I, ∀ a : Fin s × Fin s, a.1 ≤ h.1 ∧ h.2 ≤ a.2 → a ∈ I) → (∑ h ∈ I, w h) ≤ 0)

theorem real_gen {ι : Type} [Fintype ι] {s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop}
    (hf : FitsChar l fits) (pos : ι → Fin s × Fin s) (val : ι → ℤ)
    (i1 : Function.Injective (fun t => (pos t).1)) (i2 : Function.Injective (fun t => (pos t).2))
    (w : Fin s × Fin s → ℤ)
    (hw0 : ∀ h, w h = ∑ t, @ite ℤ (pos t = h) (Classical.propDecidable _) (val t) 0) :
    fits w ↔ (∑ t, val t) = 0 ∧ (∀ t, 3 * (val t).natAbs ≤ 2*l) ∧
      ∀ T : Finset ι, (∀ t ∈ T, ∀ t', Bef (pos t') (pos t) → t' ∈ T) → ∑ t ∈ T, val t ≤ 0 := by
  classical
  have hw : ∀ h, w h = ∑ t, if pos t = h then val t else 0 := by
    intro h; rw [hw0]; apply Finset.sum_congr rfl; intro t _
    by_cases e : pos t = h <;> simp [e]
  have hinj : Function.Injective pos := fun t t' h => i1 (congrArg Prod.fst h)
  have hat : ∀ t, w (pos t) = val t := by
    intro t; rw [hw]; simp [hinj.eq_iff]
  have hout : ∀ h, (∀ t, pos t ≠ h) → w h = 0 := by
    intro h hh; rw [hw]; exact Finset.sum_eq_zero (fun t _ => if_neg (hh t))
  have hsep : ∀ x h, w x ≠ 0 → w h ≠ 0 → x ≠ h → x.1 ≠ h.1 ∧ x.2 ≠ h.2 := by
    intro x h hx hh hne
    obtain ⟨t, rfl⟩ : ∃ t, pos t = x := by
      by_contra hc; exact hx (hout x (fun t ht => hc ⟨t, ht⟩))
    obtain ⟨t', rfl⟩ : ∃ t, pos t = h := by
      by_contra hc; exact hh (hout h (fun t ht => hc ⟨t, ht⟩))
    have htt : t ≠ t' := fun e => hne (by rw [e])
    exact ⟨fun e => htt (i1 e), fun e => htt (i2 e)⟩
  have hsumI : ∀ I : Finset (Fin s × Fin s),
      ∑ h ∈ I, w h = ∑ t ∈ univ.filter (fun t => pos t ∈ I), val t := by
    intro I
    simp only [hw]
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.sum_ite_eq]
  have htot : ∑ h, w h = ∑ t, val t := by rw [hsumI univ]; simp
  rw [hf _ hsep, htot]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun t => by rw [← hat]; exact h2 _, fun T hT => ?_⟩
    have := h3 (univ.filter (fun x => ∃ t ∈ T, Bef x (pos t))) (by
      intro h hh x hx
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      obtain ⟨t, ht, hb⟩ := hh
      exact ⟨t, ht, ⟨le_trans hx.1 hb.1, le_trans hb.2 hx.2⟩⟩)
    rw [hsumI] at this
    have e : univ.filter (fun t => pos t ∈ univ.filter (fun x => ∃ t ∈ T, Bef x (pos t))) = T := by
      ext t; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨t', ht', hb⟩; exact hT t' ht' t hb
      · intro ht; exact ⟨t, ht, le_refl _, le_refl _⟩
    rw [e] at this; exact this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => ?_, fun I hI => ?_⟩
    · by_cases hc : ∃ t, pos t = h
      · obtain ⟨t, rfl⟩ := hc; rw [hat]; exact h2 t
      · rw [hout h (fun t ht => hc ⟨t, ht⟩)]; simp
    · rw [hsumI]; apply h3
      intro t ht t' hb
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact hI _ ht _ hb
end PEqualNP.Outside.L_lib_2665_aux.Geometry


namespace PEqualNP.Outside.L_lib_2665_aux.Geometry
open Finset

def Adm (l : ℕ) {n : ℕ} (c : Fin n) (u : Fin n → ℤ) : Prop :=
  (∑ j, u j = 0) ∧ (∀ j, 3 * (u j).natAbs ≤ 2*l) ∧
    ∀ r ≤ n, ∑ j : Fin n, (if (j.val + n - c.val) % n < r then u j else 0) ≤ 0

def Hs {n : ℕ} (u : Fin n → ℤ) (x : ℕ) : ℤ := ∑ j : Fin n, if j.val < x then u j else 0

def Adm2 (l : ℕ) {n : ℕ} (c : Fin n) (u : Fin n → ℤ) : Prop :=
  Hs u n = 0 ∧ (∀ j, 3 * (u j).natAbs ≤ 2*l) ∧ ∀ x ≤ n, Hs u x ≤ Hs u c.val

theorem kk_eq {n c j : ℕ} (hc : c < n) (hj : j < n) :
    (j + n - c) % n = if c ≤ j then j - c else j + n - c := by
  split_ifs with h
  · have : j + n - c = (j - c) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem Hs_zero {n : ℕ} (u : Fin n → ℤ) : Hs u 0 = 0 := by
  unfold Hs; apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]

theorem Hs_full {n : ℕ} (u : Fin n → ℤ) : Hs u n = ∑ j, u j := by
  unfold Hs; apply Finset.sum_congr rfl; intro j _; rw [if_pos j.isLt]

theorem Hs_succ {n : ℕ} (u : Fin n → ℤ) (i : ℕ) (h : i < n) :
    Hs u (i+1) = Hs u i + u ⟨i, h⟩ := by
  unfold Hs
  have e : u ⟨i, h⟩ = ∑ j : Fin n, if j = ⟨i,h⟩ then u j else 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases hj : j = ⟨i, h⟩
  · subst hj; simp
  · have : j.val ≠ i := fun e => hj (Fin.ext e)
    rw [if_neg hj]
    by_cases h2 : j.val < i
    · rw [if_pos h2, if_pos (by omega)]; simp
    · rw [if_neg h2, if_neg (by omega)]; simp

theorem pre_eq {n : ℕ} (u : Fin n → ℤ) (c : Fin n) (r : ℕ) (hr : r ≤ n) :
    ∑ j : Fin n, (if (j.val + n - c.val) % n < r then u j else 0) =
      if c.val + r ≤ n then Hs u (c.val + r) - Hs u c.val
      else Hs u n - Hs u c.val + Hs u (c.val + r - n) := by
  have hc := c.isLt
  split_ifs with h
  · unfold Hs; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hj := j.isLt
    rw [kk_eq hc hj]
    split_ifs <;> first | (exfalso; omega) | simp
  · unfold Hs; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hj := j.isLt
    rw [kk_eq hc hj]
    split_ifs <;> first | (exfalso; omega) | simp

theorem adm_iff {l n : ℕ} (c : Fin n) (u : Fin n → ℤ) : Adm l c u ↔ Adm2 l c u := by
  have hc := c.isLt
  unfold Adm Adm2
  rw [← Hs_full]
  constructor
  · rintro ⟨h0, hcap, hp⟩
    refine ⟨h0, hcap, fun x hx => ?_⟩
    by_cases hxc : c.val ≤ x
    · have := hp (x - c.val) (by omega)
      rw [pre_eq u c _ (by omega), if_pos (by omega)] at this
      have e : c.val + (x - c.val) = x := by omega
      rw [e] at this; linarith
    · by_cases hx0 : x = 0
      · subst hx0
        have := hp (n - c.val) (by omega)
        rw [pre_eq u c _ (by omega), if_pos (by omega)] at this
        have e : c.val + (n - c.val) = n := by omega
        rw [e, h0] at this; rw [Hs_zero]; linarith
      · have := hp (x + n - c.val) (by omega)
        rw [pre_eq u c _ (by omega), if_neg (by omega)] at this
        have e : c.val + (x + n - c.val) - n = x := by omega
        rw [e, h0] at this; linarith
  · rintro ⟨h0, hcap, hp⟩
    refine ⟨h0, hcap, fun r hr => ?_⟩
    rw [pre_eq u c r hr]
    split_ifs with h
    · have := hp (c.val + r) h; linarith
    · have := hp (c.val + r - n) (by omega); rw [h0]; linarith

theorem adm_zero {l n : ℕ} (c : Fin n) : Adm2 l c (fun _ => 0) :=
  ⟨by unfold Hs; simp, fun j => by simp, fun x _ => by unfold Hs; simp⟩

end PEqualNP.Outside.L_lib_2665_aux.Geometry


namespace PEqualNP.Outside.L_lib_2665_aux.Geometry
open Finset

theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem off_props {m : ℕ} (n : Fin m → ℕ) (S : Fin m → Finset (Fin m))
    (hS : ∀ a t, t ∈ S a ↔ t < a) :
    (∀ a a', a < a' → (∑ i ∈ S a, n i) + n a ≤ ∑ i ∈ S a', n i) ∧
      ∀ a, (∑ i ∈ S a, n i) + n a ≤ ∑ i, n i := by
  classical
  have hins : ∀ a, (∑ i ∈ S a, n i) + n a = ∑ i ∈ insert a (S a), n i := by
    intro a; rw [Finset.sum_insert (by rw [hS]; exact lt_irrefl a), add_comm]
  refine ⟨fun a a' h => ?_, fun a => ?_⟩
  · rw [hins]; apply Finset.sum_le_sum_of_subset
    intro t ht
    rw [Finset.mem_insert, hS] at ht; rw [hS]
    rcases ht with rfl | ht
    · exact h
    · exact lt_trans ht h
  · rw [hins]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem sum_pos' {m : ℕ} (hm : 0 < m) (n : Fin m → ℕ) (hn : ∀ a, 2 ≤ n a) :
    0 < ∑ a, n a :=
  lt_of_lt_of_le (by have := hn ⟨0, hm⟩; omega)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (⟨0, hm⟩ : Fin m)))

theorem answers_gen {m l s : ℕ} (n : Fin m → ℕ) (hn : ∀ a, 2 ≤ n a)
    (fits : (Fin s × Fin s → ℤ) → Prop) (hf : FitsChar l fits)
    (off : Fin m → ℕ) (hoff : ∀ a a', a < a' → off a + n a ≤ off a')
    (hs : ∀ a, off a + n a ≤ s)
    (c : (a : Fin m) → Fin (n a)) (w : (a : Fin m) → Fin (n a) → ℤ) :
    ∃ pos : (Σ a : Fin m, Fin (n a)) → Fin s × Fin s,
      (∀ a j, (pos ⟨a, j⟩).1.val = off a + (j.val + n a - (c a).val) % n a) ∧
      (∀ a j, (pos ⟨a, j⟩).2.val = off a + (n a - 1 - (j.val + n a - (c a).val) % n a)) ∧
      ∀ Wf : Fin s × Fin s → ℤ,
        (∀ h, Wf h = ∑ t, @ite ℤ (pos t = h) (Classical.propDecidable _) (w t.1 t.2) 0) →
        (fits Wf ↔ ∀ a, Adm2 l (c a) (w a)) := by
  have hpos : ∀ a, 0 < n a := fun a => by have := hn a; omega
  obtain ⟨kk, hkk⟩ : ∃ kk : (Σ a : Fin m, Fin (n a)) → ℕ,
      ∀ t, kk t = (t.2.val + n t.1 - (c t.1).val) % n t.1 := ⟨_, fun _ => rfl⟩
  have hk : ∀ t, kk t < n t.1 := fun t => by rw [hkk]; exact Nat.mod_lt _ (hpos _)
  obtain ⟨pos, hp1, hp2⟩ : ∃ pos : (Σ a : Fin m, Fin (n a)) → Fin s × Fin s,
      (∀ t, (pos t).1.val = off t.1 + kk t) ∧
      (∀ t, (pos t).2.val = off t.1 + (n t.1 - 1 - kk t)) :=
    ⟨fun t => (⟨off t.1 + kk t, by have := hk t; have := hs t.1; omega⟩,
      ⟨off t.1 + (n t.1 - 1 - kk t), by have := hk t; have := hs t.1; omega⟩),
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨pos, fun a j => by rw [hp1, hkk], fun a j => by rw [hp2, hkk], ?_⟩
  have kinj : ∀ a (j j' : Fin (n a)), kk ⟨a, j⟩ = kk ⟨a, j'⟩ → j = j' := by
    intro a j j' h
    rw [hkk, hkk] at h
    dsimp only at h
    rw [kk_eq (c a).isLt j.isLt, kk_eq (c a).isLt j'.isLt] at h
    apply Fin.ext
    have := (c a).isLt; have := j.isLt; have := j'.isLt
    split_ifs at h <;> omega
  have sig : ∀ t t' : (Σ a : Fin m, Fin (n a)), t.1 = t'.1 → kk t = kk t' → t = t' := by
    rintro ⟨a, j⟩ ⟨a', j'⟩ h1 h2
    dsimp only at h1
    subst h1
    rw [kinj a j j' h2]
  have i1 : Function.Injective (fun t => (pos t).1) := by
    intro t t' h
    have hv : (pos t).1.val = (pos t').1.val := congrArg Fin.val h
    rw [hp1, hp1] at hv
    have h1 := hk t
    have h2 := hk t'
    rcases lt_trichotomy t.1 t'.1 with hlt | heq | hgt
    · have := hoff _ _ hlt; omega
    · apply sig t t' heq; rw [heq] at hv; omega
    · have := hoff _ _ hgt; omega
  have i2 : Function.Injective (fun t => (pos t).2) := by
    intro t t' h
    have hv : (pos t).2.val = (pos t').2.val := congrArg Fin.val h
    rw [hp2, hp2] at hv
    have h1 := hk t
    have h2 := hk t'
    rcases lt_trichotomy t.1 t'.1 with hlt | heq | hgt
    · have := hoff _ _ hlt; omega
    · apply sig t t' heq; rw [heq] at hv h1; omega
    · have := hoff _ _ hgt; omega
  have bef : ∀ t t', Bef (pos t') (pos t) ↔ t'.1 = t.1 ∧ kk t' ≤ kk t := by
    intro t t'
    unfold Bef
    rw [Fin.le_def, Fin.le_def, hp1, hp1, hp2, hp2]
    have h1 := hk t
    have h2 := hk t'
    constructor
    · rintro ⟨ha, hb⟩
      rcases lt_trichotomy t'.1 t.1 with hlt | heq | hgt
      · have := hoff _ _ hlt; omega
      · refine ⟨heq, ?_⟩; rw [heq] at ha; omega
      · have := hoff _ _ hgt; omega
    · rintro ⟨heq, hle⟩
      rw [heq]; rw [heq] at h2
      constructor <;> omega
  intro Wf hw0
  have R : fits Wf ↔ (∑ t : (Σ a : Fin m, Fin (n a)), w t.1 t.2) = 0 ∧
      (∀ t : (Σ a : Fin m, Fin (n a)), 3 * (w t.1 t.2).natAbs ≤ 2*l) ∧
      ∀ T : Finset (Σ a : Fin m, Fin (n a)),
        (∀ t ∈ T, ∀ t', Bef (pos t') (pos t) → t' ∈ T) → ∑ t ∈ T, w t.1 t.2 ≤ 0 :=
    real_gen hf pos (fun t => w t.1 t.2) i1 i2 Wf hw0
  rw [R]
  refine Iff.trans ?_ (forall_congr' (fun a => adm_iff (l := l) (c a) (w a)))
  constructor
  · rintro ⟨h1, h2, h3⟩
    have pre : ∀ a, ∀ r ≤ n a, ∑ j : Fin (n a),
        (if (j.val + n a - (c a).val) % n a < r then w a j else 0) ≤ 0 := by
      intro a r _
      have := h3 ((univ.filter (fun j : Fin (n a) => kk ⟨a, j⟩ < r)).map
        (Function.Embedding.sigmaMk a)) (by
          intro t ht t' hb
          rw [Finset.mem_map] at ht ⊢
          obtain ⟨j, hj, rfl⟩ := ht
          rw [Finset.mem_filter] at hj
          rw [bef] at hb
          simp only [Function.Embedding.sigmaMk_apply] at hb
          obtain ⟨a', j'⟩ := t'
          obtain ⟨hb1, hb2⟩ := hb
          dsimp only at hb1
          subst hb1
          exact ⟨j', Finset.mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt hb2 hj.2⟩, rfl⟩)
      rw [Finset.sum_map, Finset.sum_filter] at this
      simp only [hkk, Function.Embedding.sigmaMk_apply] at this
      exact this
    have tot : ∀ a, ∑ j, w a j ≤ 0 := by
      intro a
      have := pre a (n a) le_rfl
      have e : ∑ j : Fin (n a), (if (j.val + n a - (c a).val) % n a < n a then w a j else 0)
          = ∑ j, w a j :=
        Finset.sum_congr rfl (fun j _ => if_pos (Nat.mod_lt _ (hpos a)))
      rw [e] at this; exact this
    rw [Fintype.sum_sigma] at h1
    have bal : ∀ a, ∑ j, w a j = 0 := by
      intro a
      exact (Finset.sum_eq_zero_iff_of_nonpos (fun a _ => tot a)).1 h1 a (mem_univ a)
    intro a
    exact ⟨bal a, fun j => h2 ⟨a, j⟩, pre a⟩
  · intro h
    refine ⟨?_, fun t => (h t.1).2.1 t.2, fun T hT => ?_⟩
    · rw [Fintype.sum_sigma]; exact Finset.sum_eq_zero (fun a _ => (h a).1)
    · classical
      have e : ∑ t ∈ T, w t.1 t.2 = ∑ t, if t ∈ T then w t.1 t.2 else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext t; simp) (fun _ _ => rfl)
      rw [e, Fintype.sum_sigma]
      apply Finset.sum_nonpos; intro a _
      dsimp only
      obtain ⟨hbal, hcap, hpre⟩ := h a
      by_cases hemp : ∃ j : Fin (n a), (⟨a, j⟩ : Σ a : Fin m, Fin (n a)) ∈ T
      · obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image
          (univ.filter (fun j : Fin (n a) => (⟨a, j⟩ : Σ a : Fin m, Fin (n a)) ∈ T))
          (fun j => kk ⟨a, j⟩)
          (by obtain ⟨j, hj⟩ := hemp; exact ⟨j, Finset.mem_filter.2 ⟨mem_univ _, hj⟩⟩)
        have := hpre (kk ⟨a, j0⟩ + 1) (hk ⟨a, j0⟩)
        refine le_of_eq_of_le (Finset.sum_congr rfl (fun j _ => ?_)) this
        have hkj : kk ⟨a, j⟩ = (j.val + n a - (c a).val) % n a := hkk ⟨a, j⟩
        rw [← hkj]
        by_cases hjT : (⟨a, j⟩ : Σ a : Fin m, Fin (n a)) ∈ T
        · rw [if_pos hjT, if_pos]
          have := hmax j (Finset.mem_filter.2 ⟨mem_univ _, hjT⟩)
          omega
        · rw [if_neg hjT, if_neg]
          intro hlt; apply hjT
          exact hT ⟨a, j0⟩ (Finset.mem_filter.1 hj0).2 ⟨a, j⟩ ((bef _ _).2 ⟨rfl, by omega⟩)
      · apply le_of_eq; apply Finset.sum_eq_zero; intro j _
        rw [if_neg]; intro hj; exact hemp ⟨j, hj⟩

theorem answers_iff : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (m l s : ℕ) (n : Fin m → ℕ), (∀ a, 2 ≤ n a) →
  ∀ (fits : (Fin s × Fin s → ℤ) → Prop), FitsChar l fits →
  ∀ (offset : Fin m → ℕ), (∀ a a', a < a' → offset a + n a ≤ offset a') →
  (∀ a, offset a + n a ≤ s) →
  ∀ (c : (a : Fin m) → Fin (n a)) (w : (a : Fin m) → Fin (n a) → ℤ),
  (fits (fun h =>
    ∑ a : Fin m, ∑ j : Fin (n a),
      let k := (j.val + n a - (c a).val) % n a
      if h.1.val = offset a + k ∧ h.2.val = offset a + (n a - 1 - k) then w a j else 0) ↔
    ∀ a, Adm2 l (c a) (w a))) := by
  intro m l s n hn fits hf off hoff hs c w
  obtain ⟨pos, e1, e2, gen⟩ := answers_gen n hn fits hf off hoff hs c w
  apply gen
  intro h
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro j _
  have g1 := e1 a j
  have g2 := e2 a j
  dsimp only
  by_cases e : pos ⟨a, j⟩ = h
  · rw [if_pos e, if_pos ⟨by rw [← e, g1], by rw [← e, g2]⟩]
  · rw [if_neg e, if_neg]
    rintro ⟨q1, q2⟩
    exact e (Prod.ext (Fin.ext (by rw [g1, q1])) (Fin.ext (by rw [g2, q2])))

end PEqualNP.Outside.L_lib_2665_aux.Geometry


namespace PEqualNP.Outside.L_lib_2665_aux.Circular

open Finset PEqualNP.Outside.L_lib_2665_aux.Geometry

def arc {n : ℕ} (negative positive c : Fin n) : Prop :=
  negative ≠ positive ∧
    if positive.val < negative.val then
      positive.val < c.val ∧ c.val ≤ negative.val
    else c.val ≤ negative.val ∨ positive.val < c.val

def pulse {n : ℕ} (negative positive j : Fin n) : ℤ :=
  if j.val = negative.val then -1 else if j.val = positive.val then 1 else 0

theorem indic_height {n : ℕ} (w : Fin n) (x : ℕ) :
    Hs (fun j => if j = w then (1 : ℤ) else 0) x = if w.val < x then 1 else 0 := by
  unfold Hs
  rw [Finset.sum_eq_single w]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

theorem pulse_height {n : ℕ} {negative positive : Fin n} (distinct : negative ≠ positive)
    (x : ℕ) :
    Hs (pulse negative positive) x =
      (if positive.val < x then (1 : ℤ) else 0) - (if negative.val < x then 1 else 0) := by
  rw [← indic_height positive x, ← indic_height negative x]
  unfold Hs
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hx : j = negative
  · subst j
    by_cases cut : negative.val < x <;> simp [pulse, distinct, cut]
  · by_cases hy : j = positive
    · subst j
      have hv : positive.val ≠ negative.val := fun e => distinct ((Fin.ext e).symm)
      simp [pulse, hv, distinct.symm]
    · have hxv : j.val ≠ negative.val := fun e => hx (Fin.ext e)
      have hyv : j.val ≠ positive.val := fun e => hy (Fin.ext e)
      simp [pulse, hx, hy, hxv, hyv]

theorem pulse_unit {n : ℕ} (negative positive j : Fin n) : (pulse negative positive j).natAbs ≤ 1 := by
  unfold pulse
  split_ifs <;> decide

theorem pulse_arc {n l : ℕ} (hl : 2 ≤ l) (negative positive c : Fin n) :
    (negative ≠ positive ∧ Adm2 l c (pulse negative positive)) ↔ arc negative positive c := by
  unfold arc
  constructor
  · rintro ⟨h, _, _, max⟩
    refine ⟨h,?_⟩
    by_cases hp : positive.val < negative.val
    · rw [if_pos hp]
      have bound := max negative.val negative.isLt.le
      rw [pulse_height h, pulse_height h, if_pos hp, if_neg (by omega)] at bound
      split_ifs at bound <;> omega
    · rw [if_neg hp]
      have bound := max 0 (Nat.zero_le n)
      rw [Hs_zero, pulse_height h] at bound
      split_ifs at bound <;> omega
  · rintro ⟨h, inlet⟩
    refine ⟨h, ?_, ?_, ?_⟩
    · rw [pulse_height h, if_pos positive.isLt, if_pos negative.isLt]
      decide
    · intro j
      have := pulse_unit negative positive j
      omega
    · intro x _
      rw [pulse_height h, pulse_height h]
      split_ifs at inlet with lt <;> split_ifs <;> omega

theorem arc_of_hit {I : Type} [DecidableEq I] {n : I → ℕ} {l : ℕ} (hl : 2 ≤ l)
    (c : (i : I) → Fin (n i)) (e : Σ i : I, Fin (n i) × Fin (n i)) :
    (e.2.1 ≠ e.2.2 ∧ ∀ i, Adm2 l (c i) (fun j : Fin (n i) =>
      if i = e.1 ∧ j.val = e.2.1.val then -1 else if i = e.1 ∧ j.val = e.2.2.val then 1 else 0)) ↔
      arc e.2.1 e.2.2 (c e.1) := by
  rw [← pulse_arc hl]
  constructor
  · rintro ⟨ne, all⟩
    refine ⟨ne, ?_⟩
    have same : (fun j : Fin (n e.1) =>
        if e.1 = e.1 ∧ j.val = e.2.1.val then -1 else if e.1 = e.1 ∧ j.val = e.2.2.val then 1 else 0) =
        pulse e.2.1 e.2.2 := by
      funext j
      unfold pulse
      split_ifs <;> simp_all
    rw [← same]
    exact all e.1
  · rintro ⟨ne, main⟩
    refine ⟨ne, fun i => ?_⟩
    rcases e with ⟨a,p,q⟩
    by_cases e : i = a
    · subst i
      have same : (fun j : Fin (n a) =>
          if a = a ∧ j.val = p.val then -1 else if a = a ∧ j.val = q.val then 1 else 0) =
          pulse p q := by
        funext j
        unfold pulse
        split_ifs <;> simp_all
      exact same.symm ▸ main
    · simpa only [e, false_and, if_false] using (adm_zero (l := l) (c i))

end PEqualNP.Outside.L_lib_2665_aux.Circular

namespace PEqualNP.Outside.L_lib_2665_aux.Circular

open Finset

abbrev Pair (n : ℕ) := Fin n × Fin n

noncomputable def reply {n k : ℕ} (p : Fin k → Pair n) (c : Fin n) (j : Fin k) : Bool :=
  @decide (arc (p j).1 (p j).2 c) (Classical.propDecidable _)

def gain (k : ℕ) := max 1 (2*k)

theorem gain_pos (k : ℕ) : 0 < gain k := by unfold gain; omega

theorem arc_agree {n : ℕ} (p : Pair n) (x y : Fin n)
    (a : (p.1.val < x.val ↔ p.1.val < y.val))
    (b : (p.2.val < x.val ↔ p.2.val < y.val)) :
    arc p.1 p.2 x ↔ arc p.1 p.2 y := by
  unfold arc
  have an : x.val ≤ p.1.val ↔ y.val ≤ p.1.val := by omega
  simp only [a, b, an]

theorem reply_card {n k : ℕ} (P : Fin k → Pair n) (S : Finset (Fin n)) :
    (S.image (reply P)).card ≤ gain k := by
  classical
  by_cases hk : k = 0
  · subst k
    let w : Fin 0 → Bool := fun i => Fin.elim0 i
    have incl : S.image (reply P) ⊆ {w} := by
      intro z hz
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hz
      have eq : reply P v = w := funext (fun i => Fin.elim0 i)
      simp [eq]
    simpa [gain] using Finset.card_le_card incl
  let endpoints : Finset (Fin n) := (univ.image fun j => (P j).1) ∪ (univ.image fun j => (P j).2)
  have e1 (j : Fin k) : (P j).1 ∈ endpoints :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have e2 (j : Fin k) : (P j).2 ∈ endpoints :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have ne : endpoints.Nonempty := ⟨_,e1 ⟨0,Nat.pos_of_ne_zero hk⟩⟩
  have covered (x : Fin n) : ∃ y ∈ endpoints, reply P x = reply P y := by
    let later := endpoints.filter (fun y => x ≤ y)
    by_cases tail : later.Nonempty
    · let y := later.min' tail
      have ym : y ∈ later := Finset.min'_mem _ _
      have xy : x ≤ y := (Finset.mem_filter.mp ym).2
      have noCross (e : Fin n) (he : e ∈ endpoints) : e.val < x.val ↔ e.val < y.val := by
        constructor
        · exact fun h => h.trans_le xy
        · intro h
          by_contra h'
          have hm : e ∈ later := Finset.mem_filter.mpr ⟨he, by exact Nat.le_of_not_gt h'⟩
          have hmin : y ≤ e := Finset.min'_le _ _ hm
          exact not_lt_of_ge hmin h
      refine ⟨y, (Finset.mem_filter.mp ym).1, funext (fun j => ?_)⟩
      unfold reply
      exact decide_eq_decide.mpr (arc_agree (P j) x y (noCross _ (e1 j)) (noCross _ (e2 j)))
    · let y := endpoints.min' ne
      have below (e : Fin n) (he : e ∈ endpoints) : e.val < x.val := by
        by_contra h
        exact tail ⟨e,Finset.mem_filter.mpr ⟨he,Nat.le_of_not_gt h⟩⟩
      have above (e : Fin n) (he : e ∈ endpoints) : y.val ≤ e.val :=
        Finset.min'_le _ _ he
      refine ⟨y,Finset.min'_mem _ _, funext (fun j => ?_)⟩
      have a := below _ (e1 j)
      have b := below _ (e2 j)
      have c := above _ (e1 j)
      have d := above _ (e2 j)
      unfold reply arc
      apply decide_eq_decide.mpr
      split_ifs <;> omega
  have incl : S.image (reply P) ⊆ endpoints.image (reply P) := by
    intro q hq
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨y,hy,eq⟩ := covered x
    exact Finset.mem_image.mpr ⟨y,hy,eq.symm⟩
  have cnt₁ : (univ.image (fun j => (P j).1)).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have cnt₂ : (univ.image (fun j => (P j).2)).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have cnt : endpoints.card ≤ 2*k := by
    unfold endpoints
    exact Finset.card_union_le _ _ |>.trans (by omega)
  exact (Finset.card_le_card incl).trans (Finset.card_image_le.trans (cnt.trans (le_max_right _ _)))

theorem largest_class {A V : Type} [DecidableEq V] (f : A → V) (S : Finset A)
    (ne : S.Nonempty) {g : ℕ} (num : (S.image f).card ≤ g) :
    ∃ G : Finset A, G.Nonempty ∧ G ⊆ S ∧
      (∀ x ∈ G, ∀ y ∈ G, f x = f y) ∧ S.card ≤ G.card * g := by
  classical
  let fiber := fun y => S.filter (fun x => f x = y)
  obtain ⟨v, hv, max⟩ := Finset.exists_max_image (S.image f) (fun y => (fiber y).card)
    (ne.image f)
  obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp hv
  refine ⟨fiber v,⟨a,Finset.mem_filter.mpr ⟨ha,hfa⟩⟩,
    Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx y hy
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  · calc
      S.card = ∑ w ∈ S.image f, (fiber w).card := Finset.card_eq_sum_card_image f S
      _ ≤ ∑ _w ∈ S.image f, (fiber v).card := Finset.sum_le_sum fun _ hw => max _ hw
      _ ≤ (fiber v).card * g := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ num

theorem ceil_le {s f k : ℕ} (pos : 0 < f) :
    (s+f-1)/f ≤ k ↔ s ≤ k*f := by
  rw [Nat.div_le_iff_le_mul pos]
  omega

end PEqualNP.Outside.L_lib_2665_aux.Circular

namespace PEqualNP.Outside.L_lib_2665_aux.Circular

open Finset

abbrev Cut {m : ℕ} (n : Fin m → ℕ) := (i : Fin m) → Fin (n i)
abbrev Box {m : ℕ} (n : Fin m → ℕ) := (i : Fin m) → Finset (Fin (n i))
abbrev Probe {m : ℕ} (n : Fin m → ℕ) := (i : Fin m) × Pair (n i)
abbrev Track {r : ℕ} (Q : Fin r → ℕ) := (t : Fin r) → Fin (Q t) → Bool
abbrev History := List (List Bool)
abbrev Ask {m r : ℕ} (n : Fin m → ℕ) (Q : Fin r → ℕ) :=
  History → (t : Fin r) → Fin (Q t) → Probe n

def priorRows {r : ℕ} {Q : Fin r → ℕ} (x : Track Q) (k : ℕ) : History :=
  (List.ofFn (fun j : Fin r => List.ofFn (x j))).take k

theorem priorRows_succ {r : ℕ} {Q : Fin r → ℕ} (x : Track Q) (t : Fin r) :
    priorRows x (t.val+1) = priorRows x t.val ++ [List.ofFn (x t)] := by
  unfold priorRows
  rw [List.take_succ_eq_append_getElem (by simpa using t.isLt), List.getElem_ofFn]

def rounds (r k : ℕ) : Finset (Fin r) := Finset.univ.filter (fun t => t.val < k)
theorem rounds_succ {r : ℕ} (t : Fin r) :
    rounds r (t.val+1) = insert t (rounds r t.val) := by
  ext i
  simp only [rounds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  have eq : i=t ↔ i.val=t.val := ⟨fun e => congrArg Fin.val e,Fin.ext⟩
  rw [eq]
  omega

theorem rounds_zero (r : ℕ) : rounds r 0 = ∅ := by simp [rounds]
theorem rounds_all (r : ℕ) : rounds r r = Finset.univ := by simp [rounds]

noncomputable def allCuts {m : ℕ} {n : Fin m → ℕ} (B : Box n) : Finset (Cut n) := by
  classical
  exact univ.filter (fun c => ∀ i, c i ∈ B i)

theorem mem_allCuts {m : ℕ} {n : Fin m → ℕ} (B : Box n) (c : Cut n) :
    c ∈ allCuts B ↔ ∀ i, c i ∈ B i := by
  classical
  simp [allCuts]

theorem allCuts_card {m : ℕ} {n : Fin m → ℕ} (B : Box n) :
    (allCuts B).card = ∏ i, (B i).card := by
  classical
  let e : ↥(allCuts B) ≃ ((i : Fin m) → ↥(B i)) :=
    ⟨fun c i => ⟨c.1 i,(mem_allCuts B c.1).mp c.2 i⟩,
      fun f => ⟨fun i => (f i).1, (mem_allCuts B _).mpr (fun i => (f i).2)⟩,
      fun c => Subtype.ext rfl, fun f => funext (fun i => Subtype.ext rfl)⟩
  simpa [Fintype.card_pi] using Fintype.card_congr e

def trueReply {m : ℕ} {n : Fin m → ℕ} (e : Probe n) (c : Cut n) : Prop :=
  arc e.2.1 e.2.2 (c e.1)

def checked {m r : ℕ} {n : Fin m → ℕ} {Q : Fin r → ℕ}
    (ask : Ask n Q) (bits : Cut n → Track Q) : Prop :=
  ∀ c t j, bits c t j = true ↔ trueReply (ask (priorRows (bits c) t.val) t j) c

noncomputable def traceFiber {m r : ℕ} {n : Fin m → ℕ} {Q : Fin r → ℕ}
    (B : Box n) (bits : Cut n → Track Q) (x : Track Q) : Finset (Cut n) := by
  classical
  exact univ.filter (fun c => (∀ i, c i ∈ B i) ∧ bits c = x)

theorem mem_traceFiber {m r : ℕ} {n : Fin m → ℕ} {Q : Fin r → ℕ}
    (B : Box n) (bits : Cut n → Track Q) (x : Track Q) (c : Cut n) :
    c ∈ traceFiber B bits x ↔ (∀ i, c i ∈ B i) ∧ bits c = x := by
  classical
  simp [traceFiber]

def fiberBound {m r : ℕ} {n : Fin m → ℕ} {Q : Fin r → ℕ}
    (B : Box n) (bits : Cut n → Track Q) (K : ℕ) : Prop :=
  ∀ x : Track Q, (traceFiber B bits x).card ≤ K

def attainable {m r : ℕ} {n : Fin m → ℕ} (B : Box n) (Q : Fin r → ℕ) (K : ℕ) : Prop :=
  ∃ a : Fin r → Fin m → ℕ, (∀ t, (∑ i, a t i) ≤ Q t) ∧
    (∏ i : Fin m, let f := ∏ t : Fin r, gain (a t i)
      ((B i).card + f - 1) / f) ≤ K

noncomputable def slots {m k : ℕ} {n : Fin m → ℕ} (P : Fin k → Probe n)
    (i : Fin m) : Finset (Fin k) := univ.filter (fun j => (P j).1 = i)

theorem slots_sum {m k : ℕ} {n : Fin m → ℕ} (P : Fin k → Probe n) :
    (∑ i, (slots P i).card) = k := by
  classical
  simpa only [slots,Finset.mem_univ,true_and,Finset.filter_true,Finset.card_univ,Fintype.card_fin]
    using Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (Fin k)) (univ : Finset (Fin m))
      (fun j => (P j).1)

theorem same_binary {u v : Bool} (hyp : u=true ↔ v=true) : u = v := by
  cases u <;> cases v <;> simp_all

theorem retain {m k : ℕ} {n : Fin m → ℕ} (P : Fin k → Probe n)
    (B : Box n) (ne : ∀ i, (B i).Nonempty) :
    ∃ G : Box n, (∀ i, (G i).Nonempty) ∧ (∀ i, G i ⊆ B i) ∧
      (∀ c ∈ allCuts G, ∀ c' ∈ allCuts G, ∀ j, trueReply (P j) c ↔ trueReply (P j) c') ∧
      ∀ i, (B i).card ≤ (G i).card * gain (slots P i).card := by
  classical
  let idx (i : Fin m) : Fin (slots P i).card ≃ ↥(slots P i) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have sel (i : Fin m) (j : Fin (slots P i).card) : (P (idx i j).val).1 = i :=
    (Finset.mem_filter.mp (idx i j).2).2
  let block (i : Fin m) (j : Fin (slots P i).card) : Pair (n i) :=
    (sel i j) ▸ (P (idx i j).val).2
  have branch (i : Fin m) := largest_class (reply (block i)) (B i) (ne i)
    (reply_card (block i) (B i))
  choose G hne sub uniform floor using branch
  refine ⟨G,hne,sub,?_,floor⟩
  intro c hc c' hc' j
  let i := (P j).1
  have hj : j ∈ slots P i := Finset.mem_filter.mpr ⟨mem_univ _,rfl⟩
  let q := (idx i).symm ⟨j,hj⟩
  have eq : idx i q = ⟨j,hj⟩ := (idx i).apply_symm_apply _
  have common := congrFun (uniform i (c i) ((mem_allCuts G c).mp hc i)
    (c' i) ((mem_allCuts G c').mp hc' i)) q
  have bv : block i q = (P j).2 := by
    have aux (v : Fin k) (h : (P v).1 = (P j).1) (hv : v = j) :
        (h ▸ (P v).2 : Pair (n (P j).1)) = (P j).2 := by
      subst v
      rfl
    exact aux _ (sel i q) (congrArg Subtype.val eq)
  change @decide (arc (block i q).1 (block i q).2 (c i)) _ =
    @decide (arc (block i q).1 (block i q).2 (c' i)) _ at common
  rw [bv] at common
  exact decide_eq_decide.mp common

theorem solve_lower {m r : ℕ} {n : Fin m → ℕ} {Q : Fin r → ℕ} {B : Box n}
    (hB : ∀ i, (B i).Nonempty) (K : ℕ) {ask : Ask n Q} {bits : Cut n → Track Q}
    (law : checked ask bits) (bound : fiberBound B bits K) :
    attainable B Q K := by
  classical
  let invariant (k : ℕ) (G : Box n) (a : Fin r → Fin m → ℕ) (ref : Cut n) : Prop :=
    (∀ i, (G i).Nonempty) ∧ (∀ i, G i ⊆ B i) ∧
    (∀ c ∈ allCuts G, priorRows (bits c) k = priorRows (bits ref) k) ∧
    (∀ t : Fin r, t.val < k → (∑ i, a t i) ≤ Q t) ∧
    ∀ i, (B i).card ≤ (G i).card * ∏ t ∈ rounds r k, gain (a t i)
  have step : ∀ k ≤ r, ∃ G a ref, invariant k G a ref := by
    intro k
    induction k with
    | zero =>
      intro _
      choose ref href using hB
      refine ⟨B,fun _ _ => 0,ref,(fun i => ⟨ref i,href i⟩),fun _ => Finset.Subset.refl _,?_,?_,?_⟩
      · intro c _
        simp [priorRows]
      · intro t ht
        omega
      · intro i
        simp [rounds_zero]
    | succ k ih =>
      intro hk
      let t : Fin r := ⟨k,by omega⟩
      obtain ⟨G,a,ref,ne,sub,same,cap,old⟩ := ih (by omega)
      let P := ask (priorRows (bits ref) k) t
      obtain ⟨H,hne,hs,respond,lower⟩ := retain P G ne
      choose next nextMem using hne
      let a' := Function.update a t (fun i => (slots P i).card)
      have own : next ∈ allCuts H := (mem_allCuts H _).mpr nextMem
      have subBox : allCuts H ⊆ allCuts G := fun c hc => (mem_allCuts G c).mpr
        (fun i => hs i ((mem_allCuts H c).mp hc i))
      refine ⟨H,a',next,(fun i => ⟨next i,nextMem i⟩),fun i => (hs i).trans (sub i),?_,?_,?_⟩
      · intro c hc
        have one := same c (subBox hc)
        have two := same next (subBox own)
        have row : bits c t = bits next t := by
          funext j
          apply same_binary
          calc
            bits c t j = true ↔ trueReply (P j) c := by
              simpa only [P,t,one] using law c t j
            _ ↔ trueReply (P j) next := respond c hc next own j
            _ ↔ bits next t j = true := by
              simpa only [P,t,two] using (law next t j).symm
        rw [priorRows_succ _ t,priorRows_succ _ t,one,two,row]
      · intro t' lt
        by_cases e : t' = t
        · subst t'
          simp only [a',Function.update_self,slots_sum]
          exact le_rfl
        · rw [show a' t' = a t' from Function.update_of_ne e _ _]
          exact cap t' (by have hn : t'.val ≠ t.val := fun e' => e (Fin.ext e'); change t'.val ≠ k at hn; omega)
      · intro i
        have notin : t ∉ rounds r k := by simp [rounds,t]
        have equals : ∏ j ∈ rounds r k, gain (a' j i) =
            ∏ j ∈ rounds r k, gain (a j i) := by
          apply Finset.prod_congr rfl
          intro j hj
          have h : j ≠ t := fun e => notin (e ▸ hj)
          rw [show a' j = a j from Function.update_of_ne h _ _]
        have head : gain (a' t i) = gain (slots P i).card := by simp [a']
        rw [rounds_succ t,Finset.prod_insert notin,head,equals]
        calc
          (B i).card ≤ (G i).card * ∏ j ∈ rounds r k, gain (a j i) := old i
          _ ≤ ((H i).card * gain (slots P i).card) * ∏ j ∈ rounds r k, gain (a j i) :=
            Nat.mul_le_mul_right _ (lower i)
          _ = _ := Nat.mul_assoc _ _ _
  obtain ⟨G,a,ref,ne,sub,same,cap,lower⟩ := step r le_rfl
  have allSame : ∀ c ∈ allCuts G, bits c = bits ref := by
    intro c hc
    have eq := same c hc
    unfold priorRows at eq
    simp only [List.take_of_length_le (show (List.ofFn (fun j : Fin r => List.ofFn (bits c j))).length ≤ r by simp),
      List.take_of_length_le (show (List.ofFn (fun j : Fin r => List.ofFn (bits ref j))).length ≤ r by simp)] at eq
    exact funext (fun t => List.ofFn_injective (congrFun (List.ofFn_injective eq) t))
  have final : (allCuts G).card ≤ K := by
    refine (Finset.card_le_card (t := traceFiber B bits (bits ref)) ?_).trans (bound (bits ref))
    intro c hc
    exact (mem_traceFiber _ _ _ _).mpr ⟨fun i => sub i ((mem_allCuts G c).mp hc i),allSame c hc⟩
  refine ⟨a,fun t => cap t t.isLt,?_⟩
  rw [allCuts_card] at final
  refine (Finset.prod_le_prod' (fun i _ => ?_)).trans final
  rw [ceil_le (Finset.prod_pos fun t _ => gain_pos _)]
  simpa [rounds_all] using lower i

end PEqualNP.Outside.L_lib_2665_aux.Circular

namespace PEqualNP.Outside.L_lib_2665_aux.Circular

open Finset

theorem ordinary_arc {n : ℕ} (lo hi : Fin n) (valid : lo ≤ hi) :
    ∃ p : Pair n, ∀ x y : Fin n,
      (arc p.1 p.2 x ↔ arc p.1 p.2 y) →
      (lo ≤ x ∧ x ≤ hi ↔ lo ≤ y ∧ y ≤ hi) := by
  have nn := hi.isLt
  have hL := lo.isLt
  change lo.val ≤ hi.val at valid
  by_cases low : lo.val = 0
  · by_cases high : hi.val + 1 = n
    · refine ⟨(lo,lo), fun x y _ => ?_⟩
      change (lo.val ≤ x.val ∧ x.val ≤ hi.val) ↔ (lo.val ≤ y.val ∧ y.val ≤ hi.val)
      have := x.isLt
      have := y.isLt
      omega
    · let edgeBefore : Fin n := ⟨n-1,by omega⟩
      have distinct : hi ≠ edgeBefore := fun e => high (by have := congrArg Fin.val e; dsimp [edgeBefore] at this; omega)
      have notLess : ¬ edgeBefore.val < hi.val := by dsimp [edgeBefore]; omega
      refine ⟨(hi,edgeBefore),fun x y h => ?_⟩
      simp only [arc,if_neg notLess] at h
      have fixed : (x.val ≤ hi.val ∨ edgeBefore.val < x.val) ↔
          (y.val ≤ hi.val ∨ edgeBefore.val < y.val) := by tauto
      change (lo.val ≤ x.val ∧ x.val ≤ hi.val) ↔ (lo.val ≤ y.val ∧ y.val ≤ hi.val)
      have := x.isLt
      have := y.isLt
      dsimp [edgeBefore] at fixed
      omega
  · let edgeBefore : Fin n := ⟨lo.val-1,by omega⟩
    have less : edgeBefore.val < hi.val := by dsimp [edgeBefore]; omega
    have distinct : hi ≠ edgeBefore := fun e => not_lt_of_ge (congrArg Fin.val e).le less
    refine ⟨(hi,edgeBefore),fun x y h => ?_⟩
    simp only [arc,if_pos less] at h
    have fixed : (edgeBefore.val < x.val ∧ x.val ≤ hi.val) ↔
        (edgeBefore.val < y.val ∧ y.val ≤ hi.val) := by tauto
    change (lo.val ≤ x.val ∧ x.val ≤ hi.val) ↔ (lo.val ≤ y.val ∧ y.val ≤ hi.val)
    dsimp [edgeBefore] at fixed
    omega

theorem ordered_filter {n : ℕ} (hn : 0 < n) (S U : Finset (Fin n))
    (_subset : U ⊆ S) (closed : ∀ a ∈ U, ∀ b ∈ U, ∀ x ∈ S, a ≤ x → x ≤ b → x ∈ U) :
    ∃ p : Pair n, ∀ x ∈ S, ∀ y ∈ S,
      (arc p.1 p.2 x ↔ arc p.1 p.2 y) → (x ∈ U ↔ y ∈ U) := by
  classical
  by_cases h : U.Nonempty
  · let lo := U.min' h
    let hi := U.max' h
    have lo_mem : lo ∈ U := Finset.min'_mem _ _
    have hi_mem : hi ∈ U := Finset.max'_mem _ _
    have between (x : Fin n) (hx : x ∈ S) : x ∈ U ↔ lo ≤ x ∧ x ≤ hi :=
      ⟨fun hx' => ⟨Finset.min'_le _ _ hx',Finset.le_max' _ _ hx'⟩,
        fun h => closed lo lo_mem hi hi_mem x hx h.1 h.2⟩
    obtain ⟨p,proof⟩ := ordinary_arc lo hi (Finset.min'_le _ _ hi_mem)
    exact ⟨p,fun x hx y hy e => (between x hx).trans ((proof x y e).trans (between y hy).symm)⟩
  · let zero : Fin n := ⟨0,hn⟩
    have empty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    exact ⟨(zero,zero),fun x hx y hy _ => by simp [empty]⟩

theorem rank_bits_inj {k x y : ℕ} (hx : x < 2*k) (hy : y < 2*k)
    (same : ∀ j < k, (j ≤ x ∧ x < j+k ↔ j ≤ y ∧ y < j+k)) : x = y := by
  have aux (u v : ℕ) (hu : u < 2*k) (hv : v < 2*k)
      (h : u < v) (agree : ∀ j < k, (j ≤ u ∧ u < j+k ↔ j ≤ v ∧ v < j+k)) : False := by
    by_cases left : u < k
    · by_cases right : v < k
      · have q := agree v right
        omega
      · have q := agree 0 (by omega)
        omega
    · have q := agree (u-k+1) (by omega)
      omega
  rcases lt_trichotomy x y with h | h | h
  · exact (aux _ _ hx hy h same).elim
  · exact h
  · exact (aux _ _ hy hx h (fun j hj => (same j hj).symm)).elim

theorem nested_ceil {s f g : ℕ} (hf : 0 < f) (hg : 0 < g) :
    (((s+f-1)/f)+g-1)/g = (s+f*g-1)/(f*g) := by
  have both := Nat.mul_pos hf hg
  apply le_antisymm
  · rw [ceil_le hg, ceil_le hf]
    have := (ceil_le (s := s) (k := (s+f*g-1)/(f*g)) both).mp le_rfl
    simpa only [Nat.mul_assoc, Nat.mul_comm g f] using this
  · rw [ceil_le both]
    have a := (ceil_le (s := (s+f-1)/f) (k := (((s+f-1)/f)+g-1)/g) hg).mp le_rfl
    have b := (ceil_le hf).mp a
    simpa only [Nat.mul_assoc, Nat.mul_comm g f] using b

theorem balance {n k : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    ∃ p : Fin k → Pair n, ∀ w : Fin k → Bool,
      (S.filter (fun x => reply p x = w)).card ≤ (S.card + gain k - 1) / gain k := by
  classical
  by_cases hk : k = 0
  · subst k
    exact ⟨Fin.elim0, fun w => by simpa [gain] using Finset.card_filter_le S (fun x => reply Fin.elim0 x = w)⟩
  by_cases hs : S = ∅
  · let z : Fin n := ⟨0,hn⟩
    exact ⟨fun _ => (z,z), fun w => by simp [hs]⟩
  have kpos : 0 < k := Nat.pos_of_ne_zero hk
  have sPos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  let G := 2*k
  let W := (S.card+G-1)/G
  have Gpos : 0 < G := by dsimp [G]; omega
  have cap : S.card ≤ W*G := (ceil_le Gpos).mp le_rfl
  have Wpos : 0 < W := Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at cap; omega)
  have eq_gain : gain k = G := by dsimp [gain,G]; omega
  let rank := (S.orderIsoOfFin rfl).symm
  let key (x : ↥S) := (rank x).val / W
  have ordered (x y : ↥S) (le : x.val ≤ y.val) : key x ≤ key y :=
    Nat.div_le_div_right (by exact (rank.monotone (show x ≤ y from le)))
  have fits (x : ↥S) : key x < 2*k := by
    change (rank x).val / W < G
    rw [Nat.div_lt_iff_lt_mul Wpos, Nat.mul_comm]
    exact (rank x).isLt.trans_le cap
  let wanted (j : Fin k) := S.filter (fun x => ∃ hx : x ∈ S, j.val ≤ key ⟨x,hx⟩ ∧ key ⟨x,hx⟩ < j.val+k)
  have wanted_spec (j : Fin k) (x : ↥S) :
      x.val ∈ wanted j ↔ j.val ≤ key x ∧ key x < j.val+k := by
    simp only [wanted,Finset.mem_filter]
    constructor
    · rintro ⟨_,h,claim⟩
      exact claim
    · exact fun h => ⟨x.property,x.property,h⟩
  have contiguous (j : Fin k) :
      ∀ a ∈ wanted j, ∀ b ∈ wanted j, ∀ x ∈ S, a ≤ x → x ≤ b → x ∈ wanted j := by
    intro a ha b hb x hx lax uxb
    have ha' : a ∈ S := (Finset.mem_filter.mp ha).1
    have hb' : b ∈ S := (Finset.mem_filter.mp hb).1
    exact (wanted_spec j ⟨x,hx⟩).mpr
      ⟨((wanted_spec j ⟨a,ha'⟩).mp ha).1.trans (ordered _ _ lax),
        (ordered _ _ uxb).trans_lt ((wanted_spec j ⟨b,hb'⟩).mp hb).2⟩
  have words (j : Fin k) := ordered_filter hn S (wanted j) (Finset.filter_subset _ _) (contiguous j)
  choose p hP using words
  refine ⟨p, fun w => ?_⟩
  let F := S.filter (fun x => reply p x = w)
  have sameKey (x y : ↥S) (eq : reply p x.val = reply p y.val) : key x = key y := by
    apply rank_bits_inj (fits x) (fits y)
    intro j hj
    have bv := congrFun eq (⟨j,hj⟩ : Fin k)
    unfold reply at bv
    exact (wanted_spec _ x).symm.trans
      ((hP ⟨j,hj⟩ _ x.2 _ y.2 (decide_eq_decide.mp bv)).trans (wanted_spec _ y))
  let tag (x : Fin n) : Fin W := if hx : x ∈ S then
      ⟨(rank ⟨x,hx⟩).val % W, Nat.mod_lt _ Wpos⟩ else ⟨0,Wpos⟩
  have bound : F.card ≤ (univ : Finset (Fin W)).card := by
    apply Finset.card_le_card_of_injOn tag (fun _ _ => Finset.mem_univ _)
    intro x hx y hy e
    have h1 := Finset.mem_filter.mp hx
    have h2 := Finset.mem_filter.mp hy
    have same := sameKey ⟨x,h1.1⟩ ⟨y,h2.1⟩ (h1.2.trans h2.2.symm)
    have em : (rank ⟨x,h1.1⟩).val % W = (rank ⟨y,h2.1⟩).val % W := by
      have eq := congrArg Fin.val e
      simpa [tag,h1.1,h2.1] using eq
    have qx := Nat.mod_add_div (rank ⟨x,h1.1⟩).val W
    have qy := Nat.mod_add_div (rank ⟨y,h2.1⟩).val W
    unfold key at same
    rw [same,em] at qx
    exact congrArg Subtype.val (rank.injective (Fin.ext (qx.symm.trans qy)))
  simpa [eq_gain,W] using bound

end PEqualNP.Outside.L_lib_2665_aux.Circular

namespace PEqualNP.Outside.L_lib_2665_aux.Circular

open Finset

noncomputable def run {m r : ℕ} {n : Fin m → ℕ} {Q : Fin r → ℕ}
    (ask : Ask n Q) (c : Cut n) : ℕ → History
  | 0 => []
  | k+1 =>
    let h := run ask c k
    if hk : k < r then h ++ [List.ofFn (fun j : Fin (Q ⟨k,hk⟩) =>
      @decide (trueReply (ask h ⟨k,hk⟩ j) c) (Classical.propDecidable _))]
    else h

noncomputable def played {m r : ℕ} {n : Fin m → ℕ} {Q : Fin r → ℕ}
    (ask : Ask n Q) (c : Cut n) : Track Q :=
  fun t j => @decide (trueReply (ask (run ask c t.val) t j) c) (Classical.propDecidable _)

theorem run_agrees {m r : ℕ} {n : Fin m → ℕ} {Q : Fin r → ℕ}
    (ask : Ask n Q) (c : Cut n) : ∀ k ≤ r, run ask c k = priorRows (played ask c) k := by
  intro k
  induction k with
  | zero => simp [run,priorRows]
  | succ k ih =>
    intro hk
    let t : Fin r := ⟨k,by omega⟩
    have tlt : k < r := t.isLt
    rw [priorRows_succ _ t]
    unfold run
    rw [dif_pos tlt, ih (by omega)]
    congr 1
    congr 1
    apply congrArg List.ofFn
    funext j
    change @decide (trueReply (ask (priorRows (played ask c) k) t j) c) (Classical.propDecidable _) =
      @decide (trueReply (ask (run ask c k) t j) c) (Classical.propDecidable _)
    rw [ih (by omega)]

theorem played_checked {m r : ℕ} {n : Fin m → ℕ} {Q : Fin r → ℕ} (ask : Ask n Q) :
    checked ask (played ask) := by
  classical
  intro c t j
  change @decide (trueReply (ask (run ask c t.val) t j) c) (Classical.propDecidable _) = true ↔ _
  rw [run_agrees ask c _ t.isLt.le]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

abbrev Slot {m r : ℕ} (a : Fin r → Fin m → ℕ) (t : Fin r) := (i : Fin m) × Fin (a t i)

noncomputable def embedSlots {m r : ℕ} {a : Fin r → Fin m → ℕ} {Q : Fin r → ℕ}
    (cap : ∀ t, (∑ i, a t i) ≤ Q t) (t : Fin r) : Slot a t ↪ Fin (Q t) := by
  have count : Fintype.card (Slot a t) = ∑ i, a t i := by simp [Slot,Fintype.card_sigma]
  exact (Fintype.equivFinOfCardEq count).toEmbedding.trans (Fin.castLEEmb (cap t))

noncomputable def decode {A T : Type} (e : A ↪ T) (j : T) : Option A := by
  classical
  exact if h : ∃ i, e i = j then some (Classical.choose h) else none

theorem decode_embed {A T : Type} (e : A ↪ T) (i : A) : decode e (e i) = some i := by
  unfold decode
  have h : ∃ z, e z = e i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg some (e.injective (Classical.choose_spec h))

noncomputable def picked {n k : ℕ} (hn : 0 < n) (S : Finset (Fin n)) : Fin k → Pair n :=
  Classical.choose (balance hn S)

theorem picked_bound {n k : ℕ} (hn : 0 < n) (S : Finset (Fin n)) (w : Fin k → Bool) :
    (S.filter (fun x => reply (picked hn S) x = w)).card ≤ (S.card + gain k - 1)/gain k :=
  Classical.choose_spec (balance hn S) w

noncomputable def narrow {m r : ℕ} {n : Fin m → ℕ} {a : Fin r → Fin m → ℕ} {Q : Fin r → ℕ}
    (hn : ∀ i, 0 < n i) (emb : (t : Fin r) → Slot a t ↪ Fin (Q t))
    (t : Fin r) (S : Box n) (row : List Bool) : Box n :=
  fun i => (S i).filter (fun x => reply (picked (hn i) (S i)) x =
    fun k : Fin (a t i) => row.getD (emb t ⟨i,k⟩).val false)

noncomputable def replayFrom {m r : ℕ} {n : Fin m → ℕ} {a : Fin r → Fin m → ℕ} {Q : Fin r → ℕ}
    (hn : ∀ i, 0 < n i) (emb : (t : Fin r) → Slot a t ↪ Fin (Q t)) :
    ℕ → Box n → History → Box n
  | _, S, [] => S
  | k, S, row :: rest =>
    let next := if h : k < r then narrow hn emb ⟨k,h⟩ S row else S
    replayFrom hn emb (k+1) next rest

theorem replay_append {m r : ℕ} {n : Fin m → ℕ} {a : Fin r → Fin m → ℕ} {Q : Fin r → ℕ}
    (hn : ∀ i, 0 < n i) (emb : (t : Fin r) → Slot a t ↪ Fin (Q t))
    (h : History) (row : List Bool) (S : Box n) (k : ℕ) (lt : k+h.length < r) :
    replayFrom hn emb k S (h ++ [row]) =
      narrow hn emb ⟨k+h.length,lt⟩ (replayFrom hn emb k S h) row := by
  induction h generalizing S k with
  | nil =>
    have hk : k < r := by simpa using lt
    simp [replayFrom,hk]
  | cons h hs ih =>
    have hk : k < r := by simp at lt; omega
    have lt' : k+1+hs.length < r := by simp at lt; omega
    simp only [List.cons_append,replayFrom, dif_pos hk]
    rw [ih _ _ lt']
    congr 1
    ext
    simp
    omega

noncomputable def prepare {m r : ℕ} {n : Fin m → ℕ} {a : Fin r → Fin m → ℕ} {Q : Fin r → ℕ}
    (hn : ∀ i, 0 < n i) (B : Box n) (emb : (t : Fin r) → Slot a t ↪ Fin (Q t))
    (padding : Probe n) : Ask n Q :=
  fun h t j => match decode (emb t) j with
    | none => padding
    | some ⟨i,k⟩ => ⟨i,picked (hn i) (replayFrom hn emb 0 B h i) k⟩

theorem prepare_fixed {m r : ℕ} {n : Fin m → ℕ} {a : Fin r → Fin m → ℕ} {Q : Fin r → ℕ}
    (hn : ∀ i, 0 < n i) (B : Box n) (emb : (t : Fin r) → Slot a t ↪ Fin (Q t))
    (padding : Probe n) (h : History) (t : Fin r) (j : Fin (Q t)) :
    (prepare hn B emb padding h t j).1 = (prepare hn B emb padding [] t j).1 := by
  unfold prepare
  cases decode (emb t) j with
  | none => rfl
  | some u => cases u; rfl

theorem prepare_at {m r : ℕ} {n : Fin m → ℕ} {a : Fin r → Fin m → ℕ} {Q : Fin r → ℕ}
    (hn : ∀ i, 0 < n i) (B : Box n) (emb : (t : Fin r) → Slot a t ↪ Fin (Q t))
    (padding : Probe n) (h : History) (t : Fin r) (i : Fin m) (k : Fin (a t i)) :
    prepare hn B emb padding h t (emb t ⟨i,k⟩) =
      ⟨i,picked (hn i) (replayFrom hn emb 0 B h i) k⟩ := by
  unfold prepare
  rw [decode_embed]

theorem replay_prior_succ {m r : ℕ} {n : Fin m → ℕ} {a : Fin r → Fin m → ℕ} {Q : Fin r → ℕ}
    (hn : ∀ i, 0 < n i) (B : Box n) (emb : (t : Fin r) → Slot a t ↪ Fin (Q t))
    (x : Track Q) (t : Fin r) :
    replayFrom hn emb 0 B (priorRows x (t.val+1)) =
      narrow hn emb t (replayFrom hn emb 0 B (priorRows x t.val)) (List.ofFn (x t)) := by
  have len : (priorRows x t.val).length = t.val := by
    simp [priorRows,Nat.min_eq_left t.isLt.le]
  have lt : 0 + (priorRows x t.val).length < r := by simpa [len] using t.isLt
  rw [priorRows_succ, replay_append _ _ _ _ _ _ lt]
  congr 1
  apply Fin.ext
  simpa [len]

theorem solve_upper {m r : ℕ} {n : Fin m → ℕ} {Q : Fin r → ℕ} {B : Box n}
    (hm : 0 < m) (hn : ∀ i, 0 < n i) (K : ℕ) (yes : attainable B Q K) :
    ∃ (ask : Ask n Q) (bits : Cut n → Track Q),
      (∀ h t j, (ask h t j).1 = (ask [] t j).1) ∧ checked ask bits ∧ fiberBound B bits K := by
  classical
  obtain ⟨a,cap,large⟩ := yes
  let emb := embedSlots cap
  let base : Fin m := ⟨0,hm⟩
  let z : Fin (n base) := ⟨0,hn base⟩
  let pad : Probe n := ⟨base,z,z⟩
  let ask := prepare hn B emb pad
  let bits := played ask
  refine ⟨ask,bits,prepare_fixed hn B emb pad,played_checked ask,?_⟩
  let S (x : Track Q) (k : ℕ) := replayFrom hn emb 0 B (priorRows x k)
  have refineRound (x : Track Q) (t : Fin r) :
      S x (t.val+1) = narrow hn emb t (S x t.val) (List.ofFn (x t)) :=
    replay_prior_succ hn B emb x t
  have round_count (x : Track Q) : ∀ k ≤ r, ∀ i,
      (S x k i).card ≤ let f := ∏ t ∈ rounds r k, gain (a t i)
        ((B i).card+f-1)/f := by
    intro k
    induction k with
    | zero =>
      intro _ i
      simp [S,priorRows,replayFrom,rounds_zero]
    | succ k ih =>
      intro hk i
      let t : Fin r := ⟨k,by omega⟩
      let f := ∏ j ∈ rounds r k, gain (a j i)
      let g := gain (a t i)
      have fp : 0 < f := Finset.prod_pos fun _ _ => gain_pos _
      have gp : 0 < g := gain_pos _
      have absent : t ∉ rounds r k := by simp [rounds,t]
      have order : (S x k i).card ≤ ((B i).card + f - 1)/f := ih (by omega) i
      have oneRound : (S x (k+1) i).card ≤ ((S x k i).card+g-1)/g := by
        rw [refineRound x t]
        apply picked_bound
      have product : (∏ u ∈ rounds r (k+1), gain (a u i)) = f*g := by
        rw [rounds_succ t,Finset.prod_insert absent]
        exact Nat.mul_comm _ _
      rw [product]
      calc
        (S x (k+1) i).card ≤ ((S x k i).card+g-1)/g := oneRound
        _ ≤ ((((B i).card+f-1)/f)+g-1)/g :=
          Nat.div_le_div_right (by omega)
        _ = _ := nested_ceil fp gp
  have keep (c : Cut n) (init : ∀ i, c i ∈ B i) :
      ∀ k ≤ r, ∀ i, c i ∈ S (bits c) k i := by
    intro k
    induction k with
    | zero =>
      intro _ i
      simpa [S,priorRows,replayFrom] using init i
    | succ k ih =>
      intro hk i
      let t : Fin r := ⟨k,by omega⟩
      rw [refineRound (bits c) t]
      apply Finset.mem_filter.mpr
      refine ⟨ih (by omega) i,?_⟩
      funext j
      let j' := emb t ⟨i,j⟩
      have lookup : (List.ofFn (bits c t)).getD j'.val false = bits c t j' := by
        rw [List.getD_eq_getElem _ _ (by simpa using j'.isLt),List.getElem_ofFn]
      change reply (picked (hn i) (S (bits c) k i)) (c i) j =
        (List.ofFn (bits c t)).getD j'.val false
      rw [lookup]
      apply same_binary
      have expr := prepare_at hn B emb pad (priorRows (bits c) t.val) t i j
      have eq : ask (priorRows (bits c) t.val) t j' =
          ⟨i, picked (hn i) (S (bits c) k i) j⟩ := expr
      have law := played_checked ask c t j'
      rw [eq] at law
      change @decide (trueReply ⟨i,picked (hn i) (S (bits c) k i) j⟩ c)
        (Classical.propDecidable _) = true ↔ played ask c t j' = true
      exact (Iff.intro of_decide_eq_true decide_eq_true).trans law.symm
  intro x
  refine (Finset.card_le_card (s := traceFiber B bits x) (t := allCuts (S x r)) ?_).trans ?_
  · intro c hc
    have inside := (mem_traceFiber _ _ _ _).mp hc
    exact (mem_allCuts _ _).mpr (inside.2 ▸ keep c inside.1 r le_rfl)
  · rw [allCuts_card]
    refine (Finset.prod_le_prod' (fun i _ => ?_)).trans large
    simpa only [rounds_all] using round_count x r le_rfl i

end PEqualNP.Outside.L_lib_2665_aux.Circular

theorem PEqualNP.Outside.L_lib_2665 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m b l : ℕ, 0 < m → 0 < b → 2 ≤ l →
  let I := Fin m
  ∀ n : I → ℕ, (∀ a, 2 ≤ n a) →
  let s := ∑ a : I, n a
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
  let offset := fun (a : I) => ∑ i ∈ (Finset.univ.filter (fun t : I => t < a)), n i
  let Cut := (a : I) → Fin (n a)
  let W := (a : I) → Fin (n a) → ℤ
  let answers := fun (c : Cut) (w : W) => fits (fun h =>
    ∑ a : I, ∑ j : Fin (n a),
      let k := (j.val + n a - (c a).val) % n a
      if h.1.val = offset a + k ∧ h.2.val = offset a + (n a - 1 - k) then w a j else 0)
  let Probe := Σ i : I, Fin (n i) × Fin (n i)
  let hit := fun (c : Cut) (e : Probe) => e.2.1 ≠ e.2.2 ∧ answers c (fun i j =>
    if i = e.1 ∧ j.val = e.2.1.val then -1 else if i = e.1 ∧ j.val = e.2.2.val then 1 else 0)
  ∀ r : ℕ, ∀ Q : Fin r → ℕ, ∀ B : (i : I) → Finset (Fin (n i)), (∀ i, (B i).Nonempty) →
    ∀ K : ℕ,
    let T := (t : Fin r) → Fin (Q t) → Bool
    let hist := fun (x : T) (t : Fin r) => (List.ofFn (fun j : Fin r => List.ofFn (x j))).take t.val
    let solves := fun (fixed : Bool) =>
      ∃ (ask : List (List Bool) → (t : Fin r) → Fin (Q t) → Probe) (bits : Cut → T),
        (fixed = true → ∀ h t j, (ask h t j).1 = (ask [] t j).1) ∧
        (∀ c t j, bits c t j = true ↔ hit c (ask (hist (bits c) t) t j)) ∧
        ∀ x : T, (Finset.univ.filter (fun c : Cut => (∀ i, c i ∈ B i) ∧ bits c = x)).card ≤ K
    let possible := ∃ a : Fin r → I → ℕ, (∀ t, (∑ i, a t i) ≤ Q t) ∧
      (∏ i : I, let f := ∏ t : Fin r, max 1 (2*a t i)
                ((B i).card + f - 1) / f) ≤ K
    (solves false ↔ possible) ∧ (solves true ↔ possible)) := by
  intro m b l hm hb hl I n hn s p D mesh C legal rim step hx vy around F V fits offset Cut W answers Probe hit r Q B hB K T hist solves possible
  let geo := PEqualNP.Outside.L_lib_2665_aux.Geometry.fits_char
  have hf : PEqualNP.Outside.L_lib_2665_aux.Geometry.FitsChar l fits :=
    geo s b l (PEqualNP.Outside.L_lib_2665_aux.Geometry.sum_pos' hm n hn) hb hl
  have ho := PEqualNP.Outside.L_lib_2665_aux.Geometry.off_props n
    (fun a => @Finset.filter _ (fun t : Fin m => t < a) (fun _ => Classical.propDecidable _) Finset.univ)
    (fun a t => by rw [PEqualNP.Outside.L_lib_2665_aux.Geometry.mem_filter_g]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)
  have hitEq (c : Cut) (e : Probe) :
      hit c e ↔ PEqualNP.Outside.L_lib_2665_aux.Circular.trueReply e c := by
    let w : W := fun i j => @ite ℤ (i = e.1 ∧ j.val = e.2.1.val) (Classical.propDecidable _) (-1)
      (@ite ℤ (i = e.1 ∧ j.val = e.2.2.val) (Classical.propDecidable _) 1 0)
    change (e.2.1 ≠ e.2.2 ∧ answers c w) ↔ _
    have support := PEqualNP.Outside.L_lib_2665_aux.Geometry.answers_iff m l s n hn fits hf offset ho.1 ho.2 c w
    refine (and_congr_right (fun _ => support)).trans ?_
    have wEq : w = (fun i j => if i = e.1 ∧ j.val = e.2.1.val then -1 else
        if i = e.1 ∧ j.val = e.2.2.val then 1 else 0) := by
      funext i j
      unfold w
      split_ifs <;> rfl
    rw [wEq]
    exact PEqualNP.Outside.L_lib_2665_aux.Circular.arc_of_hit hl c e
  have allMember {A : Type} {f : Fintype A} (x : A) : x ∈ @Finset.univ A f := @Finset.mem_univ A f x
  have cardEq (bits : Cut → T) (x : T) :
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       (Finset.univ.filter (fun c : Cut => (∀ i, c i ∈ B i) ∧ bits c = x)).card) =
      (PEqualNP.Outside.L_lib_2665_aux.Circular.traceFiber B bits x).card := by
    congr 1
    ext c
    rw [PEqualNP.Outside.L_lib_2665_aux.Geometry.mem_filter_g,
      PEqualNP.Outside.L_lib_2665_aux.Circular.mem_traceFiber]
    exact ⟨fun h => h.2, fun h => ⟨allMember _,h⟩⟩
  have forward (fixed : Bool) : solves fixed → possible := by
    rintro ⟨ask,bits,_,hbits,bound⟩
    exact PEqualNP.Outside.L_lib_2665_aux.Circular.solve_lower hB K
      (fun c t j => (hbits c t j).trans (hitEq _ _))
      (fun x => (cardEq bits x) ▸ bound x)
  have reverse (fixed : Bool) : possible → solves fixed := by
    intro ha
    obtain ⟨ask,bits,blocks,hbits,bound⟩ :=
      PEqualNP.Outside.L_lib_2665_aux.Circular.solve_upper hm (fun i => by have := hn i; omega) K ha
    exact ⟨ask,bits,fun _ => blocks,fun c t j => (hbits c t j).trans (hitEq _ _).symm,
      fun x => (cardEq bits x).symm ▸ bound x⟩
  exact ⟨⟨forward false,reverse false⟩,⟨forward true,reverse true⟩⟩
