import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.Geo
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

end PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.Geo

namespace PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.Geo.General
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

end PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.Geo.General

namespace PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.Geo.Several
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

end PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.Geo.Several

namespace PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry
open PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.Geo PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.Geo.General PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.Geo.Several in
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

end PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry

namespace PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry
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
end PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry

namespace PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry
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

theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

end PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry

namespace PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry
open Finset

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

end PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry

namespace PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry
open Finset

def wz (n s c : ℕ) : ℕ := (c + n - s % n) % n

theorem wz_lt {n s c : ℕ} (hn : 0 < n) : wz n s c < n := Nat.mod_lt _ hn

theorem wz_spec {n s c : ℕ} (hn : 0 < n) (hc : c < n) : (s + wz n s c) % n = c := by
  unfold wz
  have h1 : s % n < n := Nat.mod_lt _ hn
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : s + (c + n - s % n) = c + n * (s / n + 1) := by
    have := Nat.div_add_mod s n
    rw [Nat.mul_add, mul_one]; omega
  rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem wz_uniq {n s c k : ℕ} (hn : 0 < n) (hc : c < n) (hk : k < n) (h : (s + k) % n = c) : wz n s c = k := by
  have h1 := wz_spec (s := s) hn hc
  have h2 := wz_lt (s := s) (c := c) hn
  have h3 : (s + wz n s c) ≡ (s + k) [MOD n] := h1.trans h.symm
  have h4 : wz n s c ≡ k [MOD n] := Nat.ModEq.add_left_cancel' s h3
  rwa [Nat.ModEq, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hk] at h4

theorem wz_shift {n s c r : ℕ} (hn : 0 < n) (hc : c < n) (h : r ≤ wz n s c) : wz n (s + r) c = wz n s c - r := by
  apply wz_uniq hn hc (by have := wz_lt (s := s) (c := c) hn; omega)
  rw [show s + r + (wz n s c - r) = s + wz n s c by omega, wz_spec hn hc]

theorem wz_card_le (n s v : ℕ) (hn : 0 < n) : (univ.filter fun c : Fin n => wz n s c.val < v).card ≤ v := by
  have : (univ.filter fun c : Fin n => wz n s c.val < v).card ≤ (range v).card := by
    refine card_le_card_of_injOn (fun c => wz n s c.val) (fun c hc => by simpa using hc) ?_
    intro c _ c' _ e
    apply Fin.ext
    rw [← wz_spec (s := s) hn c.isLt, ← wz_spec (s := s) hn c'.isLt]
    dsimp only at e; rw [e]
  simpa using this

theorem wz_card_ge (n s v : ℕ) (hn : 0 < n) (hv : v ≤ n) : v ≤ (univ.filter fun c : Fin n => wz n s c.val < v).card := by
  have : (range v).card ≤ (univ.filter fun c : Fin n => wz n s c.val < v).card := by
    refine card_le_card_of_injOn (fun k => ⟨(s + k) % n, Nat.mod_lt _ hn⟩) ?_ ?_
    · intro k hk
      have hk' : k < v := by simpa using hk
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      rw [wz_uniq hn (Nat.mod_lt _ hn) (by omega) rfl]; exact hk'
    · intro k hk k' hk' e
      have h1 : k < v := by simpa using hk
      have h2 : k' < v := by simpa using hk'
      have e' : (s + k) % n = (s + k') % n := congrArg Fin.val e
      have a := wz_uniq hn (Nat.mod_lt (s + k) hn) (show k < n by omega) rfl
      have b := wz_uniq hn (Nat.mod_lt (s + k') hn) (show k' < n by omega) rfl
      rw [← a, ← b, e']
  simpa using this

def arc (n x y c : ℕ) : Prop := x ≠ y ∧ ((x < y ∧ ¬ (x < c ∧ c ≤ y)) ∨ (y < x ∧ y < c ∧ c ≤ x))
instance (n x y c : ℕ) : Decidable (arc n x y c) := by unfold arc; infer_instance

theorem pair_Hs {n : ℕ} (x y : Fin n) (z : ℕ) :
    Hs (fun j : Fin n => if j.val = x.val then (-1 : ℤ) else if j.val = y.val then 1 else 0) z =
      (if x.val < z then -1 else 0) + (if y.val < z ∧ x ≠ y then 1 else 0) := by
  unfold Hs
  have e : ∀ j : Fin n, (if j.val < z then (if j.val = x.val then (-1 : ℤ) else if j.val = y.val then 1 else 0) else 0) =
      (if j = x then (if x.val < z then -1 else 0) else 0) + (if j = y then (if y.val < z ∧ x ≠ y then 1 else 0) else 0) := by
    intro j
    by_cases h1 : j = x
    · subst h1
      by_cases h2 : j = y
      · subst h2; simp
      · simp [h2]
    · have h1' : j.val ≠ x.val := fun e => h1 (Fin.ext e)
      by_cases h2 : j = y
      · subst h2
        have : x ≠ j := fun e => h1 e.symm
        simp [h1, h1', this]
      · have h2' : j.val ≠ y.val := fun e => h2 (Fin.ext e)
        simp [h1, h1', h2, h2']
  rw [sum_congr rfl fun j _ => e j, sum_add_distrib]
  simp

theorem pair_adm {l n : ℕ} (hl : 2 ≤ l) (c x y : Fin n) (hxy : x ≠ y) :
    Adm2 l c (fun j : Fin n => if j.val = x.val then (-1 : ℤ) else if j.val = y.val then 1 else 0) ↔ arc n x y c := by
  have hne : x.val ≠ y.val := fun e => hxy (Fin.ext e)
  have hx := x.isLt; have hy := y.isLt; have hc := c.isLt
  unfold Adm2 arc
  simp only [pair_Hs, ne_eq, hxy, not_false_eq_true, and_true]
  constructor
  · rintro ⟨_, _, h⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with g | g
    · left; refine ⟨g, fun ⟨g1, g2⟩ => ?_⟩
      have := h 0 (by omega)
      rw [if_pos g1, if_neg (show ¬ y.val < c.val by omega)] at this
      simp at this
    · right
      have := h x.val (by omega)
      rw [if_neg (lt_irrefl _), if_pos g] at this
      refine ⟨g, ?_⟩
      split_ifs at this <;> omega
  · rintro ⟨_, h⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [if_pos hx, if_pos hy]; norm_num
    · intro j; split_ifs <;> simp <;> omega
    · intro z hz
      rcases h with ⟨g, h⟩ | ⟨g, h1, h2⟩
      · by_cases c1 : x.val < c.val
        · rw [if_pos c1, if_pos (show y.val < c.val by omega)]; split_ifs <;> omega
        · rw [if_neg c1, if_neg (show ¬ y.val < c.val by omega)]; split_ifs <;> omega
      · rw [if_neg (show ¬ x.val < c.val by omega), if_pos h1]; split_ifs <;> omega

theorem zero_adm {l n : ℕ} (c : Fin n) : Adm2 l c (fun _ => 0) := by
  unfold Adm2 Hs; simp

end PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry


namespace PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry
open Finset PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry

def reach (s : ℕ) (e : Fin s × Fin s) : ℕ :=
  min ((e.1.val + s - e.2.val) % s) ((e.2.val + s - e.1.val) % s)

lemma card_filter_Ioc (n u v : ℕ) (huv : u ≤ v) (hv : v < n) :
    (univ.filter (fun c : Fin n => u < c.val ∧ c.val ≤ v)).card = v - u := by
  have hbij : (univ.filter (fun c : Fin n => u < c.val ∧ c.val ≤ v)).card = (Ioc u v).card := by
    refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter, mem_univ, true_and, mem_Ioc] at hc ⊢
      exact hc
    · intro a _ b _ h
      exact Fin.ext h
    · intro k hk
      simp only [mem_Ioc] at hk
      exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
  rw [hbij, Nat.card_Ioc]

lemma arc_cards (n : ℕ) (e : Fin n × Fin n) :
    min (univ.filter (fun c : Fin n => arc n e.1.val e.2.val c.val)).card
        (univ.filter (fun c : Fin n => ¬ arc n e.1.val e.2.val c.val)).card = reach n e := by
  rcases e with ⟨x, y⟩
  have hx := x.isLt
  have hy := y.isLt
  unfold reach
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · have hB : (univ.filter (fun c : Fin n => ¬ arc n x.val y.val c.val)).card = y.val - x.val := by
      have heqv : (univ.filter (fun c : Fin n => ¬ arc n x.val y.val c.val)) =
          univ.filter (fun c : Fin n => x.val < c.val ∧ c.val ≤ y.val) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold arc
        constructor
        · intro h; by_contra hc; exact h ⟨by omega, Or.inl ⟨hlt, hc⟩⟩
        · rintro ⟨h1, h2⟩ ⟨_, ⟨_, h3⟩ | ⟨h3, _, _⟩⟩
          · exact h3 ⟨h1, h2⟩
          · omega
      rw [heqv, card_filter_Ioc n x.val y.val (by omega) hy]
    have hsum : (univ.filter (fun c : Fin n => arc n x.val y.val c.val)).card +
        (univ.filter (fun c : Fin n => ¬ arc n x.val y.val c.val)).card = n := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hA : (univ.filter (fun c : Fin n => arc n x.val y.val c.val)).card = n - (y.val - x.val) := by omega
    have hm1 : (x.val + n - y.val) % n = n - (y.val - x.val) := by
      rw [show x.val + n - y.val = n - (y.val - x.val) by omega, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (y.val + n - x.val) % n = y.val - x.val := by
      rw [show y.val + n - x.val = (y.val - x.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hA, hB, hm1, hm2]
  · have hA : (univ.filter (fun c : Fin n => arc n x.val y.val c.val)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _; simp [arc, heq]
    have hm : (x.val + n - y.val) % n = 0 := by
      rw [heq, Nat.add_sub_cancel_left, Nat.mod_self]
    rw [hA, hm, Nat.zero_min, Nat.zero_min]
  · have hA : (univ.filter (fun c : Fin n => arc n x.val y.val c.val)).card = x.val - y.val := by
      have heqv : (univ.filter (fun c : Fin n => arc n x.val y.val c.val)) =
          univ.filter (fun c : Fin n => y.val < c.val ∧ c.val ≤ x.val) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold arc
        constructor
        · rintro ⟨_, ⟨h1, _⟩ | ⟨_, h2, h3⟩⟩
          · omega
          · exact ⟨h2, h3⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, Or.inr ⟨hgt, h1, h2⟩⟩
      rw [heqv, card_filter_Ioc n y.val x.val (by omega) hx]
    have hsum : (univ.filter (fun c : Fin n => arc n x.val y.val c.val)).card +
        (univ.filter (fun c : Fin n => ¬ arc n x.val y.val c.val)).card = n := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hB : (univ.filter (fun c : Fin n => ¬ arc n x.val y.val c.val)).card = n - (x.val - y.val) := by omega
    have hm1 : (x.val + n - y.val) % n = x.val - y.val := by
      rw [show x.val + n - y.val = (x.val - y.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hm2 : (y.val + n - x.val) % n = n - (x.val - y.val) := by
      rw [show y.val + n - x.val = n - (x.val - y.val) by omega, Nat.mod_eq_of_lt (by omega)]
    rw [hA, hB, hm1, hm2]

lemma interval_probe (m : ℕ) (hm : 3 ≤ m) (A : Finset (Fin m))
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hconv : ∀ a ∈ A, ∀ b ∈ A, ∀ c : Fin m, a ≤ c → c ≤ b → c ∈ A) :
    ∃ e : Fin m × Fin m, (∀ c : Fin m, arc m e.1.val e.2.val c.val ↔ c ∈ A) ∧
      reach m e = min A.card Aᶜ.card := by
  let lo := A.min' hA
  let hi := A.max' hA
  have hlo : lo ∈ A := Finset.min'_mem A hA
  have hhi : hi ∈ A := Finset.max'_mem A hA
  have hlo_le_hi : lo ≤ hi := Finset.min'_le A hi hhi
  have hmem : ∀ c : Fin m, c ∈ A ↔ lo.val ≤ c.val ∧ c.val ≤ hi.val := by
    intro c
    constructor
    · intro hc
      exact ⟨Finset.min'_le A c hc, Finset.le_max' A c hc⟩
    · rintro ⟨h1, h2⟩
      exact hconv lo hlo hi hhi c h1 h2
  have hreach_of : ∀ e : Fin m × Fin m, (∀ c : Fin m, arc m e.1.val e.2.val c.val ↔ c ∈ A) →
      reach m e = min A.card Aᶜ.card := by
    intro e he
    rw [← arc_cards m e]
    congr 1
    · congr 1; ext c; simp [he c]
    · congr 1; ext c; simp [he c]
  by_cases h0 : 0 < lo.val
  · let u : Fin m := hi
    let v : Fin m := ⟨lo.val - 1, by omega⟩
    have hiff : ∀ c : Fin m, arc m u.val v.val c.val ↔ c ∈ A := by
      intro c
      rw [hmem c]
      unfold arc
      have hvu : v.val < u.val := by
        change lo.val - 1 < hi.val
        have : lo.val ≤ hi.val := hlo_le_hi
        omega
      have hne : u.val ≠ v.val := by omega
      constructor
      · rintro ⟨_, ⟨h1, _⟩ | ⟨_, h2, h3⟩⟩
        · omega
        · change lo.val - 1 < c.val at h2; change c.val ≤ hi.val at h3; omega
      · rintro ⟨h1, h2⟩
        refine ⟨hne, Or.inr ⟨hvu, ?_, h2⟩⟩
        change lo.val - 1 < c.val; omega
    exact ⟨(u, v), hiff, hreach_of (u, v) hiff⟩
  · have hlo0 : lo.val = 0 := by omega
    obtain ⟨c0, hc0⟩ := hAc
    have hc0' : c0 ∉ A := by simpa using hc0
    have hhi_lt : hi.val < m - 1 := by
      have : ¬ (lo.val ≤ c0.val ∧ c0.val ≤ hi.val) := by rwa [← hmem c0]
      have := c0.isLt
      omega
    let u : Fin m := hi
    let v : Fin m := ⟨m - 1, by omega⟩
    have hiff : ∀ c : Fin m, arc m u.val v.val c.val ↔ c ∈ A := by
      intro c
      rw [hmem c]
      unfold arc
      have huv : u.val < v.val := by change hi.val < m - 1; omega
      have hne : u.val ≠ v.val := by omega
      have hc := c.isLt
      constructor
      · intro h; rcases h with ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩
        · change ¬ (hi.val < c.val ∧ c.val ≤ m - 1) at h2; omega
        · omega
      · intro ⟨_, h2⟩
        refine ⟨hne, Or.inl ⟨huv, ?_⟩⟩
        change ¬ (hi.val < c.val ∧ c.val ≤ m - 1); omega
    exact ⟨(u, v), hiff, hreach_of (u, v) hiff⟩

lemma bound_step (r t u z s : ℕ) (hut : u ≤ t) (h1 : z ≤ s * u) (h2 : z + s * (t - u) ≤ r) :
    z ≤ r / t * u + (r % t - (t - u)) := by
  have hdiv : r / t * t + r % t = r := by
    rw [mul_comm]; exact Nat.div_add_mod r t
  by_cases hs : s ≤ r / t
  · have : s * u ≤ r / t * u := Nat.mul_le_mul_right u hs
    omega
  · have hs1 : r / t + 1 ≤ s := by omega
    have hm : (r / t + 1) * (t - u) ≤ s * (t - u) := Nat.mul_le_mul_right (t - u) hs1
    have ht : r / t * t = r / t * u + r / t * (t - u) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hut]
    rw [Nat.add_mul, one_mul] at hm
    omega

lemma hit_iff_arc (b l s : ℕ) (hb : 0 < b) (hl : 2 ≤ l) (hs : 2 ≤ s) (cut : Fin s) (e : Fin s × Fin s) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
      answers (false,cut) (fun j => if j = e.1 then -1 else if j = e.2 then 1 else 0)) ↔
    arc s e.1.val e.2.val cut.val := by
  have hspos : 0 < s := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hs
  have hfin1 : ∀ a a' : Fin 1, ¬ (a < a') := fun a a' h =>
    Nat.not_lt.mpr (by rw [Fin.eq_zero a, Fin.eq_zero a']) h
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  dsimp only
  have hfc := PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.fits_char s b l hspos hb hl
  dsimp only at hfc
  let fits' : (Fin s × Fin s → ℤ) → Prop := fun w =>
    ∃ f : ℕ → ℕ → Fin 3,
      (∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b, (x % (b + l) ≤ b ∨ y % (b + l) ≤ b) →
        (x < s * (b + l) + b → ((x + 1) % (b + l) ≤ b ∨ y % (b + l) ≤ b) → f x y ≠ f (x + 1) y) ∧
        (y < s * (b + l) + b → (x % (b + l) ≤ b ∨ (y + 1) % (b + l) ≤ b) → f x y ≠ f x (y + 1))) ∧
      (∀ x ≤ s * (b + l) + b, ∀ y ≤ s * (b + l) + b,
        x = 0 ∨ x = s * (b + l) + b ∨ y = 0 ∨ y = s * (b + l) + b → (f x y).val = (x + y) % 3) ∧
      ∀ i : Fin s × Fin s,
        (∑ k ∈ Finset.range l, if ((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b)).val + 1) % 3 =
            (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b)).val then (1 : ℤ) else -1) +
        (∑ k ∈ Finset.range l, if ((f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
            (f (i.1.val * (b + l) + b + l) (i.2.val * (b + l) + b + k + 1)).val then (1 : ℤ) else -1) -
        (∑ k ∈ Finset.range l, if ((f (i.1.val * (b + l) + b + k) (i.2.val * (b + l) + b + l)).val + 1) % 3 =
            (f (i.1.val * (b + l) + b + k + 1) (i.2.val * (b + l) + b + l)).val then (1 : ℤ) else -1) -
        (∑ k ∈ Finset.range l, if ((f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k)).val + 1) % 3 =
            (f (i.1.val * (b + l) + b) (i.2.val * (b + l) + b + k + 1)).val then (1 : ℤ) else -1) =
        6 * w i
  have hFitsChar : FitsChar l fits' := hfc
  have hans := PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.answers_iff 1 l s (fun _ => s) (fun _ => hs)
    fits' hFitsChar (fun _ => 0) (fun a a' h => absurd h (hfin1 a a')) (fun _ => by simp)
    (fun _ => cut)
    (fun _ j => if j.val = e.1.val then (-1 : ℤ) else if j.val = e.2.val then 1 else 0)
  have harg : (fun h : Fin s × Fin s =>
      ∑ j : Fin s,
        let r := (j.val + s - cut.val) % s
        let k := if false = true then s - 1 - r else r
        if h.1.val = k ∧ h.2.val = s - 1 - k then
          (if j = e.1 then (-1 : ℤ) else if j = e.2 then 1 else 0)
        else 0) =
      (fun h : Fin s × Fin s =>
      ∑ a : Fin 1, ∑ j : Fin s,
        let k := (j.val + s - cut.val) % s
        if h.1.val = 0 + k ∧ h.2.val = 0 + (s - 1 - k) then
          (if j.val = e.1.val then (-1 : ℤ) else if j.val = e.2.val then 1 else 0)
        else 0) := by
    funext h
    rw [Fin.sum_univ_one]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Fin.ext_iff]
  change (e.1 ≠ e.2 ∧ fits' _) ↔ arc s e.1.val e.2.val cut.val
  rw [harg, hans]
  by_cases hne : e.1 = e.2
  · simp [hne, arc]
  · simp only [ne_eq, hne, not_false_eq_true, true_and]
    have hfun : (fun j : Fin s => if j.val = e.1.val then (-1 : ℤ) else if j.val = e.2.val then 1 else 0) =
        (fun j : Fin s => @ite ℤ (j.val = e.1.val) (instDecidableEqNat j.val e.1.val) (-1)
          (@ite ℤ (j.val = e.2.val) (instDecidableEqNat j.val e.2.val) 1 0)) := by
      funext j
      by_cases h1 : j.val = e.1.val <;> by_cases h2 : j.val = e.2.val <;> simp [h1, h2]
    constructor
    · intro h
      have h0 := h 0
      rw [hfun] at h0
      exact (pair_adm hl cut e.1 e.2 hne).1 h0
    · intro h _
      rw [hfun]
      exact (pair_adm hl cut e.1 e.2 hne).2 h

theorem main_comb (n q t u : ℕ) (hn : 3 ≤ n) (hq : 0 < q) (hu : 0 < u) (hut : u ≤ t)
    (E : Fin q → Fin n × Fin n) :
    let Word := Fin q → Bool
    let word := fun (c : Fin n) (j : Fin q) => decide (arc n (E j).1.val (E j).2.val c.val)
    let fiber := fun (x : Word) => (Finset.univ.filter (fun c => word c = x)).card
    (∀ x, fiber x ≤ t) →
    let quota := fun (S : Finset (Fin n)) => ∀ x : Word,
      (S.filter (fun c => word c = x)).card = fiber x - (t - u)
    let bound := fun (r : ℕ) => r / t * u + (r % t - (t - u))
    (∃ S, quota S) ∧ ∀ S, quota S →
      n ≤ S.card + (Finset.univ.image word).card * (t - u) ∧
      (3 ≤ S.card → ∃ (g : Fin S.card → Fin n) (F : Fin q → Fin S.card × Fin S.card)
        (flip : Fin q → Bool),
        StrictMono g ∧ (∀ c, g c ∈ S) ∧
        (∀ j, reach S.card (F j) ≤ bound (reach n (E j))) ∧
        (∀ c j, decide (arc S.card (F j).1.val (F j).2.val c.val) = Bool.xor (word (g c) j) (flip j)) ∧
        ∀ x : Word, (Finset.univ.filter (fun c : Fin S.card =>
          ∀ j, (x j = true ↔ arc S.card (F j).1.val (F j).2.val c.val))).card ≤ u) := by
  classical
  intro Word word fiber hfiber quota bound
  constructor
  · have hsub : ∀ x : Word, ∃ T ⊆ Finset.univ.filter (fun c : Fin n => word c = x),
        T.card = fiber x - (t - u) := by
      intro x
      exact Finset.exists_subset_card_eq (Nat.sub_le (fiber x) (t - u))
    choose T hTsub hTcard using hsub
    refine ⟨Finset.univ.biUnion T, ?_⟩
    intro x
    have hfilt : (Finset.univ.biUnion T).filter (fun c => word c = x) = T x := by
      ext c
      simp only [mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨y, hy⟩, hcx⟩
        have hcy : word c = y := (mem_filter.1 (hTsub y hy)).2
        rw [← hcx, hcy]; exact hy
      · intro hcx
        exact ⟨⟨x, hcx⟩, (mem_filter.1 (hTsub x hcx)).2⟩
    rw [hfilt, hTcard x]
  · intro S hS
    constructor
    · have hpart_univ : n = ∑ x ∈ Finset.univ.image word, fiber x := by
        have h1 := Finset.card_eq_sum_card_fiberwise (f := word) (s := Finset.univ)
          (t := Finset.univ.image word) (fun c _ => mem_image_of_mem word (mem_univ c))
        simpa [fiber] using h1
      have hpart_S : S.card = ∑ x ∈ Finset.univ.image word, (S.filter (fun c => word c = x)).card := by
        exact Finset.card_eq_sum_card_fiberwise (f := word) (s := S)
          (t := Finset.univ.image word) (fun c _ => mem_image_of_mem word (mem_univ c))
      have hsum : (∑ x ∈ Finset.univ.image word, (S.filter (fun c => word c = x)).card) +
          (Finset.univ.image word).card * (t - u) =
          ∑ x ∈ Finset.univ.image word, ((fiber x - (t - u)) + (t - u)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        congr 1
        exact Finset.sum_congr rfl fun x _ => hS x
      calc n = ∑ x ∈ Finset.univ.image word, fiber x := hpart_univ
        _ ≤ ∑ x ∈ Finset.univ.image word, ((fiber x - (t - u)) + (t - u)) :=
            Finset.sum_le_sum fun x _ => by omega
        _ = (∑ x ∈ Finset.univ.image word, (S.filter (fun c => word c = x)).card) +
            (Finset.univ.image word).card * (t - u) := hsum.symm
        _ = S.card + (Finset.univ.image word).card * (t - u) := by rw [← hpart_S]
    · intro hm
      let m := S.card
      let g : Fin m → Fin n := S.orderEmbOfFin rfl
      have hg_mono : StrictMono g := (S.orderEmbOfFin rfl).strictMono
      have hg_mem : ∀ c : Fin m, g c ∈ S := fun c => S.orderEmbOfFin_mem rfl c
      have hg_surj : ∀ d ∈ S, ∃ c : Fin m, g c = d := by
        intro d hd
        have hrange : Set.range g = (S : Set (Fin n)) := S.range_orderEmbOfFin rfl
        have : d ∈ Set.range g := hrange.symm ▸ hd
        exact this
      have hg_card : ∀ (P : Fin n → Prop) [DecidablePred P],
          (Finset.univ.filter (fun c : Fin m => P (g c))).card = (S.filter P).card := by
        intro P _
        refine Finset.card_bij (fun c _ => g c) ?_ ?_ ?_
        · intro c hc
          simp only [mem_filter, mem_univ, true_and] at hc ⊢
          exact ⟨hg_mem c, hc⟩
        · intro a _ b _ h
          exact hg_mono.injective h
        · intro d hd
          simp only [mem_filter] at hd
          obtain ⟨c, rfl⟩ := hg_surj d hd.1
          exact ⟨c, by simp [hd.2], rfl⟩
      have hsub_fiber : ∀ (W : Finset (Fin n)),
          (∀ c d : Fin n, word c = word d → c ∈ W → d ∈ W) →
          (S ∩ W).card ≤ bound W.card := by
        intro W hW
        let X := W.image word
        let Y := X.filter (fun x => t - u < fiber x)
        have hSW_filt : ∀ x ∈ X, (S ∩ W).filter (fun c => word c = x) = S.filter (fun c => word c = x) := by
          intro x hx
          obtain ⟨c0, hc0W, hc0x⟩ := mem_image.1 hx
          ext c
          simp only [mem_filter, mem_inter]
          constructor
          · rintro ⟨⟨hcS, _⟩, hcx⟩; exact ⟨hcS, hcx⟩
          · rintro ⟨hcS, hcx⟩; exact ⟨⟨hcS, hW c0 c (hc0x.trans hcx.symm) hc0W⟩, hcx⟩
        have hW_filt : ∀ x ∈ X, W.filter (fun c => word c = x) = Finset.univ.filter (fun c => word c = x) := by
          intro x hx
          obtain ⟨c0, hc0W, hc0x⟩ := mem_image.1 hx
          ext c
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨_, hcx⟩; exact hcx
          · intro hcx; exact ⟨hW c0 c (hc0x.trans hcx.symm) hc0W, hcx⟩
        have hSW_card : (S ∩ W).card = ∑ x ∈ Y, (fiber x - (t - u)) := by
          have h1 := Finset.card_eq_sum_card_fiberwise (f := word) (s := S ∩ W) (t := X)
            (fun c hc => mem_image_of_mem word (mem_inter.1 hc).2)
          rw [h1]
          have h2 : ∑ x ∈ X, ((S ∩ W).filter (fun c => word c = x)).card =
              ∑ x ∈ X, (fiber x - (t - u)) :=
            Finset.sum_congr rfl fun x hx => by rw [hSW_filt x hx, hS x]
          rw [h2, ← Finset.sum_filter_add_sum_filter_not X (fun x => t - u < fiber x)]
          have h0 : ∑ x ∈ X.filter (fun x => ¬ t - u < fiber x), (fiber x - (t - u)) = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have := (mem_filter.1 hx).2; omega
          rw [h0, add_zero]
        have hW_card : W.card = ∑ x ∈ X, fiber x := by
          have h1 := Finset.card_eq_sum_card_fiberwise (f := word) (s := W) (t := X)
            (fun c hc => mem_image_of_mem word hc)
          rw [h1]
          exact Finset.sum_congr rfl fun x hx => by rw [hW_filt x hx]
        have hz1 : (S ∩ W).card ≤ Y.card * u := by
          rw [hSW_card]
          calc ∑ x ∈ Y, (fiber x - (t - u))
              ≤ ∑ _x ∈ Y, u := Finset.sum_le_sum fun x _ => by have := hfiber x; omega
            _ = Y.card * u := by rw [Finset.sum_const, smul_eq_mul]
        have hz2 : (S ∩ W).card + Y.card * (t - u) ≤ W.card := by
          rw [hSW_card, hW_card]
          have hadd : (∑ x ∈ Y, (fiber x - (t - u))) + Y.card * (t - u) = ∑ x ∈ Y, fiber x := by
            rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x hx => by
              have := (mem_filter.1 hx).2; omega
          rw [hadd]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ X)
        exact bound_step W.card t u (S ∩ W).card Y.card hut hz1 hz2
      have hex_j : ∀ j : Fin q, ∃ (e : Fin m × Fin m) (fl : Bool),
          reach m e ≤ bound (reach n (E j)) ∧
          ∀ c : Fin m, decide (arc m e.1.val e.2.val c.val) = Bool.xor (word (g c) j) fl := by
        intro j
        let A := Finset.univ.filter (fun c : Fin n => arc n (E j).1.val (E j).2.val c.val)
        let B := Finset.univ.filter (fun c : Fin n => ¬ arc n (E j).1.val (E j).2.val c.val)
        let SA := Finset.univ.filter (fun c : Fin m => arc n (E j).1.val (E j).2.val (g c).val)
        have hA_cl : ∀ c d : Fin n, word c = word d → c ∈ A → d ∈ A := by
          intro c d hcd hc
          have hj := congrFun hcd j
          simp only [A, mem_filter, mem_univ, true_and] at hc ⊢
          simp only [word, decide_eq_decide] at hj
          exact hj.1 hc
        have hB_cl : ∀ c d : Fin n, word c = word d → c ∈ B → d ∈ B := by
          intro c d hcd hc
          have hj := congrFun hcd j
          simp only [B, mem_filter, mem_univ, true_and] at hc ⊢
          simp only [word, decide_eq_decide] at hj
          exact fun hd => hc (hj.2 hd)
        have hSA_card : SA.card = (S ∩ A).card := by
          rw [hg_card (fun d => arc n (E j).1.val (E j).2.val d.val)]
          congr 1; ext d; simp [A]
        have hSAc_card : SAᶜ.card = (S ∩ B).card := by
          have h1 : SAᶜ = Finset.univ.filter (fun c : Fin m => ¬ arc n (E j).1.val (E j).2.val (g c).val) := by
            ext c; simp [SA]
          rw [h1, hg_card (fun d => ¬ arc n (E j).1.val (E j).2.val d.val)]
          congr 1; ext d; simp [B]
        have hmin_le : min SA.card SAᶜ.card ≤ bound (reach n (E j)) := by
          rw [← arc_cards n (E j)]
          change min SA.card SAᶜ.card ≤ bound (min A.card B.card)
          rcases le_total A.card B.card with hAB | hBA
          · rw [min_eq_left hAB]
            exact le_trans (min_le_left _ _) (hSA_card ▸ hsub_fiber A hA_cl)
          · rw [min_eq_right hBA]
            exact le_trans (min_le_right _ _) (hSAc_card ▸ hsub_fiber B hB_cl)
        by_cases hSA : SA.Nonempty
        · by_cases hSAc : SAᶜ.Nonempty
          · have hne : (E j).1.val ≠ (E j).2.val := by
              intro heq
              obtain ⟨c, hc⟩ := hSA
              simp [SA, arc, heq] at hc
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hconv : ∀ a ∈ SAᶜ, ∀ b ∈ SAᶜ, ∀ c : Fin m, a ≤ c → c ≤ b → c ∈ SAᶜ := by
                intro a ha b hb c hac hcb
                simp only [SA, mem_compl, mem_filter, mem_univ, true_and] at ha hb ⊢
                have hga : (E j).1.val < (g a).val ∧ (g a).val ≤ (E j).2.val := by
                  unfold arc at ha; omega
                have hgb : (E j).1.val < (g b).val ∧ (g b).val ≤ (E j).2.val := by
                  unfold arc at hb; omega
                have hle1 : (g a).val ≤ (g c).val := hg_mono.monotone hac
                have hle2 : (g c).val ≤ (g b).val := hg_mono.monotone hcb
                unfold arc; omega
              obtain ⟨e, he, hre⟩ := interval_probe m hm SAᶜ hSAc (by simpa using hSA) hconv
              refine ⟨e, true, ?_, ?_⟩
              · rw [hre, compl_compl, min_comm]; exact hmin_le
              · intro c
                have hce := he c
                simp only [SA, mem_compl, mem_filter, mem_univ, true_and] at hce
                by_cases h : arc n (E j).1.val (E j).2.val (g c).val <;> simp [word, hce, h]
            · have hconv : ∀ a ∈ SA, ∀ b ∈ SA, ∀ c : Fin m, a ≤ c → c ≤ b → c ∈ SA := by
                intro a ha b hb c hac hcb
                simp only [SA, mem_filter, mem_univ, true_and] at ha hb ⊢
                have hga : (E j).2.val < (g a).val ∧ (g a).val ≤ (E j).1.val := by
                  unfold arc at ha; omega
                have hgb : (E j).2.val < (g b).val ∧ (g b).val ≤ (E j).1.val := by
                  unfold arc at hb; omega
                have hle1 : (g a).val ≤ (g c).val := hg_mono.monotone hac
                have hle2 : (g c).val ≤ (g b).val := hg_mono.monotone hcb
                unfold arc; omega
              obtain ⟨e, he, hre⟩ := interval_probe m hm SA hSA hSAc hconv
              refine ⟨e, false, ?_, ?_⟩
              · rw [hre]; exact hmin_le
              · intro c
                have hce := he c
                simp only [SA, mem_filter, mem_univ, true_and] at hce
                by_cases h : arc n (E j).1.val (E j).2.val (g c).val <;> simp [word, hce, h]
          · let z0 : Fin m := ⟨0, by omega⟩
            refine ⟨(z0, z0), true, ?_, ?_⟩
            · simp [reach]
            · intro c
              have hc : c ∈ SA := by
                by_contra h
                exact hSAc ⟨c, by simpa using h⟩
              simp only [SA, mem_filter, mem_univ, true_and] at hc
              have h0 : ¬ arc m z0.val z0.val c.val := by simp [arc]
              simp only [word, decide_eq_false h0, decide_eq_true hc, Bool.xor_self]
        · let z0 : Fin m := ⟨0, by omega⟩
          refine ⟨(z0, z0), false, ?_, ?_⟩
          · simp [reach]
          · intro c
            have hc : c ∉ SA := fun h => hSA ⟨c, h⟩
            simp only [SA, mem_filter, mem_univ, true_and] at hc
            have h0 : ¬ arc m z0.val z0.val c.val := by simp [arc]
            simp only [word, decide_eq_false h0, decide_eq_false hc, Bool.xor_false]
      choose F flip hFreach hFxor using hex_j
      refine ⟨g, F, flip, hg_mono, hg_mem, hFreach, fun c j => hFxor j c, ?_⟩
      intro x
      let x' : Word := fun j => Bool.xor (x j) (flip j)
      have hfilt : (Finset.univ.filter (fun c : Fin m =>
          ∀ j, x j = true ↔ arc m (F j).1.val (F j).2.val c.val)) =
          Finset.univ.filter (fun c : Fin m => word (g c) = x') := by
        ext c
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h
          funext j
          have hj := hFxor j c
          have h1 : decide (arc m (F j).1.val (F j).2.val c.val) = x j := by
            by_cases ha : arc m (F j).1.val (F j).2.val c.val
            · rw [decide_eq_true ha, (h j).mpr ha]
            · rw [decide_eq_false ha]
              cases hx : x j
              · rfl
              · exact absurd ((h j).mp hx) ha
          rw [h1] at hj
          dsimp only [x']
          cases hx : x j <;> cases hf : flip j <;> cases hw : word (g c) j <;> simp_all
        · intro h j
          have hj := hFxor j c
          have h1 := congrFun h j
          dsimp only [x'] at h1
          rw [h1] at hj
          have h2 : decide (arc m (F j).1.val (F j).2.val c.val) = x j := by
            cases hx : x j <;> cases hf : flip j <;> simp_all
          rw [← h2]
          simp
      rw [hfilt, hg_card (fun d => word d = x'), hS x']
      have := hfiber x'
      omega

end PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry

namespace PEqualNP.Outside.L_lib_2732_aux

open Finset
open PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry (arc reach main_comb hit_iff_arc)

def jump {n : ℕ} (a : Fin n) (r : ℕ) : Fin n :=
  ⟨(a.val+r)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

theorem jump_val_small {n : ℕ} (a : Fin n) (r : ℕ) (h : a.val+r<n) :
    (jump a r).val = a.val+r :=
  Nat.mod_eq_of_lt h

theorem jump_val_large {n : ℕ} (a : Fin n) (r : ℕ)
    (h : n≤a.val+r) (h' : a.val+r<2*n) :
    (jump a r).val = a.val+r-n := by
  change (a.val+r)%n = _
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

theorem jump_zero {n : ℕ} (a : Fin n) : jump a 0 = a := by
  apply Fin.ext
  rw [jump_val_small _ _ (by have := a.isLt; omega)]
  omega

theorem jump_jump {n : ℕ} (a : Fin n) (r s : ℕ) :
    jump (jump a r) s = jump a (r+s) := by
  apply Fin.ext
  change (((a.val+r)%n)+s)%n = (a.val+(r+s))%n
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem jump_inj {n : ℕ} (a : Fin n) {i j : ℕ} (hi : i<n) (hj : j<n)
    (e : jump a i = jump a j) : i=j := by
  have ha := a.isLt
  have ev := congrArg Fin.val e
  by_cases h₁ : a.val+i<n <;> by_cases h₂ : a.val+j<n
  · rw [jump_val_small _ _ h₁, jump_val_small _ _ h₂] at ev
    omega
  · rw [jump_val_small _ _ h₁, jump_val_large _ _ (by omega) (by omega)] at ev
    omega
  · rw [jump_val_large _ _ (by omega) (by omega), jump_val_small _ _ h₂] at ev
    omega
  · rw [jump_val_large _ _ (by omega) (by omega),
        jump_val_large _ _ (by omega) (by omega)] at ev
    omega

def passed {n : ℕ} (u v z : Fin n) : Prop :=
  if u.val ≤ v.val then u.val ≤ z.val ∧ z.val < v.val
  else u.val ≤ z.val ∨ z.val < v.val

theorem passed_jump {n : ℕ} (a z : Fin n) {r : ℕ} (hr : r<n) :
    passed a (jump a r) z ↔ ∃ i < r, z = jump a i := by
  have ha := a.isLt
  have hz := z.isLt
  by_cases h : a.val+r<n
  · simp only [passed, jump_val_small _ _ h, show a.val ≤ a.val+r by omega, if_true]
    constructor
    · intro h'
      refine ⟨z.val-a.val, by omega, Fin.ext ?_⟩
      rw [jump_val_small _ _ (by omega)]
      omega
    · rintro ⟨i, hi, rfl⟩
      rw [jump_val_small _ _ (by omega)]
      omega
  · have e : (jump a r).val = a.val+r-n := jump_val_large _ _ (by omega) (by omega)
    simp only [passed,e,show ¬a.val≤a.val+r-n by omega,if_false]
    constructor
    · rintro (hl|hl)
      · refine ⟨z.val-a.val, by omega, Fin.ext ?_⟩
        rw [jump_val_small _ _ (by omega)]
        omega
      · refine ⟨n-a.val+z.val, by omega, Fin.ext ?_⟩
        rw [jump_val_large _ _ (by omega) (by omega)]
        omega
    · rintro ⟨i, hi, rfl⟩
      by_cases h' : a.val+i<n
      · rw [jump_val_small _ _ h']
        omega
      · rw [jump_val_large _ _ (by omega) (by omega)]
        omega

def word {q n : ℕ} (E : Fin q → Fin n × Fin n) (c : Fin n) (j : Fin q) : Bool :=
  decide (arc n (E j).1.val (E j).2.val c.val)

def endAt {q n : ℕ} (E : Fin q → Fin n × Fin n) (p : Fin q × Bool) : Fin n :=
  if p.2 then (E p.1).2 else (E p.1).1

theorem word_eq_of_passed {q n : ℕ} (E : Fin q → Fin n × Fin n) {a b : Fin n}
    (h : ∀ j, passed a b (E j).1 ↔ passed a b (E j).2) : word E a = word E b := by
  funext j
  have hj := h j
  change decide (arc n (E j).1.val (E j).2.val a.val) =
    decide (arc n (E j).1.val (E j).2.val b.val)
  rw [decide_eq_decide]
  unfold arc
  by_cases hab : a.val ≤ b.val
  · simp only [passed, if_pos hab] at hj
    omega
  · simp only [passed, if_neg hab] at hj
    omega

theorem count_words {q n : ℕ} (hq : 0<q) (E : Fin q → Fin n × Fin n) :
    (univ.image (word E)).card ≤ 2*q := by
  classical
  let A : Finset (Fin n) := univ.image (endAt E)
  have A_non : A.Nonempty := ⟨endAt E (⟨0,hq⟩,false), mem_image_of_mem _ (mem_univ _)⟩
  have hEnds (j : Fin q) : (E j).1 ∈ A ∧ (E j).2 ∈ A := by
    exact ⟨mem_image.mpr ⟨(j,false),mem_univ _,rfl⟩,
      mem_image.mpr ⟨(j,true),mem_univ _,rfl⟩⟩
  have hw : univ.image (word E) ⊆ A.image (fun a => word E (jump a 1)) := by
    intro w hw
    obtain ⟨c,_,rfl⟩ := mem_image.mp hw
    let L := A.filter (· < c)
    by_cases hL : L.Nonempty
    · let a := L.max' hL
      have ha := mem_filter.mp (L.max'_mem hL)
      have han := a.isLt
      have hc := c.isLt
      have hac : a.val<c.val := ha.2
      have hv := jump_val_small a 1 (by omega)
      refine mem_image.mpr ⟨a,ha.1,?_⟩
      apply word_eq_of_passed
      have none (z : Fin n) (hz : z ∈ A) : ¬passed (jump a 1) c z := by
        intro h
        have hz' : a.val+1 ≤ z.val ∧ z.val<c.val := by
          simpa only [passed,hv,show a.val+1≤c.val by omega,if_true] using h
        have hm : z ≤ a := L.le_max' _ (mem_filter.mpr ⟨hz,hz'.2⟩)
        change z.val ≤ a.val at hm
        omega
      exact fun j => iff_of_false (none _ (hEnds j).1) (none _ (hEnds j).2)
    · let a := A.max' A_non
      have ha : a ∈ A := A.max'_mem A_non
      have hc := c.isLt
      have han := a.isLt
      have lower (z : Fin n) (hz : z ∈ A) : c.val ≤ z.val := by
        by_contra! h
        exact hL ⟨z,mem_filter.mpr ⟨hz,h⟩⟩
      refine mem_image.mpr ⟨a,ha,?_⟩
      apply word_eq_of_passed
      have none (z : Fin n) (hz : z ∈ A) : ¬passed (jump a 1) c z := by
        have hmax : z ≤ a := A.le_max' _ hz
        change z.val ≤ a.val at hmax
        have hz' := lower z hz
        have hc' := lower a ha
        by_cases h : a.val+1<n
        · simp only [passed,jump_val_small _ _ h,show ¬a.val+1≤c.val by omega,if_false]
          omega
        · have hv := jump_val_large a 1 (by omega) (by omega)
          have hzero : (jump a 1).val=0 := by omega
          simp only [passed,hzero,Nat.zero_le,if_true,true_and]
          omega
      exact fun j => iff_of_false (none _ (hEnds j).1) (none _ (hEnds j).2)
  calc
    _ ≤ (A.image (fun a => word E (jump a 1))).card := card_le_card hw
    _ ≤ A.card := card_image_le
    _ ≤ (univ : Finset (Fin q × Bool)).card := card_image_le
    _ = 2*q := by simp [Nat.mul_comm]

theorem fibers_inj {n q : ℕ} {E : Fin q → Fin n × Fin n}
    (h : ∀ x : Fin q → Bool, (univ.filter (fun c : Fin n =>
      ∀ j, (x j = true ↔ arc n (E j).1.val (E j).2.val c.val))).card ≤ 1) :
    Function.Injective (word E) := by
  classical
  intro a b e
  apply (card_le_one.mp (h (word E a))) a _ b _
  · apply mem_filter.mpr
    exact ⟨mem_univ _,fun j => by simp [word]⟩
  · apply mem_filter.mpr
    rw [e]
    exact ⟨mem_univ _,fun j => by simp [word]⟩

theorem endpoints_bijective {q : ℕ} (hq : 3≤q) (E : Fin q → Fin (2*q) × Fin (2*q))
    (h : Function.Injective (word E)) : Function.Bijective (endAt E) := by
  classical
  have surj : Function.Surjective (endAt E) := by
    intro a
    by_contra! hn
    have closed (z : Fin (2*q)) (hz : z≠a) : ¬passed a (jump a 1) z := by
      rw [passed_jump _ _ (by omega)]
      rintro ⟨i, hi, e⟩
      have hi0 : i=0 := by omega
      subst i
      rw [jump_zero] at e
      exact hz e
    have eq : word E a = word E (jump a 1) :=
      word_eq_of_passed E (fun j => iff_of_false (closed _ (hn (j,false))) (closed _ (hn (j,true))))
    have e : jump a 0 = jump a 1 := (jump_zero a).trans (h eq)
    have hbad := jump_inj a (show 0 < 2*q by omega) (show 1 < 2*q by omega) e
    omega
  have hc : Fintype.card (Fin q × Bool) = Fintype.card (Fin (2*q)) := by simp [Nat.mul_comm]
  exact ⟨(Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj,hc⟩ |>.1, surj⟩

end PEqualNP.Outside.L_lib_2732_aux


namespace PEqualNP.Outside.L_lib_2732_aux

open Finset
open PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry (arc reach main_comb)

def distance {n : ℕ} (a b : Fin n) : ℕ := (b.val+n-a.val)%n

theorem jump_distance {n : ℕ} (a b : Fin n) : jump a (distance a b) = b := by
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  by_cases h : a.val≤b.val
  · have e : distance a b=b.val-a.val := by
      unfold distance
      rw [show b.val+n-a.val=n+(b.val-a.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [e,jump_val_small _ _ (by omega)]
    omega
  · have e : distance a b=b.val+n-a.val := Nat.mod_eq_of_lt (by omega)
    rw [e,jump_val_large _ _ (by omega) (by omega)]
    omega

theorem jump_left_inj {n r : ℕ} {a b : Fin n} (hr : r<n)
    (e : jump a r = jump b r) : a=b := by
  have ha := a.isLt
  have hb := b.isLt
  have ev := congrArg Fin.val e
  apply Fin.ext
  by_cases h₁ : a.val+r<n <;> by_cases h₂ : b.val+r<n
  · rw [jump_val_small _ _ h₁,jump_val_small _ _ h₂] at ev
    omega
  · rw [jump_val_small _ _ h₁,jump_val_large _ _ (by omega) (by omega)] at ev
    omega
  · rw [jump_val_large _ _ (by omega) (by omega),jump_val_small _ _ h₂] at ev
    omega
  · rw [jump_val_large _ _ (by omega) (by omega),jump_val_large _ _ (by omega) (by omega)] at ev
    omega

def pairAt {n : ℕ} (v : Fin n × Fin n) (a b : Fin n) : Prop :=
  (v.1=a ∧ v.2=b) ∨ (v.1=b ∧ v.2=a)

def occupies {n : ℕ} (v : Fin n × Fin n) (z : Fin n) : Prop :=
  z=v.1 ∨ z=v.2

theorem occupies_pair {n : ℕ} {v : Fin n × Fin n} {a b z : Fin n}
    (h : pairAt v a b) : occupies v z ↔ (z=a ∨ z=b) := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [occupies,h₁,h₂,or_comm]

theorem same_label {q n : ℕ} {E : Fin q → Fin n × Fin n}
    (hin : Function.Injective (endAt E)) {i j : Fin q} {a : Fin n}
    (hi : occupies (E i) a) (hj : occupies (E j) a) : i=j := by
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · exact congrArg Prod.fst (hin (show endAt E (i,false) = endAt E (j,false) from hi.symm.trans hj))
  · exact congrArg Prod.fst (hin (show endAt E (i,false) = endAt E (j,true) from hi.symm.trans hj))
  · exact congrArg Prod.fst (hin (show endAt E (i,true) = endAt E (j,false) from hi.symm.trans hj))
  · exact congrArg Prod.fst (hin (show endAt E (i,true) = endAt E (j,true) from hi.symm.trans hj))

theorem not_closed {q n : ℕ} {E : Fin q → Fin n × Fin n}
    (hw : Function.Injective (word E)) (he : Function.Injective (endAt E))
    {a : Fin n} {r : ℕ} (hr : 0<r) (hn : r<n) (J : Finset (Fin q))
    (seen : ∀ i<r, ∃ j∈J, occupies (E j) (jump a i))
    (full : ∀ j∈J, passed a (jump a r) (E j).1 ∧ passed a (jump a r) (E j).2) : False := by
  have inJ (j : Fin q) (z : Fin n) (hz : occupies (E j) z)
      (hpass : passed a (jump a r) z) : j∈J := by
    obtain ⟨i,hi,ez⟩ := (passed_jump a z hn).mp hpass
    obtain ⟨j',hj',hjz⟩ := seen i hi
    rw [ez] at hz
    have old := same_label he hz hjz
    exact old.symm ▸ hj'
  have eq : word E a = word E (jump a r) := by
    apply word_eq_of_passed E
    intro j
    constructor
    · intro hj
      exact (full j (inJ j _ (Or.inl rfl) hj)).2
    · intro hj
      exact (full j (inJ j _ (Or.inr rfl) hj)).1
  have en : jump a 0 = jump a r := (jump_zero a).trans (hw eq)
  have := jump_inj a (show 0<n by omega) hn en
  omega

theorem not_adjacent {q n : ℕ} {E : Fin q → Fin n × Fin n}
    (hw : Function.Injective (word E)) (he : Function.Injective (endAt E))
    (hn : 2<n) {j : Fin q} {a : Fin n} (hp : pairAt (E j) a (jump a 1)) : False := by
  classical
  apply not_closed hw he (show 0<2 by decide) hn {j}
  · intro i hi
    refine ⟨j,mem_singleton_self j,(occupies_pair hp).mpr ?_⟩
    have hs : i=0 ∨ i=1 := by omega
    rcases hs with rfl|rfl
    · exact Or.inl (jump_zero a)
    · exact Or.inr rfl
  · intro j' hj
    rw [mem_singleton.mp hj]
    have ha : passed a (jump a 2) a :=
      (passed_jump a a hn).mpr ⟨0,by decide,(jump_zero a).symm⟩
    have hb : passed a (jump a 2) (jump a 1) :=
      (passed_jump a (jump a 1) hn).mpr ⟨1,by decide,rfl⟩
    rcases hp with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
    · exact ⟨ha,hb⟩
    · exact ⟨hb,ha⟩

theorem not_alternating {q n : ℕ} {E : Fin q → Fin n × Fin n}
    (hw : Function.Injective (word E)) (he : Function.Injective (endAt E))
    (hn : 4<n) {j l : Fin q} {a : Fin n}
    (hj : pairAt (E j) a (jump a 2)) (hl : pairAt (E l) (jump a 1) (jump a 3)) : False := by
  classical
  apply not_closed hw he (show 0<4 by decide) hn {j,l}
  · intro i hi
    have hs : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hs with rfl|rfl|rfl|rfl
    · exact ⟨j,by simp,(occupies_pair hj).mpr (Or.inl (jump_zero a))⟩
    · exact ⟨l,by simp,(occupies_pair hl).mpr (Or.inl rfl)⟩
    · exact ⟨j,by simp,(occupies_pair hj).mpr (Or.inr rfl)⟩
    · exact ⟨l,by simp,(occupies_pair hl).mpr (Or.inr rfl)⟩
  · intro p hp
    have every (i : ℕ) (hi : i<4) : passed a (jump a 4) (jump a i) :=
      (passed_jump a _ hn).mpr ⟨i,hi,rfl⟩
    have ha : passed a (jump a 4) a := by simpa only [jump_zero] using every 0 (by decide)
    rcases mem_insert.mp hp with eq|eq
    · subst p
      rcases hj with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
      · exact ⟨ha,every 2 (by decide)⟩
      · exact ⟨every 2 (by decide),ha⟩
    · rcases mem_singleton.mp eq with rfl
      rcases hl with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
      · exact ⟨every 1 (by decide),every 3 (by decide)⟩
      · exact ⟨every 3 (by decide),every 1 (by decide)⟩

theorem short_span {q n : ℕ} {E : Fin q → Fin n × Fin n}
    (hw : Function.Injective (word E)) (he : Function.Injective (endAt E))
    (hn : 2<n) (j : Fin q) (hs : reach n (E j)≤2) :
    ∃ a : Fin n, pairAt (E j) a (jump a 2) := by
  let x := (E j).1
  let y := (E j).2
  have hxy : x≠y := by
    intro h
    have e := he (show endAt E (j,false) = endAt E (j,true) from h)
    have q := congrArg Prod.snd e
    cases q
  have both {a b : Fin n} (hab : a≠b) (hd : distance a b≤2) :
      distance a b=1 ∨ distance a b=2 := by
    have h0 : distance a b≠0 := by
      intro eq
      have e := jump_distance a b
      rw [eq,jump_zero] at e
      exact hab e
    omega
  change min (distance y x) (distance x y) ≤ 2 at hs
  rcases le_total (distance y x) (distance x y) with le|le
  · rw [min_eq_left le] at hs
    rcases both hxy.symm hs with eq|eq
    · have jx : jump y 1=x := eq ▸ jump_distance y x
      exact (not_adjacent hw he hn (show pairAt (E j) y (jump y 1) from Or.inr ⟨jx.symm,rfl⟩)).elim
    · have jx : jump y 2=x := eq ▸ jump_distance y x
      exact ⟨y,Or.inr ⟨jx.symm,rfl⟩⟩
  · rw [min_eq_right le] at hs
    rcases both hxy hs with eq|eq
    · have jy : jump x 1=y := eq ▸ jump_distance x y
      exact (not_adjacent hw he hn (show pairAt (E j) x (jump x 1) from Or.inl ⟨rfl,jy.symm⟩)).elim
    · have jy : jump x 2=y := eq ▸ jump_distance x y
      exact ⟨x,Or.inl ⟨rfl,jy.symm⟩⟩

theorem two_short_disjoint_middle {q n : ℕ} {E : Fin q → Fin n × Fin n}
    (hw : Function.Injective (word E)) (he : Function.Injective (endAt E))
    (hn : 4<n) {j l : Fin q} {a b : Fin n}
    (hj : pairAt (E j) a (jump a 2)) (hl : pairAt (E l) b (jump b 2))
    (hm : occupies (E l) (jump a 1)) : False := by
  rcases (occupies_pair hl).mp hm with e|e
  · have et : jump b 2=jump a 3 := by rw [← e,jump_jump]
    have hl' : pairAt (E l) (jump a 1) (jump a 3) := by rw [e,← et]; exact hl
    exact not_alternating hw he hn hj hl'
  · have hstart : jump b 1=a := by
      apply jump_left_inj (r:=1) (by omega)
      rw [jump_jump,show 1+1=2 by decide,← e]
    have et : jump a 2=jump b 3 := by rw [← hstart,jump_jump]
    have hj' : pairAt (E j) (jump b 1) (jump b 3) := by rw [hstart,← et]; exact hj
    exact not_alternating hw he hn hl hj'

theorem short_count {h k : ℕ} (hq : 3≤h+k)
    (E : Fin (h+k) → Fin (2*(h+k)) × Fin (2*(h+k)))
    (hw : Function.Injective (word E))
    (hs : ∀ j : Fin (h+k), h≤j.val → reach (2*(h+k)) (E j)≤2) : k≤2*h := by
  classical
  obtain ⟨he,hsurj⟩ := endpoints_bijective hq E hw
  let idS (i : Fin k) : Fin (h+k) := ⟨h+i.val,by have := i.isLt; omega⟩
  have ex (i : Fin k) : ∃ a, pairAt (E (idS i)) a (jump a 2) :=
    short_span hw he (by omega) (idS i) (hs _ (by dsimp [idS]; omega))
  choose a ha using ex
  choose p hp using fun i : Fin k => hsurj (jump (a i) 1)
  have long (i : Fin k) : (p i).1.val < h := by
    by_contra! hh
    let j := (p i).1
    have occ : occupies (E j) (jump (a i) 1) := by
      have eq := hp i
      dsimp [endAt] at eq
      cases hbit : (p i).2 <;> rw [hbit] at eq
      · exact Or.inl eq.symm
      · exact Or.inr eq.symm
    obtain ⟨b,hb⟩ := short_span hw he (by omega) j (hs j hh)
    exact two_short_disjoint_middle hw he (by omega) (ha i) hb occ
  let f (i : Fin k) : Fin h × Bool := (⟨(p i).1.val,long i⟩,(p i).2)
  have f_inj : Function.Injective f := by
    intro i j hEq
    have e1 := congrArg (fun p : Fin h × Bool => p.1.val) hEq
    have e2 := congrArg Prod.snd hEq
    have ep : p i=p j := Prod.ext (Fin.ext e1) e2
    have eq : jump (a i) 1 = jump (a j) 1 := (hp i).symm.trans (ep ▸ hp j)
    have ea := jump_left_inj (r:=1) (by omega) eq
    have occ1 := (occupies_pair (ha i)).mpr (Or.inl rfl)
    have occ2 := (occupies_pair (ha j)).mpr (Or.inl ea)
    have ei := congrArg Fin.val (same_label he occ1 occ2)
    dsimp [idS] at ei
    exact Fin.ext (by omega)
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective f f_inj

theorem compression {h k t : ℕ} (hq : 3≤h+k) (ht : 0<t)
    (E : Fin (h+k) → Fin (2*(h+k)*t) × Fin (2*(h+k)*t))
    (hs : ∀ j : Fin (h+k), h≤j.val → reach (2*(h+k)*t) (E j)≤2*t)
    (hf : ∀ x : Fin (h+k) → Bool, (univ.filter (fun c : Fin (2*(h+k)*t) =>
      ∀ j, x j=true ↔ arc (2*(h+k)*t) (E j).1.val (E j).2.val c.val)).card≤t) :
    k≤2*h := by
  classical
  let q := h+k
  let n := 2*q*t
  have hn : 3≤n := by
    have hq' : 3≤q := hq
    have hm := Nat.mul_le_mul_left (2*q) (show 1≤t by omega)
    rw [Nat.mul_one] at hm
    exact (show 3≤2*q by omega).trans hm
  have fibers (x : Fin q → Bool) : (univ.filter (fun c : Fin n => word E c=x)).card≤t := by
    have heq : (univ.filter (fun c : Fin n => word E c=x)) =
        univ.filter (fun c : Fin n => ∀ j, x j=true ↔ arc n (E j).1.val (E j).2.val c.val) := by
      ext c
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · intro eq j
        rw [← eq]
        change decide (arc n (E j).1.val (E j).2.val c.val) = true ↔
          arc n (E j).1.val (E j).2.val c.val
        simp only [decide_eq_true_eq]
      · intro eq
        funext j
        have e := (eq j).symm
        simpa only [word,decide_eq_true_eq] using
          (Bool.eq_iff_iff.mpr (trans (decide_eq_true_eq) e) :
            decide (arc n (E j).1.val (E j).2.val c.val) = x j)
    rw [heq]; exact hf x
  obtain ⟨⟨S,hS⟩,hall⟩ := main_comb n q t 1 hn (by omega) (by decide) (by omega) E fibers
  specialize hall S hS
  have hwords : (univ.image (word E)).card≤2*q := count_words (by omega) E
  have cap : S.card ≤ (univ.image (word E)).card := by
    apply card_le_card_of_injOn (word E) (fun c _ => mem_image_of_mem _ (mem_univ _))
    intro a ha b hb eq
    have hon : (S.filter (fun c => word E c=word E a)).card≤1 := by
      have hlim := fibers (word E a)
      have es := hS (word E a)
      change (S.filter (fun c => word E c=word E a)).card =
        (univ.filter (fun c : Fin n => word E c=word E a)).card-(t-1) at es
      omega
    exact card_le_one.mp hon a (mem_filter.mpr ⟨ha,rfl⟩) b (mem_filter.mpr ⟨hb,eq.symm⟩)
  have prod : n = 2*q + 2*q*(t-1) := by
    dsimp [n]
    have ex := Nat.mul_add (2*q) 1 (t-1)
    rw [Nat.mul_one,show 1+(t-1)=t by omega] at ex
    exact ex
  have hprod := Nat.mul_le_mul_right (t-1) hwords
  have exactS : S.card=2*q := by
    have le : n ≤ S.card+(univ.image (word E)).card*(t-1) := hall.1
    omega
  have exists_norm :
      ∃ F : Fin q → Fin (2*q) × Fin (2*q),
        (∀ j : Fin q, h≤j.val → reach (2*q) (F j)≤2) ∧
        ∀ x : Fin q → Bool, (univ.filter (fun c : Fin (2*q) =>
          ∀ j, x j=true ↔ arc (2*q) (F j).1.val (F j).2.val c.val)).card≤1 := by
    rw [← exactS]
    obtain ⟨g,F,flip,_,_,hreach,_,hF⟩ := hall.2 (by omega)
    refine ⟨F, ?_, hF⟩
    intro j hj
    have r := hreach j
    have hr := hs j hj
    let u := reach n (E j)
    change reach S.card (F j) ≤ u/t*1 + (u%t-(t-1)) at r
    have hm : u%t<t := Nat.mod_lt _ ht
    have hd : u/t≤2 :=
      (Nat.div_le_div_right hr).trans (by rw [Nat.mul_div_cancel _ ht])
    omega
  obtain ⟨F,hsF,hfF⟩ := exists_norm
  exact short_count hq F (fibers_inj hfF) hsF

end PEqualNP.Outside.L_lib_2732_aux

namespace PEqualNP.Outside.L_lib_2732_aux

open Finset
open PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry (arc reach)

def first (i : ℕ) : ℕ := if i=0 then 0 else 2*i-1

def last (h i : ℕ) : ℕ := if i+1=h then 2*h-1 else 2*i+2

def inside (ab : ℕ × ℕ) (c : ℕ) : Prop := ab.1 < c ∧ c ≤ ab.2

theorem initial_bounds {h i : ℕ} (hi : i<h) :
    first i < last h i ∧ last h i < 2*h ∧ last h i ≤ first i + min 3 h := by
  have spec : first i < last h i ∧ last h i < 2*h ∧
      last h i ≤ first i+3 ∧ last h i ≤ first i+h := by
    by_cases h0 : i=0
    · subst i
      simp only [first,ite_true,last,Nat.zero_add,Nat.mul_zero]
      split <;> omega
    · simp only [first,ite_eq_right h0,last]
      split <;> omega
  obtain ⟨h₁,h₂,h₃,h₄⟩ := spec
  have hmin := le_min (show last h i-first i≤3 by omega) (show last h i-first i≤h by omega)
  exact ⟨h₁,h₂,by omega⟩

theorem has_event {h r : ℕ} (hr : r<2*h) :
    ∃ i<h, first i = r ∨ last h i = r := by
  by_cases h0 : r=0
  · exact ⟨0,by omega,Or.inl (by simp [first,h0])⟩
  by_cases hen : r=2*h-1
  · refine ⟨h-1,by omega,Or.inr ?_⟩
    simp only [last,show h-1+1=h by omega,if_true]
    omega
  by_cases he : r%2=0
  · refine ⟨r/2-1,by omega,Or.inr ?_⟩
    simp only [last,show r/2-1+1≠h by omega,if_false]
    omega
  · refine ⟨(r+1)/2,by omega,Or.inl ?_⟩
    simp only [first,show (r+1)/2≠0 by omega,if_false]
    omega

theorem base_separates {h c d : ℕ} (hd : d<2*h) (hcd : c<d) :
    ∃ i<h, ¬ (inside (first i,last h i) c ↔ inside (first i,last h i) d) := by
  let i := d/2
  have hi : i<h := by dsimp [i]; omega
  have hiD : inside (first i,last h i) d := by
    change first i < d ∧ d ≤ last h i
    have half : 2*i≤d ∧ d≤2*i+1 := by dsimp [i]; omega
    by_cases h0 : i=0
    · simp only [first,ite_eq_left h0,last]
      split <;> omega
    · simp only [first,ite_eq_right h0,last]
      split <;> omega
  by_cases hc : first i < c
  · have hi0 : i≠0 := by
      intro v
      rw [first,v,if_pos rfl] at hc
      dsimp [i] at v
      omega
    have hfi : first i=2*i-1 := by simp [first,hi0]
    rw [hfi] at hc
    have hC : c=2*i := by dsimp [i] at *; omega
    have hD : d=2*i+1 := by dsimp [i] at *; omega
    have hbefore : last h (i-1)=2*i := by
      simp only [last,show i-1+1≠h by omega,if_false]
      omega
    refine ⟨i-1,by omega,?_⟩
    have insideC : inside (first (i-1), last h (i-1)) c := by
      change first (i-1) < c ∧ c ≤ last h (i-1)
      rw [hbefore]
      by_cases h'' : i-1=0 <;> simp only [first,h'',if_true,if_false] <;> omega
    intro h
    have := (h.mp insideC).2
    rw [hbefore] at this
    omega
  · exact ⟨i,hi,fun h => hc (h.mpr hiD).1⟩

def start (k r : ℕ) : ℕ := r+2*min k r

def centre (k r : ℕ) : ℕ := start k r + if r<k then 1 else 0

theorem start_mono (k : ℕ) : StrictMono (start k) := by
  intro i j hij
  have hm : min k i ≤ min k j := min_le_min_left k hij.le
  unfold start
  omega

theorem start_le_centre (k i : ℕ) : start k i ≤ centre k i := Nat.le_add_right ..

theorem centre_lt_next (k i : ℕ) : centre k i < start k (i+1) := by
  by_cases h : i<k
  · simp only [centre,if_pos h,start,min_eq_right (Nat.le_of_lt h),
      min_eq_right (show i+1≤k by omega)]
    omega
  · have hk : k ≤ i := by omega
    have hk' : k ≤ i+1 := by omega
    simp only [centre,ite_eq_right h,start,min_eq_left hk,min_eq_left hk']
    omega

theorem centre_mono (k : ℕ) : StrictMono (centre k) := by
  intro i j hij
  exact (centre_lt_next k i).trans_le
    (((start_mono k).monotone (show i+1≤j by omega)).trans (start_le_centre k j))

theorem centre_gap (k : ℕ) {i j : ℕ} (hij : i≤j) :
    centre k j - centre k i ≤ 3*(j-i) := by
  by_cases hi : i<k <;> by_cases hj : j<k
  · simp only [centre,start,if_pos hi,if_pos hj,min_eq_right hi.le,min_eq_right hj.le]
    omega
  · simp only [centre,start,if_pos hi,if_neg hj,min_eq_right hi.le,min_eq_left (show k≤j by omega)]
    omega
  · omega
  · have hki : k ≤ i := by omega
    have hkj : k ≤ j := by omega
    simp only [centre,start,ite_eq_right hi,ite_eq_right hj,min_eq_left hki,min_eq_left hkj]
    omega

theorem at_start (k i j r : ℕ) :
    inside (centre k i,centre k j) (start k r) ↔ inside (i,j) r := by
  change (centre k i < start k r ∧ start k r ≤ centre k j) ↔ (i<r ∧ r≤j)
  have low : centre k i < start k r ↔ i<r := by
    constructor
    · intro h
      by_contra! hr
      exact (not_lt_of_ge (((start_mono k).monotone hr).trans (start_le_centre k i))) h
    · intro h
      exact (centre_lt_next k i).trans_le ((start_mono k).monotone (by omega))
  have high : start k r ≤ centre k j ↔ r≤j := by
    constructor
    · intro h
      by_contra! hr
      exact (not_lt_of_ge h) ((centre_lt_next k j).trans_le ((start_mono k).monotone (by omega)))
    · intro h
      exact ((start_mono k).monotone h).trans (start_le_centre k j)
  exact and_congr low high

def placed (h k i : ℕ) : ℕ × ℕ :=
  if i<h then (centre k (first i),centre k (last h i))
  else (3*(i-h),3*(i-h)+2)

theorem placed_bound {h k i : ℕ} (hk : k≤2*h) (hi : i<h+k) :
    (placed h k i).1 < (placed h k i).2 ∧ (placed h k i).2 < 2*(h+k) ∧
    (placed h k i).2-(placed h k i).1 ≤ (if i<h then 3*min 3 h else 2) := by
  by_cases he : i<h
  · obtain ⟨hab,hb,hspan⟩ := initial_bounds he
    simp only [placed,if_pos he]
    refine ⟨centre_mono k hab, ?_, ?_⟩
    · have toEnd : centre k (last h i) < start k (2*h) :=
        (centre_lt_next k _).trans_le ((start_mono k).monotone (by omega))
      simpa only [start,min_eq_left hk, Nat.mul_add] using toEnd
    · exact (centre_gap k hab.le).trans (by omega)
  · simp only [placed,if_neg he]
    omega

theorem a_block {h k c : ℕ} (hk : k≤2*h) (hc : c<2*(h+k))
    (hshort : ∀ i<k, ¬ inside (3*i,3*i+2) c) :
    ∃ r<2*h, c=start k r := by
  by_cases h : c<3*k
  · let r := c/3
    have hr : r<k := by dsimp [r]; omega
    have hmod : c%3=0 := by
      by_contra! hne
      exact hshort r hr (by change 3*r<c ∧ c≤3*r+2; dsimp [r]; omega)
    refine ⟨r,by omega,?_⟩
    simp only [start,min_eq_right hr.le]
    dsimp [r]
    omega
  · let r := c-2*k
    have hr : k≤r := by dsimp [r]; omega
    refine ⟨r,by dsimp [r]; omega,?_⟩
    simp only [start,min_eq_left hr]
    dsimp [r]
    omega

theorem placed_separates {h k c d : ℕ} (hk : k≤2*h) (hc : c<2*(h+k)) (hd : d<2*(h+k))
    (hlt : c<d)
    (e : ∀ j<h+k, inside (placed h k j) c ↔ inside (placed h k j) d) : False := by
  by_cases hs : ∃ i<k, inside (3*i,3*i+2) c
  · obtain ⟨i,hi,hic⟩ := hs
    have same := e (h+i) (by omega)
    simp only [placed,show ¬h+i<h by omega,if_false, Nat.add_sub_cancel_left] at same
    have hid := same.mp hic
    change 3*i<c ∧ c≤3*i+2 at hic
    change 3*i<d ∧ d≤3*i+2 at hid
    have ec : c=3*i+1 := by omega
    have ed : d=3*i+2 := by omega
    have mi : centre k i=c := by simp only [centre,start,if_pos hi,min_eq_right hi.le,ec]; omega
    obtain ⟨j,hj,hj'⟩ := has_event (show i<2*h by omega)
    have eq := e j (by omega)
    simp only [placed,if_pos hj] at eq
    have hab := centre_mono k (initial_bounds hj).1
    rcases hj' with l|r
    · have he : centre k (first j)=c := by rw [l,mi]
      rw [show inside (centre k (first j),centre k (last h j)) c ↔ False by
        change (centre k (first j)<c ∧ _) ↔ False
        rw [he]; simp, false_iff] at eq
      exact eq ⟨by simpa [he] using hlt, by omega⟩
    · have he : centre k (last h j)=c := by rw [r,mi]
      have act : inside (centre k (first j),centre k (last h j)) c := ⟨by omega,by omega⟩
      have n := (eq.mp act).2
      change d≤centre k (last h j) at n
      omega
  · have hsC : ∀ i<k, ¬inside (3*i,3*i+2) c := fun i hi hc' => hs ⟨i,hi,hc'⟩
    have hsD : ∀ i<k, ¬inside (3*i,3*i+2) d := by
      intro i hi hd'
      have same := e (h+i) (by omega)
      simp only [placed,show ¬h+i<h by omega,if_false,Nat.add_sub_cancel_left] at same
      exact hsC i hi (same.mpr hd')
    obtain ⟨a,ha,ra⟩ := a_block hk hc hsC
    obtain ⟨b,hb,rb⟩ := a_block hk hd hsD
    have hab : a<b := by
      by_contra! hh
      rw [ra,rb] at hlt
      exact (not_lt_of_ge ((start_mono k).monotone hh)) hlt
    obtain ⟨j,hj,hn⟩ := base_separates hb hab
    have eq := e j (by omega)
    simp only [ra,rb,placed,if_pos hj,at_start] at eq
    exact hn eq

def lifted (t p : ℕ) : ℕ := (p+1)*t-1

theorem lifted_lt {t : ℕ} (ht : 0<t) (p c : ℕ) : lifted t p < c ↔ p < c/t := by
  have hpos : 0 < (p+1)*t := by positivity
  unfold lifted
  rw [show (p+1)*t-1<c ↔ (p+1)*t≤c by omega, ← Nat.le_div_iff_mul_le ht]
  omega

theorem lifted_le {t : ℕ} (ht : 0<t) (p c : ℕ) : c ≤ lifted t p ↔ c/t ≤ p := by
  simpa only [not_lt] using not_congr (lifted_lt ht p c)

theorem mk_batch {h k t : ℕ} (hk : k≤2*h) (ht : 0<t) :
    ∃ E : Fin (h+k) → Fin (2*(h+k)*t) × Fin (2*(h+k)*t),
      (∀ j, reach (2*(h+k)*t) (E j) ≤ if j.val<h then 3*(min 3 h)*t else 2*t) ∧
      ∀ x : Fin (h+k) → Bool, (univ.filter (fun c : Fin (2*(h+k)*t) =>
        ∀ j, (x j = true ↔ arc (2*(h+k)*t) (E j).1.val (E j).2.val c.val))).card ≤ t := by
  classical
  let s := 2*(h+k)*t
  have bound (p : ℕ) (hp : p<2*(h+k)) : lifted t p < s := by
    have he : (p+1)*t ≤ s := Nat.mul_le_mul_right t (by omega)
    have hn : 0 < (p+1)*t := by positivity
    dsimp [lifted]
    omega
  let E : Fin (h+k) → Fin s × Fin s := fun j =>
    let pp := placed h k j.val
    let hb := placed_bound hk j.isLt
    (⟨lifted t pp.2,bound _ hb.2.1⟩, ⟨lifted t pp.1,bound _ (hb.1.trans hb.2.1)⟩)
  have ordered (j : Fin (h+k)) : (E j).2.val < (E j).1.val := by
    have hp := (placed_bound hk j.isLt).1
    change lifted t (placed h k j.val).1 < lifted t (placed h k j.val).2
    unfold lifted
    have he : ((placed h k j.val).1+1)*t < ((placed h k j.val).2+1)*t :=
      Nat.mul_lt_mul_of_pos_right (by omega) ht
    have hl : 0<((placed h k j.val).1+1)*t := by positivity
    omega
  have code (j : Fin (h+k)) (c : Fin s) :
      arc s (E j).1.val (E j).2.val c.val ↔ inside (placed h k j.val) (c.val/t) := by
    have he := ordered j
    have hb : (E j).1.val ≠ (E j).2.val := by omega
    have ha : ¬(E j).1.val < (E j).2.val := by omega
    unfold arc
    simp only [hb,ne_eq,not_false_eq_true,ha,false_and,false_or,he,true_and]
    change (lifted t (placed h k j.val).1<c.val ∧ c.val≤lifted t (placed h k j.val).2) ↔ _
    rw [lifted_lt ht,lifted_le ht]
    rfl
  refine ⟨E, ?_, ?_⟩
  · intro j
    have hs := (E j).1.isLt
    have he := ordered j
    have hx : ((E j).1.val+s-(E j).2.val)%s = (E j).1.val-(E j).2.val := by
      rw [show (E j).1.val+s-(E j).2.val=s+((E j).1.val-(E j).2.val) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    unfold reach
    apply (min_le_left _ _).trans
    rw [hx]
    have hd : (E j).1.val - (E j).2.val =
        ((placed h k j.val).2 - (placed h k j.val).1)*t := by
      dsimp [E,lifted]
      rw [Nat.sub_mul]
      have hp1 : 0<((placed h k j.val).1+1)*t := by positivity
      have hp2 : 0<((placed h k j.val).2+1)*t := by positivity
      simp only [Nat.add_mul,one_mul] at hp1 hp2 ⊢
      omega
    rw [hd]
    have hg := Nat.mul_le_mul_right t (placed_bound hk j.isLt).2.2
    split <;> rename_i hv <;> simpa [hv,Nat.mul_assoc] using hg
  · intro x
    let S := univ.filter (fun c : Fin s => ∀ j, x j = true ↔ arc s (E j).1.val (E j).2.val c.val)
    change S.card ≤ t
    rw [← Fintype.card_fin t, ← card_univ]
    apply card_le_card_of_injOn (fun c : Fin s => (⟨c.val % t,Nat.mod_lt _ ht⟩ : Fin t))
      (fun _ _ => mem_univ _)
    intro a ha b hb eq
    have qa : a.val/t<2*(h+k) := (Nat.div_lt_iff_lt_mul ht).mpr a.isLt
    have qb : b.val/t<2*(h+k) := (Nat.div_lt_iff_lt_mul ht).mpr b.isLt
    have same (j : ℕ) (hj : j<h+k) :
        inside (placed h k j) (a.val/t) ↔ inside (placed h k j) (b.val/t) :=
      (code ⟨j,hj⟩ a).symm.trans
        (((mem_filter.mp ha).2 ⟨j,hj⟩).symm.trans
          (((mem_filter.mp hb).2 ⟨j,hj⟩).trans (code ⟨j,hj⟩ b)))
    have Q : a.val/t=b.val/t := by
      rcases lt_trichotomy (a.val/t) (b.val/t) with h|h|h
      · exact (placed_separates hk qa qb h same).elim
      · exact h
      · exact (placed_separates hk qb qa h (fun j hj => (same j hj).symm)).elim
    apply Fin.ext
    have R := congrArg Fin.val eq
    change a.val % t=b.val % t at R
    have ha' := Nat.mod_add_div a.val t
    have hb' := Nat.mod_add_div b.val t
    rw [Q,R] at ha'
    omega

end PEqualNP.Outside.L_lib_2732_aux


namespace PEqualNP.Outside.L_lib_2732_aux

open Finset
open PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry (arc reach arc_cards)

theorem total_reach {n : ℕ} (e : Fin n × Fin n) : 2 * reach n e ≤ n := by
  let A := (univ : Finset (Fin n)).filter (fun c => arc n e.1.val e.2.val c.val)
  have hc : Aᶜ = (univ : Finset (Fin n)).filter (fun c => ¬arc n e.1.val e.2.val c.val) := by
    ext c
    simp [A]
  have hsum : A.card + Aᶜ.card = n := by simp
  have hmin : min A.card Aᶜ.card = reach n e := by
    rw [hc]
    exact arc_cards n e
  rw [← hmin]
  have hl : min A.card Aᶜ.card ≤ A.card := min_le_left .. 
  have hr : min A.card Aᶜ.card ≤ Aᶜ.card := min_le_right ..
  omega

end PEqualNP.Outside.L_lib_2732_aux

theorem PEqualNP.Outside.L_lib_2732 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  let bank := fun (q t : ℕ) (allow : (Fin q → ℕ) → Prop) =>
    let s := 2*q*t
    ∃ E : Fin q → Fin s × Fin s,
      allow (fun j => reach s (E j)) ∧
      ∀ x : Fin q → Bool, (Finset.univ.filter (fun c : Fin s =>
        ∀ j, (x j = true ↔ hit s c (E j)))).card ≤ t
  ∀ h k t : ℕ, 3 ≤ h+k → 0 < t →
    let works := fun (R : ℕ) => bank (h+k) t (fun v =>
      ∀ j, v j ≤ if j.val < h then R else 2*t)
    (works ((h+k)*t) ↔ k ≤ 2*h) ∧
      (works (3*(min 3 h)*t) ↔ k ≤ 2*h)) := by
  classical
  intro b l hb hl hit reach bank h k t hq ht works
  let q := h+k
  let s := 2*q*t
  have hn : 2 ≤ s := by
    have hq' : 3≤q := hq
    have hm := Nat.mul_le_mul_left (2*q) (show 1≤t by omega)
    rw [Nat.mul_one] at hm
    exact (show 2≤2*q by omega).trans hm
  have hitArc (c : Fin s) (e : Fin s × Fin s) :
      hit s c e ↔ PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.arc s e.1.val e.2.val c.val :=
    PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.hit_iff_arc b l s hb hl hn c e
  let hitSet (E : Fin q → Fin s × Fin s) (x : Fin q → Bool) : Finset (Fin s) :=
      @Finset.filter (Fin s) (fun c => ∀ j, x j=true ↔ hit s c (E j))
        (fun _ => Classical.propDecidable _) Finset.univ
  have filters (E : Fin q → Fin s × Fin s) (x : Fin q → Bool) :
      (hitSet E x).card =
      ((Finset.univ : Finset (Fin s)).filter
        (fun c => ∀ j, x j=true ↔ PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.arc s
          (E j).1.val (E j).2.val c.val)).card := by
    congr 1
    ext c
    simp only [hitSet,Finset.mem_filter,Finset.mem_univ,true_and]
    simp_rw [hitArc]
  have necessary (R : ℕ) (proof : works R) : k≤2*h := by
    obtain ⟨E,hr,hf⟩ := proof
    apply PEqualNP.Outside.L_lib_2732_aux.compression hq ht E
    · intro j hj
      have hreach := hr j
      simp only [ite_eq_right (not_lt.mpr hj)] at hreach
      exact hreach
    · intro x
      rw [← filters E x]
      exact hf x
  have sufficient (hk : k≤2*h) : works (q*t) ∧ works (3*min 3 h*t) := by
    obtain ⟨E,hr,hf⟩ := PEqualNP.Outside.L_lib_2732_aux.mk_batch hk ht
    have same (x : Fin q → Bool) : (hitSet E x).card≤t :=
      (filters E x).trans_le (hf x)
    constructor
    · refine ⟨E,?_,same⟩
      intro j
      by_cases hj : j.val<h
      · simp only [ite_eq_left hj]
        have ht' := PEqualNP.Outside.L_lib_2732_aux.total_reach (E j)
        change 2 * PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.reach s (E j) ≤ s at ht'
        have hs : s=2*(q*t) := Nat.mul_assoc _ _ _
        change PEqualNP.Outside.L_lib_2732_aux.IntervalGeometry.reach s (E j) ≤ q*t
        omega
      · simp only [ite_eq_right hj]
        have hreach := hr j
        simp only [ite_eq_right hj] at hreach
        exact hreach
    · refine ⟨E,?_,same⟩
      intro j
      have hreach := hr j
      by_cases hj : j.val<h
      · simp only [ite_eq_left hj] at hreach ⊢
        exact hreach
      · simp only [ite_eq_right hj] at hreach ⊢
        exact hreach
  exact ⟨⟨necessary _,fun hk => (sufficient hk).1⟩,⟨necessary _,fun hk => (sufficient hk).2⟩⟩

