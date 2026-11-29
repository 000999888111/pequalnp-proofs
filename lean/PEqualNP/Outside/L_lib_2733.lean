import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2733.Geo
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

end PEqualNP.Outside.L_lib_2733.Geo

namespace PEqualNP.Outside.L_lib_2733.Geo.General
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

end PEqualNP.Outside.L_lib_2733.Geo.General

namespace PEqualNP.Outside.L_lib_2733.Geo.Several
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

end PEqualNP.Outside.L_lib_2733.Geo.Several

namespace PEqualNP.Outside.L_lib_2733
open PEqualNP.Outside.L_lib_2733.Geo PEqualNP.Outside.L_lib_2733.Geo.General PEqualNP.Outside.L_lib_2733.Geo.Several in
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

end PEqualNP.Outside.L_lib_2733

namespace PEqualNP.Outside.L_lib_2733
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
end PEqualNP.Outside.L_lib_2733

namespace PEqualNP.Outside.L_lib_2733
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

end PEqualNP.Outside.L_lib_2733

namespace PEqualNP.Outside.L_lib_2733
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

end PEqualNP.Outside.L_lib_2733

namespace PEqualNP.Outside.L_lib_2733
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

end PEqualNP.Outside.L_lib_2733

namespace PEqualNP.Outside.L_lib_2733
open Finset PEqualNP.Outside.L_lib_2733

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
  have hfc := PEqualNP.Outside.L_lib_2733.fits_char s b l hspos hb hl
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
  have hans := PEqualNP.Outside.L_lib_2733.answers_iff 1 l s (fun _ => s) (fun _ => hs)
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

end PEqualNP.Outside.L_lib_2733

namespace PEqualNP.Outside.L_lib_2733
open Finset

def fd (m a x : ℕ) : ℕ := (x + m - a) % m

theorem fd_spec {m a x : ℕ} (ha : a < m) (hx : x < m) :
    (a ≤ x ∧ fd m a x = x - a) ∨ (x < a ∧ fd m a x = x + m - a) := by
  unfold fd
  rcases Nat.lt_or_ge x a with h | h
  · right; exact ⟨h, Nat.mod_eq_of_lt (by omega)⟩
  · left; refine ⟨h, ?_⟩
    rw [show x + m - a = (x - a) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem mod_spec {m y : ℕ} (hy : y < 2 * m) :
    (y < m ∧ y % m = y) ∨ (m ≤ y ∧ y % m = y - m) := by
  rcases Nat.lt_or_ge y m with h | h
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · right; refine ⟨h, ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

def rc (m a b : ℕ) : ℕ := min (fd m b a) (fd m a b)

structure Good (q : ℕ) (a b : Fin q → ℕ) : Prop where
  ba : ∀ j, a j < 2 * q
  bb : ∀ j, b j < 2 * q
  ab : ∀ j j', a j ≠ b j'
  aa : ∀ j j', a j = a j' → j = j'
  bb' : ∀ j j', b j = b j' → j = j'
  sep : ∀ k k', k < k' → k' < 2 * q →
    ∃ j, ¬((k ≤ a j ∧ a j < k') ↔ (k ≤ b j ∧ b j < k'))

theorem Good.ne4 {q : ℕ} {a b : Fin q → ℕ} (G : Good q a b) {j j' : Fin q} (h : j' ≠ j) :
    a j' ≠ a j ∧ a j' ≠ b j ∧ b j' ≠ a j ∧ b j' ≠ b j :=
  ⟨fun e => h (G.aa _ _ e), G.ab _ _, fun e => G.ab _ _ e.symm, fun e => h (G.bb' _ _ e)⟩

theorem Good.own {q : ℕ} {a b : Fin q → ℕ} (G : Good q a b) (j j' : Fin q)
    (h : a j' = a j ∨ a j' = b j ∨ b j' = a j ∨ b j' = b j) : j' = j := by
  rcases h with h | h | h | h
  · exact G.aa _ _ h
  · exact absurd h (G.ab _ _)
  · exact absurd h.symm (G.ab _ _)
  · exact G.bb' _ _ h

theorem Good.surj {q : ℕ} {a b : Fin q → ℕ} (G : Good q a b) (x : ℕ) (hx : x < 2 * q) :
    ∃ j, a j = x ∨ b j = x := by
  let f : Fin q × Bool → Fin (2 * q) := fun p =>
    cond p.2 ⟨b p.1, G.bb p.1⟩ ⟨a p.1, G.ba p.1⟩
  have hinj : Function.Injective f := by
    rintro ⟨j, s⟩ ⟨j', s'⟩ h
    cases s <;> cases s'
    · have h' : a j = a j' := congrArg Fin.val h
      rw [G.aa _ _ h']
    · have h' : a j = b j' := congrArg Fin.val h
      exact absurd h' (G.ab _ _)
    · have h' : b j = a j' := congrArg Fin.val h
      exact absurd h'.symm (G.ab _ _)
    · have h' : b j = b j' := congrArg Fin.val h
      rw [G.bb' _ _ h']
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, by simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm]⟩
  obtain ⟨⟨j, s⟩, hj⟩ := hbij.2 ⟨x, hx⟩
  cases s
  · have h' : a j = x := congrArg Fin.val hj
    exact ⟨j, Or.inl h'⟩
  · have h' : b j = x := congrArg Fin.val hj
    exact ⟨j, Or.inr h'⟩

theorem Good.sepC {q : ℕ} {a b : Fin q → ℕ} (G : Good q a b) (s0 d : ℕ) (hs : s0 < 2 * q)
    (hd : 0 < d) (hd' : d < 2 * q) :
    ∃ j, ¬(fd (2 * q) s0 (a j) < d ↔ fd (2 * q) s0 (b j) < d) := by
  rcases Nat.lt_or_ge (s0 + d) (2 * q) with h | h
  · obtain ⟨j, hj⟩ := G.sep s0 (s0 + d) (by omega) h
    refine ⟨j, fun H => hj ?_⟩
    have g1 := G.ba j
    have g2 := G.bb j
    have h1 := fd_spec hs g1
    have h2 := fd_spec hs g2
    constructor <;> intro <;> omega
  · obtain ⟨j, hj⟩ := G.sep (s0 + d - 2 * q) s0 (by omega) hs
    refine ⟨j, fun H => hj ?_⟩
    have g1 := G.ba j
    have g2 := G.bb j
    have h1 := fd_spec hs g1
    have h2 := fd_spec hs g2
    constructor <;> intro <;> omega

theorem Good.inj {q : ℕ} {a b : Fin q → ℕ} (G : Good q a b) (k k' : ℕ) (hk : k < 2 * q)
    (hk' : k' < 2 * q)
    (H : ∀ j, arc (2 * q) (a j) (b j) k ↔ arc (2 * q) (a j) (b j) k') : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨j, hj⟩ := G.sep k k' h hk'
    have hH := H j
    have hne' := G.ab j j
    have g1 := G.ba j
    have g2 := G.bb j
    unfold arc at hH
    apply hj
    constructor <;> intro <;> omega
  · obtain ⟨j, hj⟩ := G.sep k' k h hk
    have hH := H j
    have hne' := G.ab j j
    have g1 := G.ba j
    have g2 := G.bb j
    unfold arc at hH
    apply hj
    constructor <;> intro <;> omega

theorem Good.L1 {q : ℕ} {a b : Fin q → ℕ} (G : Good q a b) (hq : 2 ≤ q) (j : Fin q) :
    2 ≤ rc (2 * q) (a j) (b j) := by
  by_contra hlt
  have hne := G.ab j j
  have haj := G.ba j
  have hbj := G.bb j
  have h1 := fd_spec haj hbj
  have h2 := fd_spec hbj haj
  have h0 := fd_spec haj haj
  have h0' := fd_spec hbj hbj
  unfold rc at hlt
  rcases (by omega : fd (2 * q) (a j) (b j) = 1 ∨ fd (2 * q) (b j) (a j) = 1) with hc | hc
  · obtain ⟨j', hj'⟩ := G.sepC (a j) 2 haj (by omega) (by omega)
    apply hj'
    have g1 := G.ba j'
    have g2 := G.bb j'
    have h3 := fd_spec haj g1
    have h4 := fd_spec haj g2
    by_cases e : j' = j
    · have t1 : a j' = a j := by rw [e]
      have t2 : b j' = b j := by rw [e]
      constructor <;> intro <;> omega
    · obtain ⟨n1, n2, n3, n4⟩ := G.ne4 e
      constructor <;> intro <;> omega
  · obtain ⟨j', hj'⟩ := G.sepC (b j) 2 hbj (by omega) (by omega)
    apply hj'
    have g1 := G.ba j'
    have g2 := G.bb j'
    have h3 := fd_spec hbj g1
    have h4 := fd_spec hbj g2
    by_cases e : j' = j
    · have t1 : a j' = a j := by rw [e]
      have t2 : b j' = b j := by rw [e]
      constructor <;> intro <;> omega
    · obtain ⟨n1, n2, n3, n4⟩ := G.ne4 e
      constructor <;> intro <;> omega

def Flank (m p r z : ℕ) : Prop :=
  (fd m p z = 1 ∧ fd m z r = 1) ∨ (fd m r z = 1 ∧ fd m z p = 1)

theorem out4 {m p0 p1 p2 p3 u : ℕ} (h0 : p0 < m) (h1 : p1 < m) (h2 : p2 < m) (h3 : p3 < m)
    (hu : u < m) (f1 : fd m p0 p1 = 1) (f2 : fd m p0 p2 = 2) (f3 : fd m p0 p3 = 3)
    (n : u ≠ p0 ∧ u ≠ p1 ∧ u ≠ p2 ∧ u ≠ p3) : 4 ≤ fd m p0 u := by
  have e1 := fd_spec h0 h1
  have e2 := fd_spec h0 h2
  have e3 := fd_spec h0 h3
  have e4 := fd_spec h0 hu
  omega

theorem Good.closed4 {q : ℕ} {a b : Fin q → ℕ} (G : Good q a b) (hq : 3 ≤ q) (j j' : Fin q)
    (p0 p1 p2 p3 : ℕ) (h0 : p0 < 2 * q) (h1 : p1 < 2 * q) (h2 : p2 < 2 * q) (h3 : p3 < 2 * q)
    (f1 : fd (2 * q) p0 p1 = 1) (f2 : fd (2 * q) p0 p2 = 2) (f3 : fd (2 * q) p0 p3 = 3)
    (hj : (a j = p0 ∨ a j = p1 ∨ a j = p2 ∨ a j = p3) ∧ (b j = p0 ∨ b j = p1 ∨ b j = p2 ∨ b j = p3))
    (hj' : (a j' = p0 ∨ a j' = p1 ∨ a j' = p2 ∨ a j' = p3) ∧
      (b j' = p0 ∨ b j' = p1 ∨ b j' = p2 ∨ b j' = p3))
    (hall : ∀ u, (u = p0 ∨ u = p1 ∨ u = p2 ∨ u = p3) → (u = a j ∨ u = b j ∨ u = a j' ∨ u = b j')) :
    False := by
  have f0 : fd (2 * q) p0 p0 = 0 := by
    have := fd_spec h0 h0
    omega
  have B : ∀ u, (u = p0 ∨ u = p1 ∨ u = p2 ∨ u = p3) → fd (2 * q) p0 u < 4 := by
    intro u hu
    rcases hu with h | h | h | h <;> rw [h] <;> omega
  obtain ⟨j'', hj''⟩ := G.sepC p0 4 h0 (by omega) (by omega)
  apply hj''
  by_cases c1 : j'' = j
  · rw [c1]
    exact ⟨fun _ => B _ hj.2, fun _ => B _ hj.1⟩
  by_cases c2 : j'' = j'
  · rw [c2]
    exact ⟨fun _ => B _ hj'.2, fun _ => B _ hj'.1⟩
  obtain ⟨n1, n2, n3, n4⟩ := G.ne4 c1
  obtain ⟨n5, n6, n7, n8⟩ := G.ne4 c2
  have A1 : 4 ≤ fd (2 * q) p0 (a j'') := by
    refine out4 h0 h1 h2 h3 (G.ba j'') f1 f2 f3 ⟨?_, ?_, ?_, ?_⟩
    · intro e; rcases hall p0 (Or.inl rfl) with h | h | h | h
      · exact n1 (e.trans h)
      · exact n2 (e.trans h)
      · exact n5 (e.trans h)
      · exact n6 (e.trans h)
    · intro e; rcases hall p1 (Or.inr (Or.inl rfl)) with h | h | h | h
      · exact n1 (e.trans h)
      · exact n2 (e.trans h)
      · exact n5 (e.trans h)
      · exact n6 (e.trans h)
    · intro e; rcases hall p2 (Or.inr (Or.inr (Or.inl rfl))) with h | h | h | h
      · exact n1 (e.trans h)
      · exact n2 (e.trans h)
      · exact n5 (e.trans h)
      · exact n6 (e.trans h)
    · intro e; rcases hall p3 (Or.inr (Or.inr (Or.inr rfl))) with h | h | h | h
      · exact n1 (e.trans h)
      · exact n2 (e.trans h)
      · exact n5 (e.trans h)
      · exact n6 (e.trans h)
  have A2 : 4 ≤ fd (2 * q) p0 (b j'') := by
    refine out4 h0 h1 h2 h3 (G.bb j'') f1 f2 f3 ⟨?_, ?_, ?_, ?_⟩
    · intro e; rcases hall p0 (Or.inl rfl) with h | h | h | h
      · exact n3 (e.trans h)
      · exact n4 (e.trans h)
      · exact n7 (e.trans h)
      · exact n8 (e.trans h)
    · intro e; rcases hall p1 (Or.inr (Or.inl rfl)) with h | h | h | h
      · exact n3 (e.trans h)
      · exact n4 (e.trans h)
      · exact n7 (e.trans h)
      · exact n8 (e.trans h)
    · intro e; rcases hall p2 (Or.inr (Or.inr (Or.inl rfl))) with h | h | h | h
      · exact n3 (e.trans h)
      · exact n4 (e.trans h)
      · exact n7 (e.trans h)
      · exact n8 (e.trans h)
    · intro e; rcases hall p3 (Or.inr (Or.inr (Or.inr rfl))) with h | h | h | h
      · exact n3 (e.trans h)
      · exact n4 (e.trans h)
      · exact n7 (e.trans h)
      · exact n8 (e.trans h)
  exact ⟨fun h => absurd h (Nat.not_lt.2 A1), fun h => absurd h (Nat.not_lt.2 A2)⟩

theorem Good.L2core {q : ℕ} {a b : Fin q → ℕ} (G : Good q a b) (hq : 3 ≤ q) (j j' : Fin q)
    (x y z w : ℕ)
    (hxy : (a j = x ∧ b j = y) ∨ (a j = y ∧ b j = x)) (h2 : fd (2 * q) x y = 2)
    (hzw : (a j' = z ∧ b j' = w) ∨ (a j' = w ∧ b j' = z)) (hz : fd (2 * q) x z = 1) :
    fd (2 * q) z w ≠ 2 ∧ fd (2 * q) w z ≠ 2 := by
  have b1 := G.ba j
  have b2 := G.bb j
  have b3 := G.ba j'
  have b4 := G.bb j'
  have hx : x < 2 * q := by omega
  have hy : y < 2 * q := by omega
  have hz' : z < 2 * q := by omega
  have hw : w < 2 * q := by omega
  constructor
  · intro hc
    have fxw : fd (2 * q) x w = 3 := by
      have e3 := fd_spec hx hz'
      have e4 := fd_spec hx hw
      have e5 := fd_spec hz' hw
      omega
    exact G.closed4 hq j j' x z y w hx hz' hy hw hz h2 fxw (by omega) (by omega)
      (fun u hu => by omega)
  · intro hc
    have e3 := fd_spec hx hz'
    have e4 := fd_spec hw hx
    have e5 := fd_spec hw hz'
    have e6 := fd_spec hw hy
    have e7 := fd_spec hx hy
    have g1 : fd (2 * q) w x = 1 := by omega
    have g2 : fd (2 * q) w z = 2 := hc
    have g3 : fd (2 * q) w y = 3 := by omega
    clear e3 e4 e5 e6 e7
    exact G.closed4 hq j j' w x z y hw hx hz' hy g1 g2 g3 (by omega) (by omega)
      (fun u hu => by omega)

theorem Good.mid {q : ℕ} {a b : Fin q → ℕ} (G : Good q a b) (hq : 3 ≤ q) (j : Fin q)
    (h2 : rc (2 * q) (a j) (b j) ≤ 2) :
    ∃ j', (Flank (2 * q) (a j) (b j) (a j') ∨ Flank (2 * q) (a j) (b j) (b j')) ∧
      3 ≤ rc (2 * q) (a j') (b j') := by
  have hL := G.L1 (by omega) j
  have haj := G.ba j
  have hbj := G.bb j
  have s1 := fd_spec haj hbj
  have s2 := fd_spec hbj haj
  have key : ∀ x y, ((a j = x ∧ b j = y) ∨ (a j = y ∧ b j = x)) → fd (2 * q) x y = 2 →
      ∃ j', (Flank (2 * q) x y (a j') ∨ Flank (2 * q) x y (b j')) ∧
        3 ≤ rc (2 * q) (a j') (b j') := by
    intro x y hxy hf
    have hx : x < 2 * q := by omega
    have hy : y < 2 * q := by omega
    have hm := mod_spec (m := 2 * q) (y := x + 1) (by omega)
    have hzlt : (x + 1) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
    obtain ⟨j', hj'⟩ := G.surj _ hzlt
    have hL' := G.L1 (by omega) j'
    have f1 := fd_spec hx hy
    have f2 := fd_spec hx hzlt
    have f3 := fd_spec hzlt hy
    refine ⟨j', ?_, ?_⟩
    · rcases hj' with e | e
      · left; left; rw [e]; constructor <;> omega
      · right; left; rw [e]; constructor <;> omega
    · rcases hj' with e | e
      · have := G.L2core hq j j' x y (a j') (b j') hxy hf (Or.inl ⟨rfl, rfl⟩)
          (by rw [e]; omega)
        unfold rc at hL' ⊢
        omega
      · have := G.L2core hq j j' x y (b j') (a j') hxy hf (Or.inr ⟨rfl, rfl⟩)
          (by rw [e]; omega)
        unfold rc at hL' ⊢
        omega
  unfold rc at h2 hL
  rcases (by omega : fd (2 * q) (a j) (b j) = 2 ∨ fd (2 * q) (b j) (a j) = 2) with hc | hc
  · exact key (a j) (b j) (Or.inl ⟨rfl, rfl⟩) hc
  · obtain ⟨j', hj', h3⟩ := key (b j) (a j) (Or.inr ⟨rfl, rfl⟩) hc
    refine ⟨j', ?_, h3⟩
    unfold Flank at hj' ⊢
    rcases hj' with h | h
    · left; exact h.symm
    · right; exact h.symm

theorem Good.lower {h : ℕ} {a b : Fin h → ℕ} (G : Good h a b) (hh : 0 < h) :
    ∃ i, min 3 h ≤ rc (2 * h) (a i) (b i) := by
  rcases (by omega : h = 1 ∨ h = 2 ∨ 3 ≤ h) with h1 | h1 | h3
  · refine ⟨⟨0, hh⟩, ?_⟩
    have hne := G.ab ⟨0, hh⟩ ⟨0, hh⟩
    have g1 := G.ba ⟨0, hh⟩
    have g2 := G.bb ⟨0, hh⟩
    have s1 := fd_spec g1 g2
    have s2 := fd_spec g2 g1
    unfold rc
    omega
  · refine ⟨⟨0, hh⟩, ?_⟩
    have := G.L1 (by omega) ⟨0, hh⟩
    omega
  · by_contra hcon
    push Not at hcon
    obtain ⟨j', -, h3'⟩ := G.mid h3 ⟨0, hh⟩ (by have := hcon ⟨0, hh⟩; omega)
    have := hcon j'
    omega

end PEqualNP.Outside.L_lib_2733

namespace PEqualNP.Outside.L_lib_2733
open Finset

theorem upper (h : ℕ) (hh : 0 < h) :
    ∃ a b : Fin h → ℕ, Good h a b ∧ ∀ i, rc (2 * h) (a i) (b i) ≤ min 3 h := by
  rcases (by omega : h = 1 ∨ h = 2 ∨ 3 ≤ h) with h1 | h1 | h3
  · subst h1
    refine ⟨fun _ => 0, fun _ => 1, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro j; beta_reduce; omega
    · intro j; beta_reduce; omega
    · intro j j'; beta_reduce; omega
    · intro j j' _; exact Subsingleton.elim _ _
    · intro j j' _; exact Subsingleton.elim _ _
    · intro k k' hk hk'
      refine ⟨⟨0, by omega⟩, fun H => ?_⟩
      have H' : (k ≤ 0 ∧ 0 < k') ↔ (k ≤ 1 ∧ 1 < k') := H
      omega
    · intro i; show rc (2 * 1) 0 1 ≤ min 3 1; decide
  · subst h1
    refine ⟨fun i => i.val, fun i => i.val + 2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro j; have := j.isLt; beta_reduce; omega
    · intro j; have := j.isLt; beta_reduce; omega
    · intro j j'; have := j.isLt; have := j'.isLt; beta_reduce; omega
    · intro j j' e; exact Fin.ext e
    · intro j j' e; exact Fin.ext (by beta_reduce at e; omega)
    · intro k k' hk hk'
      rcases (by omega : k' ≤ 2 ∨ (k' = 3 ∧ k = 2) ∨ (k' = 3 ∧ k ≤ 1)) with c | c | c
      · refine ⟨⟨k' - 1, by omega⟩, fun H => ?_⟩
        have H' : (k ≤ k' - 1 ∧ k' - 1 < k') ↔ (k ≤ k' - 1 + 2 ∧ k' - 1 + 2 < k') := H
        omega
      · refine ⟨⟨0, by omega⟩, fun H => ?_⟩
        have H' : (k ≤ 0 ∧ 0 < k') ↔ (k ≤ 0 + 2 ∧ 0 + 2 < k') := H
        omega
      · refine ⟨⟨1, by omega⟩, fun H => ?_⟩
        have H' : (k ≤ 1 ∧ 1 < k') ↔ (k ≤ 1 + 2 ∧ 1 + 2 < k') := H
        omega
    · intro i
      have hi := i.isLt
      beta_reduce
      have s1 := fd_spec (m := 2 * 2) (a := i.val + 2) (x := i.val) (by omega) (by omega)
      have s2 := fd_spec (m := 2 * 2) (a := i.val) (x := i.val + 2) (by omega) (by omega)
      unfold rc
      omega
  · refine ⟨fun i => 2 * i.val, fun i => (2 * i.val + 3) % (2 * h), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro j; have := j.isLt; beta_reduce; omega
    · intro j; exact Nat.mod_lt _ (by omega)
    · intro j j'
      have := j.isLt
      have := j'.isLt
      have hm := mod_spec (m := 2 * h) (y := 2 * j'.val + 3) (by omega)
      beta_reduce
      omega
    · intro j j' e; exact Fin.ext (by beta_reduce at e; omega)
    · intro j j' e
      have := j.isLt
      have := j'.isLt
      have hm := mod_spec (m := 2 * h) (y := 2 * j'.val + 3) (by omega)
      have hm' := mod_spec (m := 2 * h) (y := 2 * j.val + 3) (by omega)
      beta_reduce at e
      exact Fin.ext (by omega)
    · intro k k' hk hk'
      have wit : ∀ i (hi : i < h),
          ¬((k ≤ 2 * i ∧ 2 * i < k') ↔
            (k ≤ (2 * i + 3) % (2 * h) ∧ (2 * i + 3) % (2 * h) < k')) →
          ∃ j : Fin h, ¬((k ≤ (fun i : Fin h => 2 * i.val) j ∧
            (fun i : Fin h => 2 * i.val) j < k') ↔
            (k ≤ (fun i : Fin h => (2 * i.val + 3) % (2 * h)) j ∧
              (fun i : Fin h => (2 * i.val + 3) % (2 * h)) j < k')) :=
        fun i hi H => ⟨⟨i, hi⟩, H⟩
      rcases (by omega : (k' = k + 1 ∧ k % 2 = 0) ∨ (k' = k + 1 ∧ k % 2 = 1 ∧ 3 ≤ k) ∨
          (k' = k + 1 ∧ k = 1) ∨ (k + 2 ≤ k' ∧ 2 * ((k' - 1) / 2) + 3 < 2 * h) ∨
          (k + 2 ≤ k' ∧ k' = 2 * h - 1 ∧ 2 ≤ k) ∨ (k' = 2 * h - 1 ∧ k = 1) ∨
          (k' = 2 * h - 1 ∧ k = 0)) with c | c | c | c | c | c | c
      · refine wit (k / 2) (by omega) ?_
        have hm := mod_spec (m := 2 * h) (y := 2 * (k / 2) + 3) (by omega)
        omega
      · refine wit ((k - 3) / 2) (by omega) ?_
        have hm := mod_spec (m := 2 * h) (y := 2 * ((k - 3) / 2) + 3) (by omega)
        omega
      · refine wit (h - 1) (by omega) ?_
        have hm := mod_spec (m := 2 * h) (y := 2 * (h - 1) + 3) (by omega)
        omega
      · refine wit ((k' - 1) / 2) (by omega) ?_
        have hm := mod_spec (m := 2 * h) (y := 2 * ((k' - 1) / 2) + 3) (by omega)
        omega
      · refine wit (h - 1) (by omega) ?_
        have hm := mod_spec (m := 2 * h) (y := 2 * (h - 1) + 3) (by omega)
        omega
      · refine wit 0 (by omega) ?_
        have hm := mod_spec (m := 2 * h) (y := 2 * 0 + 3) (by omega)
        omega
      · refine wit (h - 2) (by omega) ?_
        have hm := mod_spec (m := 2 * h) (y := 2 * (h - 2) + 3) (by omega)
        omega
    · intro i
      have hi := i.isLt
      beta_reduce
      have hm := mod_spec (m := 2 * h) (y := 2 * i.val + 3) (by omega)
      have hlt : (2 * i.val + 3) % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
      have s1 := fd_spec (m := 2 * h) (a := (2 * i.val + 3) % (2 * h)) (x := 2 * i.val) hlt
        (by omega)
      have s2 := fd_spec (m := 2 * h) (a := 2 * i.val) (x := (2 * i.val + 3) % (2 * h))
        (by omega) hlt
      unfold rc
      omega

def bigA (h : ℕ) (a' : Fin h → ℕ) (j : Fin (h + 2 * h)) : ℕ :=
  if hj : j.val < h then 3 * a' ⟨j.val, hj⟩ + 1 else 3 * (j.val - h)

def bigB (h : ℕ) (b' : Fin h → ℕ) (j : Fin (h + 2 * h)) : ℕ :=
  if hj : j.val < h then 3 * b' ⟨j.val, hj⟩ + 1 else 3 * (j.val - h) + 2

theorem bigA_L (h : ℕ) (a' : Fin h → ℕ) (i : Fin h) :
    bigA h a' (Fin.castAdd (2 * h) i) = 3 * a' i + 1 := by
  unfold bigA
  rw [dif_pos (show (Fin.castAdd (2 * h) i).val < h from i.isLt)]
  rfl

theorem bigB_L (h : ℕ) (b' : Fin h → ℕ) (i : Fin h) :
    bigB h b' (Fin.castAdd (2 * h) i) = 3 * b' i + 1 := by
  unfold bigB
  rw [dif_pos (show (Fin.castAdd (2 * h) i).val < h from i.isLt)]
  rfl

theorem bigA_S (h : ℕ) (a' : Fin h → ℕ) (u : Fin (2 * h)) :
    bigA h a' (Fin.natAdd h u) = 3 * u.val := by
  unfold bigA
  rw [dif_neg (show ¬ (Fin.natAdd h u).val < h from by show ¬ (h + u.val < h); omega)]
  show 3 * (h + u.val - h) = 3 * u.val
  omega

theorem bigB_S (h : ℕ) (b' : Fin h → ℕ) (u : Fin (2 * h)) :
    bigB h b' (Fin.natAdd h u) = 3 * u.val + 2 := by
  unfold bigB
  rw [dif_neg (show ¬ (Fin.natAdd h u).val < h from by show ¬ (h + u.val < h); omega)]
  show 3 * (h + u.val - h) + 2 = 3 * u.val + 2
  omega

theorem fin_split (h : ℕ) (j : Fin (h + 2 * h)) :
    (∃ i : Fin h, j = Fin.castAdd (2 * h) i) ∨ (∃ u : Fin (2 * h), j = Fin.natAdd h u) := by
  by_cases hj : j.val < h
  · exact Or.inl ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨j.val - h, by have := j.isLt; omega⟩,
      Fin.ext (by show j.val = h + (j.val - h); omega)⟩

theorem expand {h : ℕ} {a' b' : Fin h → ℕ} (G : Good h a' b') :
    Good (h + 2 * h) (bigA h a') (bigB h b') ∧
    (∀ j : Fin (h + 2 * h), h ≤ j.val →
      rc (2 * (h + 2 * h)) (bigA h a' j) (bigB h b' j) ≤ 2) ∧
    (∀ i : Fin h, rc (2 * (h + 2 * h)) (bigA h a' (Fin.castAdd (2 * h) i))
      (bigB h b' (Fin.castAdd (2 * h) i)) = 3 * rc (2 * h) (a' i) (b' i)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    rcases fin_split h j with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · rw [bigA_L]; have := G.ba i; omega
    · rw [bigA_S]; have := u.isLt; omega
  · intro j
    rcases fin_split h j with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · rw [bigB_L]; have := G.bb i; omega
    · rw [bigB_S]; have := u.isLt; omega
  · intro j j'
    rcases fin_split h j with ⟨i, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases fin_split h j' with ⟨i', rfl⟩ | ⟨u', rfl⟩
    · rw [bigA_L, bigB_L]; have := G.ab i i'; omega
    · rw [bigA_L, bigB_S]; omega
    · rw [bigA_S, bigB_L]; omega
    · rw [bigA_S, bigB_S]; omega
  · intro j j' e
    rcases fin_split h j with ⟨i, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases fin_split h j' with ⟨i', rfl⟩ | ⟨u', rfl⟩
    · rw [bigA_L, bigA_L] at e
      have := G.aa i i' (by omega)
      rw [this]
    · rw [bigA_L, bigA_S] at e; omega
    · rw [bigA_S, bigA_L] at e; omega
    · rw [bigA_S, bigA_S] at e
      have : u = u' := Fin.ext (by omega)
      rw [this]
  · intro j j' e
    rcases fin_split h j with ⟨i, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases fin_split h j' with ⟨i', rfl⟩ | ⟨u', rfl⟩
    · rw [bigB_L, bigB_L] at e
      have := G.bb' i i' (by omega)
      rw [this]
    · rw [bigB_L, bigB_S] at e; omega
    · rw [bigB_S, bigB_L] at e; omega
    · rw [bigB_S, bigB_S] at e
      have : u = u' := Fin.ext (by omega)
      rw [this]
  · intro K K' hK hK'
    have wS : ∀ u (hu : u < 2 * h),
        ¬((K ≤ 3 * u ∧ 3 * u < K') ↔ (K ≤ 3 * u + 2 ∧ 3 * u + 2 < K')) →
        ∃ j, ¬((K ≤ bigA h a' j ∧ bigA h a' j < K') ↔ (K ≤ bigB h b' j ∧ bigB h b' j < K')) :=
      fun u hu H => ⟨Fin.natAdd h ⟨u, hu⟩, by rw [bigA_S, bigB_S]; exact H⟩
    have wL : ∀ i : Fin h,
        ¬((K ≤ 3 * a' i + 1 ∧ 3 * a' i + 1 < K') ↔ (K ≤ 3 * b' i + 1 ∧ 3 * b' i + 1 < K')) →
        ∃ j, ¬((K ≤ bigA h a' j ∧ bigA h a' j < K') ↔ (K ≤ bigB h b' j ∧ bigB h b' j < K')) :=
      fun i H => ⟨Fin.castAdd (2 * h) i, by rw [bigA_L, bigB_L]; exact H⟩
    rcases (by omega : K % 3 = 2 ∨ (K % 3 = 1 ∧ K + 2 ≤ K') ∨ (K % 3 = 1 ∧ K' = K + 1) ∨
        (K % 3 = 0 ∧ K' % 3 ≠ 0) ∨ (K % 3 = 0 ∧ K' % 3 = 0)) with c | c | c | c | c
    · exact wS (K / 3) (by omega) (by omega)
    · exact wS (K / 3) (by omega) (by omega)
    · obtain ⟨i, hi⟩ := G.surj (K / 3) (by omega)
      have := G.ab i i
      exact wL i (by omega)
    · exact wS (K' / 3) (by omega) (by omega)
    · obtain ⟨i, hi⟩ := G.sep (K / 3) (K' / 3) (by omega) (by omega)
      exact wL i (by omega)
  · intro j hj
    rcases fin_split h j with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · exact absurd hj (by show ¬ (h ≤ i.val); have := i.isLt; omega)
    · rw [bigA_S, bigB_S]
      have hu := u.isLt
      have s1 := fd_spec (m := 2 * (h + 2 * h)) (a := 3 * u.val + 2) (x := 3 * u.val)
        (by omega) (by omega)
      have s2 := fd_spec (m := 2 * (h + 2 * h)) (a := 3 * u.val) (x := 3 * u.val + 2)
        (by omega) (by omega)
      unfold rc
      omega
  · intro i
    rw [bigA_L, bigB_L]
    have g1 := G.ba i
    have g2 := G.bb i
    have s1 := fd_spec (m := 2 * (h + 2 * h)) (a := 3 * b' i + 1) (x := 3 * a' i + 1)
      (by omega) (by omega)
    have s2 := fd_spec (m := 2 * (h + 2 * h)) (a := 3 * a' i + 1) (x := 3 * b' i + 1)
      (by omega) (by omega)
    have s3 := fd_spec g2 g1
    have s4 := fd_spec g1 g2
    unfold rc
    omega

end PEqualNP.Outside.L_lib_2733

namespace PEqualNP.Outside.L_lib_2733
open Finset

theorem flank_lin {m p r z : ℕ} (hp : p < m) (hr : r < m) (hz : z < m) (F : Flank m p r z) :
    ((p + 1 = z ∨ (p + 1 = m ∧ z = 0)) ∧ (z + 1 = r ∨ (z + 1 = m ∧ r = 0))) ∨
    ((r + 1 = z ∨ (r + 1 = m ∧ z = 0)) ∧ (z + 1 = p ∨ (z + 1 = m ∧ p = 0))) := by
  unfold Flank at F
  have e1 := fd_spec hp hz
  have e2 := fd_spec hz hr
  have e3 := fd_spec hr hz
  have e4 := fd_spec hz hp
  omega

theorem flank_share {m p r p' r' z : ℕ} (hp : p < m) (hr : r < m) (hp' : p' < m) (hr' : r' < m)
    (hz : z < m) (F : Flank m p r z) (F' : Flank m p' r' z) : p' = p ∨ p' = r := by
  have L := flank_lin hp hr hz F
  have L' := flank_lin hp' hr' hz F'
  omega

theorem tri1 {m z p r p2 r2 : ℕ} (hm : 6 ≤ m) (hp : p < m) (hr : r < m) (hz : z < m)
    (hp2 : p2 < m) (hr2 : r2 < m) (F : Flank m p r z) (F2 : Flank m p2 r2 ((z + 2) % m)) :
    (p2 = p ∨ p2 = r ∨ r2 = p ∨ r2 = r) ∧ ¬(p2 = p ∧ r2 = r) := by
  have hy := mod_spec (m := m) (y := z + 2) (by omega)
  have hylt : (z + 2) % m < m := Nat.mod_lt _ (by omega)
  have L := flank_lin hp hr hz F
  have L2 := flank_lin hp2 hr2 hylt F2
  omega

theorem tri2 {m z p r p3 r3 z3 : ℕ} (hm : 6 ≤ m) (hp : p < m) (hr : r < m) (hz : z < m)
    (hp3 : p3 < m) (hr3 : r3 < m) (hz3 : z3 < m) (F : Flank m p r z) (F3 : Flank m p3 r3 z3)
    (hy : p3 = (z + 2) % m ∨ r3 = (z + 2) % m) : z3 = (z + 3) % m ∨ z3 = p ∨ z3 = r := by
  have h2 := mod_spec (m := m) (y := z + 2) (by omega)
  have h3 := mod_spec (m := m) (y := z + 3) (by omega)
  have L := flank_lin hp hr hz F
  have L3 := flank_lin hp3 hr3 hz3 F3
  omega

theorem tri3 {h z p r r0 : ℕ} (hh : 0 < h) (hp : p < 2 * (h + 2 * h)) (hr : r < 2 * (h + 2 * h))
    (hz : z < 2 * (h + 2 * h)) (F : Flank (2 * (h + 2 * h)) p r z) (hz3 : z % 3 ≠ r0)
    (hr0 : r0 < 3) : p % 3 = r0 ∨ r % 3 = r0 := by
  have L := flank_lin hp hr hz F
  omega

theorem tri4 {h k k' r0 p r z : ℕ} (hh : 0 < h) (hp : p < 2 * (h + 2 * h))
    (hr : r < 2 * (h + 2 * h)) (hz : z < 2 * (h + 2 * h)) (hr0 : r0 < 3) (hz3 : z % 3 = r0)
    (F : Flank (2 * (h + 2 * h)) p r z) (hk : k < k') (hk' : k' < 2 * h) :
    fd (2 * (h + 2 * h)) ((3 * k + r0 + 2 * (h + 2 * h) - 1) % (2 * (h + 2 * h))) p < 3 * (k' - k) ↔
    fd (2 * (h + 2 * h)) ((3 * k + r0 + 2 * (h + 2 * h) - 1) % (2 * (h + 2 * h))) r <
      3 * (k' - k) := by
  have hs := mod_spec (m := 2 * (h + 2 * h)) (y := 3 * k + r0 + 2 * (h + 2 * h) - 1) (by omega)
  have hslt : (3 * k + r0 + 2 * (h + 2 * h) - 1) % (2 * (h + 2 * h)) < 2 * (h + 2 * h) :=
    Nat.mod_lt _ (by omega)
  have L := flank_lin hp hr hz F
  have e1 := fd_spec hslt hp
  have e2 := fd_spec hslt hr
  generalize (3 * k + r0 + 2 * (h + 2 * h) - 1) % (2 * (h + 2 * h)) = s0 at *
  constructor <;> intro <;> omega

theorem tri5 {h k k' r0 x : ℕ} (hh : 0 < h) (hx : x < 2 * (h + 2 * h)) (hr0 : r0 < 3)
    (hx3 : x % 3 = r0) (hk : k < k') (hk' : k' < 2 * h) :
    fd (2 * (h + 2 * h)) ((3 * k + r0 + 2 * (h + 2 * h) - 1) % (2 * (h + 2 * h))) x < 3 * (k' - k) ↔
    (k ≤ x / 3 ∧ x / 3 < k') := by
  have hs := mod_spec (m := 2 * (h + 2 * h)) (y := 3 * k + r0 + 2 * (h + 2 * h) - 1) (by omega)
  have hslt : (3 * k + r0 + 2 * (h + 2 * h) - 1) % (2 * (h + 2 * h)) < 2 * (h + 2 * h) :=
    Nat.mod_lt _ (by omega)
  have e1 := fd_spec hslt hx
  generalize (3 * k + r0 + 2 * (h + 2 * h) - 1) % (2 * (h + 2 * h)) = s0 at *
  constructor <;> intro <;> omega

theorem rc3 {h x y r0 : ℕ} (hx : x < 2 * (h + 2 * h)) (hy : y < 2 * (h + 2 * h))
    (hx3 : x % 3 = r0) (hy3 : y % 3 = r0) :
    rc (2 * (h + 2 * h)) x y = 3 * rc (2 * h) (x / 3) (y / 3) := by
  have s1 := fd_spec hy hx
  have s2 := fd_spec hx hy
  have s3 := fd_spec (m := 2 * h) (a := y / 3) (x := x / 3) (by omega) (by omega)
  have s4 := fd_spec (m := 2 * h) (a := x / 3) (x := y / 3) (by omega) (by omega)
  unfold rc
  omega

theorem contract {h : ℕ} (hh : 0 < h) {a b : Fin (h + 2 * h) → ℕ} (G : Good (h + 2 * h) a b)
    (hs : ∀ j : Fin (h + 2 * h), h ≤ j.val → rc (2 * (h + 2 * h)) (a j) (b j) ≤ 2) :
    ∃ a' b' : Fin h → ℕ, Good h a' b' ∧
      ∀ i : Fin h, rc (2 * (h + 2 * h)) (a (Fin.castAdd (2 * h) i))
        (b (Fin.castAdd (2 * h) i)) = 3 * rc (2 * h) (a' i) (b' i) := by
  have hq : 3 ≤ h + 2 * h := by omega
  have hA : ∀ u : Fin (2 * h), ∃ pp : Fin h × Bool,
      Flank (2 * (h + 2 * h)) (a (Fin.natAdd h u)) (b (Fin.natAdd h u))
        (cond pp.2 (b (Fin.castAdd (2 * h) pp.1)) (a (Fin.castAdd (2 * h) pp.1))) := by
    intro u
    obtain ⟨j', hj', h3⟩ := G.mid hq (Fin.natAdd h u) (hs _ (by show h ≤ h + u.val; omega))
    rcases fin_split h j' with ⟨i, rfl⟩ | ⟨u', rfl⟩
    · rcases hj' with hf | hf
      · exact ⟨(i, false), hf⟩
      · exact ⟨(i, true), hf⟩
    · have := hs (Fin.natAdd h u') (by show h ≤ h + u'.val; omega)
      omega
  choose Φ hΦ using hA
  have epb : ∀ pp : Fin h × Bool,
      cond pp.2 (b (Fin.castAdd (2 * h) pp.1)) (a (Fin.castAdd (2 * h) pp.1)) <
        2 * (h + 2 * h) := by
    rintro ⟨i, s⟩
    cases s
    · exact G.ba _
    · exact G.bb _
  have hinj : Function.Injective Φ := by
    intro u1 u2 e
    have f1 := hΦ u1
    have f2 := hΦ u2
    rw [e] at f1
    have sh := flank_share (G.ba _) (G.bb _) (G.ba _) (G.bb _) (epb _) f1 f2
    have := G.own (Fin.natAdd h u1) (Fin.natAdd h u2)
      (by rcases sh with s | s
          · exact Or.inl s
          · exact Or.inr (Or.inl s))
    have hv : h + u2.val = h + u1.val := congrArg Fin.val this
    exact Fin.ext (by omega)
  have hbij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).2
      ⟨hinj, by simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm]⟩
  have hLa : ∀ i : Fin h, ∃ u : Fin (2 * h), Flank (2 * (h + 2 * h)) (a (Fin.natAdd h u))
      (b (Fin.natAdd h u)) (a (Fin.castAdd (2 * h) i)) := by
    intro i
    obtain ⟨u, hu⟩ := hbij.2 (i, false)
    have := hΦ u
    rw [hu] at this
    exact ⟨u, this⟩
  have hLb : ∀ i : Fin h, ∃ u : Fin (2 * h), Flank (2 * (h + 2 * h)) (a (Fin.natAdd h u))
      (b (Fin.natAdd h u)) (b (Fin.castAdd (2 * h) i)) := by
    intro i
    obtain ⟨u, hu⟩ := hbij.2 (i, true)
    have := hΦ u
    rw [hu] at this
    exact ⟨u, this⟩
  obtain ⟨isL, hisL⟩ : ∃ isL : ℕ → Prop, ∀ z, isL z ↔
      ∃ i : Fin h, a (Fin.castAdd (2 * h) i) = z ∨ b (Fin.castAdd (2 * h) i) = z :=
    ⟨_, fun z => Iff.rfl⟩
  have Lb : ∀ z, isL z → z < 2 * (h + 2 * h) := by
    intro z hz
    obtain ⟨i, hi | hi⟩ := (hisL z).1 hz
    · rw [← hi]; exact G.ba _
    · rw [← hi]; exact G.bb _
  have F1 : ∀ z, isL z → ∃ u : Fin (2 * h),
      Flank (2 * (h + 2 * h)) (a (Fin.natAdd h u)) (b (Fin.natAdd h u)) z := by
    intro z hz
    obtain ⟨i, hi | hi⟩ := (hisL z).1 hz
    · rw [← hi]; exact hLa i
    · rw [← hi]; exact hLb i
  have F2 : ∀ u : Fin (2 * h), ∃ z, isL z ∧
      Flank (2 * (h + 2 * h)) (a (Fin.natAdd h u)) (b (Fin.natAdd h u)) z := by
    intro u
    have hf := hΦ u
    rcases hpp : Φ u with ⟨i, s⟩
    rw [hpp] at hf
    cases s
    · exact ⟨_, (hisL _).2 ⟨i, Or.inl rfl⟩, hf⟩
    · exact ⟨_, (hisL _).2 ⟨i, Or.inr rfl⟩, hf⟩
  have NB : ∀ (u : Fin (2 * h)) (z : ℕ), isL z →
      a (Fin.natAdd h u) ≠ z ∧ b (Fin.natAdd h u) ≠ z := by
    intro u z hz
    obtain ⟨i, hi⟩ := (hisL z).1 hz
    have key : ¬ (Fin.castAdd (2 * h) i = Fin.natAdd h u) := by
      intro e
      have hv : i.val = h + u.val := congrArg Fin.val e
      have := i.isLt
      omega
    constructor
    · intro e
      apply key
      apply G.own
      rcases hi with hi | hi
      · exact Or.inl (hi.trans e.symm)
      · exact Or.inr (Or.inr (Or.inl (hi.trans e.symm)))
    · intro e
      apply key
      apply G.own
      rcases hi with hi | hi
      · exact Or.inr (Or.inl (hi.trans e.symm))
      · exact Or.inr (Or.inr (Or.inr (hi.trans e.symm)))
  have cls : ∀ y, y < 2 * (h + 2 * h) → isL y ∨
      ∃ u : Fin (2 * h), a (Fin.natAdd h u) = y ∨ b (Fin.natAdd h u) = y := by
    intro y hy
    obtain ⟨j, hj⟩ := G.surj y hy
    rcases fin_split h j with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inl ((hisL y).2 ⟨i, hj⟩)
    · exact Or.inr ⟨u, hj⟩
  have F3 : ∀ z, isL z → isL ((z + 3) % (2 * (h + 2 * h))) := by
    intro z hz
    have hzlt := Lb z hz
    obtain ⟨u, hu⟩ := F1 z hz
    have hylt : (z + 2) % (2 * (h + 2 * h)) < 2 * (h + 2 * h) := Nat.mod_lt _ (by omega)
    rcases cls _ hylt with hy | ⟨u3, hu3⟩
    · exfalso
      obtain ⟨u2, hu2⟩ := F1 _ hy
      obtain ⟨t1, t2⟩ := tri1 (by omega) (G.ba _) (G.bb _) hzlt (G.ba _) (G.bb _) hu hu2
      have e := G.own (Fin.natAdd h u) (Fin.natAdd h u2) t1
      apply t2
      rw [e]
      exact ⟨rfl, rfl⟩
    · obtain ⟨z3, hz3, hF3⟩ := F2 u3
      rcases tri2 (by omega) (G.ba _) (G.bb _) hzlt (G.ba _) (G.bb _) (Lb z3 hz3) hu hF3 hu3
        with e | e | e
      · rw [← e]; exact hz3
      · exact absurd e.symm (NB u z3 hz3).1
      · exact absurd e.symm (NB u z3 hz3).2
  have F3n : ∀ n z, isL z → z + 3 * n < 2 * (h + 2 * h) → isL (z + 3 * n) := by
    intro n
    induction n with
    | zero => intro z hz _; exact hz
    | succ n ih =>
      intro z hz hlt
      have h1 := F3 _ (ih z hz (by omega))
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      rw [show z + 3 * (n + 1) = z + 3 * n + 3 by omega]
      exact h1
  have hz0 : isL (a (Fin.castAdd (2 * h) ⟨0, hh⟩)) := (hisL _).2 ⟨⟨0, hh⟩, Or.inl rfl⟩
  obtain ⟨z0, hz0e⟩ : ∃ z0, a (Fin.castAdd (2 * h) ⟨0, hh⟩) = z0 := ⟨_, rfl⟩
  rw [hz0e] at hz0
  obtain ⟨r0, hr0⟩ : ∃ r0, z0 % 3 = r0 := ⟨_, rfl⟩
  have hz0lt := Lb z0 hz0
  have hr0L : isL r0 := by
    have htop := F3n ((2 * (h + 2 * h) - 1 - z0) / 3) z0 hz0 (by omega)
    have h1 := F3 _ htop
    have hm := mod_spec (m := 2 * (h + 2 * h))
      (y := z0 + 3 * ((2 * (h + 2 * h) - 1 - z0) / 3) + 3) (by omega)
    have e : (z0 + 3 * ((2 * (h + 2 * h) - 1 - z0) / 3) + 3) % (2 * (h + 2 * h)) = r0 := by
      omega
    rw [e] at h1
    exact h1
  have hr03 : r0 < 3 := by omega
  have F4 : ∀ z, z < 2 * (h + 2 * h) → z % 3 = r0 → isL z := by
    intro z hz hz3
    have := F3n (z / 3) r0 hr0L (by omega)
    rw [show r0 + 3 * (z / 3) = z by omega] at this
    exact this
  have F5 : ∀ z, isL z → z % 3 = r0 := by
    intro z hz
    by_contra hne
    obtain ⟨u, hu⟩ := F1 z hz
    rcases tri3 hh (G.ba _) (G.bb _) (Lb z hz) hu hne hr03 with e | e
    · exact (NB u _ (F4 _ (G.ba _) e)).1 rfl
    · exact (NB u _ (F4 _ (G.bb _) e)).2 rfl
  have La : ∀ i : Fin h, a (Fin.castAdd (2 * h) i) % 3 = r0 :=
    fun i => F5 _ ((hisL _).2 ⟨i, Or.inl rfl⟩)
  have Lbb : ∀ i : Fin h, b (Fin.castAdd (2 * h) i) % 3 = r0 :=
    fun i => F5 _ ((hisL _).2 ⟨i, Or.inr rfl⟩)
  refine ⟨fun i => a (Fin.castAdd (2 * h) i) / 3, fun i => b (Fin.castAdd (2 * h) i) / 3,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    have := G.ba (Fin.castAdd (2 * h) i)
    beta_reduce
    omega
  · intro i
    have := G.bb (Fin.castAdd (2 * h) i)
    beta_reduce
    omega
  · intro i i' e
    have h0 := G.ab (Fin.castAdd (2 * h) i) (Fin.castAdd (2 * h) i')
    have h1 := La i
    have h2 := Lbb i'
    beta_reduce at e
    omega
  · intro i i' e
    have h1 := La i
    have h2 := La i'
    beta_reduce at e
    have := G.aa (Fin.castAdd (2 * h) i) (Fin.castAdd (2 * h) i') (by omega)
    have hv : (Fin.castAdd (2 * h) i).val = (Fin.castAdd (2 * h) i').val := congrArg Fin.val this
    exact Fin.ext hv
  · intro i i' e
    have h1 := Lbb i
    have h2 := Lbb i'
    beta_reduce at e
    have := G.bb' (Fin.castAdd (2 * h) i) (Fin.castAdd (2 * h) i') (by omega)
    have hv : (Fin.castAdd (2 * h) i).val = (Fin.castAdd (2 * h) i').val := congrArg Fin.val this
    exact Fin.ext hv
  · intro k k' hk hk'
    obtain ⟨j, hj⟩ := G.sepC ((3 * k + r0 + 2 * (h + 2 * h) - 1) % (2 * (h + 2 * h)))
      (3 * (k' - k)) (Nat.mod_lt _ (by omega)) (by omega) (by omega)
    rcases fin_split h j with ⟨i, rfl⟩ | ⟨u, rfl⟩
    · refine ⟨i, fun H => hj ?_⟩
      rw [tri5 hh (G.ba _) hr03 (La i) hk hk', tri5 hh (G.bb _) hr03 (Lbb i) hk hk']
      exact H
    · exfalso
      apply hj
      obtain ⟨z, hz, hF⟩ := F2 u
      exact tri4 hh (G.ba _) (G.bb _) (Lb z hz) hr03 (F5 z hz) hF hk hk'
  · intro i
    exact rc3 (G.ba _) (G.bb _) (La i) (Lbb i)

end PEqualNP.Outside.L_lib_2733

namespace PEqualNP.Outside.L_lib_2733
open Finset

def Valid (n t : ℕ) {q : ℕ} (E : Fin q → Fin n × Fin n) : Prop :=
  ∀ (x : Fin q → Bool) (S : Finset (Fin n)),
    (∀ c ∈ S, ∀ j, (x j = true ↔ arc n (E j).1.val (E j).2.val c.val)) → S.card ≤ t

theorem arc_iff (n x y c : ℕ) :
    arc n x y c ↔ ((x < y ∧ ¬(x < c ∧ ¬ y < c)) ∨ (y < x ∧ y < c ∧ ¬ x < c)) := by
  unfold arc
  omega

theorem scale_lt {t α c : ℕ} (ht : 0 < t) : α * t + (t - 1) < c ↔ α < c / t := by
  have h1 := Nat.div_add_mod c t
  have h2 := Nat.mod_lt c ht
  constructor
  · intro h
    by_contra hc
    have h3 := Nat.mul_le_mul_right t (show c / t ≤ α by omega)
    rw [Nat.mul_comm (c / t)] at h3
    omega
  · intro h
    have h3 := Nat.mul_le_mul_right t (show α + 1 ≤ c / t by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (c / t)] at h3
    omega

theorem scale_lt2 {t α β o : ℕ} (ht : 0 < t) : α * t + o < β * t + o ↔ α < β := by
  constructor
  · intro h
    by_contra hc
    have h3 := Nat.mul_le_mul_right t (show β ≤ α by omega)
    omega
  · intro h
    have h3 := Nat.mul_le_mul_right t (show α + 1 ≤ β by omega)
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega

theorem idx_lt {α q t o : ℕ} (h : α < 2 * q) (ho : o < t) : α * t + o < 2 * q * t := by
  have h3 := Nat.mul_le_mul_right t (show α + 1 ≤ 2 * q by omega)
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

theorem arc_scale {t α β c n n' : ℕ} (ht : 0 < t) :
    arc n (α * t + (t - 1)) (β * t + (t - 1)) c ↔ arc n' α β (c / t) := by
  have k1 := scale_lt (α := α) (c := c) ht
  have k2 := scale_lt (α := β) (c := c) ht
  have k3 := scale_lt2 (t := t) (α := α) (β := β) (o := t - 1) ht
  have k4 := scale_lt2 (t := t) (α := β) (β := α) (o := t - 1) ht
  rw [arc_iff, arc_iff]
  constructor <;> intro <;> omega

theorem fd_scale {q t α β o : ℕ} (hα : α < 2 * q) (hβ : β < 2 * q) (ho : o < t) :
    fd (2 * q * t) (α * t + o) (β * t + o) = fd (2 * q) α β * t := by
  have hx := idx_lt hα ho
  have hy := idx_lt hβ ho
  rcases fd_spec hα hβ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : β * t = α * t + fd (2 * q) α β * t := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rcases fd_spec hx hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · omega
    · omega
  · have e : β * t + 2 * q * t = α * t + fd (2 * q) α β * t := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      congr 1
      omega
    have e2 := Nat.mul_le_mul_right t (show β + 1 ≤ α by omega)
    rw [Nat.add_mul, Nat.one_mul] at e2
    rcases fd_spec hx hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · omega
    · omega

theorem rc_scale {q t α β o : ℕ} (hα : α < 2 * q) (hβ : β < 2 * q) (ho : o < t) :
    rc (2 * q * t) (α * t + o) (β * t + o) = rc (2 * q) α β * t := by
  unfold rc
  rw [fd_scale hβ hα ho, fd_scale hα hβ ho]
  rcases Nat.le_total (fd (2 * q) β α) (fd (2 * q) α β) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right t h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right t h)]

theorem block_card {n t : ℕ} (ht : 0 < t) (S : Finset (Fin n)) (k : ℕ)
    (hS : ∀ c ∈ S, c.val / t = k) : S.card ≤ t := by
  have : S.card ≤ (range t).card := by
    refine card_le_card_of_injOn (fun c => c.val % t)
      (fun c _ => by simpa using Nat.mod_lt _ ht) ?_
    intro c hc c' hc' e
    apply Fin.ext
    have h1 := Nat.div_add_mod c.val t
    have h2 := Nat.div_add_mod c'.val t
    have e1 := hS c hc
    have e2 := hS c' hc'
    have e' : c.val % t = c'.val % t := e
    rw [← h1, ← h2, e1, e2, e']
  simpa using this

theorem div_block {t k i : ℕ} (ht : 0 < t) (hi : i < t) : (k * t + i) / t = k := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hi, Nat.zero_add]

theorem bank_of_good {q t : ℕ} (ht : 0 < t) {a b : Fin q → ℕ} (G : Good q a b) :
    ∃ E : Fin q → Fin (2 * q * t) × Fin (2 * q * t),
      (∀ j, rc (2 * q * t) (E j).1.val (E j).2.val = rc (2 * q) (a j) (b j) * t) ∧
      Valid (2 * q * t) t E := by
  have ho : t - 1 < t := by omega
  refine ⟨fun j => (⟨a j * t + (t - 1), idx_lt (G.ba j) ho⟩,
    ⟨b j * t + (t - 1), idx_lt (G.bb j) ho⟩), ?_, ?_⟩
  · intro j
    exact rc_scale (G.ba j) (G.bb j) ho
  · intro x S hS
    rcases S.eq_empty_or_nonempty with hE | ⟨c1, hc1⟩
    · rw [hE]; simp
    · refine block_card ht S (c1.val / t) ?_
      intro c hc
      have hlt : ∀ c : Fin (2 * q * t), c.val / t < 2 * q := fun c =>
        Nat.div_lt_of_lt_mul (by
          have := c.isLt
          calc c.val < 2 * q * t := this
            _ = t * (2 * q) := Nat.mul_comm _ _)
      apply G.inj _ _ (hlt c) (hlt c1)
      intro j
      have h1 : x j = true ↔ arc (2 * q * t) (a j * t + (t - 1)) (b j * t + (t - 1)) c.val :=
        hS c hc j
      have h2 : x j = true ↔ arc (2 * q * t) (a j * t + (t - 1)) (b j * t + (t - 1)) c1.val :=
        hS c1 hc1 j
      have s1 := arc_scale (n := 2 * q * t) (n' := 2 * q) (α := a j) (β := b j) (c := c.val) ht
      have s2 := arc_scale (n := 2 * q * t) (n' := 2 * q) (α := a j) (β := b j) (c := c1.val) ht
      exact s1.symm.trans (h1.symm.trans (h2.trans s2))

theorem arc_step {n x y c : ℕ} (hx : x < n) (hy : y < n) (hc : c < n) (h1 : c ≠ x)
    (h2 : c ≠ y) : arc n x y c ↔ arc n x y ((c + 1) % n) := by
  have := mod_spec (m := n) (y := c + 1) (by omega)
  unfold arc
  constructor <;> intro <;> omega

end PEqualNP.Outside.L_lib_2733

namespace PEqualNP.Outside.L_lib_2733
open Finset

theorem core {q t n : ℕ} (hq : 0 < q) (ht : 0 < t) (hn : n = 2 * q * t) (X Y : Fin q → ℕ)
    (hX : ∀ j, X j < n) (hY : ∀ j, Y j < n)
    (V : ∀ (x : Fin q → Bool) (S : Finset (Fin n)),
      (∀ c ∈ S, ∀ j, (x j = true ↔ arc n (X j) (Y j) c.val)) → S.card ≤ t) :
    ∃ a b : Fin q → ℕ, Good q a b ∧ ∀ j, rc n (X j) (Y j) = rc (2 * q) (a j) (b j) * t := by
  have h2t : 2 * t ≤ n := by
    rw [hn]; exact Nat.mul_le_mul_right t (show 2 ≤ 2 * q by omega)
  have hnpos : 0 < n := by omega
  have top : (2 * q - 1) * t + t = n := by
    have e : (2 * q - 1 + 1) * t = 2 * q * t := by rw [Nat.sub_add_cancel (by omega)]
    rw [Nat.add_mul, Nat.one_mul] at e
    rw [hn]; exact e
  have eplt : ∀ j (s : Bool), cond s (Y j) (X j) < n := by
    intro j s
    cases s
    · exact hX j
    · exact hY j
  have run : ∀ c, c < n → ∀ d, (∀ i, i < d → ∀ j, (c + i) % n ≠ X j ∧ (c + i) % n ≠ Y j) →
      ∀ j, (arc n (X j) (Y j) ((c + d) % n) ↔ arc n (X j) (Y j) c) := by
    intro c hc d
    induction d with
    | zero => intro _ j; rw [Nat.add_zero, Nat.mod_eq_of_lt hc]
    | succ d ih =>
      intro hfree j
      have h1 := ih (fun i hi => hfree i (by omega)) j
      have h2 := hfree d (by omega) j
      have h3 := arc_step (hX j) (hY j) (Nat.mod_lt (c + d) hnpos) h2.1 h2.2
      rw [Nat.mod_add_mod] at h3
      exact h3.symm.trans h1
  have U1 : ∀ c, c < n → ∃ d, d < t ∧ ∃ j, (c + d) % n = X j ∨ (c + d) % n = Y j := by
    intro c hc
    by_contra hcon
    have hcon' : ∀ d, d < t → ∀ j, (c + d) % n ≠ X j ∧ (c + d) % n ≠ Y j := by
      intro d hd j
      constructor
      · intro e; exact hcon ⟨d, hd, j, Or.inl e⟩
      · intro e; exact hcon ⟨d, hd, j, Or.inr e⟩
    have hmem : ∀ c' ∈ (range (t + 1)).image
        (fun d => (⟨(c + d) % n, Nat.mod_lt _ hnpos⟩ : Fin n)),
        ∀ j, (decide (arc n (X j) (Y j) c) = true ↔ arc n (X j) (Y j) c'.val) := by
      intro c' hc' j
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hc'
      have hd' : d < t + 1 := mem_range.1 hd
      rw [decide_eq_true_iff]
      exact (run c hc d (fun i hi => hcon' i (by omega)) j).symm
    have hS := V (fun j => decide (arc n (X j) (Y j) c)) _ hmem
    have hcard : ((range (t + 1)).image
        (fun d => (⟨(c + d) % n, Nat.mod_lt _ hnpos⟩ : Fin n))).card = t + 1 := by
      rw [card_image_of_injOn, card_range]
      intro d1 hd1 d2 hd2 e
      have e' : (c + d1) % n = (c + d2) % n := congrArg Fin.val e
      have hd1' : d1 < t + 1 := by simpa using hd1
      have hd2' : d2 < t + 1 := by simpa using hd2
      have m1 := mod_spec (m := n) (y := c + d1) (by omega)
      have m2 := mod_spec (m := n) (y := c + d2) (by omega)
      omega
    omega
  obtain ⟨f, hf⟩ : ∃ f : Fin q × Bool × Fin t → Fin n, ∀ j s (d : Fin t),
      (f (j, s, d)).val = (cond s (Y j) (X j) + n - d.val) % n :=
    ⟨fun p => ⟨(cond p.2.1 (Y p.1) (X p.1) + n - p.2.2.val) % n, Nat.mod_lt _ hnpos⟩,
      fun _ _ _ => rfl⟩
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨d, hd, j, hj⟩ := U1 c.val c.isLt
    have hclt := c.isLt
    have m1 := mod_spec (m := n) (y := c.val + d) (by omega)
    rcases hj with e | e
    · refine ⟨(j, false, ⟨d, hd⟩), Fin.ext ?_⟩
      rw [hf]
      show (X j + n - d) % n = c.val
      have := hX j
      have m2 := mod_spec (m := n) (y := X j + n - d) (by omega)
      omega
    · refine ⟨(j, true, ⟨d, hd⟩), Fin.ext ?_⟩
      rw [hf]
      show (Y j + n - d) % n = c.val
      have := hY j
      have m2 := mod_spec (m := n) (y := Y j + n - d) (by omega)
      omega
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rw [hn]; ring⟩
  have gap : ∀ (j j' : Fin q) (s s' : Bool) (d d' : ℕ), d < t → d' < t →
      (cond s (Y j) (X j) + n - d) % n = (cond s' (Y j') (X j') + n - d') % n →
      j = j' ∧ s = s' ∧ d = d' := by
    intro j j' s s' d d' hd hd' e
    have h := hbij.1 (a₁ := (j, s, ⟨d, hd⟩)) (a₂ := (j', s', ⟨d', hd'⟩))
      (Fin.ext (by rw [hf, hf]; exact e))
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact h
  have ep0 : ∀ j (s : Bool), (cond s (Y j) (X j) + n - 0) % n = cond s (Y j) (X j) := by
    intro j s
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (eplt j s)]
  have neXY : ∀ j j', X j ≠ Y j' := by
    intro j j' e
    have h := gap j j' false true 0 0 ht ht (by rw [ep0, ep0]; exact e)
    exact absurd h.2.1 (by decide)
  have injX : ∀ j j', X j = X j' → j = j' := fun j j' e =>
    (gap j j' false false 0 0 ht ht (by rw [ep0, ep0]; exact e)).1
  have injY : ∀ j j', Y j = Y j' → j = j' := fun j j' e =>
    (gap j j' true true 0 0 ht ht (by rw [ep0, ep0]; exact e)).1
  obtain ⟨isT, hT⟩ : ∃ isT : ℕ → Prop, ∀ z, isT z ↔ ∃ j, ∃ s : Bool, cond s (Y j) (X j) = z :=
    ⟨_, fun _ => Iff.rfl⟩
  have Tlt : ∀ z, isT z → z < n := by
    intro z hz
    obtain ⟨j, s, rfl⟩ := (hT z).1 hz
    exact eplt j s
  have nogap : ∀ z z' d, isT z → isT z' → 0 < d → d < t → z = (z' + n - d) % n → False := by
    intro z z' d hz hz' hd0 hdt e
    obtain ⟨j, s, rfl⟩ := (hT z).1 hz
    obtain ⟨j', s', rfl⟩ := (hT z').1 hz'
    have h := gap j j' s s' 0 d ht hdt (by rw [ep0]; exact e)
    omega
  have cl : ∀ z, isT z → isT ((z + n - t) % n) := by
    intro z hz
    have zlt := Tlt z hz
    have hc : (z + n - t) % n < n := Nat.mod_lt _ hnpos
    obtain ⟨d, hd, j', hj'⟩ := U1 _ hc
    have hw : isT (((z + n - t) % n + d) % n) := by
      rcases hj' with e | e
      · exact (hT _).2 ⟨j', false, e.symm⟩
      · exact (hT _).2 ⟨j', true, e.symm⟩
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hd0, Nat.add_zero, Nat.mod_mod] at hw
      exact hw
    · exfalso
      refine nogap _ z (t - d) hw hz (by omega) (by omega) ?_
      have m1 := mod_spec (m := n) (y := z + n - t) (by omega)
      have m2 := mod_spec (m := n) (y := (z + n - t) % n + d) (by omega)
      have m3 := mod_spec (m := n) (y := z + n - (t - d)) (by omega)
      omega
  have down : ∀ i y, isT y → ∀ z, z + i * t = y → isT z := by
    intro i
    induction i with
    | zero =>
      intro y hy z hz
      rw [Nat.zero_mul, Nat.add_zero] at hz
      rw [hz]; exact hy
    | succ i ih =>
      intro y hy z hz
      have hy' := cl y hy
      have ylt := Tlt y hy
      rw [Nat.add_mul, Nat.one_mul] at hz
      have m := mod_spec (m := n) (y := y + n - t) (by omega)
      have e : (y + n - t) % n = y - t := by omega
      rw [e] at hy'
      exact ih (y - t) hy' z (by omega)
  obtain ⟨y0, hy0⟩ : ∃ y0, X ⟨0, hq⟩ = y0 := ⟨_, rfl⟩
  have hy0T : isT y0 := (hT _).2 ⟨⟨0, hq⟩, false, hy0⟩
  obtain ⟨c0, hc0e⟩ : ∃ c0, y0 % t = c0 := ⟨_, rfl⟩
  have hc0 : c0 < t := by rw [← hc0e]; exact Nat.mod_lt _ ht
  have hc0T : isT c0 := by
    refine down (y0 / t) y0 hy0T c0 ?_
    have e1 := Nat.mod_add_div y0 t
    rw [Nat.mul_comm] at e1
    omega
  have htop : isT (c0 + n - t) := by
    have h1 := cl c0 hc0T
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  have divlt : ∀ z, z < n → z / t < 2 * q := fun z hz =>
    Nat.div_lt_of_lt_mul (by
      rw [hn] at hz
      calc z < 2 * q * t := hz
        _ = t * (2 * q) := Nat.mul_comm _ _)
  have OT : ∀ z, z < n → z % t = c0 → isT z := by
    intro z hz hz3
    have hzd := divlt z hz
    refine down (2 * q - 1 - z / t) (c0 + n - t) htop z ?_
    have e1 := Nat.mod_add_div z t
    rw [Nat.mul_comm] at e1
    have e2 : z / t * t + (2 * q - 1 - z / t) * t = (2 * q - 1) * t := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  have TO : ∀ z, isT z → z % t = c0 := by
    intro z hz
    by_contra hne
    have zlt := Tlt z hz
    have e1 := Nat.mod_add_div z t
    rw [Nat.mul_comm] at e1
    have hrt := Nat.mod_lt z ht
    have hzd := divlt z zlt
    have hk : z / t * t + t ≤ n := by
      have h3 := Nat.mul_le_mul_right t (show z / t + 1 ≤ 2 * q by omega)
      rw [Nat.add_mul, Nat.one_mul, ← hn] at h3
      exact h3
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hz' : isT (c0 + z / t * t) :=
        OT _ (by omega) (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0])
      refine nogap z _ (c0 - z % t) hz hz' (by omega) (by omega) ?_
      have m := mod_spec (m := n) (y := c0 + z / t * t + n - (c0 - z % t)) (by omega)
      omega
    · rcases Nat.lt_or_ge (z / t + 1) (2 * q) with hsm | hbig
      · have hk2 : (z / t + 1) * t + t ≤ n := by
          have h3 := Nat.mul_le_mul_right t (show z / t + 1 + 1 ≤ 2 * q by omega)
          rw [Nat.add_mul, Nat.one_mul, ← hn] at h3
          exact h3
        have e5 : (z / t + 1) * t = z / t * t + t := by rw [Nat.add_mul, Nat.one_mul]
        have hz' : isT (c0 + (z / t + 1) * t) :=
          OT _ (by omega) (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0])
        refine nogap z _ (t - z % t + c0) hz hz' (by omega) (by omega) ?_
        have m := mod_spec (m := n) (y := c0 + (z / t + 1) * t + n - (t - z % t + c0))
          (by omega)
        omega
      · have e6 : z / t * t + t = n := by
          have : z / t = 2 * q - 1 := by omega
          rw [this]; exact top
        refine nogap z c0 (t - z % t + c0) hz hc0T (by omega) (by omega) ?_
        have m := mod_spec (m := n) (y := c0 + n - (t - z % t + c0)) (by omega)
        omega
  have hXc : ∀ j, X j % t = c0 := fun j => TO _ ((hT _).2 ⟨j, false, rfl⟩)
  have hYc : ∀ j, Y j % t = c0 := fun j => TO _ ((hT _).2 ⟨j, true, rfl⟩)
  have exX : ∀ j, X j = X j / t * t + c0 := by
    intro j
    have e1 := Nat.mod_add_div (X j) t
    rw [Nat.mul_comm] at e1
    have := hXc j
    omega
  have exY : ∀ j, Y j = Y j / t * t + c0 := by
    intro j
    have e1 := Nat.mod_add_div (Y j) t
    rw [Nat.mul_comm] at e1
    have := hYc j
    omega
  have eqdiv : ∀ u v, u % t = c0 → v % t = c0 → u / t = v / t → u = v := by
    intro u v hu hv e
    have h1 := Nat.mod_add_div u t
    have h2 := Nat.mod_add_div v t
    rw [e] at h1
    omega
  obtain ⟨r, hr⟩ : ∃ r, r = t - 1 - c0 := ⟨_, rfl⟩
  have arcX : ∀ j c, arc n (X j) (Y j) c ↔
      arc (2 * q) (X j / t) (Y j / t) ((c + r) / t) := by
    intro j c
    have ex := exX j
    have ey := exY j
    have k1 := scale_lt (α := X j / t) (c := c + r) ht
    have k2 := scale_lt (α := Y j / t) (c := c + r) ht
    have k3 := scale_lt2 (t := t) (α := X j / t) (β := Y j / t) (o := c0) ht
    have k4 := scale_lt2 (t := t) (α := Y j / t) (β := X j / t) (o := c0) ht
    rw [arc_iff, arc_iff]
    constructor <;> intro <;> omega
  refine ⟨fun j => X j / t, fun j => Y j / t, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j; exact divlt _ (hX j)
  · intro j; exact divlt _ (hY j)
  · intro j j' e; exact neXY j j' (eqdiv _ _ (hXc j) (hYc j') e)
  · intro j j' e; exact injX j j' (eqdiv _ _ (hXc j) (hXc j') e)
  · intro j j' e; exact injY j j' (eqdiv _ _ (hYc j) (hYc j') e)
  · intro k k' hk hk'
    by_contra hcon
    have hcon' : ∀ j, ((k ≤ X j / t ∧ X j / t < k') ↔ (k ≤ Y j / t ∧ Y j / t < k')) := by
      intro j
      by_contra hj
      exact hcon ⟨j, hj⟩
    have par : ∀ j, arc (2 * q) (X j / t) (Y j / t) k ↔ arc (2 * q) (X j / t) (Y j / t) k' := by
      intro j
      have h := hcon' j
      have hne : X j / t ≠ Y j / t := fun e => neXY j j (eqdiv _ _ (hXc j) (hYc j) e)
      unfold arc
      constructor <;> intro <;> omega
    have hkt : k * t + t ≤ k' * t := by
      have h3 := Nat.mul_le_mul_right t (show k + 1 ≤ k' by omega)
      rw [Nat.add_mul, Nat.one_mul] at h3
      exact h3
    have hk't : k' * t + t ≤ n := by
      have h3 := Nat.mul_le_mul_right t (show k' + 1 ≤ 2 * q by omega)
      rw [Nat.add_mul, Nat.one_mul, ← hn] at h3
      exact h3
    have gb : ∀ i, (if i < t then k' * t + i - r else k * t - r) < n := by
      intro i
      split_ifs <;> omega
    have hmem : ∀ c ∈ (range (t + 1)).image
        (fun i => (⟨if i < t then k' * t + i - r else k * t - r, gb i⟩ : Fin n)),
        ∀ j, (decide (arc (2 * q) (X j / t) (Y j / t) k') = true ↔
          arc n (X j) (Y j) c.val) := by
      intro c hc j
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
      rw [decide_eq_true_iff, arcX]
      show arc (2 * q) (X j / t) (Y j / t) k' ↔ arc (2 * q) (X j / t) (Y j / t)
        (((if i < t then k' * t + i - r else k * t - r) + r) / t)
      by_cases hit : i < t
      · rw [if_pos hit, show k' * t + i - r + r = k' * t + i by omega, div_block ht hit]
      · rw [if_neg hit]
        have hdiv : (k * t - r + r) / t = k := by
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · rw [hk0, Nat.zero_mul, Nat.zero_sub, Nat.zero_add]
            exact Nat.div_eq_of_lt (by omega)
          · have h3 := Nat.mul_le_mul_right t (show 1 ≤ k by omega)
            rw [Nat.one_mul] at h3
            rw [Nat.sub_add_cancel (by omega)]
            exact Nat.mul_div_cancel _ ht
        rw [hdiv]
        exact (par j).symm
    have hS := V (fun j => decide (arc (2 * q) (X j / t) (Y j / t) k')) _ hmem
    have hcard : ((range (t + 1)).image
        (fun i => (⟨if i < t then k' * t + i - r else k * t - r, gb i⟩ : Fin n))).card =
        t + 1 := by
      rw [card_image_of_injOn, card_range]
      intro i1 hi1 i2 hi2 e
      have e' : (if i1 < t then k' * t + i1 - r else k * t - r) =
          (if i2 < t then k' * t + i2 - r else k * t - r) := congrArg Fin.val e
      have h1 : i1 < t + 1 := by simpa using hi1
      have h2 : i2 < t + 1 := by simpa using hi2
      split_ifs at e' <;> omega
    omega
  · intro j
    have h := rc_scale (q := q) (t := t) (α := X j / t) (β := Y j / t) (o := c0)
      (divlt _ (hX j)) (divlt _ (hY j)) hc0
    rw [← exX j, ← exY j, ← hn] at h
    exact h

theorem good_of_valid {q t : ℕ} (hq : 0 < q) (ht : 0 < t)
    (E : Fin q → Fin (2 * q * t) × Fin (2 * q * t)) (V : Valid (2 * q * t) t E) :
    ∃ a b : Fin q → ℕ, Good q a b ∧
      ∀ j, rc (2 * q * t) (E j).1.val (E j).2.val = rc (2 * q) (a j) (b j) * t :=
  core hq ht rfl (fun j => (E j).1.val) (fun j => (E j).2.val) (fun j => (E j).1.isLt)
    (fun j => (E j).2.isLt) V

end PEqualNP.Outside.L_lib_2733

namespace PEqualNP.Outside.L_lib_2733
open Finset

theorem bk_iff {q t : ℕ} (hq : 0 < q) (ht : 0 < t) (allow : (Fin q → ℕ) → Prop) :
    (∃ E : Fin q → Fin (2 * q * t) × Fin (2 * q * t),
      allow (fun j => rc (2 * q * t) (E j).1.val (E j).2.val) ∧ Valid (2 * q * t) t E) ↔
    ∃ a b : Fin q → ℕ, Good q a b ∧ allow (fun j => rc (2 * q) (a j) (b j) * t) := by
  constructor
  · rintro ⟨E, hal, V⟩
    obtain ⟨a, b, G, hr⟩ := good_of_valid hq ht E V
    refine ⟨a, b, G, ?_⟩
    have e : (fun j => rc (2 * q * t) (E j).1.val (E j).2.val) =
        fun j => rc (2 * q) (a j) (b j) * t := funext hr
    rw [← e]
    exact hal
  · rintro ⟨a, b, G, hal⟩
    obtain ⟨E, hr, V⟩ := bank_of_good ht G
    refine ⟨E, ?_, V⟩
    have e : (fun j => rc (2 * q * t) (E j).1.val (E j).2.val) =
        fun j => rc (2 * q) (a j) (b j) * t := funext hr
    rw [e]
    exact hal

def BigP (h t : ℕ) (p : Fin h → ℕ) : Prop :=
  ∃ E : Fin (h + 2 * h) → Fin (2 * (h + 2 * h) * t) × Fin (2 * (h + 2 * h) * t),
    (fun r : Fin (h + 2 * h) → ℕ => (∀ j : Fin (h + 2 * h), h ≤ j.val → r j ≤ 2 * t) ∧
      ∀ i : Fin h, r (Fin.castAdd (2 * h) i) = p i)
      (fun j => rc (2 * (h + 2 * h) * t) (E j).1.val (E j).2.val) ∧
    Valid (2 * (h + 2 * h) * t) t E

def SmallP (h t : ℕ) (v : Fin h → ℕ) : Prop :=
  ∃ E : Fin h → Fin (2 * h * t) × Fin (2 * h * t),
    (fun r : Fin h → ℕ => r = v) (fun j => rc (2 * h * t) (E j).1.val (E j).2.val) ∧
    Valid (2 * h * t) t E

theorem bigP_iff {h t : ℕ} (hh : 0 < h) (ht : 0 < t) (p : Fin h → ℕ) :
    BigP h t p ↔ ∃ a b : Fin (h + 2 * h) → ℕ, Good (h + 2 * h) a b ∧
      ((∀ j : Fin (h + 2 * h), h ≤ j.val → rc (2 * (h + 2 * h)) (a j) (b j) * t ≤ 2 * t) ∧
        ∀ i : Fin h, rc (2 * (h + 2 * h)) (a (Fin.castAdd (2 * h) i))
          (b (Fin.castAdd (2 * h) i)) * t = p i) :=
  bk_iff (q := h + 2 * h) (by omega) ht
    (fun r => (∀ j : Fin (h + 2 * h), h ≤ j.val → r j ≤ 2 * t) ∧
      ∀ i : Fin h, r (Fin.castAdd (2 * h) i) = p i)

theorem smallP_iff {h t : ℕ} (hh : 0 < h) (ht : 0 < t) (v : Fin h → ℕ) :
    SmallP h t v ↔ ∃ a b : Fin h → ℕ, Good h a b ∧
      (fun j => rc (2 * h) (a j) (b j) * t) = v :=
  bk_iff hh ht (fun r => r = v)

theorem main1 {h t : ℕ} (hh : 0 < h) (ht : 0 < t) (p : Fin h → ℕ) :
    BigP h t p ↔ ∃ v : Fin h → ℕ, SmallP h t v ∧ ∀ i, p i = 3 * v i := by
  rw [bigP_iff hh ht]
  constructor
  · rintro ⟨a, b, G, hs, hp⟩
    have hs' : ∀ j : Fin (h + 2 * h), h ≤ j.val → rc (2 * (h + 2 * h)) (a j) (b j) ≤ 2 :=
      fun j hj => Nat.le_of_mul_le_mul_right (hs j hj) ht
    obtain ⟨a', b', G', hr⟩ := contract hh G hs'
    refine ⟨fun j => rc (2 * h) (a' j) (b' j) * t, (smallP_iff hh ht _).2 ⟨a', b', G', rfl⟩, ?_⟩
    intro i
    rw [← hp i, hr i, Nat.mul_assoc]
  · rintro ⟨v, hv, hp⟩
    obtain ⟨a', b', G', rfl⟩ := (smallP_iff hh ht _).1 hv
    obtain ⟨G, hs, hr⟩ := expand G'
    refine ⟨bigA h a', bigB h b', G, fun j hj => Nat.mul_le_mul_right t (hs j hj), ?_⟩
    intro i
    rw [hr i, hp i, Nat.mul_assoc]

theorem main (h t : ℕ) (hh : 0 < h) (ht : 0 < t) :
    (∀ p : Fin h → ℕ, BigP h t p ↔ ∃ v : Fin h → ℕ, SmallP h t v ∧ ∀ i, p i = 3 * v i) ∧
    ∀ R : ℕ, ((∃ p : Fin h → ℕ, BigP h t p ∧ ∀ i, p i ≤ R) ↔ 3 * (min 3 h) * t ≤ R) := by
  refine ⟨fun p => main1 hh ht p, fun R => ?_⟩
  constructor
  · rintro ⟨p, hbig, hpR⟩
    obtain ⟨v, hv, hp⟩ := (main1 hh ht p).1 hbig
    obtain ⟨a', b', G', rfl⟩ := (smallP_iff hh ht _).1 hv
    obtain ⟨i, hi⟩ := G'.lower hh
    calc 3 * min 3 h * t = 3 * (min 3 h * t) := Nat.mul_assoc _ _ _
      _ ≤ 3 * (rc (2 * h) (a' i) (b' i) * t) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right t hi)
      _ = p i := (hp i).symm
      _ ≤ R := hpR i
  · intro hR
    obtain ⟨a', b', G', hu⟩ := upper h hh
    refine ⟨fun i => 3 * (rc (2 * h) (a' i) (b' i) * t),
      (main1 hh ht _).2 ⟨fun j => rc (2 * h) (a' j) (b' j) * t,
        (smallP_iff hh ht _).2 ⟨a', b', G', rfl⟩, fun i => rfl⟩, ?_⟩
    intro i
    calc 3 * (rc (2 * h) (a' i) (b' i) * t) ≤ 3 * (min 3 h * t) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right t (hu i))
      _ = 3 * min 3 h * t := (Nat.mul_assoc _ _ _).symm
      _ ≤ R := hR

end PEqualNP.Outside.L_lib_2733

theorem PEqualNP.Outside.L_lib_2733 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  ∀ h t : ℕ, 0 < h → 0 < t →
    let big := fun (p : Fin h → ℕ) => bank (h+2*h) t (fun r =>
      (∀ j, h ≤ j.val → r j ≤ 2*t) ∧ ∀ i, r (Fin.castAdd (2*h) i) = p i)
    (∀ p : Fin h → ℕ, big p ↔ ∃ v : Fin h → ℕ,
      bank h t (fun r => r = v) ∧ ∀ i, p i = 3*v i) ∧
      ∀ R : ℕ, ((∃ p : Fin h → ℕ, big p ∧ ∀ i, p i ≤ R) ↔ 3*(min 3 h)*t ≤ R)) := by
  intro b l hb hl hit reach bank h t hh ht big
  have hhit : ∀ s (hs : 2 ≤ s) (c : Fin s) (e : Fin s × Fin s),
      hit s c e ↔ PEqualNP.Outside.L_lib_2733.arc s e.1.val e.2.val c.val :=
    fun s hs c e => PEqualNP.Outside.L_lib_2733.hit_iff_arc b l s hb hl hs c e
  have hbank : ∀ q (hq : 0 < q) (allow : (Fin q → ℕ) → Prop), bank q t allow ↔
      ∃ E : Fin q → Fin (2 * q * t) × Fin (2 * q * t),
        allow (fun j => PEqualNP.Outside.L_lib_2733.rc (2 * q * t) (E j).1.val (E j).2.val) ∧
        PEqualNP.Outside.L_lib_2733.Valid (2 * q * t) t E := by
    intro q hq allow
    have hs2 : 2 ≤ 2 * q * t := by
      have := Nat.mul_le_mul (show 2 ≤ 2 * q by omega) (show 1 ≤ t from ht)
      omega
    refine exists_congr fun E => and_congr Iff.rfl ?_
    constructor
    · intro H x S hS
      refine le_trans (Finset.card_le_card ?_) (H x)
      intro c hc
      exact PEqualNP.Outside.L_lib_2733.mem_filter_g.2
        ⟨Finset.mem_univ _, fun j => (hS c hc j).trans (hhit _ hs2 c (E j)).symm⟩
    · intro V x
      refine V x _ ?_
      intro c hc j
      exact ((PEqualNP.Outside.L_lib_2733.mem_filter_g.1 hc).2 j).trans (hhit _ hs2 c (E j))
  have M := PEqualNP.Outside.L_lib_2733.main h t hh ht
  refine ⟨fun p => ?_, fun R => ?_⟩
  · exact ((hbank (h + 2 * h) (by omega)
      (fun r => (∀ j : Fin (h + 2 * h), h ≤ j.val → r j ≤ 2 * t) ∧
        ∀ i : Fin h, r (Fin.castAdd (2 * h) i) = p i)).trans (M.1 p)).trans
      (exists_congr fun v => and_congr (hbank h hh (fun r => r = v)).symm Iff.rfl)
  · exact (exists_congr fun (p : Fin h → ℕ) => and_congr (hbank (h + 2 * h) (by omega)
      (fun r => (∀ j : Fin (h + 2 * h), h ≤ j.val → r j ≤ 2 * t) ∧
        ∀ i : Fin h, r (Fin.castAdd (2 * h) i) = p i)) Iff.rfl).trans (M.2 R)
