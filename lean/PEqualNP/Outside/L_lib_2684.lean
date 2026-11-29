import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2684.Geo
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

end PEqualNP.Outside.L_lib_2684.Geo

namespace PEqualNP.Outside.L_lib_2684.Geo.General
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

end PEqualNP.Outside.L_lib_2684.Geo.General

namespace PEqualNP.Outside.L_lib_2684.Geo.Several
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

end PEqualNP.Outside.L_lib_2684.Geo.Several

namespace PEqualNP.Outside.L_lib_2684
open PEqualNP.Outside.L_lib_2684.Geo PEqualNP.Outside.L_lib_2684.Geo.General PEqualNP.Outside.L_lib_2684.Geo.Several in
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

end PEqualNP.Outside.L_lib_2684

namespace PEqualNP.Outside.L_lib_2684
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
end PEqualNP.Outside.L_lib_2684

namespace PEqualNP.Outside.L_lib_2684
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

end PEqualNP.Outside.L_lib_2684

namespace PEqualNP.Outside.L_lib_2684
open Finset

noncomputable def ind (p : Prop) : ℕ := @ite ℕ p (Classical.propDecidable p) 1 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by unfold ind; rw [if_pos h]
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; rw [if_neg h]
theorem ind_le (p : Prop) : ind p ≤ 1 := by
  by_cases h : p
  · rw [ind_pos h]
  · rw [ind_neg h]; omega
theorem ind_dec (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by
  by_cases h : p
  · rw [ind_pos h, if_pos h]
  · rw [ind_neg h, if_neg h]
theorem ind_mono {p p' : Prop} (h : p → p') : ind p ≤ ind p' := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact Nat.zero_le _

theorem sum_ind {ι : Type} [Fintype ι] (a : ι) : ∑ t, ind (t = a) = 1 := by
  classical
  have h : ∀ t, ind (t = a) = if t = a then 1 else 0 := fun t => ind_dec _
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_ind' {ι : Type} [Fintype ι] (a : ι) : ∑ t, ind (a = t) = 1 := by
  classical
  have h : ∀ t, ind (a = t) = if a = t then 1 else 0 := fun t => ind_dec _
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true]

noncomputable def cnt {ι : Type} [Fintype ι] (p : ι → Prop) : ℕ :=
  (@Finset.filter ι p (fun _ => Classical.propDecidable _) Finset.univ).card

theorem cnt_eq {ι : Type} [Fintype ι] (p : ι → Prop) : cnt p = ∑ t, ind (p t) := by
  unfold cnt ind; rw [Finset.card_filter]

theorem cnt_congr {ι : Type} [Fintype ι] {p p' : ι → Prop} (h : ∀ t, p t ↔ p' t) : cnt p = cnt p' := by
  have : p = p' := funext fun t => propext (h t)
  rw [this]

theorem cnt_mono {ι : Type} [Fintype ι] {p p' : ι → Prop} (h : ∀ t, p t → p' t) :
    cnt p ≤ cnt p' := by
  rw [cnt_eq, cnt_eq]; exact Finset.sum_le_sum (fun t _ => ind_mono (h t))

theorem cnt_pos {ι : Type} [Fintype ι] (p : ι → Prop) (h : ∃ t, p t) : 1 ≤ cnt p := by
  obtain ⟨t, ht⟩ := h
  rw [cnt_eq, ← ind_pos ht]
  exact Finset.single_le_sum (f := fun t => ind (p t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)

theorem cnt_zero {ι : Type} [Fintype ι] (p : ι → Prop) (h : ∀ t, ¬ p t) : cnt p = 0 := by
  rw [cnt_eq]; exact Finset.sum_eq_zero (fun t _ => ind_neg (h t))

theorem exists_of_cnt {ι : Type} [Fintype ι] (p : ι → Prop) (h : 1 ≤ cnt p) : ∃ t, p t := by
  by_contra hcon
  rw [cnt_zero p (fun t ht => hcon ⟨t, ht⟩)] at h
  omega

theorem two_of_cnt {ι : Type} [Fintype ι] (p : ι → Prop) (h : 2 ≤ cnt p) :
    ∃ a b, a ≠ b ∧ p a ∧ p b := by
  unfold cnt at h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
  exact ⟨a, b, hab, (mem_filter_g.1 ha).2, (mem_filter_g.1 hb).2⟩

theorem cnt_sum {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι ⊕ κ → Prop) :
    cnt p = cnt (fun t => p (Sum.inl t)) + cnt (fun t => p (Sum.inr t)) := by
  rw [cnt_eq, cnt_eq, cnt_eq, Fintype.sum_sum_type]

theorem cnt_prod {α β : Type} [Fintype α] [Fintype β] (r : β → Prop) :
    cnt (fun t : α × β => r t.2) = Fintype.card α * cnt r := by
  rw [cnt_eq, cnt_eq, Fintype.sum_prod_type]
  simp

theorem cnt_inj {ι κ : Type} [Fintype ι] [Fintype κ] (f : κ → ι) (hf : Function.Injective f)
    (p' : κ → Prop) (p : ι → Prop) (h : ∀ t, p' t → p (f t)) : cnt p' ≤ cnt p := by
  classical
  unfold cnt
  rw [← Finset.card_image_of_injective _ hf]
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨Finset.mem_univ _, h t ht.2⟩

theorem cnt_two {ι : Type} [Fintype ι] (p : ι → Prop) (a b : ι) (hab : a ≠ b) (pa : p a)
    (pb : p b) : 2 ≤ cnt p := by
  rw [cnt_eq]
  have h : ∀ t, ind (t = a) + ind (t = b) ≤ ind (p t) := by
    intro t
    by_cases h1 : t = a
    · subst h1; rw [ind_pos rfl, ind_neg hab, ind_pos pa]
    · by_cases h2 : t = b
      · subst h2; rw [ind_neg h1, ind_pos rfl, ind_pos pb]
      · rw [ind_neg h1, ind_neg h2]; exact Nat.zero_le _
  calc 2 = ∑ t, (ind (t = a) + ind (t = b)) := by
        rw [Finset.sum_add_distrib, sum_ind, sum_ind]
    _ ≤ _ := Finset.sum_le_sum (fun t _ => h t)

theorem cnt_xor {ι : Type} [Fintype ι] (a b : ι → Prop) :
    cnt (fun t => ¬ (a t ↔ b t)) = cnt (fun t => a t ∧ ¬ b t) + cnt (fun t => b t ∧ ¬ a t) := by
  rw [cnt_eq, cnt_eq, cnt_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t _
  by_cases ha : a t <;> by_cases hb : b t
  · rw [ind_neg (by tauto), ind_neg (by tauto), ind_neg (by tauto)]
  · rw [ind_pos (by tauto), ind_pos (by tauto), ind_neg (by tauto)]
  · rw [ind_pos (by tauto), ind_neg (by tauto), ind_pos (by tauto)]
  · rw [ind_neg (by tauto), ind_neg (by tauto), ind_neg (by tauto)]

theorem cnt_small {α : Type} [Fintype α] (S : α → Prop) (g : α → ℕ) (lo hi : ℕ)
    (hinj : ∀ c c', S c → S c' → g c = g c' → c = c')
    (hmap : ∀ c, S c → lo < g c ∧ g c ≤ hi) : cnt S ≤ hi - lo := by
  classical
  unfold cnt
  rw [← Nat.card_Ioc lo hi, ← Finset.card_image_of_injOn (f := g)]
  · apply Finset.card_le_card
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    rw [Finset.mem_Ioc]
    exact hmap c (Finset.mem_filter.1 hc).2
  · intro c hc c' hc' h
    exact hinj c c' (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
      (Finset.mem_filter.1 (Finset.mem_coe.1 hc')).2 h

def Hit {n : ℕ} (e : Fin n × Fin n) (c : Fin n) : Prop :=
  (e.2.val < e.1.val ∧ e.2.val < c.val ∧ c.val ≤ e.1.val) ∨
  (e.1.val < e.2.val ∧ (c.val ≤ e.1.val ∨ e.2.val < c.val))

theorem Hs_pair {n : ℕ} (w : Fin n → ℤ) (u v : Fin n)
    (hw : ∀ j : Fin n, w j = (if j = u then -1 else 0) + (if j = v then 1 else 0)) (x : ℕ) :
    Hs w x = (if u.val < x then -1 else 0) + (if v.val < x then 1 else 0) := by
  unfold Hs
  have e : ∀ j : Fin n, (if j.val < x then w j else 0) =
      (if j = u then (if u.val < x then (-1:ℤ) else 0) else 0) +
      (if j = v then (if v.val < x then (1:ℤ) else 0) else 0) := by
    intro j
    rw [hw j]
    have a1 : (if j = u then (if u.val < x then (-1:ℤ) else 0) else 0) =
        if j.val < x then (if j = u then (-1:ℤ) else 0) else 0 := by
      by_cases h1 : j = u
      · subst h1; simp
      · simp [h1]
    have a2 : (if j = v then (if v.val < x then (1:ℤ) else 0) else 0) =
        if j.val < x then (if j = v then (1:ℤ) else 0) else 0 := by
      by_cases h1 : j = v
      · subst h1; simp
      · simp [h1]
    rw [a1, a2]; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

theorem hit_adm {l n : ℕ} (hl : 2 ≤ l) (w : Fin n → ℤ) (u v : Fin n) (huv : u ≠ v)
    (hw : ∀ j : Fin n, w j = (if j = u then -1 else 0) + (if j = v then 1 else 0)) (c : Fin n) :
    Adm2 l c w ↔ Hit (u, v) c := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hu := u.isLt
  have hv := v.isLt
  have hc := c.isLt
  have HP := Hs_pair w u v hw
  show _ ↔ ((v.val < u.val ∧ v.val < c.val ∧ c.val ≤ u.val) ∨
    (u.val < v.val ∧ (c.val ≤ u.val ∨ v.val < c.val)))
  constructor
  · rintro ⟨-, -, h3⟩
    have a := h3 (v.val + 1) (by omega)
    have b := h3 0 (Nat.zero_le _)
    rw [HP, HP] at a b
    split_ifs at a b <;> omega
  · intro h
    refine ⟨?_, fun j => ?_, fun x hx => ?_⟩
    · rw [HP, if_pos hu, if_pos hv]; norm_num
    · rw [hw j]; split_ifs <;> norm_num <;> omega
    · rw [HP, HP]; split_ifs <;> omega

theorem hit_iff {m l : ℕ} (hl : 2 ≤ l) (n : Fin m → ℕ) (c : (a : Fin m) → Fin (n a)) (i : Fin m)
    (u v : Fin (n i)) (huv : u ≠ v) (w : (a : Fin m) → Fin (n a) → ℤ)
    (hw1 : ∀ a, a ≠ i → ∀ j, w a j = 0)
    (hw2 : ∀ j, w i j = (if j = u then -1 else 0) + (if j = v then 1 else 0)) :
    (∀ a, Adm2 l (c a) (w a)) ↔ Hit (u, v) (c i) := by
  rw [← hit_adm hl (w i) u v huv hw2 (c i)]
  constructor
  · intro h; exact h i
  · intro h a
    by_cases ha : a = i
    · subst ha; exact h
    · have : w a = fun _ => 0 := funext (hw1 a ha)
      rw [this]; exact adm_zero _

def dist {n : ℕ} (e : Fin n × Fin n) : ℕ :=
  min ((e.1.val + n - e.2.val) % n) ((e.2.val + n - e.1.val) % n)

theorem dist_gt {n : ℕ} (u v : Fin n) (h : v.val < u.val) :
    dist (u, v) = min (u.val - v.val) (n - (u.val - v.val)) := by
  have hu := u.isLt
  show min ((u.val + n - v.val) % n) ((v.val + n - u.val) % n) = _
  have e1 : u.val + n - v.val = (u.val - v.val) + n := by omega
  rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem dist_lt {n : ℕ} (u v : Fin n) (h : u.val < v.val) :
    dist (u, v) = min (v.val - u.val) (n - (v.val - u.val)) := by
  have hv := v.isLt
  show min ((u.val + n - v.val) % n) ((v.val + n - u.val) % n) = _
  have e1 : v.val + n - u.val = (v.val - u.val) + n := by omega
  rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem dist_self {n : ℕ} (u : Fin n) : dist (u, u) = 0 := by
  show min ((u.val + n - u.val) % n) ((u.val + n - u.val) % n) = 0
  rw [Nat.add_sub_cancel_left, Nat.mod_self]; simp

def Sep {n : ℕ} (e : Fin n × Fin n) (x y : Fin n) : Prop := ¬ (Hit e x ↔ Hit e y)

def Rel {n : ℕ} (d : ℕ) {ι : Type} [Fintype ι] (P : ι → Fin n × Fin n) : Prop :=
  ∀ x y : Fin n, x ≠ y → d ≤ cnt (fun t => Sep (P t) x y)

noncomputable def prc (n R d : ℕ) : ℕ :=
  @ite ℕ (R = 1) (Classical.propDecidable _) (n * (d / 2) + (d % 2) * (n - 1))
    (@ite ℕ (R = 2 ∧ d = 1) (Classical.propDecidable _) ((2*(n-1)+2)/3) ((n*d+1)/2))

theorem prc_one {n R d : ℕ} (h : R = 1) : prc n R d = n * (d / 2) + (d % 2) * (n - 1) := by
  unfold prc; rw [if_pos h]
theorem prc_two {n R d : ℕ} (h1 : R ≠ 1) (h : R = 2 ∧ d = 1) :
    prc n R d = (2*(n-1)+2)/3 := by
  unfold prc; rw [if_neg h1, if_pos h]
theorem prc_gen {n R d : ℕ} (h1 : R ≠ 1) (h : ¬ (R = 2 ∧ d = 1)) :
    prc n R d = (n*d+1)/2 := by
  unfold prc; rw [if_neg h1, if_neg h]

end PEqualNP.Outside.L_lib_2684

namespace PEqualNP.Outside.L_lib_2684
open Finset

def succF (n : ℕ) (j : Fin n) : Fin n :=
  ⟨if j.val + 1 < n then j.val + 1 else 0, by have := j.isLt; split_ifs <;> omega⟩

theorem sep_succ {n : ℕ} (e : Fin n × Fin n) (x : Fin n) :
    Sep e x (succF n x) → e.1 ≠ e.2 ∧ (x = e.1 ∨ x = e.2) := by
  obtain ⟨u, v⟩ := e
  have hu := u.isLt
  have hv := v.isLt
  have hx := x.isLt
  simp only [Sep, Hit, succF, Fin.ext_iff, ne_eq]
  intro h
  split_ifs at h <;> omega

theorem deg_bound {n d : ℕ} (hn : 2 ≤ n) {ι : Type} [Fintype ι] (P : ι → Fin n × Fin n)
    (hR : Rel d P) : n * d ≤ 2 * cnt (fun t => (P t).1 ≠ (P t).2) := by
  have h1 : ∀ x : Fin n, d ≤ ∑ t, ind (Sep (P t) x (succF n x)) := by
    intro x
    rw [← cnt_eq]
    apply hR
    intro h
    have := congrArg Fin.val h
    have hx := x.isLt
    simp only [succF] at this
    split_ifs at this <;> omega
  have h2 : ∑ _x : Fin n, d ≤ ∑ x : Fin n, ∑ t, ind (Sep (P t) x (succF n x)) :=
    Finset.sum_le_sum (fun x _ => h1 x)
  rw [Finset.sum_comm] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 : ∀ t, ∑ x : Fin n, ind (Sep (P t) x (succF n x)) ≤ 2 * ind ((P t).1 ≠ (P t).2) := by
    intro t
    by_cases hp : (P t).1 ≠ (P t).2
    · rw [ind_pos hp]
      calc ∑ x : Fin n, ind (Sep (P t) x (succF n x))
          ≤ ∑ x : Fin n, (ind (x = (P t).1) + ind (x = (P t).2)) := by
            apply Finset.sum_le_sum; intro x _
            by_cases hs : Sep (P t) x (succF n x)
            · have hle := ind_le (Sep (P t) x (succF n x))
              rcases (sep_succ _ _ hs).2 with h | h
              · rw [ind_pos h]; omega
              · rw [ind_pos h]; omega
            · rw [ind_neg hs]; exact Nat.zero_le _
        _ = 2 := by rw [Finset.sum_add_distrib, sum_ind, sum_ind]
        _ = 2 * 1 := rfl
    · rw [ind_neg hp]
      apply le_of_eq; apply Finset.sum_eq_zero; intro x _
      exact ind_neg (fun hs => hp (sep_succ _ _ hs).1)
  calc n * d ≤ ∑ t, ∑ x : Fin n, ind (Sep (P t) x (succF n x)) := h2
    _ ≤ ∑ t, 2 * ind ((P t).1 ≠ (P t).2) := Finset.sum_le_sum (fun t _ => h3 t)
    _ = 2 * cnt (fun t => (P t).1 ≠ (P t).2) := by rw [cnt_eq, Finset.mul_sum]

theorem iso_exists {n : ℕ} (hn : 3 ≤ n) (e : Fin n × Fin n) (hp : e.1 ≠ e.2) (hd : dist e ≤ 1) :
    ∃ z : Fin n, ∀ x y : Fin n, Sep e x y ↔ ¬ (x = z ↔ y = z) := by
  obtain ⟨u, v⟩ := e
  have hu := u.isLt
  have hv := v.isLt
  have hne : u.val ≠ v.val := fun h => hp (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [dist_lt u v h] at hd
    by_cases h1 : v.val = u.val + 1
    · refine ⟨v, fun x y => ?_⟩
      have hx := x.isLt
      have hy := y.isLt
      simp only [Sep, Hit, Fin.ext_iff]; omega
    · refine ⟨u, fun x y => ?_⟩
      have hx := x.isLt
      have hy := y.isLt
      simp only [Sep, Hit, Fin.ext_iff]; omega
  · rw [dist_gt u v h] at hd
    by_cases h1 : u.val = v.val + 1
    · refine ⟨u, fun x y => ?_⟩
      have hx := x.isLt
      have hy := y.isLt
      simp only [Sep, Hit, Fin.ext_iff]; omega
    · refine ⟨v, fun x y => ?_⟩
      have hx := x.isLt
      have hy := y.isLt
      simp only [Sep, Hit, Fin.ext_iff]; omega

theorem arith_R1 {n d : ℕ} (hn : 2 ≤ n) (m : Fin n → ℕ)
    (h : ∀ x y : Fin n, x ≠ y → d ≤ m x + m y) :
    n * (d / 2) + (d % 2) * (n - 1) ≤ ∑ z, m z := by
  obtain ⟨z0, -, hz0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) m
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hK : ∀ z ∈ Finset.univ.erase z0, d / 2 + d % 2 + (d / 2 - m z0) ≤ m z := by
    intro z hz
    have h1 := h z z0 (Finset.ne_of_mem_erase hz)
    have h2 := hz0 z (Finset.mem_univ _)
    omega
  have hs := Finset.sum_le_sum hK
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  obtain ⟨N, hN⟩ : ∃ N, n - 1 = N := ⟨_, rfl⟩
  have hn' : n = N + 1 := by omega
  rw [hN] at hs ⊢
  have e1 : N * (d / 2 + d % 2 + (d / 2 - m z0)) =
      N * (d / 2) + N * (d % 2) + N * (d / 2 - m z0) := by ring
  have e2 : n * (d / 2) = N * (d / 2) + d / 2 := by rw [hn']; ring
  have e3 : d % 2 * N = N * (d % 2) := by ring
  have e4 : d / 2 - m z0 ≤ N * (d / 2 - m z0) := Nat.le_mul_of_pos_left _ (by omega)
  rw [e1] at hs
  rw [e2, e3]
  generalize N * (d / 2) = A at *
  generalize N * (d % 2) = B at *
  generalize N * (d / 2 - m z0) = C at *
  omega

theorem lower_R1 {n d : ℕ} (hn : 3 ≤ n) {ι : Type} [Fintype ι] (P : ι → Fin n × Fin n)
    (hdist : ∀ t, (P t).1 ≠ (P t).2 → dist (P t) ≤ 1) (hR : Rel d P) :
    n * (d / 2) + (d % 2) * (n - 1) ≤ cnt (fun t => (P t).1 ≠ (P t).2) := by
  have hz : ∀ t, ∃ z : Fin n, (P t).1 ≠ (P t).2 →
      ∀ x y : Fin n, Sep (P t) x y ↔ ¬ (x = z ↔ y = z) := by
    intro t
    by_cases hp : (P t).1 ≠ (P t).2
    · obtain ⟨z, hz⟩ := iso_exists hn (P t) hp (hdist t hp)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨⟨0, by omega⟩, fun h => absurd h hp⟩
  choose z hz using hz
  have hnp : ∀ t, ¬ ((P t).1 ≠ (P t).2) → ∀ x y, ¬ Sep (P t) x y := by
    intro t hp x y hs
    apply hs
    have : (P t).1.val = (P t).2.val := by
      by_contra h; exact hp (fun e => h (congrArg Fin.val e))
    unfold Hit; omega
  obtain ⟨mm, hmm⟩ : ∃ mm : Fin n → ℕ, ∀ x, mm x = cnt (fun t => (P t).1 ≠ (P t).2 ∧ z t = x) :=
    ⟨_, fun _ => rfl⟩
  have key : ∀ x y : Fin n, x ≠ y → cnt (fun t => Sep (P t) x y) = mm x + mm y := by
    intro x y hxy
    rw [hmm, hmm, cnt_eq, cnt_eq, cnt_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _
    by_cases hp : (P t).1 ≠ (P t).2
    · have hs := hz t hp x y
      rcases eq_or_ne (z t) x with h1 | h1
      · have h2 : z t ≠ y := fun h => hxy (h1.symm.trans h)
        rw [ind_pos (hs.2 (fun hh => h2 (hh.1 h1.symm).symm)), ind_pos ⟨hp, h1⟩,
          ind_neg (fun h => h2 h.2)]
      · rcases eq_or_ne (z t) y with h2 | h2
        · rw [ind_pos (hs.2 (fun hh => h1 (hh.2 h2.symm).symm)), ind_neg (fun h => h1 h.2),
            ind_pos ⟨hp, h2⟩]
        · rw [ind_neg (fun h => hs.1 h ⟨fun e => absurd e.symm h1, fun e => absurd e.symm h2⟩),
            ind_neg (fun h => h1 h.2), ind_neg (fun h => h2 h.2)]
    · rw [ind_neg (hnp t hp x y), ind_neg (fun h => hp h.1), ind_neg (fun h => hp h.1)]
  have hsum : ∑ x, mm x = cnt (fun t => (P t).1 ≠ (P t).2) := by
    simp only [hmm, cnt_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    by_cases hp : (P t).1 ≠ (P t).2
    · rw [ind_pos hp]
      refine Eq.trans (Finset.sum_congr rfl (fun x _ => ?_)) (sum_ind' (z t))
      by_cases h : z t = x
      · rw [ind_pos ⟨hp, h⟩, ind_pos h]
      · rw [ind_neg (fun hh => h hh.2), ind_neg h]
    · rw [ind_neg hp]; apply Finset.sum_eq_zero; intro x _; exact ind_neg (fun h => hp h.1)
  rw [← hsum]
  exact arith_R1 (by omega) mm (fun x y hxy => by rw [← key x y hxy]; exact hR x y hxy)

theorem small_side {n : ℕ} (e : Fin n × Fin n) (hd : e.1 ≠ e.2 → dist e ≤ 2) :
    ∃ S : Fin n → Prop, cnt S ≤ 2 * ind (e.1 ≠ e.2) ∧ ∀ x y, Sep e x y ↔ ¬ (S x ↔ S y) := by
  obtain ⟨u, v⟩ := e
  have hu := u.isLt
  have hv := v.isLt
  show ∃ S : Fin n → Prop, cnt S ≤ 2 * ind (u ≠ v) ∧ ∀ x y, Sep (u, v) x y ↔ ¬ (S x ↔ S y)
  by_cases hp : u = v
  · refine ⟨fun _ => False, ?_, fun x y => ?_⟩
    · rw [cnt_zero _ (fun _ h => h)]; exact Nat.zero_le _
    · have hv' : u.val = v.val := congrArg Fin.val hp
      have hH : ∀ c : Fin n, ¬ Hit (u, v) c := by
        intro c
        show ¬ ((v.val < u.val ∧ v.val < c.val ∧ c.val ≤ u.val) ∨
          (u.val < v.val ∧ (c.val ≤ u.val ∨ v.val < c.val)))
        omega
      constructor
      · intro h
        exact absurd (Iff.intro (fun a => absurd a (hH x)) (fun a => absurd a (hH y))) h
      · intro h; exact absurd Iff.rfl h
  · have hne : u.val ≠ v.val := fun h => hp (Fin.ext h)
    have hd' : dist (u, v) ≤ 2 := hd hp
    rw [ind_pos hp]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [dist_lt u v h] at hd'
      by_cases h2 : v.val - u.val ≤ 2
      · refine ⟨fun c => u.val < c.val ∧ c.val ≤ v.val, ?_, fun x y => ?_⟩
        · have := cnt_small (fun c : Fin n => u.val < c.val ∧ c.val ≤ v.val) Fin.val u.val v.val
            (fun c c' _ _ h => Fin.ext h) (fun c hc => hc)
          omega
        · simp only [Sep, Hit]; omega
      · refine ⟨fun c => c.val ≤ u.val ∨ v.val < c.val, ?_, fun x y => ?_⟩
        · have := cnt_small (fun c : Fin n => c.val ≤ u.val ∨ v.val < c.val)
            (fun c => if c.val ≤ u.val then c.val + n else c.val) v.val (u.val + n)
            (fun c c' hc hc' h => by
              apply Fin.ext
              have := c.isLt; have := c'.isLt
              split_ifs at h <;> omega)
            (fun c hc => by
              have := c.isLt
              split_ifs <;> omega)
          omega
        · simp only [Sep, Hit]; omega
    · rw [dist_gt u v h] at hd'
      by_cases h2 : u.val - v.val ≤ 2
      · refine ⟨fun c => v.val < c.val ∧ c.val ≤ u.val, ?_, fun x y => ?_⟩
        · have := cnt_small (fun c : Fin n => v.val < c.val ∧ c.val ≤ u.val) Fin.val v.val u.val
            (fun c c' _ _ h => Fin.ext h) (fun c hc => hc)
          omega
        · simp only [Sep, Hit]; omega
      · refine ⟨fun c => c.val ≤ v.val ∨ u.val < c.val, ?_, fun x y => ?_⟩
        · have := cnt_small (fun c : Fin n => c.val ≤ v.val ∨ u.val < c.val)
            (fun c => if c.val ≤ v.val then c.val + n else c.val) u.val (v.val + n)
            (fun c c' hc hc' h => by
              apply Fin.ext
              have := c.isLt; have := c'.isLt
              split_ifs at h <;> omega)
            (fun c hc => by
              have := c.isLt
              split_ifs <;> omega)
          omega
        · simp only [Sep, Hit]; omega

theorem lower_R2 {n : ℕ} {ι : Type} [Fintype ι] (P : ι → Fin n × Fin n)
    (hdist : ∀ t, (P t).1 ≠ (P t).2 → dist (P t) ≤ 2) (hR : Rel 1 P) :
    2 * n ≤ 3 * cnt (fun t => (P t).1 ≠ (P t).2) + 2 := by
  choose S hS1 hS2 using fun t => small_side (P t) (hdist t)
  have hsep : ∀ x y : Fin n, x ≠ y → ∃ t, ¬ (S t x ↔ S t y) := by
    intro x y hxy
    have := hR x y hxy
    by_contra hcon
    rw [cnt_zero _ (fun t ht => hcon ⟨t, (hS2 t x y).1 ht⟩)] at this
    omega
  obtain ⟨wt, hwt⟩ : ∃ wt : Fin n → ℕ, ∀ c, wt c = cnt (fun t => S t c) := ⟨_, fun _ => rfl⟩
  have hprop : ∀ t c, S t c → (P t).1 ≠ (P t).2 := by
    intro t c hc
    by_contra hp
    have h1 := hS1 t
    rw [ind_neg (not_not.2 hp)] at h1
    have h2 := cnt_pos (S t) ⟨c, hc⟩
    omega
  have htot : ∑ c, wt c ≤ 2 * cnt (fun t => (P t).1 ≠ (P t).2) := by
    simp only [hwt, cnt_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum; intro t _
    have := hS1 t
    rw [cnt_eq] at this; exact this
  have h0 : cnt (fun c => wt c = 0) ≤ 1 := by
    by_contra hcon
    obtain ⟨x, y, hxy, hx, hy⟩ := two_of_cnt _ (by omega : 2 ≤ cnt (fun c => wt c = 0))
    obtain ⟨t, ht⟩ := hsep x y hxy
    rw [hwt] at hx hy
    have ax : ¬ S t x := fun h => by have := cnt_pos (fun t => S t x) ⟨t, h⟩; omega
    have ay : ¬ S t y := fun h => by have := cnt_pos (fun t => S t y) ⟨t, h⟩; omega
    exact ht ⟨fun h => absurd h ax, fun h => absurd h ay⟩
  have h1 : cnt (fun c => wt c = 1) ≤ cnt (fun t => (P t).1 ≠ (P t).2) := by
    have a1 : ∀ c, ind (wt c = 1) ≤ ∑ t, ind (wt c = 1 ∧ S t c) := by
      intro c
      by_cases hc : wt c = 1
      · obtain ⟨t, ht⟩ := exists_of_cnt (fun t => S t c) (by rw [← hwt]; omega)
        calc ind (wt c = 1) = ind (wt c = 1 ∧ S t c) := by
              rw [ind_pos hc, ind_pos (⟨hc, ht⟩ : wt c = 1 ∧ S t c)]
          _ ≤ _ := Finset.single_le_sum (f := fun t => ind (wt c = 1 ∧ S t c))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      · rw [ind_neg hc]; exact Nat.zero_le _
    have a2 : ∀ t, ∑ c, ind (wt c = 1 ∧ S t c) ≤ ind ((P t).1 ≠ (P t).2) := by
      intro t
      rw [← cnt_eq]
      by_cases hp : (P t).1 ≠ (P t).2
      · rw [ind_pos hp]
        by_contra hcon
        obtain ⟨x, y, hxy, hx, hy⟩ := two_of_cnt _ (by omega : 2 ≤ cnt (fun c => wt c = 1 ∧ S t c))
        obtain ⟨t', ht'⟩ := hsep x y hxy
        have hxw := hx.1
        have hyw := hy.1
        rw [hwt] at hxw hyw
        have hne : t' ≠ t := by
          rintro rfl; exact ht' ⟨fun _ => hy.2, fun _ => hx.2⟩
        have ax : ¬ S t' x := fun h => by
          have := cnt_two (fun t => S t x) t' t hne h hx.2; omega
        have ay : ¬ S t' y := fun h => by
          have := cnt_two (fun t => S t y) t' t hne h hy.2; omega
        exact ht' ⟨fun h => absurd h ax, fun h => absurd h ay⟩
      · rw [ind_neg hp, cnt_zero _ (fun c hc => hp (hprop t c hc.2))]
    calc cnt (fun c => wt c = 1) = ∑ c, ind (wt c = 1) := cnt_eq _
      _ ≤ ∑ c, ∑ t, ind (wt c = 1 ∧ S t c) := Finset.sum_le_sum (fun c _ => a1 c)
      _ = ∑ t, ∑ c, ind (wt c = 1 ∧ S t c) := Finset.sum_comm
      _ ≤ ∑ t, ind ((P t).1 ≠ (P t).2) := Finset.sum_le_sum (fun t _ => a2 t)
      _ = cnt (fun t => (P t).1 ≠ (P t).2) := (cnt_eq _).symm
  have hpt : ∀ c, 2 ≤ wt c + ind (wt c = 1) + 2 * ind (wt c = 0) := by
    intro c
    by_cases c0 : wt c = 0
    · rw [ind_pos c0]; omega
    · by_cases c1 : wt c = 1
      · rw [ind_pos c1]; omega
      · omega
  have hs : ∑ _c : Fin n, 2 ≤ ∑ c, (wt c + ind (wt c = 1) + 2 * ind (wt c = 0)) :=
    Finset.sum_le_sum (fun c _ => hpt c)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have e1 := cnt_eq (fun c : Fin n => wt c = 1)
  have e0 := cnt_eq (fun c : Fin n => wt c = 0)
  omega

theorem lower {n R d : ℕ} (hn : 3 ≤ n) {ι : Type} [Fintype ι] (P : ι → Fin n × Fin n)
    (hdist : ∀ t, (P t).1 ≠ (P t).2 → dist (P t) ≤ R) (hR : Rel d P) :
    prc n R d ≤ cnt (fun t => (P t).1 ≠ (P t).2) := by
  by_cases h1 : R = 1
  · rw [prc_one h1]; subst h1; exact lower_R1 hn P hdist hR
  · by_cases h2 : R = 2 ∧ d = 1
    · rw [prc_two h1 h2]
      obtain ⟨rfl, rfl⟩ := h2
      have := lower_R2 P hdist hR
      omega
    · rw [prc_gen h1 h2]
      have := deg_bound (by omega) P hR
      generalize n * d = X at *
      omega

end PEqualNP.Outside.L_lib_2684

namespace PEqualNP.Outside.L_lib_2684
open Finset

def Good (n R d k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (P : ι → Fin n × Fin n),
    Fintype.card ι = k ∧ (∀ t, dist (P t) ≤ R) ∧ Rel d P

theorem mkGood {n R d k : ℕ} {ι : Type} [Fintype ι] (U V : ι → ℕ)
    (hcard : Fintype.card ι = k)
    (hb : ∀ t, V t < U t ∧ U t < n)
    (hdist : ∀ t, U t - V t ≤ R ∨ n - (U t - V t) ≤ R)
    (hrel : ∀ x y : Fin n, x ≠ y → d ≤ cnt (fun t =>
      ¬ ((V t < x.val ∧ x.val ≤ U t) ↔ (V t < y.val ∧ y.val ≤ U t)))) :
    Good n R d k := by
  obtain ⟨P, hP⟩ : ∃ P : ι → Fin n × Fin n, ∀ t, (P t).1.val = U t ∧ (P t).2.val = V t :=
    ⟨fun t => (⟨U t, (hb t).2⟩, ⟨V t, lt_trans (hb t).1 (hb t).2⟩), fun t => ⟨rfl, rfl⟩⟩
  refine ⟨ι, inferInstance, P, hcard, fun t => ?_, fun x y hxy => ?_⟩
  · have h : dist (P t) = min ((P t).1.val - (P t).2.val) (n - ((P t).1.val - (P t).2.val)) :=
      dist_gt (P t).1 (P t).2 (by rw [(hP t).1, (hP t).2]; exact (hb t).1)
    rw [h, (hP t).1, (hP t).2]
    have := hdist t
    omega
  · refine le_trans (hrel x y hxy) (le_of_eq (cnt_congr (fun t => ?_)))
    have := hb t
    unfold Sep Hit
    rw [(hP t).1, (hP t).2]
    omega

def iU (n z : ℕ) : ℕ := if z = 0 then n - 1 else z
def iV (z : ℕ) : ℕ := z - 1

theorem iso_two {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hxy : x ≠ y) :
    2 ≤ cnt (fun z : Fin n => ¬ ((iV z.val < x.val ∧ x.val ≤ iU n z.val) ↔
      (iV z.val < y.val ∧ y.val ≤ iU n z.val))) := by
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hx := x.isLt
  have hy := y.isLt
  apply cnt_two _ x y hxy
  · simp only [iU, iV]; split_ifs <;> omega
  · simp only [iU, iV]; split_ifs <;> omega

theorem iso_copies {n : ℕ} (hn : 3 ≤ n) (e : ℕ) (x y : Fin n) (hxy : x ≠ y) :
    e * 2 ≤ cnt (fun t : Fin e × Fin n => ¬ ((iV t.2.val < x.val ∧ x.val ≤ iU n t.2.val) ↔
      (iV t.2.val < y.val ∧ y.val ≤ iU n t.2.val))) := by
  rw [cnt_prod (fun z : Fin n => ¬ ((iV z.val < x.val ∧ x.val ≤ iU n z.val) ↔
      (iV z.val < y.val ∧ y.val ≤ iU n z.val))), Fintype.card_fin]
  exact Nat.mul_le_mul_left e (iso_two hn x y hxy)

theorem good_R1 {n d R : ℕ} (hn : 3 ≤ n) (hR : 0 < R) :
    Good n R d (n * (d / 2) + (d % 2) * (n - 1)) := by
  apply mkGood (ι := (Fin (d / 2) × Fin n) ⊕ (Fin (d % 2) × Fin (n - 1)))
    (fun t => Sum.elim (fun a => iU n a.2.val) (fun a => a.2.val + 1) t)
    (fun t => Sum.elim (fun a => iV a.2.val) (fun a => a.2.val) t)
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_comm n]
  · rintro (⟨a, z⟩ | ⟨a, k⟩)
    · have := z.isLt
      simp only [Sum.elim_inl, iU, iV]; split_ifs <;> omega
    · have := k.isLt
      simp only [Sum.elim_inr]; omega
  · rintro (⟨a, z⟩ | ⟨a, k⟩)
    · have := z.isLt
      simp only [Sum.elim_inl, iU, iV]; split_ifs <;> omega
    · have := k.isLt
      simp only [Sum.elim_inr]; omega
  · intro x y hxy
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have hx := x.isLt
    have hy := y.isLt
    rw [cnt_sum]
    have h2 : d % 2 * 1 ≤ cnt (fun t : Fin (d % 2) × Fin (n - 1) =>
        ¬ ((t.2.val < x.val ∧ x.val ≤ t.2.val + 1) ↔ (t.2.val < y.val ∧ y.val ≤ t.2.val + 1))) := by
      rw [cnt_prod (fun k : Fin (n - 1) =>
        ¬ ((k.val < x.val ∧ x.val ≤ k.val + 1) ↔ (k.val < y.val ∧ y.val ≤ k.val + 1))),
        Fintype.card_fin]
      apply Nat.mul_le_mul_left
      apply cnt_pos
      by_cases h0 : x.val = 0
      · exact ⟨⟨y.val - 1, by omega⟩, by simp only []; omega⟩
      · exact ⟨⟨x.val - 1, by omega⟩, by simp only []; omega⟩
    refine le_trans ?_ (Nat.add_le_add (iso_copies hn (d / 2) x y hxy) h2)
    omega

def cU (n z : ℕ) : ℕ := if z = 0 then n - 1 else if z = n - 1 then n - 2 else z + 1
def cV (n z : ℕ) : ℕ := if z = 0 then 1 else if z = n - 1 then 0 else z - 1
def In (n z c : ℕ) : Prop := c = z ∨ c = z + 1 ∨ (z = n - 1 ∧ c = 0)
def Adj (n x y : ℕ) : Prop := y = x + 1 ∨ x = y + 1 ∨ (x = 0 ∧ y = n - 1) ∨ (y = 0 ∧ x = n - 1)
def zc (n k : ℕ) : ℕ := if 2 * k + 1 < n then 2 * k + 1 else 0

theorem chord_sep {n : ℕ} (hn : 3 ≤ n) (z x y : ℕ) (hz : z < n) (hx : x < n) (hy : y < n) :
    ¬ ((cV n z < x ∧ x ≤ cU n z) ↔ (cV n z < y ∧ y ≤ cU n z)) ↔ ¬ (In n z x ↔ In n z y) := by
  unfold cU cV In
  split_ifs <;> omega

theorem chord_side {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hxy : x ≠ y) :
    1 ≤ cnt (fun z : Fin n => In n z.val x.val ∧ ¬ In n z.val y.val) ∧
    (¬ Adj n x.val y.val → 2 ≤ cnt (fun z : Fin n => In n z.val x.val ∧ ¬ In n z.val y.val)) := by
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hx := x.isLt
  have hy := y.isLt
  obtain ⟨px, hpx⟩ : ∃ px : Fin n, px.val = if x.val = 0 then n - 1 else x.val - 1 :=
    ⟨⟨if x.val = 0 then n - 1 else x.val - 1, by split_ifs <;> omega⟩, rfl⟩
  constructor
  · apply cnt_pos
    by_cases h : y.val = x.val + 1 ∨ (x.val = n - 1 ∧ y.val = 0)
    · refine ⟨px, ?_⟩
      show In n px.val x.val ∧ ¬ In n px.val y.val
      unfold In
      split_ifs at hpx <;> omega
    · refine ⟨x, ?_⟩
      show In n x.val x.val ∧ ¬ In n x.val y.val
      unfold In
      omega
  · intro hadj
    unfold Adj at hadj
    apply cnt_two _ x px
    · intro h
      have := congrArg Fin.val h
      split_ifs at hpx <;> omega
    · show In n x.val x.val ∧ ¬ In n x.val y.val
      unfold In
      omega
    · show In n px.val x.val ∧ ¬ In n px.val y.val
      unfold In
      split_ifs at hpx <;> omega

theorem iso_sepN (n z x y : ℕ) (hz : z = x ∨ z = y) (hne : x ≠ y) (hx : x < n) (hy : y < n) :
    ¬ ((iV z < x ∧ x ≤ iU n z) ↔ (iV z < y ∧ y ≤ iU n z)) := by
  unfold iU iV
  split_ifs <;> omega

theorem iso_bounds {n : ℕ} (hn : 3 ≤ n) (z : ℕ) (hz : z < n) :
    (iV z < iU n z ∧ iU n z < n) ∧ (iU n z - iV z ≤ 1 ∨ n - (iU n z - iV z) ≤ 1) := by
  unfold iU iV
  split_ifs <;> omega

theorem zc_val (n k : ℕ) : (2 * k + 1 < n ∧ zc n k = 2 * k + 1) ∨ (¬ 2 * k + 1 < n ∧ zc n k = 0) := by
  unfold zc
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨h, rfl⟩

theorem cover_one {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) (hadj : Adj n x.val y.val) :
    1 ≤ cnt (fun k : Fin ((n + 1) / 2) =>
      ¬ ((iV (zc n k.val) < x.val ∧ x.val ≤ iU n (zc n k.val)) ↔
        (iV (zc n k.val) < y.val ∧ y.val ≤ iU n (zc n k.val)))) := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Adj at hadj
  have hne : x.val ≠ y.val := by omega
  have gen : ∀ k : ℕ, k < (n + 1) / 2 → (zc n k = x.val ∨ zc n k = y.val) →
      1 ≤ cnt (fun k : Fin ((n + 1) / 2) =>
      ¬ ((iV (zc n k.val) < x.val ∧ x.val ≤ iU n (zc n k.val)) ↔
        (iV (zc n k.val) < y.val ∧ y.val ≤ iU n (zc n k.val)))) := by
    intro k hk hz
    apply cnt_pos
    exact ⟨⟨k, hk⟩, iso_sepN n (zc n k) x.val y.val hz hne hx hy⟩
  rcases hadj with h | h | h | h
  · have := zc_val n (x.val / 2)
    exact gen (x.val / 2) (by omega) (by omega)
  · have := zc_val n (y.val / 2)
    exact gen (y.val / 2) (by omega) (by omega)
  · have := zc_val n ((n - 1) / 2)
    exact gen ((n - 1) / 2) (by omega) (by omega)
  · have := zc_val n ((n - 1) / 2)
    exact gen ((n - 1) / 2) (by omega) (by omega)

theorem good_odd {n d R : ℕ} (hn : 3 ≤ n) (hR : 2 ≤ R) (hd3 : 3 ≤ d) (hodd : d % 2 = 1) :
    Good n R d ((n * d + 1) / 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e + 3 := ⟨(d - 3) / 2, by omega⟩
  apply mkGood (ι := Fin n ⊕ (Fin ((n + 1) / 2) ⊕ (Fin e × Fin n)))
    (fun t => Sum.elim (fun z => cU n z.val)
      (fun s => Sum.elim (fun k => iU n (zc n k.val)) (fun a => iU n a.2.val) s) t)
    (fun t => Sum.elim (fun z => cV n z.val)
      (fun s => Sum.elim (fun k => iV (zc n k.val)) (fun a => iV a.2.val) s) t)
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h : n * (2 * e + 3) + 1 = 2 * (e * n + n) + (n + 1) := by ring
    rw [h, Nat.mul_add_div (by norm_num)]
    omega
  · rintro (z | k | ⟨a, z⟩)
    · have := z.isLt
      simp only [Sum.elim_inl, cU, cV]; split_ifs <;> omega
    · have hk : zc n k.val < n := by
        have := zc_val n k.val; omega
      exact (iso_bounds hn _ hk).1
    · exact (iso_bounds hn _ z.isLt).1
  · rintro (z | k | ⟨a, z⟩)
    · have := z.isLt
      simp only [Sum.elim_inl, cU, cV]; split_ifs <;> omega
    · have hk : zc n k.val < n := by
        have := zc_val n k.val; omega
      have := (iso_bounds hn _ hk).2
      simp only [Sum.elim_inl, Sum.elim_inr]
      omega
    · have := (iso_bounds hn _ z.isLt).2
      simp only [Sum.elim_inr]
      omega
  · intro x y hxy
    have hx := x.isLt
    have hy := y.isLt
    rw [cnt_sum, cnt_sum]
    have hC : cnt (fun z : Fin n => ¬ ((cV n z.val < x.val ∧ x.val ≤ cU n z.val) ↔
        (cV n z.val < y.val ∧ y.val ≤ cU n z.val))) =
        cnt (fun z : Fin n => In n z.val x.val ∧ ¬ In n z.val y.val) +
        cnt (fun z : Fin n => In n z.val y.val ∧ ¬ In n z.val x.val) := by
      rw [← cnt_xor]
      exact cnt_congr (fun z => chord_sep hn z.val x.val y.val z.isLt hx hy)
    have hA := chord_side hn x y hxy
    have hB := chord_side hn y x hxy.symm
    have hCK : ∃ a b, a ≤ cnt (fun z : Fin n => ¬ ((cV n z.val < x.val ∧ x.val ≤ cU n z.val) ↔
        (cV n z.val < y.val ∧ y.val ≤ cU n z.val))) ∧
        b ≤ cnt (fun k : Fin ((n + 1) / 2) =>
          ¬ ((iV (zc n k.val) < x.val ∧ x.val ≤ iU n (zc n k.val)) ↔
            (iV (zc n k.val) < y.val ∧ y.val ≤ iU n (zc n k.val)))) ∧ 3 ≤ a + b := by
      by_cases hadj : Adj n x.val y.val
      · exact ⟨2, 1, by rw [hC]; omega, cover_one hn x y hadj, by omega⟩
      · have hadj' : ¬ Adj n y.val x.val := by
          unfold Adj at hadj ⊢; omega
        have h1 := hA.2 hadj
        have h2 := hB.2 hadj'
        exact ⟨4, 0, by rw [hC]; omega, Nat.zero_le _, by omega⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hCK
    refine le_trans ?_ (Nat.add_le_add ha (Nat.add_le_add hb (iso_copies hn e x y hxy)))
    omega

def tV (t : ℕ) : ℕ := 3 * (t / 2) + t % 2

theorem sep3 (n x y : ℕ) (h : x < y) (hy : y < n) :
    ∃ t, t < (2 * (n - 1) + 2) / 3 ∧
      ¬ ((tV t < x ∧ x ≤ min (tV t + 2) (n - 1)) ↔ (tV t < y ∧ y ≤ min (tV t + 2) (n - 1))) := by
  by_cases h0 : (y - 1) % 3 = 0
  · refine ⟨2 * ((y - 1) / 3), ?_, ?_⟩ <;> (try simp only [tV]) <;> omega
  · by_cases h2 : (y - 1) % 3 = 2 ∧ x = 3 * ((y - 1) / 3) + 2
    · refine ⟨2 * ((y - 1) / 3), ?_, ?_⟩ <;> (try simp only [tV]) <;> omega
    · refine ⟨2 * ((y - 1) / 3) + 1, ?_, ?_⟩ <;> (try simp only [tV]) <;> omega

theorem good_3 {n R : ℕ} (hn : 3 ≤ n) (hR : 2 ≤ R) : Good n R 1 ((2 * (n - 1) + 2) / 3) := by
  apply mkGood (ι := Fin ((2 * (n - 1) + 2) / 3))
    (fun t => min (tV t.val + 2) (n - 1)) (fun t => tV t.val)
  · exact Fintype.card_fin _
  · intro t
    have := t.isLt
    simp only [tV]; omega
  · intro t
    have := t.isLt
    simp only [tV]; omega
  · intro x y hxy
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    apply cnt_pos
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨t, ht, hs⟩ := sep3 n x.val y.val h y.isLt
      exact ⟨⟨t, ht⟩, hs⟩
    · obtain ⟨t, ht, hs⟩ := sep3 n y.val x.val h x.isLt
      exact ⟨⟨t, ht⟩, fun hh => hs hh.symm⟩

theorem sep4 (n x y : ℕ) (h : x < y) (hy : y < n) :
    ∃ k, k < (n + 1) / 2 ∧
      ¬ ((2 * k - 1 < x ∧ x ≤ min (2 * k + 2) (n - 1)) ↔
        (2 * k - 1 < y ∧ y ≤ min (2 * k + 2) (n - 1))) := by
  by_cases h2 : x = 2 * (y / 2) ∧ 2 ≤ x
  · exact ⟨y / 2 - 1, by omega, by omega⟩
  · exact ⟨y / 2, by omega, by omega⟩

theorem good_4 {n R : ℕ} (hn : 3 ≤ n) (hR : 3 ≤ R) : Good n R 1 ((n + 1) / 2) := by
  apply mkGood (ι := Fin ((n + 1) / 2))
    (fun t => min (2 * t.val + 2) (n - 1)) (fun t => 2 * t.val - 1)
  · exact Fintype.card_fin _
  · intro t
    have := t.isLt
    omega
  · intro t
    have := t.isLt
    omega
  · intro x y hxy
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    apply cnt_pos
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨t, ht, hs⟩ := sep4 n x.val y.val h y.isLt
      exact ⟨⟨t, ht⟩, hs⟩
    · obtain ⟨t, ht, hs⟩ := sep4 n y.val x.val h x.isLt
      exact ⟨⟨t, ht⟩, fun hh => hs hh.symm⟩

theorem even_prc (n d : ℕ) (h : d % 2 = 0) :
    (n * d + 1) / 2 = n * (d / 2) + (d % 2) * (n - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
  have h0 : n * (2 * e) = 2 * (n * e) := by ring
  have h1 : 2 * e / 2 = e := by omega
  rw [h0, h1, h, Nat.zero_mul]
  generalize n * e = A
  omega

theorem upper {n R d : ℕ} (hn : 3 ≤ n) (hR : 0 < R) (hd : 0 < d) :
    Good n R d (prc n R d) := by
  by_cases h1 : R = 1
  · rw [prc_one h1]; exact good_R1 hn hR
  · by_cases h2 : R = 2 ∧ d = 1
    · rw [prc_two h1 h2]
      obtain ⟨-, rfl⟩ := h2
      exact good_3 hn (by omega)
    · rw [prc_gen h1 h2]
      by_cases he : d % 2 = 0
      · rw [even_prc n d he]; exact good_R1 hn hR
      · by_cases hd1 : d = 1
        · subst hd1
          rw [Nat.mul_one]
          exact good_4 hn (by omega)
        · exact good_odd hn (by omega) (by omega) (by omega)

end PEqualNP.Outside.L_lib_2684

namespace PEqualNP.Outside.L_lib_2684
open Finset

def GRel {m : ℕ} (n : Fin m → ℕ) (d : ℕ) {q : ℕ}
    (P : Fin q → Σ i : Fin m, Fin (n i) × Fin (n i)) : Prop :=
  ∀ c c' : (a : Fin m) → Fin (n a), c ≠ c' →
    d ≤ cnt (fun j => ¬ (Hit (P j).2 (c (P j).1) ↔ Hit (P j).2 (c' (P j).1)))

theorem glob_lower {m : ℕ} (n : Fin m → ℕ) (hn : ∀ a, 3 ≤ n a) (R : Fin m → ℕ) (d q : ℕ)
    (P : Fin q → Σ i : Fin m, Fin (n i) × Fin (n i))
    (hdist : ∀ j, dist (P j).2 ≤ R (P j).1) (hrel : GRel n d P) :
    ∑ i, prc (n i) (R i) d ≤ q := by
  have hpos : ∀ a, 0 < n a := fun a => by have := hn a; omega
  have hi : ∀ i, prc (n i) (R i) d ≤ cnt (fun j => (P j).1 = i) := by
    intro i
    have hex : ∀ j, ∃ uv : Fin (n i) × Fin (n i),
        (P j = ⟨i, uv⟩) ∨ ((P j).1 ≠ i ∧ uv.1 = uv.2) := by
      intro j
      rcases hPj : P j with ⟨a, uv⟩
      by_cases h : a = i
      · subst h; exact ⟨uv, Or.inl rfl⟩
      · exact ⟨(⟨0, hpos i⟩, ⟨0, hpos i⟩), Or.inr ⟨h, rfl⟩⟩
    choose Pi hPi using hex
    have hd' : ∀ t, (Pi t).1 ≠ (Pi t).2 → dist (Pi t) ≤ R i := by
      intro t hp
      rcases hPi t with h | h
      · have := hdist t
        rw [h] at this
        exact this
      · exact absurd h.2 hp
    have hr : Rel d Pi := by
      intro x y hxy
      obtain ⟨c0, -⟩ : ∃ c0 : (a : Fin m) → Fin (n a), True := ⟨fun a => ⟨0, hpos a⟩, trivial⟩
      have hne : Function.update c0 i x ≠ Function.update c0 i y := by
        intro h
        have := congrFun h i
        rw [Function.update_self, Function.update_self] at this
        exact hxy this
      refine le_trans (hrel _ _ hne) (cnt_mono (fun j hj => ?_))
      rcases hPi j with h | h
      · rw [h] at hj
        dsimp only at hj
        rw [Function.update_self, Function.update_self] at hj
        exact hj
      · exfalso; apply hj
        rw [Function.update_of_ne h.1, Function.update_of_ne h.1]
    have := lower (hn i) Pi hd' hr
    refine le_trans this (cnt_mono (fun j hj => ?_))
    rcases hPi j with h | h
    · rw [h]
    · exact absurd h.2 hj
  calc ∑ i, prc (n i) (R i) d ≤ ∑ i, cnt (fun j => (P j).1 = i) :=
        Finset.sum_le_sum (fun i _ => hi i)
    _ = q := by
      simp only [cnt_eq]
      rw [Finset.sum_comm]
      simp only [sum_ind', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]

theorem glob_upper {m : ℕ} (hm : 0 < m) (n : Fin m → ℕ) (hn : ∀ a, 3 ≤ n a) (R : Fin m → ℕ)
    (hR : ∀ i, 0 < R i) (d q : ℕ) (hd : 0 < d) (hq : ∑ i, prc (n i) (R i) d ≤ q) :
    ∃ P : Fin q → Σ i : Fin m, Fin (n i) × Fin (n i),
      (∀ j, dist (P j).2 ≤ R (P j).1) ∧ GRel n d P := by
  have hpos : ∀ a, 0 < n a := fun a => by have := hn a; omega
  have hG : ∀ i, ∃ (ι : Type) (_ : Fintype ι) (P : ι → Fin (n i) × Fin (n i)),
      Fintype.card ι = prc (n i) (R i) d ∧ (∀ t, dist (P t) ≤ R i) ∧ Rel d P :=
    fun i => upper (hn i) (hR i) hd
  choose ι inst Pc hcard hdist hrel using hG
  obtain ⟨r, hr⟩ : ∃ r, q = (∑ i, prc (n i) (R i) d) + r := Nat.exists_eq_add_of_le hq
  have hc : Fintype.card (Fin q) = Fintype.card ((Σ i, ι i) ⊕ Fin r) := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fin]
    simp only [hcard]
    exact hr
  obtain ⟨e⟩ : Nonempty (Fin q ≃ (Σ i, ι i) ⊕ Fin r) := ⟨Fintype.equivOfCardEq hc⟩
  obtain ⟨G, hG1, hG2⟩ : ∃ G : (Σ i, ι i) ⊕ Fin r → Σ i : Fin m, Fin (n i) × Fin (n i),
      (∀ i t, G (Sum.inl ⟨i, t⟩) = ⟨i, Pc i t⟩) ∧
      (∀ t, G (Sum.inr t) = ⟨⟨0, hm⟩, (⟨0, hpos _⟩, ⟨0, hpos _⟩)⟩) :=
    ⟨fun s => Sum.elim (fun t => ⟨t.1, Pc t.1 t.2⟩)
      (fun _ => ⟨⟨0, hm⟩, (⟨0, hpos _⟩, ⟨0, hpos _⟩)⟩) s, fun _ _ => rfl, fun _ => rfl⟩
  refine ⟨fun j => G (e j), fun j => ?_, fun c c' hcc => ?_⟩
  · show dist (G (e j)).2 ≤ R (G (e j)).1
    generalize e j = s
    rcases s with ⟨i, t⟩ | t
    · rw [hG1]; exact hdist i t
    · rw [hG2]
      show dist ((⟨0, hpos _⟩ : Fin (n ⟨0, hm⟩)), (⟨0, hpos _⟩ : Fin (n ⟨0, hm⟩))) ≤ _
      rw [dist_self]; exact Nat.zero_le _
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hcc
    refine le_trans (hrel i (c i) (c' i) hi) ?_
    apply cnt_inj (fun t : ι i => e.symm (Sum.inl ⟨i, t⟩))
    · intro t t' h
      have h2 := Sum.inl_injective (e.symm.injective h)
      exact eq_of_heq (Sigma.mk.inj h2).2
    · intro t ht
      have hGe : G (e (e.symm (Sum.inl ⟨i, t⟩))) = ⟨i, Pc i t⟩ := by
        rw [Equiv.apply_symm_apply, hG1]
      beta_reduce
      rw [hGe]
      exact ht

theorem main : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ m l : ℕ, 0 < m → 2 ≤ l →
  let I := Fin m
  ∀ n : I → ℕ, (∀ a, 3 ≤ n a) →
  let Cut := (a : I) → Fin (n a)
  let W := (a : I) → Fin (n a) → ℤ
  ∀ answers : Cut → W → Prop, (∀ c w, answers c w ↔ ∀ a, Adm2 l (c a) (w a)) →
  let Probe := Σ i : I, Fin (n i) × Fin (n i)
  let hit := fun (c : Cut) (e : Probe) => e.2.1 ≠ e.2.2 ∧ answers c (fun i j =>
    if i = e.1 ∧ j.val = e.2.1.val then -1 else if i = e.1 ∧ j.val = e.2.2.val then 1 else 0)
  let distance := fun (e : Probe) =>
    min ((e.2.1.val+n e.1-e.2.2.val) % n e.1) ((e.2.2.val+n e.1-e.2.1.val) % n e.1)
  ∀ R : I → ℕ, (∀ i, 0 < R i) → ∀ d q : ℕ, 0 < d →
    let price := fun i => if R i = 1 then
      n i * (d / 2) + (d % 2) * (n i - 1)
      else if R i = 2 ∧ d = 1 then (2*(n i-1)+2)/3
      else (n i*d+1)/2
    let reliable := fun (P : Fin q → Probe) => ∀ c c' : Cut, c ≠ c' →
      d ≤ (Finset.univ.filter (fun j => ¬ (hit c (P j) ↔ hit c' (P j)))).card
    (∃ P : Fin q → Probe, (∀ j, distance (P j) ≤ R (P j).1) ∧ reliable P) ↔
      (∑ i, price i) ≤ q) := by
  intro m l hm hl I n hn Cut W answers hans Probe hit distance R hR d q hd price reliable
  have hH : ∀ (c : Cut) (e : Probe), hit c e ↔ Hit e.2 (c e.1) := by
    rintro c ⟨i, u, v⟩
    show (u ≠ v ∧ answers c _) ↔ Hit (u, v) (c i)
    by_cases huv : u = v
    · have hv' : u.val = v.val := congrArg Fin.val huv
      constructor
      · intro h; exact absurd huv h.1
      · intro h; exfalso; revert h
        show ¬ ((v.val < u.val ∧ v.val < (c i).val ∧ (c i).val ≤ u.val) ∨
          (u.val < v.val ∧ ((c i).val ≤ u.val ∨ v.val < (c i).val)))
        omega
    · rw [hans]
      refine Iff.trans (and_iff_right huv) (hit_iff hl n c i u v huv _ ?_ ?_)
      · intro a ha j
        dsimp only
        rw [if_neg (fun h => ha h.1), if_neg (fun h => ha h.1)]
      · intro j
        dsimp only
        by_cases h1 : j = u
        · have c1 : i = i ∧ j.val = u.val := ⟨rfl, congrArg Fin.val h1⟩
          have c2 : ¬ j = v := fun h => huv (h1.symm.trans h)
          rw [if_pos c1, if_pos h1, if_neg c2]; norm_num
        · have c1 : ¬ (i = i ∧ j.val = u.val) := fun h => h1 (Fin.ext h.2)
          rw [if_neg c1, if_neg h1]
          by_cases h2 : j = v
          · have c2 : i = i ∧ j.val = v.val := ⟨rfl, congrArg Fin.val h2⟩
            rw [if_pos c2, if_pos h2]; norm_num
          · have c2 : ¬ (i = i ∧ j.val = v.val) := fun h => h2 (Fin.ext h.2)
            rw [if_neg c2, if_neg h2]; norm_num
  have hrel : ∀ P : Fin q → Probe, reliable P ↔ GRel n d P := by
    intro P
    show (∀ c c' : Cut, c ≠ c' → d ≤ _) ↔
      (∀ c c' : (a : Fin m) → Fin (n a), c ≠ c' → d ≤ _)
    refine forall_congr' (fun c => forall_congr' (fun c' => imp_congr Iff.rfl ?_))
    refine Iff.of_eq (congrArg (fun z => d ≤ z) ?_)
    refine Eq.trans (show _ = cnt (fun j => ¬ (hit c (P j) ↔ hit c' (P j))) from rfl)
      (cnt_congr (fun j => ?_))
    rw [hH c (P j), hH c' (P j)]
  show (∃ P : Fin q → Probe, (∀ j, distance (P j) ≤ R (P j).1) ∧ reliable P) ↔ (∑ i, price i) ≤ q
  constructor
  · rintro ⟨P, hd1, hr⟩
    exact glob_lower n hn R d q P hd1 ((hrel P).1 hr)
  · intro h
    obtain ⟨P, hd1, hr⟩ := glob_upper hm n hn R hR d q hd h
    exact ⟨P, hd1, (hrel P).2 hr⟩

end PEqualNP.Outside.L_lib_2684

theorem PEqualNP.Outside.L_lib_2684 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m b l : ℕ, 0 < m → 0 < b → 2 ≤ l →
  let I := Fin m
  ∀ n : I → ℕ, (∀ a, 3 ≤ n a) →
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
  let distance := fun (e : Probe) =>
    min ((e.2.1.val+n e.1-e.2.2.val) % n e.1) ((e.2.2.val+n e.1-e.2.1.val) % n e.1)
  ∀ R : I → ℕ, (∀ i, 0 < R i) → ∀ d q : ℕ, 0 < d →
    let price := fun i => if R i = 1 then
      n i * (d / 2) + (d % 2) * (n i - 1)
      else if R i = 2 ∧ d = 1 then (2*(n i-1)+2)/3
      else (n i*d+1)/2
    let reliable := fun (P : Fin q → Probe) => ∀ c c' : Cut, c ≠ c' →
      d ≤ (Finset.univ.filter (fun j => ¬ (hit c (P j) ↔ hit c' (P j)))).card
    (∃ P : Fin q → Probe, (∀ j, distance (P j) ≤ R (P j).1) ∧ reliable P) ↔
      (∑ i, price i) ≤ q) := by
  intro m b l hm hb hl I n hn s p D mesh C legal rim step hx vy around F V fits offset Cut W answers
  have hn2 : ∀ a, 2 ≤ n a := fun a => by have := hn a; omega
  have hf : PEqualNP.Outside.L_lib_2684.FitsChar l fits :=
    PEqualNP.Outside.L_lib_2684.fits_char s b l (PEqualNP.Outside.L_lib_2684.sum_pos' hm n hn2) hb hl
  have ho := PEqualNP.Outside.L_lib_2684.off_props n
    (fun a => @Finset.filter _ (fun t : Fin m => t < a) (fun _ => Classical.propDecidable _) Finset.univ)
    (fun a t => by rw [PEqualNP.Outside.L_lib_2684.mem_filter_g]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)
  exact PEqualNP.Outside.L_lib_2684.main m l hm hl n hn answers
    (fun c w => PEqualNP.Outside.L_lib_2684.answers_iff m l s n hn2 fits hf offset ho.1 ho.2 c w)
