import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2614.Geo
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

end PEqualNP.Outside.L_lib_2614.Geo

namespace PEqualNP.Outside.L_lib_2614.Geo.General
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

end PEqualNP.Outside.L_lib_2614.Geo.General

namespace PEqualNP.Outside.L_lib_2614.Geo.Several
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

end PEqualNP.Outside.L_lib_2614.Geo.Several

namespace PEqualNP.Outside.L_lib_2614
open PEqualNP.Outside.L_lib_2614.Geo PEqualNP.Outside.L_lib_2614.Geo.General PEqualNP.Outside.L_lib_2614.Geo.Several in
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

end PEqualNP.Outside.L_lib_2614

namespace PEqualNP.Outside.L_lib_2614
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
end PEqualNP.Outside.L_lib_2614

namespace PEqualNP.Outside.L_lib_2614
open Finset

noncomputable def ind (p : Prop) : ℕ := @ite ℕ p (Classical.propDecidable p) 1 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by unfold ind; rw [if_pos h]
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by unfold ind; rw [if_neg h]
theorem ind_le (p : Prop) : ind p ≤ 1 := by
  by_cases h : p
  · rw [ind_pos h]
  · rw [ind_neg h]; omega
theorem ind_not (p : Prop) : ind (¬ p) + ind p = 1 := by
  by_cases h : p
  · rw [ind_pos h, ind_neg (not_not.2 h)]
  · rw [ind_neg h, ind_pos h]
theorem ind_dec (p : Prop) [Decidable p] : ind p = if p then 1 else 0 := by
  by_cases h : p
  · rw [ind_pos h, if_pos h]
  · rw [ind_neg h, if_neg h]

noncomputable def cnt {ι : Type} [Fintype ι] (p : ι → Prop) : ℕ :=
  (@Finset.filter ι p (fun _ => Classical.propDecidable _) Finset.univ).card

theorem cnt_eq {ι : Type} [Fintype ι] (p : ι → Prop) : cnt p = ∑ t, ind (p t) := by
  unfold cnt ind; rw [Finset.card_filter]

theorem cnt_congr {ι : Type} [Fintype ι] {p p' : ι → Prop} (h : ∀ t, p t ↔ p' t) : cnt p = cnt p' := by
  have : p = p' := funext fun t => propext (h t)
  rw [this]

theorem cnt_le {ι : Type} [Fintype ι] (p : ι → Prop) : cnt p ≤ Fintype.card ι := by
  rw [cnt_eq]
  calc ∑ t, ind (p t) ≤ ∑ _t : ι, 1 := Finset.sum_le_sum (fun _ _ => ind_le _)
    _ = Fintype.card ι := by simp

theorem cnt_not {ι : Type} [Fintype ι] (p : ι → Prop) :
    cnt (fun t => ¬ p t) + cnt p = Fintype.card ι := by
  rw [cnt_eq, cnt_eq, ← Finset.sum_add_distrib]
  simp only [ind_not]; simp

theorem cnt_pos {ι : Type} [Fintype ι] (p : ι → Prop) (h : ∃ t, p t) : 1 ≤ cnt p := by
  obtain ⟨t, ht⟩ := h
  rw [cnt_eq, ← ind_pos ht]
  exact Finset.single_le_sum (f := fun t => ind (p t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)

theorem cnt_lt {ι : Type} [Fintype ι] (p : ι → Prop) (h : ∃ t, ¬ p t) :
    cnt p + 1 ≤ Fintype.card ι := by
  have := cnt_not p
  have := cnt_pos (fun t => ¬ p t) h
  omega

theorem cnt_zero {ι : Type} [Fintype ι] (p : ι → Prop) (h : ∀ t, ¬ p t) : cnt p = 0 := by
  rw [cnt_eq]; exact Finset.sum_eq_zero (fun t _ => ind_neg (h t))

theorem cnt_sum {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι ⊕ κ → Prop) :
    cnt p = cnt (fun t => p (Sum.inl t)) + cnt (fun t => p (Sum.inr t)) := by
  rw [cnt_eq, cnt_eq, cnt_eq, Fintype.sum_sum_type]

theorem cnt_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (p : ι → Prop) :
    cnt (fun t => p (e t)) = cnt p := by
  rw [cnt_eq, cnt_eq]
  exact Equiv.sum_comp e (fun t => ind (p t))

theorem cnt_prod {α β : Type} [Fintype α] [Fintype β] (r : β → Prop) :
    cnt (fun t : α × β => r t.2) = Fintype.card α * cnt r := by
  rw [cnt_eq, cnt_eq, Fintype.sum_prod_type]
  simp

def pos (s : ℕ) (c j : Fin s) : ℕ := (j.val + s - c.val) % s
def arc (s : ℕ) (c j : Fin s) (k : ℕ) : Prop := (j.val + s - c.val) % s < k

theorem arc_def {s : ℕ} (c j : Fin s) (k : ℕ) : arc s c j k ↔ pos s c j < k := Iff.rfl

theorem pos_spec {s : ℕ} (c j : Fin s) :
    pos s c j < s ∧ (pos s c j + c.val = j.val ∨ pos s c j + c.val = j.val + s) := by
  have hc := c.isLt
  have hj := j.isLt
  unfold pos
  by_cases h : c.val ≤ j.val
  · have e : j.val + s - c.val = (j.val - c.val) + s := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem exists_pos {s : ℕ} (c : Fin s) (k : ℕ) (hk : k < s) : ∃ c' : Fin s, pos s c c' = k := by
  have hc := c.isLt
  by_cases h : c.val + k < s
  · refine ⟨⟨c.val + k, h⟩, ?_⟩
    have := pos_spec c ⟨c.val + k, h⟩
    simp only at this; omega
  · refine ⟨⟨c.val + k - s, by omega⟩, ?_⟩
    have := pos_spec c ⟨c.val + k - s, by omega⟩
    simp only at this; omega

noncomputable def cutG {ι : Type} [Fintype ι] {s : ℕ} (P : ι → Fin s × Fin s) (c : Fin s) (k : ℕ) : ℕ :=
  cnt (fun t => ¬ (arc s c (P t).1 k ↔ arc s c (P t).2 k))

noncomputable def rk (s : ℕ) (v : Bool × Fin s) (j : Fin s) : ℕ :=
  @ite ℕ (v.1 = true) (Classical.propDecidable _) (s-1-(j.val + s - v.2.val) % s)
    ((j.val + s - v.2.val) % s)

theorem rk_false {s : ℕ} (c j : Fin s) : rk s (false, c) j = pos s c j := by
  unfold rk pos; rw [if_neg (by simp)]
theorem rk_true {s : ℕ} (c j : Fin s) : rk s (true, c) j = s - 1 - pos s c j := by
  unfold rk pos; rw [if_pos rfl]

theorem rk_lt {s : ℕ} (v : Bool × Fin s) (j : Fin s) : rk s v j < s := by
  obtain ⟨β, c⟩ := v
  have := pos_spec c j
  cases β
  · rw [rk_false]; omega
  · rw [rk_true]; omega

theorem rk_inj {s : ℕ} (v : Bool × Fin s) : Function.Injective (rk s v) := by
  obtain ⟨β, c⟩ := v
  intro a b h
  have h1 := pos_spec c a
  have h2 := pos_spec c b
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  cases β
  · rw [rk_false, rk_false] at h; omega
  · rw [rk_true, rk_true] at h; omega

noncomputable def testD {s : ℕ} (fits : (Fin s × Fin s → ℤ) → Prop) (v : Bool × Fin s)
    (e : Fin s × Fin s) : Prop :=
  fits (fun h => ∑ j : Fin s,
    @ite ℤ (h.1.val = rk s v j ∧ h.2.val = s-1-rk s v j) (Classical.propDecidable _)
      (@ite ℤ (j = e.1) (Classical.propDecidable _) (-1)
        (@ite ℤ (j = e.2) (Classical.propDecidable _) 1 0)) 0)

def Reliable {s : ℕ} (fits : (Fin s × Fin s → ℤ) → Prop) (d : ℕ) {q : ℕ}
    (P : Fin q → Fin s × Fin s) : Prop :=
  ∀ x y : Bool × Fin s, x ≠ y →
    d ≤ cnt (fun t => ¬ (testD fits x (P t) ↔ testD fits y (P t)))

noncomputable def optimum (s d : ℕ) : ℕ :=
  @ite ℕ (s = 3) (Classical.propDecidable _) (3*d)
    (@ite ℕ (s = 4) (Classical.propDecidable _) (2*d+d % 2)
      (@ite ℕ (d = 1) (Classical.propDecidable _)
        (max ((s+1)/2) (@ite ℕ (s = 8) (Classical.propDecidable _) 5 (Nat.clog 2 (2*s))))
        ((s*d+1)/2)))

theorem test_iff {s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    (hl : 2 ≤ l) (v : Bool × Fin s) (e : Fin s × Fin s) (he : e.1 ≠ e.2) :
    testD fits v e ↔ rk s v e.1 < rk s v e.2 := by
  classical
  have hlt := rk_lt v
  let pp : Fin s → Fin s × Fin s :=
    fun j => (⟨rk s v j, hlt j⟩, ⟨s - 1 - rk s v j, by have := hlt j; omega⟩)
  let val : Fin s → ℤ := fun j => @ite ℤ (j = e.1) (Classical.propDecidable _) (-1)
        (@ite ℤ (j = e.2) (Classical.propDecidable _) 1 0)
  have i1 : Function.Injective (fun t => (pp t).1) := fun a b h => rk_inj v (congrArg Fin.val h)
  have i2 : Function.Injective (fun t => (pp t).2) := fun a b h => rk_inj v (by
    have h' : s - 1 - rk s v a = s - 1 - rk s v b := congrArg Fin.val h
    have := hlt a; have := hlt b; omega)
  have key := real_gen hf pp val i1 i2 (fun h => ∑ j : Fin s,
    @ite ℤ (h.1.val = rk s v j ∧ h.2.val = s-1-rk s v j) (Classical.propDecidable _)
      (@ite ℤ (j = e.1) (Classical.propDecidable _) (-1)
        (@ite ℤ (j = e.2) (Classical.propDecidable _) 1 0)) 0) (fun h => by
      apply Finset.sum_congr rfl; intro t _
      have hiff : (h.1.val = rk s v t ∧ h.2.val = s-1-rk s v t) ↔ pp t = h := by
        constructor
        · rintro ⟨a, b⟩; exact Prod.ext (Fin.ext a.symm) (Fin.ext b.symm)
        · rintro rfl; exact ⟨rfl, rfl⟩
      by_cases hh : pp t = h
      · rw [if_pos hh, if_pos (hiff.2 hh)]
      · rw [if_neg hh, if_neg (fun x => hh (hiff.1 x))])
  refine key.trans ?_
  have v1 : val e.1 = -1 := if_pos rfl
  have v2 : val e.2 = 1 := (if_neg (Ne.symm he)).trans (if_pos rfl)
  have v0 : ∀ j, j ≠ e.1 → j ≠ e.2 → val j = 0 := by
    intro j h1 h2; exact (if_neg h1).trans (if_neg h2)
  have hval : ∀ t, val t = (if t = e.1 then -1 else 0) + (if t = e.2 then 1 else 0) := by
    intro t
    by_cases h1 : t = e.1
    · rw [h1, v1, if_pos rfl, if_neg he]; simp
    · by_cases h2 : t = e.2
      · rw [h2, v2, if_neg (Ne.symm he), if_pos rfl]; simp
      · rw [v0 t h1 h2, if_neg h1, if_neg h2]; simp
  have hsum : ∀ T : Finset (Fin s),
      ∑ t ∈ T, val t = (if e.1 ∈ T then -1 else 0) + (if e.2 ∈ T then 1 else 0) := by
    intro T
    simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hcap : ∀ t, 3 * (val t).natAbs ≤ 2*l := by
    intro t
    by_cases h1 : t = e.1
    · rw [h1, v1]; simp; omega
    · by_cases h2 : t = e.2
      · rw [h2, v2]; simp; omega
      · rw [v0 t h1 h2]; simp
  have htot : ∑ t, val t = 0 := by rw [hsum univ]; simp
  have hb : ∀ t t', Bef (pp t') (pp t) ↔ rk s v t' ≤ rk s v t := by
    intro t t'
    have := hlt t; have := hlt t'
    show (rk s v t' ≤ rk s v t ∧ s - 1 - rk s v t ≤ s - 1 - rk s v t') ↔ _
    omega
  constructor
  · rintro ⟨_, _, h3⟩
    have := h3 (univ.filter (fun t => rk s v t ≤ rk s v e.2)) (by
      intro t ht t' hb'
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      exact le_trans ((hb t t').1 hb') ht)
    rw [hsum] at this
    by_contra hcon
    have hne : rk s v e.1 ≠ rk s v e.2 := fun h => he (rk_inj v h)
    rw [if_neg (by simp only [mem_filter, mem_univ, true_and]; omega),
      if_pos (by simp only [mem_filter, mem_univ, true_and]; exact le_refl _)] at this
    omega
  · intro hlt'
    refine ⟨htot, hcap, fun T hT => ?_⟩
    rw [hsum]
    by_cases h2 : e.2 ∈ T
    · have h1 : e.1 ∈ T := hT _ h2 _ ((hb _ _).2 (le_of_lt hlt'))
      rw [if_pos h1, if_pos h2]; norm_num
    · rw [if_neg h2]; split_ifs <;> norm_num

theorem test_flip {s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    (hl : 2 ≤ l) (β β' : Bool) (c c' : Fin s) (e : Fin s × Fin s) (he : e.1 ≠ e.2) :
    (testD fits (β, c) e ↔ testD fits (β', c') e) ↔
      ((β = β') ↔ (arc s c e.1 (pos s c c') ↔ arc s c e.2 (pos s c c'))) := by
  rw [test_iff hf hl _ _ he, test_iff hf hl _ _ he]
  have a1 := pos_spec c e.1
  have a2 := pos_spec c e.2
  have b1 := pos_spec c' e.1
  have b2 := pos_spec c' e.2
  have k := pos_spec c c'
  have hne : e.1.val ≠ e.2.val := fun h => he (Fin.ext h)
  have h1 := e.1.isLt
  have h2 := e.2.isLt
  have h3 := c.isLt
  have h4 := c'.isLt
  rcases β with _ | _ <;> rcases β' with _ | _ <;>
    simp only [rk_false, rk_true, arc_def, Bool.false_eq_true, Bool.true_eq_false, true_iff,
      false_iff, eq_self_iff_true] <;> omega

theorem part1 {s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    (hl : 2 ≤ l) (hs : 3 ≤ s) {q : ℕ} (d : ℕ) (P : Fin q → Fin s × Fin s)
    (hP : ∀ t, (P t).1 ≠ (P t).2) :
    Reliable fits d P ↔ ∀ c : Fin s, ∀ k : ℕ, 0 < k → k < s →
      d ≤ cutG P c k ∧ cutG P c k + d ≤ q := by
  have same : ∀ (β : Bool) (c c' : Fin s),
      cnt (fun t => ¬ (testD fits (β, c) (P t) ↔ testD fits (β, c') (P t)))
        = cutG P c (pos s c c') := by
    intro β c c'
    unfold cutG
    apply cnt_congr; intro t
    rw [test_flip hf hl β β c c' (P t) (hP t)]
    simp only [eq_self_iff_true, true_iff]
  have opp : ∀ (β β' : Bool) (c c' : Fin s), β ≠ β' →
      cnt (fun t => ¬ (testD fits (β, c) (P t) ↔ testD fits (β', c') (P t)))
        + cutG P c (pos s c c') = q := by
    intro β β' c c' hb
    have h := cnt_not (fun t : Fin q => ¬ (arc s c (P t).1 (pos s c c') ↔ arc s c (P t).2 (pos s c c')))
    rw [Fintype.card_fin] at h
    have e2 : cnt (fun t => ¬ (testD fits (β, c) (P t) ↔ testD fits (β', c') (P t)))
        = cnt (fun t : Fin q => ¬ ¬ (arc s c (P t).1 (pos s c c') ↔ arc s c (P t).2 (pos s c c'))) := by
      apply cnt_congr; intro t
      rw [test_flip hf hl β β' c c' (P t) (hP t)]
      simp only [hb, false_iff]
    rw [e2]; exact h
  constructor
  · intro hR c k hk0 hks
    obtain ⟨c', hc'⟩ := exists_pos c k hks
    have hne : c ≠ c' := by
      intro h; rw [← h] at hc'
      have := pos_spec c c; omega
    have h1 := hR (false, c) (false, c') (fun h => hne (Prod.mk.inj h).2)
    rw [same, hc'] at h1
    have h2 := hR (false, c) (true, c') (fun h => by simp at h)
    have h3 := opp false true c c' (by simp)
    rw [hc'] at h3
    omega
  · intro hC x y hxy
    obtain ⟨β, c⟩ := x
    obtain ⟨β', c'⟩ := y
    have hk := pos_spec c c'
    by_cases hb : β = β'
    · subst hb
      have hne : c ≠ c' := fun h => hxy (by rw [h])
      have hv : c.val ≠ c'.val := fun h => hne (Fin.ext h)
      rw [same]
      exact (hC c _ (by omega) hk.1).1
    · have h3 := opp β β' c c' hb
      by_cases k0 : pos s c c' = 0
      · have hz : cutG P c (pos s c c') = 0 := by
          unfold cutG; apply cnt_zero; intro t
          rw [k0]; simp only [arc_def]; omega
        have := hC ⟨0, by omega⟩ 1 (by omega) (by omega)
        omega
      · have := hC c _ (by omega) hk.1
        omega

end PEqualNP.Outside.L_lib_2614

namespace PEqualNP.Outside.L_lib_2614
open Finset

def spI (s : ℕ) (c : Fin s) (k : ℕ) (e : Fin s × Fin s) : ℕ :=
  if (pos s c e.1 < k ↔ pos s c e.2 < k) then 0 else 1

theorem cutG_sum {ι : Type} [Fintype ι] {s : ℕ} (P : ι → Fin s × Fin s) (c : Fin s) (k : ℕ) :
    cutG P c k = ∑ t, spI s c k (P t) := by
  unfold cutG; rw [cnt_eq]; apply Finset.sum_congr rfl; intro t _
  by_cases h : (arc s c (P t).1 k ↔ arc s c (P t).2 k)
  · rw [ind_neg (not_not.2 h)]; exact (if_pos h).symm
  · rw [ind_pos h]; exact (if_neg h).symm

theorem deg_edge {s : ℕ} (e : Fin s × Fin s) (he : e.1 ≠ e.2) : ∑ c : Fin s, spI s c 1 e = 2 := by
  have h : ∀ c : Fin s, spI s c 1 e = (if c = e.1 then 1 else 0) + (if c = e.2 then 1 else 0) := by
    intro c
    have a1 := pos_spec c e.1
    have a2 := pos_spec c e.2
    have h1 := e.1.isLt
    have h2 := e.2.isLt
    have h3 := c.isLt
    have hne : e.1.val ≠ e.2.val := fun h => he (Fin.ext h)
    unfold spI
    by_cases c1 : c = e.1
    · have c2 : c ≠ e.2 := fun h => he (c1.symm.trans h)
      have : c.val = e.1.val := by rw [c1]
      rw [if_pos c1, if_neg c2, if_neg (by omega)]
    · by_cases c2 : c = e.2
      · have : c.val = e.2.val := by rw [c2]
        rw [if_neg c1, if_pos c2, if_neg (by omega)]
      · have : c.val ≠ e.1.val := fun h => c1 (Fin.ext h)
        have : c.val ≠ e.2.val := fun h => c2 (Fin.ext h)
        rw [if_neg c1, if_neg c2, if_pos (by omega)]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem deg_sum {ι : Type} [Fintype ι] {s : ℕ} (P : ι → Fin s × Fin s)
    (hP : ∀ t, (P t).1 ≠ (P t).2) : ∑ c : Fin s, cutG P c 1 = 2 * Fintype.card ι := by
  simp only [cutG_sum]
  rw [Finset.sum_comm]
  simp only [deg_edge _ (hP _)]
  simp [mul_comm]

theorem deg_bounds {s q d : ℕ} (hs : 3 ≤ s) (P : Fin q → Fin s × Fin s)
    (hP : ∀ t, (P t).1 ≠ (P t).2)
    (hC : ∀ c : Fin s, ∀ k : ℕ, 0 < k → k < s → d ≤ cutG P c k ∧ cutG P c k + d ≤ q) :
    s * d ≤ 2 * q ∧ 2 * q + s * d ≤ s * q := by
  have hsum := deg_sum P hP
  rw [Fintype.card_fin] at hsum
  have h1 : ∑ _c : Fin s, d ≤ ∑ c : Fin s, cutG P c 1 :=
    Finset.sum_le_sum (fun c _ => (hC c 1 (by omega) (by omega)).1)
  have h2 : ∑ c : Fin s, (cutG P c 1 + d) ≤ ∑ _c : Fin s, q :=
    Finset.sum_le_sum (fun c _ => (hC c 1 (by omega) (by omega)).2)
  rw [Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
  omega

set_option maxRecDepth 100000 in
theorem four_edge : ∀ a b : Fin 4, spI 4 0 1 (a, b) + spI 4 1 1 (a, b) =
    spI 4 0 2 (a, b) + 2 * (if ((a, b) = ((0 : Fin 4), (1 : Fin 4)) ∨ (a, b) = ((1 : Fin 4), (0 : Fin 4))) then 1 else 0) := by
  decide +kernel

theorem four_odd {q d : ℕ} (P : Fin q → Fin 4 × Fin 4)
    (hC : ∀ c : Fin 4, ∀ k : ℕ, 0 < k → k < 4 → d ≤ cutG P c k ∧ cutG P c k + d ≤ q)
    (hq : q = 2 * d) : d % 2 = 0 := by
  have h01 := hC 0 1 (by omega) (by omega)
  have h11 := hC 1 1 (by omega) (by omega)
  have h02 := hC 0 2 (by omega) (by omega)
  have hid : cutG P 0 1 + cutG P 1 1 = cutG P 0 2 +
      2 * ∑ t, (if ((P t).1, (P t).2) = ((0 : Fin 4), (1 : Fin 4)) ∨ ((P t).1, (P t).2) = ((1 : Fin 4), (0 : Fin 4)) then 1 else 0) := by
    simp only [cutG_sum]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _
    exact four_edge (P t).1 (P t).2
  omega

theorem count_bound {s : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} {q : ℕ}
    (P : Fin q → Fin s × Fin s) (hR : Reliable fits 1 P) : 2 * s ≤ 2 ^ q := by
  classical
  let f : Bool × Fin s → (Fin q → Bool) := fun x t => decide (testD fits x (P t))
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have h := hR x y hne
    have hz : cnt (fun t => ¬ (testD fits x (P t) ↔ testD fits y (P t))) = 0 := by
      apply cnt_zero; intro t hcon; apply hcon
      have := congrFun hxy t
      simp only [f] at this
      exact decide_eq_decide.1 this
    omega
  have := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using this

def in2 (c : Fin 8) (e : Fin 8 × Fin 8) : ℕ := if pos 8 c e.1 < 2 ∧ pos 8 c e.2 < 2 then 1 else 0
def in4 (c : Fin 8) (e : Fin 8 × Fin 8) : ℕ := if pos 8 c e.1 < 4 ∧ pos 8 c e.2 < 4 then 1 else 0
def nn (c : Fin 8) (e : Fin 8 × Fin 8) : ℕ :=
  if (e.1 = c ∧ e.2 = c + 2) ∨ (e.2 = c ∧ e.1 = c + 2) then 1 else 0

set_option maxRecDepth 100000 in
theorem e8_I2 : ∀ c a b : Fin 8, a ≠ b →
    spI 8 c 1 (a, b) + spI 8 (c+1) 1 (a, b) = spI 8 c 2 (a, b) + 2 * in2 c (a, b) := by decide +kernel

set_option maxRecDepth 100000 in
theorem e8_I4 : ∀ c a b : Fin 8, a ≠ b →
    spI 8 c 1 (a, b) + spI 8 (c+1) 1 (a, b) + spI 8 (c+2) 1 (a, b) + spI 8 (c+3) 1 (a, b)
      = spI 8 c 4 (a, b) + 2 * in4 c (a, b) := by decide +kernel

set_option maxRecDepth 100000 in
theorem e8_J : ∀ a b : Fin 8, a ≠ b →
    ∑ c : Fin 8, in4 c (a, b) ≤ 1 + ∑ c : Fin 8, nn c (a, b) + 2 * ∑ c : Fin 8, in2 c (a, b) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem e8_K : ∀ c a b : Fin 8, nn c (a, b) + nn (c+2) (a, b) ≤ spI 8 (c+2) 1 (a, b) := by decide +kernel

set_option maxRecDepth 100000 in
theorem e8_L : ∀ c a b : Fin 8, nn c (a, b) + nn (c+1) (a, b) ≤ in4 c (a, b) := by decide +kernel

theorem eight (P : Fin 4 → Fin 8 × Fin 8) (hP : ∀ t, (P t).1 ≠ (P t).2)
    (hC : ∀ c : Fin 8, ∀ k : ℕ, 0 < k → k < 8 → 1 ≤ cutG P c k ∧ cutG P c k + 1 ≤ 4) : False := by
  obtain ⟨D, hD⟩ : ∃ D : Fin 8 → ℕ, ∀ c, D c = ∑ t, spI 8 c 1 (P t) := ⟨_, fun _ => rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ D : Fin 8 → ℕ, ∀ c, D c = ∑ t, spI 8 c 2 (P t) := ⟨_, fun _ => rfl⟩
  obtain ⟨C4, hC4⟩ : ∃ D : Fin 8 → ℕ, ∀ c, D c = ∑ t, spI 8 c 4 (P t) := ⟨_, fun _ => rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ D : Fin 8 → ℕ, ∀ c, D c = ∑ t, in2 c (P t) := ⟨_, fun _ => rfl⟩
  obtain ⟨I4, hI4⟩ : ∃ D : Fin 8 → ℕ, ∀ c, D c = ∑ t, in4 c (P t) := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ D : Fin 8 → ℕ, ∀ c, D c = ∑ t, nn c (P t) := ⟨_, fun _ => rfl⟩
  have f1 : ∀ c, 1 ≤ D c ∧ D c + 1 ≤ 4 := by
    intro c; rw [hD, ← cutG_sum]; exact hC c 1 (by omega) (by omega)
  have f2 : ∀ c, 1 ≤ C2 c ∧ C2 c + 1 ≤ 4 := by
    intro c; rw [hC2, ← cutG_sum]; exact hC c 2 (by omega) (by omega)
  have f4 : ∀ c, 1 ≤ C4 c ∧ C4 c + 1 ≤ 4 := by
    intro c; rw [hC4, ← cutG_sum]; exact hC c 4 (by omega) (by omega)
  have g2 : ∀ c, D c + D (c+1) = C2 c + 2 * I2 c := by
    intro c; simp only [hD, hC2, hI2]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => e8_I2 c _ _ (hP t))
  have g4 : ∀ c, D c + D (c+1) + D (c+2) + D (c+3) = C4 c + 2 * I4 c := by
    intro c; simp only [hD, hC4, hI4]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => e8_I4 c _ _ (hP t))
  have gK : ∀ c, N c + N (c+2) ≤ D (c+2) := by
    intro c; simp only [hD, hN]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun t _ => e8_K c _ _)
  have gL : ∀ c, N c + N (c+1) ≤ I4 c := by
    intro c; simp only [hI4, hN]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun t _ => e8_L c _ _)
  have dsum : ∑ c, D c = 8 := by
    have := deg_sum P hP
    simp only [cutG_sum, Fintype.card_fin] at this
    simp only [hD]; exact this
  have gJ : ∑ c, I4 c ≤ 4 + ∑ c, N c + 2 * ∑ c, I2 c := by
    simp only [hI4, hN, hI2]
    have c1 : ∑ c : Fin 8, ∑ t, in4 c (P t) = ∑ t, ∑ c : Fin 8, in4 c (P t) := Finset.sum_comm
    have c2 : ∑ c : Fin 8, ∑ t, nn c (P t) = ∑ t, ∑ c : Fin 8, nn c (P t) := Finset.sum_comm
    have c3 : ∑ c : Fin 8, ∑ t, in2 c (P t) = ∑ t, ∑ c : Fin 8, in2 c (P t) := Finset.sum_comm
    rw [c1, c2, c3]
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
      (fun t _ => e8_J (P t).1 (P t).2 (hP t))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    simpa using h
  simp only [Fin.sum_univ_eight] at dsum gJ
  have hD : D 0 = 1 ∧ D 1 = 1 ∧ D 2 = 1 ∧ D 3 = 1 ∧ D 4 = 1 ∧ D 5 = 1 ∧ D 6 = 1 ∧ D 7 = 1 := by
    have a0 := f1 0
    have a1 := f1 1
    have a2 := f1 2
    have a3 := f1 3
    have a4 := f1 4
    have a5 := f1 5
    have a6 := f1 6
    have a7 := f1 7
    omega
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := hD
  have i0 : I2 0 = 0 := by
    have p : D 0 + D 1 = C2 0 + 2 * I2 0 := g2 0
    have b := f2 0
    omega
  have j0 : I4 0 = 1 := by
    have r : D 0 + D 1 + D 2 + D 3 = C4 0 + 2 * I4 0 := g4 0
    have b := f4 0
    omega
  have i1 : I2 1 = 0 := by
    have p : D 1 + D 2 = C2 1 + 2 * I2 1 := g2 1
    have b := f2 1
    omega
  have j1 : I4 1 = 1 := by
    have r : D 1 + D 2 + D 3 + D 4 = C4 1 + 2 * I4 1 := g4 1
    have b := f4 1
    omega
  have i2 : I2 2 = 0 := by
    have p : D 2 + D 3 = C2 2 + 2 * I2 2 := g2 2
    have b := f2 2
    omega
  have j2 : I4 2 = 1 := by
    have r : D 2 + D 3 + D 4 + D 5 = C4 2 + 2 * I4 2 := g4 2
    have b := f4 2
    omega
  have i3 : I2 3 = 0 := by
    have p : D 3 + D 4 = C2 3 + 2 * I2 3 := g2 3
    have b := f2 3
    omega
  have j3 : I4 3 = 1 := by
    have r : D 3 + D 4 + D 5 + D 6 = C4 3 + 2 * I4 3 := g4 3
    have b := f4 3
    omega
  have i4 : I2 4 = 0 := by
    have p : D 4 + D 5 = C2 4 + 2 * I2 4 := g2 4
    have b := f2 4
    omega
  have j4 : I4 4 = 1 := by
    have r : D 4 + D 5 + D 6 + D 7 = C4 4 + 2 * I4 4 := g4 4
    have b := f4 4
    omega
  have i5 : I2 5 = 0 := by
    have p : D 5 + D 6 = C2 5 + 2 * I2 5 := g2 5
    have b := f2 5
    omega
  have j5 : I4 5 = 1 := by
    have r : D 5 + D 6 + D 7 + D 0 = C4 5 + 2 * I4 5 := g4 5
    have b := f4 5
    omega
  have i6 : I2 6 = 0 := by
    have p : D 6 + D 7 = C2 6 + 2 * I2 6 := g2 6
    have b := f2 6
    omega
  have j6 : I4 6 = 1 := by
    have r : D 6 + D 7 + D 0 + D 1 = C4 6 + 2 * I4 6 := g4 6
    have b := f4 6
    omega
  have i7 : I2 7 = 0 := by
    have p : D 7 + D 0 = C2 7 + 2 * I2 7 := g2 7
    have b := f2 7
    omega
  have j7 : I4 7 = 1 := by
    have r : D 7 + D 0 + D 1 + D 2 = C4 7 + 2 * I4 7 := g4 7
    have b := f4 7
    omega
  have hN : 4 ≤ N 0 + N 1 + N 2 + N 3 + N 4 + N 5 + N 6 + N 7 := by omega
  have k0 : N 0 + N 2 ≤ 1 := by
    have k : N 0 + N 2 ≤ D 2 := gK 0
    omega
  have l0 : N 0 + N 1 ≤ 1 := by
    have l : N 0 + N 1 ≤ I4 0 := gL 0
    omega
  have k1 : N 1 + N 3 ≤ 1 := by
    have k : N 1 + N 3 ≤ D 3 := gK 1
    omega
  have l1 : N 1 + N 2 ≤ 1 := by
    have l : N 1 + N 2 ≤ I4 1 := gL 1
    omega
  have k2 : N 2 + N 4 ≤ 1 := by
    have k : N 2 + N 4 ≤ D 4 := gK 2
    omega
  have l2 : N 2 + N 3 ≤ 1 := by
    have l : N 2 + N 3 ≤ I4 2 := gL 2
    omega
  have k3 : N 3 + N 5 ≤ 1 := by
    have k : N 3 + N 5 ≤ D 5 := gK 3
    omega
  have l3 : N 3 + N 4 ≤ 1 := by
    have l : N 3 + N 4 ≤ I4 3 := gL 3
    omega
  have k4 : N 4 + N 6 ≤ 1 := by
    have k : N 4 + N 6 ≤ D 6 := gK 4
    omega
  have l4 : N 4 + N 5 ≤ 1 := by
    have l : N 4 + N 5 ≤ I4 4 := gL 4
    omega
  have k5 : N 5 + N 7 ≤ 1 := by
    have k : N 5 + N 7 ≤ D 7 := gK 5
    omega
  have l5 : N 5 + N 6 ≤ 1 := by
    have l : N 5 + N 6 ≤ I4 5 := gL 5
    omega
  have k6 : N 6 + N 0 ≤ 1 := by
    have k : N 6 + N 0 ≤ D 0 := gK 6
    omega
  have l6 : N 6 + N 7 ≤ 1 := by
    have l : N 6 + N 7 ≤ I4 6 := gL 6
    omega
  have k7 : N 7 + N 1 ≤ 1 := by
    have k : N 7 + N 1 ≤ D 1 := gK 7
    omega
  have l7 : N 7 + N 0 ≤ 1 := by
    have l : N 7 + N 0 ≤ I4 7 := gL 7
    omega
  clear f1 f2 f4 g2 g4 gK gL dsum gJ d0 d1 d2 d3 d4 d5 d6 d7 i0 i1 i2 i3 i4 i5 i6 i7 j0 j1 j2 j3 j4 j5 j6 j7
  have e02 : N 0 + N 2 = 1 := by omega
  have e01 : N 0 + N 1 = 1 := by omega
  have e12 : N 1 + N 2 = 1 := by omega
  omega

theorem opt3 (d : ℕ) : optimum 3 d = 3 * d := if_pos rfl
theorem opt4 (d : ℕ) : optimum 4 d = 2 * d + d % 2 := (if_neg (by omega)).trans (if_pos rfl)
theorem opt8 : optimum 8 1 = max ((8+1)/2) 5 := by
  unfold optimum
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl]
theorem opt1 {s : ℕ} (h3 : s ≠ 3) (h4 : s ≠ 4) (h8 : s ≠ 8) :
    optimum s 1 = max ((s+1)/2) (Nat.clog 2 (2*s)) := by
  unfold optimum
  rw [if_neg h3, if_neg h4, if_pos rfl, if_neg h8]
theorem optg {s d : ℕ} (h3 : s ≠ 3) (h4 : s ≠ 4) (h1 : d ≠ 1) :
    optimum s d = (s*d+1)/2 := by
  unfold optimum
  rw [if_neg h3, if_neg h4, if_neg h1]

theorem lower {s l : ℕ} {fits : (Fin s × Fin s → ℤ) → Prop} (hf : FitsChar l fits)
    (hl : 2 ≤ l) (hs : 3 ≤ s) {q d : ℕ} (P : Fin q → Fin s × Fin s)
    (hP : ∀ t, (P t).1 ≠ (P t).2) (hR : Reliable fits d P) : optimum s d ≤ q := by
  have hC := (part1 hf hl hs d P hP).1 hR
  obtain ⟨b1, b2⟩ := deg_bounds hs P hP hC
  by_cases h3 : s = 3
  · subst h3; rw [opt3]; omega
  by_cases h4 : s = 4
  · subst h4; rw [opt4]
    by_cases hq : q = 2 * d
    · have := four_odd P hC hq; omega
    · omega
  by_cases h1 : d = 1
  · subst h1
    have hcb := count_bound P hR
    by_cases h8 : s = 8
    · subst h8; rw [opt8]
      apply max_le
      · omega
      · by_contra hlt
        have hq4 : q ≤ 4 := by omega
        interval_cases q
        · norm_num at hcb
        · norm_num at hcb
        · norm_num at hcb
        · norm_num at hcb
        · exact eight P hP hC
    · rw [opt1 h3 h4 h8]
      apply max_le
      · omega
      · exact Nat.clog_le_of_le_pow hcb
  · rw [optg h3 h4 h1]; omega

end PEqualNP.Outside.L_lib_2614

namespace PEqualNP.Outside.L_lib_2614
open Finset

def Rng {ι : Type} [Fintype ι] {s : ℕ} (P : ι → Fin s × Fin s) (lo hi : ℕ) : Prop :=
  ∀ c : Fin s, ∀ k : ℕ, 0 < k → k < s → lo ≤ cutG P c k ∧ cutG P c k ≤ hi

def Proper {ι : Type} {s : ℕ} (P : ι → Fin s × Fin s) : Prop := ∀ t, (P t).1 ≠ (P t).2

theorem cutG_sumtype {ι κ : Type} [Fintype ι] [Fintype κ] {s : ℕ} (P : ι → Fin s × Fin s)
    (R : κ → Fin s × Fin s) (c : Fin s) (k : ℕ) :
    cutG (Sum.elim P R) c k = cutG P c k + cutG R c k := by
  unfold cutG; rw [cnt_sum]; rfl

theorem rng_sum {ι κ : Type} [Fintype ι] [Fintype κ] {s : ℕ} {P : ι → Fin s × Fin s}
    {R : κ → Fin s × Fin s} {lo hi lo' hi' : ℕ} (h1 : Rng P lo hi) (h2 : Rng R lo' hi') :
    Rng (Sum.elim P R) (lo+lo') (hi+hi') := by
  intro c k hk0 hks
  rw [cutG_sumtype]
  have := h1 c k hk0 hks
  have := h2 c k hk0 hks
  omega

theorem proper_sum {ι κ : Type} {s : ℕ} {P : ι → Fin s × Fin s}
    {R : κ → Fin s × Fin s} (h1 : Proper P) (h2 : Proper R) : Proper (Sum.elim P R) := by
  intro t
  rcases t with t | t
  · exact h1 t
  · exact h2 t

theorem transport {s q d : ℕ} (hs : 3 ≤ s) {ι : Type} [Fintype ι] (P : ι → Fin s × Fin s)
    (hP : Proper P) {lo hi n : ℕ} (hR : Rng P lo hi) (hcard : Fintype.card ι = n)
    (hlo : d ≤ lo) (hhi : hi + d ≤ n) (hq : n ≤ q) :
    ∃ P' : Fin q → Fin s × Fin s, (∀ t, (P' t).1 ≠ (P' t).2) ∧
      ∀ c : Fin s, ∀ k : ℕ, 0 < k → k < s → d ≤ cutG P' c k ∧ cutG P' c k + d ≤ q := by
  obtain ⟨r, hr⟩ : ∃ r, q = n + r := ⟨q - n, by omega⟩
  let R : Fin r → Fin s × Fin s := fun _ => (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hc : Fintype.card (Fin q) = Fintype.card (ι ⊕ Fin r) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard, hr]
  let e : Fin q ≃ ι ⊕ Fin r := Fintype.equivOfCardEq hc
  refine ⟨fun t => Sum.elim P R (e t), fun t => ?_, fun c k hk0 hks => ?_⟩
  · show (Sum.elim P R (e t)).1 ≠ (Sum.elim P R (e t)).2
    generalize e t = x
    rcases x with x | x
    · exact hP x
    · intro h
      have := congrArg Fin.val h
      simp [R] at this
  · have e1 : cutG (fun t => Sum.elim P R (e t)) c k = cutG (Sum.elim P R) c k := by
      unfold cutG
      exact cnt_equiv e (fun t => ¬ (arc s c (Sum.elim P R t).1 k ↔ arc s c (Sum.elim P R t).2 k))
    rw [e1, cutG_sumtype]
    have := hR c k hk0 hks
    have h2 : cutG R c k ≤ r := by
      unfold cutG
      have := cnt_le (fun t : Fin r => ¬ (arc s c (R t).1 k ↔ arc s c (R t).2 k))
      rwa [Fintype.card_fin] at this
    omega

def succF (s : ℕ) (j : Fin s) : Fin s :=
  ⟨if j.val + 1 < s then j.val + 1 else 0, by have := j.isLt; split_ifs <;> omega⟩

def cyc (m s : ℕ) : Fin m × Fin s → Fin s × Fin s := fun t => (t.2, succF s t.2)

theorem cyc_one {s : ℕ} (hs : 3 ≤ s) (c : Fin s) (k : ℕ) (hk0 : 0 < k) (hks : k < s) :
    cnt (fun j : Fin s => ¬ (arc s c j k ↔ arc s c (succF s j) k)) = 2 := by
  obtain ⟨jA, hA⟩ := exists_pos c (k-1) (by omega)
  obtain ⟨jB, hB⟩ := exists_pos c (s-1) (by omega)
  have hne : jA ≠ jB := by intro h; rw [h] at hA; omega
  rw [cnt_eq]
  have h : ∀ j : Fin s, ind (¬ (arc s c j k ↔ arc s c (succF s j) k))
      = (if j = jA then 1 else 0) + (if j = jB then 1 else 0) := by
    intro j
    have a1 := pos_spec c j
    have a2 := pos_spec c (succF s j)
    have hv : (succF s j).val = if j.val + 1 < s then j.val + 1 else 0 := rfl
    have sA := pos_spec c jA
    have sB := pos_spec c jB
    have := j.isLt
    have := c.isLt
    have := jA.isLt
    have := jB.isLt
    simp only [arc_def]
    by_cases c1 : j = jA
    · have c2 : j ≠ jB := fun h => hne (c1.symm.trans h)
      have : j.val = jA.val := by rw [c1]
      rw [if_pos c1, if_neg c2, ind_pos (by split_ifs at hv <;> omega)]
    · by_cases c2 : j = jB
      · have : j.val = jB.val := by rw [c2]
        rw [if_neg c1, if_pos c2, ind_pos (by split_ifs at hv <;> omega)]
      · have : j.val ≠ jA.val := fun h => c1 (Fin.ext h)
        have : j.val ≠ jB.val := fun h => c2 (Fin.ext h)
        rw [if_neg c1, if_neg c2, ind_neg (by split_ifs at hv <;> omega)]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem cyc_rng {s : ℕ} (hs : 3 ≤ s) (m : ℕ) : Rng (cyc m s) (2*m) (2*m) := by
  intro c k hk0 hks
  have := cnt_prod (α := Fin m) (fun j : Fin s => ¬ (arc s c j k ↔ arc s c (succF s j) k))
  rw [cyc_one hs c k hk0 hks, Fintype.card_fin] at this
  have e : cutG (cyc m s) c k = m * 2 := this
  omega

theorem cyc_proper {s : ℕ} (hs : 3 ≤ s) (m : ℕ) : Proper (cyc m s) := by
  intro t h
  have h' : t.2.val = (succF s t.2).val := congrArg Fin.val h
  have hv : (succF s t.2).val = if t.2.val + 1 < s then t.2.val + 1 else 0 := rfl
  have := t.2.isLt
  split_ifs at hv <;> omega

theorem cyc_card (m s : ℕ) : Fintype.card (Fin m × Fin s) = m * s := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

def chord (s a : ℕ) (h : s = 2*a) : Fin a → Fin s × Fin s :=
  fun i => (⟨i.val, by omega⟩, ⟨i.val + a, by omega⟩)

theorem chord_at {s a : ℕ} (h : s = 2*a) (v : Fin s) :
    ∃ t, ((chord s a h t).1.val = v.val ∧ (chord s a h t).2.val = v.val + a) ∨
      ((chord s a h t).2.val = v.val ∧ (chord s a h t).1.val + a = v.val) := by
  have := v.isLt
  by_cases hv : v.val < a
  · exact ⟨⟨v.val, hv⟩, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨⟨v.val - a, by omega⟩, Or.inr ⟨?_, ?_⟩⟩
    · show v.val - a + a = v.val; omega
    · show v.val - a + a = v.val; omega

theorem chord_rng {s a : ℕ} (h : s = 2*a) (ha : 2 ≤ a) : Rng (chord s a h) 1 a := by
  intro c k hk0 hks
  constructor
  · unfold cutG; apply cnt_pos
    obtain ⟨v, hv⟩ := exists_pos c (if k ≤ a then 0 else s-1) (by split_ifs <;> omega)
    obtain ⟨t, ht⟩ := chord_at h v
    refine ⟨t, ?_⟩
    have a1 := pos_spec c (chord s a h t).1
    have a2 := pos_spec c (chord s a h t).2
    have a3 := pos_spec c v
    have := v.isLt
    have := c.isLt
    have := (chord s a h t).1.isLt
    have := (chord s a h t).2.isLt
    simp only [arc_def]
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs at hv <;> omega
  · unfold cutG
    have := cnt_le (fun t : Fin a => ¬ (arc s c (chord s a h t).1 k ↔ arc s c (chord s a h t).2 k))
    rwa [Fintype.card_fin] at this

theorem chord_proper {s a : ℕ} (h : s = 2*a) (ha : 2 ≤ a) : Proper (chord s a h) := by
  intro t e
  have h' : t.val = t.val + a := congrArg Fin.val e
  omega

def mrg (s : ℕ) (hs : 0 < s) (x : Fin (s+1)) : Fin s :=
  ⟨if x.val < s then x.val else s - 1, by split_ifs <;> omega⟩

theorem mrg_arc {s : ℕ} (hs : 2 ≤ s) (c : Fin s) (k : ℕ) (hk0 : 0 < k) (hks : k < s) :
    ∃ k', 0 < k' ∧ k' < s+1 ∧ ∀ x : Fin (s+1),
      (arc s c (mrg s (by omega) x) k ↔ arc (s+1) ⟨c.val, by omega⟩ x k') := by
  have hc := c.isLt
  refine ⟨if s - 1 - c.val < k then k+1 else k, by split_ifs <;> omega, by split_ifs <;> omega,
    fun x => ?_⟩
  have a1 := pos_spec c (mrg s (by omega) x)
  have a2 := pos_spec (⟨c.val, by omega⟩ : Fin (s+1)) x
  have := x.isLt
  have e1 : (mrg s (by omega) x).val = if x.val < s then x.val else s-1 := rfl
  dsimp only at a2
  simp only [arc_def]
  split_ifs at e1 ⊢ <;> omega

theorem mrg_rng {ι : Type} [Fintype ι] {s : ℕ} (hs : 2 ≤ s) {P : ι → Fin (s+1) × Fin (s+1)}
    {lo hi : ℕ} (hR : Rng P lo hi) :
    Rng (fun t => (mrg s (by omega) (P t).1, mrg s (by omega) (P t).2)) lo hi := by
  intro c k hk0 hks
  obtain ⟨k', h1, h2, h3⟩ := mrg_arc hs c k hk0 hks
  have e : cutG (fun t => (mrg s (by omega) (P t).1, mrg s (by omega) (P t).2)) c k
      = cutG P ⟨c.val, by omega⟩ k' := by
    unfold cutG; apply cnt_congr; intro t
    simp only [h3]
  rw [e]; exact hR _ k' h1 h2

theorem mrg_proper {ι : Type} {s : ℕ} (hs : 2 ≤ s) {P : ι → Fin (s+1) × Fin (s+1)}
    (hP : ∀ t, (P t).1.val ≠ (P t).2.val ∧ ¬ (s - 1 ≤ (P t).1.val ∧ s - 1 ≤ (P t).2.val)) :
    Proper (fun t => (mrg s (by omega) (P t).1, mrg s (by omega) (P t).2)) := by
  intro t e
  have h' : (if (P t).1.val < s then (P t).1.val else s - 1)
      = (if (P t).2.val < s then (P t).2.val else s - 1) := congrArg Fin.val e
  have := hP t
  have := (P t).1.isLt
  have := (P t).2.isLt
  split_ifs at h' <;> omega

def ch3 (s a : ℕ) (h : s = 2*a) (ha : 2 ≤ a) : Fin a → Fin s × Fin s :=
  fun i => (⟨2*i.val, by omega⟩,
    ⟨if 2*i.val + 3 < s then 2*i.val + 3 else 2*i.val + 3 - s, by split_ifs <;> omega⟩)

theorem ch3_at {s a : ℕ} (h : s = 2*a) (ha : 2 ≤ a) (c : Fin s) (r : ℕ) (hr : r < s)
    (hpar : (c.val + r) % 2 = 0) :
    ∃ t, pos s c (ch3 s a h ha t).1 = r ∧
      pos s c (ch3 s a h ha t).2 = (if r + 3 < s then r + 3 else r + 3 - s) := by
  obtain ⟨v, hv⟩ := exists_pos c r hr
  have a3 := pos_spec c v
  have := v.isLt
  have := c.isLt
  refine ⟨⟨v.val / 2, by omega⟩, ?_, ?_⟩
  · have a1 := pos_spec c (ch3 s a h ha ⟨v.val / 2, by omega⟩).1
    have e1 : (ch3 s a h ha ⟨v.val / 2, by omega⟩).1.val = 2 * (v.val / 2) := rfl
    omega
  · have a2 := pos_spec c (ch3 s a h ha ⟨v.val / 2, by omega⟩).2
    have e2 : (ch3 s a h ha ⟨v.val / 2, by omega⟩).2.val
        = if 2 * (v.val / 2) + 3 < s then 2 * (v.val / 2) + 3 else 2 * (v.val / 2) + 3 - s := rfl
    split_ifs at e2 ⊢ <;> omega

theorem ch3_rng {s a : ℕ} (h : s = 2*a) (ha : 5 ≤ a) : Rng (ch3 s a h (by omega)) 1 (a-1) := by
  intro c k hk0 hks
  have E := ch3_at h (by omega) c
  constructor
  · unfold cutG; apply cnt_pos
    obtain ⟨r, hr, hpar, hsp⟩ : ∃ r, r < s ∧ (c.val + r) % 2 = 0 ∧
        ¬ (r < k ↔ (if r + 3 < s then r+3 else r+3-s) < k) := by
      by_cases hc : c.val % 2 = 0
      · by_cases k1 : k = 1
        · exact ⟨0, by omega, by omega, by split_ifs <;> omega⟩
        · by_cases k2 : k ≤ s - 2
          · exact ⟨s-2, by omega, by omega, by split_ifs <;> omega⟩
          · exact ⟨s-4, by omega, by omega, by split_ifs <;> omega⟩
      · by_cases k1 : k ≤ s - 3
        · exact ⟨s-3, by omega, by omega, by split_ifs <;> omega⟩
        · exact ⟨s-1, by omega, by omega, by split_ifs <;> omega⟩
    obtain ⟨t, h1, h2⟩ := E r hr hpar
    exact ⟨t, by simp only [arc_def]; rw [h1, h2]; exact hsp⟩
  · have hlt : cnt (fun t : Fin a => ¬ (arc s c (ch3 s a h (by omega) t).1 k ↔
        arc s c (ch3 s a h (by omega) t).2 k)) + 1 ≤ Fintype.card (Fin a) := by
      apply cnt_lt
      obtain ⟨r, hr, hpar, hsp⟩ : ∃ r, r < s ∧ (c.val + r) % 2 = 0 ∧
          (r < k ↔ (if r + 3 < s then r+3 else r+3-s) < k) := by
        by_cases hc : c.val % 2 = 0
        · by_cases k1 : 4 ≤ k
          · exact ⟨0, by omega, by omega, by split_ifs <;> omega⟩
          · exact ⟨4, by omega, by omega, by split_ifs <;> omega⟩
        · by_cases k1 : 5 ≤ k
          · exact ⟨1, by omega, by omega, by split_ifs <;> omega⟩
          · exact ⟨5, by omega, by omega, by split_ifs <;> omega⟩
      obtain ⟨t, h1, h2⟩ := E r hr hpar
      exact ⟨t, by simp only [arc_def]; rw [h1, h2]; exact not_not.2 hsp⟩
    rw [Fintype.card_fin] at hlt
    have e : cutG (ch3 s a h (by omega)) c k = cnt (fun t : Fin a =>
      ¬ (arc s c (ch3 s a h (by omega) t).1 k ↔ arc s c (ch3 s a h (by omega) t).2 k)) := rfl
    omega

theorem ch3_vals {s a : ℕ} (h : s = 2*a) (ha : 2 ≤ a) (t : Fin a) :
    (ch3 s a h ha t).1.val = 2 * t.val ∧
    ((ch3 s a h ha t).2.val = 2 * t.val + 3 ∨ (ch3 s a h ha t).2.val + s = 2 * t.val + 3) := by
  refine ⟨rfl, ?_⟩
  have e2 : (ch3 s a h ha t).2.val
      = if 2 * t.val + 3 < s then 2 * t.val + 3 else 2 * t.val + 3 - s := rfl
  have := t.isLt
  split_ifs at e2 <;> omega

theorem ch3_proper {s a : ℕ} (h : s = 2*a) (ha : 2 ≤ a) : Proper (ch3 s a h ha) := by
  intro t e
  have h' : (ch3 s a h ha t).1.val = (ch3 s a h ha t).2.val := congrArg Fin.val e
  have := ch3_vals h ha t
  omega

theorem rng_of_sum {ι : Type} [Fintype ι] {s : ℕ} (P : ι → Fin s × Fin s) (lo hi : ℕ)
    (h : ∀ c k : Fin s, 0 < k.val →
      lo ≤ ∑ t, spI s c k.val (P t) ∧ ∑ t, spI s c k.val (P t) ≤ hi) : Rng P lo hi := by
  intro c k hk0 hks
  rw [cutG_sum]
  exact h c ⟨k, hks⟩ hk0

def P5 : Fin 4 → Fin 5 × Fin 5 := ![(0,1),(0,2),(0,4),(1,3)]
def P6 : Fin 4 → Fin 6 × Fin 6 := ![(0,1),(0,3),(0,5),(2,4)]
def P7 : Fin 4 → Fin 7 × Fin 7 := ![(0,1),(0,5),(2,4),(3,6)]
def P8 : Fin 5 → Fin 8 × Fin 8 := ![(0,1),(0,2),(0,6),(3,5),(4,7)]
def path4 : Fin 3 → Fin 4 × Fin 4 := ![(0,1),(1,2),(2,3)]

set_option maxRecDepth 100000 in
theorem P5_rng : Rng P5 1 3 := rng_of_sum _ _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem P6_rng : Rng P6 1 3 := rng_of_sum _ _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem P7_rng : Rng P7 1 3 := rng_of_sum _ _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem P8_rng : Rng P8 1 4 := rng_of_sum _ _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem path4_rng : Rng path4 1 2 := rng_of_sum _ _ _ (by decide +kernel)
theorem P5_proper : Proper P5 := by unfold Proper; decide
theorem P6_proper : Proper P6 := by unfold Proper; decide
theorem P7_proper : Proper P7 := by unfold Proper; decide
theorem P8_proper : Proper P8 := by unfold Proper; decide
theorem path4_proper : Proper path4 := by unfold Proper; decide

end PEqualNP.Outside.L_lib_2614

namespace PEqualNP.Outside.L_lib_2614
open Finset

theorem pow_small {q : ℕ} (h : q ≤ 3) : 2 ^ q ≤ 8 := by
  interval_cases q <;> norm_num

theorem upper {s q d : ℕ} (hs : 3 ≤ s) (h : optimum s d ≤ q) :
    ∃ P : Fin q → Fin s × Fin s, (∀ t, (P t).1 ≠ (P t).2) ∧
      ∀ c : Fin s, ∀ k : ℕ, 0 < k → k < s → d ≤ cutG P c k ∧ cutG P c k + d ≤ q := by
  by_cases h3 : s = 3
  · subst h3; rw [opt3] at h
    exact transport hs (cyc d 3) (cyc_proper hs d) (cyc_rng hs d) (cyc_card d 3)
      (by omega) (by omega) (by omega)
  by_cases h4 : s = 4
  · subst h4; rw [opt4] at h
    obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' d
    · subst hm
      exact transport hs (cyc m 4) (cyc_proper hs m) (cyc_rng hs m) (cyc_card m 4)
        (by omega) (by omega) (by omega)
    · subst hm
      exact transport hs (Sum.elim (cyc m 4) path4) (proper_sum (cyc_proper hs m) path4_proper)
        (rng_sum (cyc_rng hs m) path4_rng) (n := m*4+3)
        (by rw [Fintype.card_sum, cyc_card, Fintype.card_fin]) (by omega) (by omega) (by omega)
  by_cases h1 : d = 1
  · subst h1
    by_cases h8 : s = 8
    · subst h8; rw [opt8] at h
      have h5 : 5 ≤ q := le_trans (le_max_right _ _) h
      exact transport hs P8 P8_proper P8_rng (n := 5) (by simp) (by omega) (by omega) h5
    rw [opt1 h3 h4 h8] at h
    have hA : (s+1)/2 ≤ q := le_trans (le_max_left _ _) h
    have hB : 2 * s ≤ 2 ^ q :=
      (Nat.clog_le_iff_le_pow (by norm_num)).1 (le_trans (le_max_right _ _) h)
    by_cases h5 : s = 5
    · subst h5
      have h4q : 4 ≤ q := by
        by_contra hc
        have := pow_small (show q ≤ 3 by omega)
        omega
      exact transport hs P5 P5_proper P5_rng (n := 4) (by simp) (by omega) (by omega) h4q
    by_cases h6 : s = 6
    · subst h6
      have h4q : 4 ≤ q := by
        by_contra hc
        have := pow_small (show q ≤ 3 by omega)
        omega
      exact transport hs P6 P6_proper P6_rng (n := 4) (by simp) (by omega) (by omega) h4q
    by_cases h7 : s = 7
    · subst h7
      exact transport hs P7 P7_proper P7_rng (n := 4) (by simp) (by omega) (by omega) (by omega)
    rcases Nat.even_or_odd' s with ⟨a, ha | ha⟩
    · exact transport hs (ch3 s a ha (by omega)) (ch3_proper ha (by omega))
        (ch3_rng ha (by omega)) (n := a) (by simp) (by omega) (by omega) (by omega)
    · have hs1 : s + 1 = 2 * (a+1) := by omega
      exact transport hs
        (fun t => (mrg s (by omega) (ch3 (s+1) (a+1) hs1 (by omega) t).1,
          mrg s (by omega) (ch3 (s+1) (a+1) hs1 (by omega) t).2))
        (mrg_proper (by omega) (fun t => by
          have := ch3_vals hs1 (by omega) t
          have := t.isLt
          omega))
        (mrg_rng (by omega) (ch3_rng hs1 (by omega))) (n := a+1) (by simp)
        (by omega) (by omega) (by omega)
  rw [optg h3 h4 h1] at h
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' d
  · subst hm
    have e : s * (2*m) = 2 * (m*s) := by ring
    have e2 : m * 4 ≤ m * s := Nat.mul_le_mul_left m (by omega)
    exact transport hs (cyc m s) (cyc_proper hs m) (cyc_rng hs m) (cyc_card m s)
      (by omega) (by omega) (by omega)
  · subst hm
    have hm1 : 1 ≤ m := by omega
    have e : s * (2*m+1) = 2 * (m*s) + s := by ring
    have e2 : m * 5 ≤ m * s := Nat.mul_le_mul_left m (by omega)
    rcases Nat.even_or_odd' s with ⟨a, ha | ha⟩
    · exact transport hs (Sum.elim (cyc m s) (chord s a ha))
        (proper_sum (cyc_proper hs m) (chord_proper ha (by omega)))
        (rng_sum (cyc_rng hs m) (chord_rng ha (by omega))) (n := m*s + a)
        (by rw [Fintype.card_sum, cyc_card, Fintype.card_fin]) (by omega) (by omega) (by omega)
    · have hs1 : s + 1 = 2 * (a+1) := by omega
      exact transport hs
        (Sum.elim (cyc m s) (fun t => (mrg s (by omega) (chord (s+1) (a+1) hs1 t).1,
          mrg s (by omega) (chord (s+1) (a+1) hs1 t).2)))
        (proper_sum (cyc_proper hs m) (mrg_proper (by omega) (fun t => by
          have h1 : (chord (s+1) (a+1) hs1 t).1.val = t.val := rfl
          have h2 : (chord (s+1) (a+1) hs1 t).2.val = t.val + (a+1) := rfl
          have := t.isLt
          omega)))
        (rng_sum (cyc_rng hs m) (mrg_rng (by omega) (chord_rng hs1 (by omega))))
        (n := m*s + (a+1))
        (by rw [Fintype.card_sum, cyc_card, Fintype.card_fin]) (by omega) (by omega) (by omega)

theorem main {s l : ℕ} (hs : 3 ≤ s) (hl : 2 ≤ l) {fits : (Fin s × Fin s → ℤ) → Prop}
    (hf : FitsChar l fits) (q d : ℕ) :
    (∀ P : Fin q → Fin s × Fin s, (∀ t, (P t).1 ≠ (P t).2) →
      (Reliable fits d P ↔ ∀ c : Fin s, ∀ k : ℕ, 0 < k → k < s →
        d ≤ cutG P c k ∧ cutG P c k + d ≤ q)) ∧
    ((∃ P : Fin q → Fin s × Fin s, (∀ t, (P t).1 ≠ (P t).2) ∧ Reliable fits d P) ↔
      optimum s d ≤ q) := by
  refine ⟨fun P hP => part1 hf hl hs d P hP,
    ⟨fun ⟨P, hP, hR⟩ => lower hf hl hs P hP hR, fun h => ?_⟩⟩
  obtain ⟨P, hP, hC⟩ := upper hs h
  exact ⟨P, hP, (part1 hf hl hs d P hP).2 hC⟩

end PEqualNP.Outside.L_lib_2614

theorem PEqualNP.Outside.L_lib_2614 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : ℕ, 3 ≤ s → 0 < b → 2 ≤ l →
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
  let pair := J × J
  let test := fun (v : layout) (e : pair) =>
    answers v (fun j => if j = e.1 then (-1 : ℤ) else if j = e.2 then 1 else 0)
  ∀ q d : ℕ,
    let proper := fun (P : Fin q → pair) => ∀ t, (P t).1 ≠ (P t).2
    let reliable := fun (P : Fin q → pair) => ∀ x y : layout, x ≠ y →
      d ≤ (Finset.univ.filter (fun t => ¬ (test x (P t) ↔ test y (P t)))).card
    let arc := fun (c j : J) (k : ℕ) => (j.val+s-c.val)%s < k
    let cut := fun (P : Fin q → pair) (c : J) (k : ℕ) =>
      (Finset.univ.filter (fun t => ¬ (arc c (P t).1 k ↔ arc c (P t).2 k))).card
    let optimum := if s = 3 then 3*d else if s = 4 then 2*d+d % 2 else
      if d = 1 then max ((s+1)/2) (if s = 8 then 5 else Nat.clog 2 (2*s)) else (s*d+1)/2
    (∀ P : Fin q → pair, proper P →
      (reliable P ↔ ∀ c : J, ∀ k : ℕ, 0 < k → k < s →
        d ≤ cut P c k ∧ cut P c k + d ≤ q)) ∧
      ((∃ P : Fin q → pair, proper P ∧ reliable P) ↔ optimum ≤ q)) := by
  intro s b l hs hb hl p D mesh C legal rim step hx vy around F V fits J W layout answers pair test q d proper reliable arc cut optimum
  have hf : PEqualNP.Outside.L_lib_2614.FitsChar l fits :=
    PEqualNP.Outside.L_lib_2614.fits_char s b l (by omega) hb hl
  exact PEqualNP.Outside.L_lib_2614.main hs hl hf q d
