import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2288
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
def singleCharge {s : ℕ} (a : Cell s) (d : Cell s→ℕ) (h : Cell s) : ℤ :=
  if h=a then -((∑ q, d q : ℕ):ℤ) else (d h:ℤ)

theorem col_sum {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (bp : b<p) (hp : p=b+l) {i : ℕ} (hi : i<s) :
    circ f (i*p) 0 p (s*p+b) = ∑ j : Fin s, circ f (i*p+b) (j.val*p+b) l l := by
  rw [splitY,tiledY]
  simp only [Nat.zero_add]
  rw [ystrip law bp (dim_bound p b hi) (by omega),add_zero,
    Fin.sum_univ_eq_sum_range (fun j => circ f (i*p+b) (j*p+b) l l) s]
  exact sum_congr rfl (fun _ hj => coarse law bp hp (dim_bound p b hi) (dim_bound p b (mem_range.mp hj)))

theorem full_rise {f : Coloring} {x w D : ℕ} (pin : rim D f) (bound : x+w≤D) :
    circ f x 0 w D=north f (x+w) 0 D-north f x 0 D := by
  simp only [circ,Nat.zero_add]
  rw [east_rim pin bound (Nat.zero_le _) (Or.inl rfl),east_rim pin bound (le_refl _) (Or.inr rfl)]
  ring

theorem full_run {f : Coloring} {y h D : ℕ} (pin : rim D f) (bound : y+h≤D) :
    circ f 0 y D h=east f 0 y D-east f 0 (y+h) D := by
  simp only [circ,Nat.zero_add]
  rw [north_rim pin (le_refl _) bound (Or.inr rfl),north_rim pin (Nat.zero_le _) bound (Or.inl rfl)]
  ring

theorem total_capacity {s p b l : ℕ} {f : Coloring} (a : Cell s) (d : Cell s→ℕ)
    (winds : ∀ h : Cell s, circ f (h.1.val*p+b) (h.2.val*p+b) l l=6*singleCharge a d h) :
    3*∑ h, d h≤2*l := by
  let x:=a.1.val*p+b
  let y:=a.2.val*p+b
  have w:=winds a
  have neg : singleCharge a d a= -((∑ q, d q : ℕ):ℤ) := by simp [singleCharge]
  rw [neg] at w
  have e:=(path_bounds (fun i => f i y) x l).1
  have n:=(path_bounds (f (x+l)) y l).1
  have t:=(path_bounds (fun i => f i (y+l)) x l).2
  have v:=(path_bounds (f x) y l).2
  change -(l:ℤ)≤east f x y l at e
  change -(l:ℤ)≤north f (x+l) y l at n
  change east f x (y+l) l≤l at t
  change north f x y l≤l at v
  change circ f x y l l=_ at w
  simp only [circ] at w
  omega

theorem left_rises {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (pin : rim (s*p+b) f) (bp : b<p) (hp : p=b+l) (a : Cell s) (d : Cell s→ℕ)
    (winds : ∀ h : Cell s, circ f (h.1.val*p+b) (h.2.val*p+b) l l=6*singleCharge a d h)
    (i : ℕ) (le : i≤a.1.val) : north f (i*p) 0 (s*p+b)=((s*p+b : ℕ):ℤ) := by
  let D:=s*p+b
  induction i with
  | zero => simpa only [Nat.zero_mul] using north_rim pin (x:=0) (y:=0) (n:=D) (by omega) (by omega) (Or.inl rfl)
  | succ i ih =>
    have hi : i<s := by have := a.1.isLt; omega
    have nonneg : 0≤circ f (i*p) 0 p D := by
      rw [col_sum law bp hp hi]
      apply sum_nonneg
      intro j hj
      have ne : (⟨i,hi⟩,j)≠a := by
        intro eq; have v:=congrArg (fun h : Cell s => h.1.val) eq; dsimp at v; omega
      rw [winds (⟨i,hi⟩,j),singleCharge,ite_eq_right ne]
      positivity
    rw [full_rise pin (dim_bound p b hi)] at nonneg
    change 0≤north f (i*p+p) 0 D-north f (i*p) 0 D at nonneg
    have prev:=ih (by omega)
    change north f (i*p) 0 D=(D:ℤ) at prev
    rw [prev] at nonneg
    rw [Nat.succ_mul]
    have ub:=(path_bounds (f (i*p+p)) 0 D).2
    change north f (i*p+p) 0 D≤D at ub
    change north f (i*p+p) 0 D=(D:ℤ)
    omega

theorem top_runs {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (pin : rim (s*p+b) f) (bp : b<p) (hp : p=b+l) (a : Cell s) (d : Cell s→ℕ)
    (winds : ∀ h : Cell s, circ f (h.1.val*p+b) (h.2.val*p+b) l l=6*singleCharge a d h)
    (j : ℕ) (lo : a.2.val<j) (hi : j≤s) : east f 0 (j*p) (s*p+b)=((s*p+b : ℕ):ℤ) := by
  let D:=s*p+b
  have at_s : east f 0 (s*p) D=D := by
    have move:=row_transport pin (y:=s*p) (h:=b) (le_refl D) (ystrip law bp (by omega) (le_refl D))
    exact move.trans (east_rim pin (by omega) (le_refl D) (Or.inr rfl))
  have down (n : ℕ) : ∀ j, j+n=s → a.2.val<j → east f 0 (j*p) D=D := by
    induction n with
    | zero =>
      intro j eq _
      have e : j=s := by omega
      rw [e]
      exact at_s
    | succ n ih =>
      intro j eq above
      have hj : j<s := by omega
      have nonneg : 0≤circ f 0 (j*p) D p := by
        rw [row_sum law bp hp hj]
        apply sum_nonneg
        intro i _
        have ne : (i,⟨j,hj⟩)≠a := by
          intro h; have v:=congrArg (fun h : Cell s => h.2.val) h; dsimp at v; omega
        rw [winds (i,⟨j,hj⟩),singleCharge,ite_eq_right ne]
        positivity
      have next:=ih (j+1) (by omega) (by omega)
      rw [Nat.succ_mul] at next
      rw [full_run pin (dim_bound p b hj)] at nonneg
      change 0≤east f 0 (j*p) D-east f 0 (j*p+p) D at nonneg
      rw [next] at nonneg
      exact le_antisymm (path_bounds (fun x => f x (j*p)) 0 D).2 (by omega)
  exact down (s-j) j (by omega) lo

theorem southeast {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (pin : rim (s*p+b) f) (bp : b<p) (hp : p=b+l) (a : Cell s) (d : Cell s→ℕ)
    (winds : ∀ h : Cell s, circ f (h.1.val*p+b) (h.2.val*p+b) l l=6*singleCharge a d h) :
    ∀ h : Cell s, 0<d h → a.1≤h.1 ∧ h.2≤a.2 := by
  let D:=s*p+b
  intro h demand
  constructor
  · by_contra! west
    have zero : circ f (h.1.val*p) 0 p D=0 := by
      rw [full_rise pin (dim_bound p b h.1.isLt),← Nat.succ_mul,
        left_rises law pin bp hp a d winds _ (by exact west),
        left_rises law pin bp hp a d winds _ (by exact west.le),sub_self]
    rw [col_sum law bp hp h.1.isLt] at zero
    have value (j : Fin s) : circ f (h.1.val*p+b) (j.val*p+b) l l=6*(d (h.1,j):ℤ) := by
      rw [winds (h.1,j),singleCharge,ite_eq_right]
      intro eq
      have hx := congrArg (fun q : Cell s => q.1) eq
      exact west.ne hx
    simp_rw [value] at zero
    have hz:=Finset.single_le_sum (f:=fun j => 6*(d (h.1,j):ℤ)) (fun _ _ => by positivity) (mem_univ h.2)
    rw [zero] at hz
    have eta : (h.1,h.2)=h := rfl
    rw [eta] at hz
    omega
  · by_contra! above
    have zero : circ f 0 (h.2.val*p) D p=0 := by
      rw [full_run pin (dim_bound p b h.2.isLt),← Nat.succ_mul,
        top_runs law pin bp hp a d winds _ (by exact above) (by exact h.2.isLt.le),
        top_runs law pin bp hp a d winds _ (by have v : a.2.val<h.2.val := above; omega) (by exact h.2.isLt),sub_self]
    rw [row_sum law bp hp h.2.isLt] at zero
    have value (i : Fin s) : circ f (i.val*p+b) (h.2.val*p+b) l l=6*(d (i,h.2):ℤ) := by
      rw [winds (i,h.2),singleCharge,ite_eq_right]
      intro eq
      have hy := congrArg (fun q : Cell s => q.2) eq
      exact above.ne' hy
    simp_rw [value] at zero
    have hz:=Finset.single_le_sum (f:=fun i => 6*(d (i,h.2):ℤ)) (fun _ _ => by positivity) (mem_univ h.1)
    rw [zero] at hz
    have eta : (h.1,h.2)=h := rfl
    rw [eta] at hz
    omega

theorem sum_tail {s n : ℕ} (hn : n≤s) (v : ℕ→ℤ) (low : ∀ i<n, v i=0) :
    (∑ i ∈ range (s-n), v (n+i))=∑ i : Fin s, v i.val := by
  rw [Fin.sum_univ_eq_sum_range v s]
  conv_rhs => rw [show s=n+(s-n) by omega,sum_range_add]
  rw [sum_eq_zero (s:=range n) (f:=v) (fun i hi => low i (mem_range.mp hi)),zero_add]

theorem sum_head {s n : ℕ} (hn : n≤s) (v : ℕ→ℤ) (hi : ∀ i, n≤ i → i<s → v i=0) :
    (∑ i ∈ range n, v i)=∑ i : Fin s, v i.val := by
  rw [Fin.sum_univ_eq_sum_range v s]
  conv_rhs => rw [show s=n+(s-n) by omega,sum_range_add]
  rw [sum_eq_zero (s:=range (s-n)) (f:=fun i => v (n+i)) (fun i h => hi _ (by omega)
    (by have := mem_range.mp h; omega)),add_zero]

theorem right_band {s p b l n : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (bp : b<p) (hp : p=b+l) (hn : n≤s) (j : Fin s) (v : ℕ→ℤ)
    (value : ∀ i, n≤ i → i<s → circ f (i*p+b) (j.val*p+b) l l=v i) (low : ∀ i<n, v i=0) :
    circ f (n*p) (j.val*p+b) ((s-n)*p+b) l=∑ i : Fin s, v i.val := by
  have height:=dim_bound p b j.isLt
  have ex : n*p+(s-n)*p=s*p := by rw [←Nat.add_mul,show n+(s-n)=s by omega]
  rw [splitX,tiledX,ex,xstrip law bp (le_refl _) (by omega),add_zero,←sum_tail hn v low]
  apply sum_congr rfl
  intro i hi
  have upto : n+i<s := by have := mem_range.mp hi; omega
  have bx:=dim_bound p b upto
  rw [←Nat.add_mul,←value (n+i) (by omega) upto]
  calc
    circ f ((n+i)*p) (j.val*p+b) p l = circ f ((n+i)*p) (j.val*p+b) b l +
        circ f ((n+i)*p+b) (j.val*p+b) l l := by
      conv_lhs => arg 4; rw [hp]
      exact splitX ..
    _ = _ := by rw [xstrip law bp (by omega) (by omega),zero_add]

theorem bottom_band {s p b l n : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (bp : b<p) (hp : p=b+l) (hn : n≤s) (i : Fin s) (v : ℕ→ℤ)
    (value : ∀ j<n, circ f (i.val*p+b) (j*p+b) l l=v j)
    (hi : ∀ j, n≤j → j<s → v j=0) :
    circ f (i.val*p+b) 0 l (n*p)=∑ j : Fin s, v j.val := by
  have width:=dim_bound p b i.isLt
  rw [tiledY,←sum_head hn v hi]
  apply sum_congr rfl
  intro j hj
  have below:=mem_range.mp hj
  have by':=dim_bound p b (s:=s) (i:=j) (by omega)
  rw [Nat.zero_add,←value j below]
  calc
    circ f (i.val*p+b) (j*p) l p = circ f (i.val*p+b) (j*p) l b +
        circ f (i.val*p+b) (j*p+b) l l := by
      conv_lhs => arg 5; rw [hp]
      exact splitY ..
    _ = _ := by rw [ystrip law bp (by omega) (by omega),zero_add]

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

theorem axial_capacity {s p b l : ℕ} {f : Coloring} (law : legal (s*p+b) p b f)
    (pin : rim (s*p+b) f) (bp : b<p) (hp : p=b+l) (a : Cell s) (d : Cell s→ℕ) (da : d a=0)
    (winds : ∀ h : Cell s, circ f (h.1.val*p+b) (h.2.val*p+b) l l=6*singleCharge a d h) :
    3*(∑ h : Cell s, if h.2=a.2 then d h else 0)≤l ∧
    3*(∑ h : Cell s, if h.1=a.1 then d h else 0)≤l := by
  let D:=s*p+b
  have reach:=southeast law pin bp hp a d winds
  constructor
  · let n:=a.1.val+1
    let x:=n*p
    let W:=(s-n)*p+b
    let y:=a.2.val*p+b
    let v:=fun i : ℕ => if h : i<s then 6*(d (⟨i,h⟩,a.2):ℤ) else 0
    have hn : n≤s := a.1.isLt
    have ex : x+W=D := by dsimp [x,W,D]; rw [←Nat.add_assoc,←Nat.add_mul,show n+(s-n)=s by omega]
    have endy : y+l=(a.2.val+1)*p := by dsimp [y]; rw [Nat.succ_mul]; omega
    have val (i : ℕ) (lo : n≤ i) (hi : i<s) : circ f (i*p+b) (a.2.val*p+b) l l=v i := by
      rw [winds (⟨i,hi⟩,a.2)]
      have ne : (⟨i,hi⟩,a.2)≠a := by intro e; have q:=congrArg (fun h : Cell s => h.1.val) e; dsimp [n] at *; omega
      simp [singleCharge,ne,v,hi]
    have zero (i : ℕ) (hi : i<n) : v i=0 := by
      have hs : i<s := by omega
      have van : d (⟨i,hs⟩,a.2)=0 := by
        by_contra! pos
        have east:=(reach (⟨i,hs⟩,a.2) (Nat.pos_of_ne_zero pos)).1
        change a.1.val≤ i at east
        have hit : (⟨i,hs⟩,a.2)=a := Prod.ext (Fin.ext (by change i=a.1.val; dsimp [n] at hi; omega)) rfl
        rw [hit,da] at pos; omega
      simp [v,hs,van]
    have flux:=right_band law bp hp hn a.2 v val zero
    change circ f x y W l=∑ i : Fin s, v i.val at flux
    have ev (i : Fin s) : v i.val=6*(d (i,a.2):ℤ) := by simp [v,i.isLt]
    simp_rw [ev] at flux
    have top:=top_runs law pin bp hp a d winds (a.2.val+1) (by omega) a.2.isLt
    change east f 0 ((a.2.val+1)*p) D=(D:ℤ) at top
    rw [←endy,←ex] at top
    have sat:=suffix_max (fun i => f i (y+l)) x W top
    change east f x (y+l) W=W at sat
    rw [circ,sat] at flux
    have e:= (path_bounds (fun i => f i y) x W).2
    have r:= (path_bounds (f (x+W)) y l).2
    have left:= (path_bounds (f x) y l).1
    change east f x y W≤W at e
    change north f (x+W) y l≤l at r
    change -(l:ℤ)≤north f x y l at left
    have bound : (∑ i : Fin s, (6:ℤ)*d (i,a.2))≤2*l := by omega
    rw [←Finset.mul_sum,←Nat.cast_sum] at bound
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq',mem_univ,ite_true]
    omega
  · let x:=a.1.val*p+b
    let H:=a.2.val*p
    let v:=fun j : ℕ => if h : j<s then 6*(d (a.1,⟨j,h⟩):ℤ) else 0
    have val (j : ℕ) (hj : j<a.2.val) : circ f (a.1.val*p+b) (j*p+b) l l=v j := by
      have hs : j<s := hj.trans a.2.isLt
      have ne : (a.1,⟨j,hs⟩)≠a := by intro e; have q:=congrArg (fun h : Cell s => h.2.val) e; dsimp at q; omega
      rw [winds (a.1,⟨j,hs⟩)]
      simp [singleCharge,ne,v,hs]
    have zero (j : ℕ) (hj : a.2.val≤j) (hs : j<s) : v j=0 := by
      have van : d (a.1,⟨j,hs⟩)=0 := by
        by_contra! pos
        have north':=(reach (a.1,⟨j,hs⟩) (Nat.pos_of_ne_zero pos)).2
        change j≤a.2.val at north'
        have hit : (a.1,⟨j,hs⟩)=a := Prod.ext rfl (Fin.ext (by change j=a.2.val; omega))
        rw [hit,da] at pos; omega
      simp [v,hs,van]
    have flux:=bottom_band law bp hp a.2.isLt.le a.1 v val zero
    change circ f x 0 l H=∑ j : Fin s, v j.val at flux
    have ev (j : Fin s) : v j.val=6*(d (a.1,j):ℤ) := by simp [v,j.isLt]
    simp_rw [ev] at flux
    have bx:=dim_bound p b a.1.isLt
    have by':=dim_bound p b a.2.isLt
    have inner:=xstrip law bp (i:=a.1.val) (y:=0) (h:=D) (by omega) (by omega)
    rw [full_rise pin (by omega),left_rises law pin bp hp a d winds a.1.val (by omega)] at inner
    have maxleft : north f x 0 D=D := by change north f x 0 D-(D:ℤ)=0 at inner; omega
    have sat:=prefix_max (f x) (n:=H) (D:=D) (by dsimp [H,D]; omega) maxleft
    change north f x 0 H=H at sat
    rw [circ,sat] at flux
    simp only [Nat.zero_add] at flux
    have e:= (path_bounds (fun i => f i 0) x l).2
    have r:= (path_bounds (f (x+l)) 0 H).2
    have t:= (path_bounds (fun i => f i H) x l).1
    change east f x 0 l≤l at e
    change north f (x+l) 0 H≤H at r
    change -(l:ℤ)≤east f x H l at t
    have bound : (∑ j : Fin s, (6:ℤ)*d (a.1,j))≤2*l := by omega
    rw [←Finset.mul_sum,←Nat.cast_sum] at bound
    have eqc : (∑ h : Cell s, if h.1=a.1 then d h else 0)=(∑ j : Fin s, d (a.1,j)) := by
      rw [Fintype.sum_prod_type,sum_eq_single a.1]
      · simp
      · intro i hi ne; simp [ne]
      · simp
    rw [eqc]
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

theorem single_as_fun {s : ℕ} (a : Cell s) (d : Cell s→ℕ) : singleCharge a d = fun h =>
    if h=a then -((∑ q, d q : ℕ):ℤ) else (d h:ℤ) := rfl

end PEqualNP.Outside.L_lib_2288

namespace PEqualNP.Outside.L_lib_2288.General
open Finset

abbrev UnitAt {s : ℕ} (d : Cell s→ℕ) := (h : Cell s) × Fin (d h)
abbrev Ticket {s : ℕ} (d : Cell s→ℕ) := UnitAt d × Fin 3
abbrev dest {s : ℕ} {d : Cell s→ℕ} (u : Ticket d) : Cell s := u.1.1

theorem count_units {s : ℕ} (d : Cell s→ℕ) : Fintype.card (UnitAt d)=∑ h, d h := by
  simp [UnitAt,Fintype.card_sigma]
theorem sum_tickets {s : ℕ} {d : Cell s→ℕ} (g : Cell s→ℤ) :
    (∑ u : Ticket d, g (dest u))=3*∑ h, (d h:ℤ)*g h := by
  rw [Fintype.sum_prod_type]
  simp only [dest,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [←mul_sum,Fintype.sum_sigma]
  simp

def rowGroup {s : ℕ} (d : Cell s→ℕ) (a : Cell s) : Finset (Ticket d) :=
  univ.filter fun u => (dest u).2=a.2
def colGroup {s : ℕ} (d : Cell s→ℕ) (a : Cell s) : Finset (Ticket d) :=
  univ.filter fun u => (dest u).1=a.1

theorem group_size {s : ℕ} (d : Cell s→ℕ) (q : Cell s→Prop) [DecidablePred q] :
    (univ.filter (fun u : Ticket d => q (dest u))).card=3*(∑ h, if q h then d h else 0) := by
  classical
  have ind (T : Type) [Fintype T] (Q : T→Prop) [DecidablePred Q] :
      ((univ.filter Q).card:ℤ)=∑ u : T, mark (Q u) := by
    rw [Finset.card_filter]
    push_cast
    apply sum_congr rfl
    intro u _
    by_cases h : Q u <;> simp [h]
  apply Nat.cast_injective (R:=ℤ)
  rw [ind,sum_tickets (d:=d) (fun h => mark (q h))]
  push_cast
  congr 1
  apply sum_congr rfl
  intro h _
  by_cases a : q h <;> simp [a]

structure Split {s : ℕ} (d : Cell s→ℕ) (a : Cell s) (l : ℕ) (E : Finset (Ticket d)) : Prop where
  row : rowGroup d a⊆E
  col : Disjoint E (colGroup d a)
  east : E.card≤l
  south : Eᶜ.card≤l

theorem split_exists {s l : ℕ} (a : Cell s) (d : Cell s→ℕ) (da : d a=0)
    (row : 3*(∑ h : Cell s, if h.2=a.2 then d h else 0)≤l)
    (col : 3*(∑ h : Cell s, if h.1=a.1 then d h else 0)≤l) (tot : 3*(∑ h, d h)≤2*l) :
    ∃ E, Split d a l E := by
  classical
  let R:=rowGroup d a
  let C:=colGroup d a
  have sub : R⊆Cᶜ := by
    intro u h
    have yr : (dest u).2=a.2 := (mem_filter.mp h).2
    apply mem_compl.mpr
    intro xu
    have xc : (dest u).1=a.1 := (mem_filter.mp xu).2
    have e : dest u=a := Prod.ext xc yr
    have hpos : 0<d (dest u) := Nat.zero_lt_of_lt u.1.2.isLt
    rw [e,da] at hpos; omega
  have nr : R.card≤l := (group_size d (fun h => h.2=a.2)).symm ▸ row
  have nc : C.card≤l := (group_size d (fun h => h.1=a.1)).symm ▸ col
  let N:=Fintype.card (Ticket d)
  have count : N=(∑ h,d h)*3 := by simp [N,Fintype.card_prod]
  have nc' : Cᶜ.card=N-C.card := card_compl _
  have nr' := card_le_card sub
  let t:=max R.card (N-l)
  have nt : t≤l := by dsimp [t]; omega
  have nt' : t≤Cᶜ.card := by dsimp [t]; omega
  obtain ⟨E,re,ec,eq⟩:=exists_subsuperset_card_eq sub (le_max_left R.card (N-l)) nt'
  refine ⟨E,re,disjoint_left.mpr (fun u hu hc => mem_compl.mp (ec hu) hc),eq ▸ nt,?_⟩
  rw [card_compl,eq]
  change N-t≤l
  dsimp [t]; omega

noncomputable def rank {T : Type} [Fintype T] [DecidableEq T] (E : Finset T) (u : T) : ℕ :=
  if h : u∈E then (Fintype.equivFin E ⟨u,h⟩).val else 0
theorem rank_lt {T : Type} [Fintype T] [DecidableEq T] {E : Finset T} {u : T} (hu : u∈E) :
    rank E u<E.card := by simpa [rank,hu] using (Fintype.equivFin E ⟨u,hu⟩).isLt
theorem rank_inj {T : Type} [Fintype T] [DecidableEq T] {E : Finset T} {u v : T}
    (hu : u∈E) (hv : v∈E) (e : rank E u=rank E v) : u=v := by
  simp only [rank,dite_eq_left hu,dite_eq_left hv] at e
  exact congrArg Subtype.val ((Fintype.equivFin E).injective (Fin.ext e))

def xbase {s : ℕ} (p : ℕ) (a : Cell s) := a.1.val*p
def ybase {s : ℕ} (p : ℕ) (a : Cell s) := a.2.val*p
def beginX {s : ℕ} (p b : ℕ) (a : Cell s) := xbase p a+b
def finishX {s : ℕ} (p : ℕ) (a : Cell s) := xbase p a+p-1
def ceilingY {s : ℕ} (p : ℕ) (a : Cell s) := ybase p a+p

noncomputable def plan {s : ℕ} {d : Cell s→ℕ} (p b : ℕ) (a : Cell s) (E : Finset (Ticket d)) (u : Ticket d) : Route :=
  let t:=dest u
  {start:=beginX p b a, stop:=finishX p t,
   hi:=if u∈E then ybase p a+b+rank E u else ybase p a+b,
   lo:=if t.2=a.2 then ybase p a+b+rank E u else if u∈E then ybase p t+b else ybase p t+b+rank Eᶜ u,
   bend:=if t.2=a.2 then finishX p t else if u∈E then xbase p t+b+rank E u else xbase p a+b+rank Eᶜ u}

def Reach {s : ℕ} (a : Cell s) (d : Cell s→ℕ) := ∀ h, 0<d h → a.1≤h.1 ∧ h.2≤a.2

theorem ticket_order {s l p : ℕ} {d : Cell s→ℕ} {a : Cell s} {E : Finset (Ticket d)}
    (split' : Split d a l E) (reach : Reach a d) (u : Ticket d) :
    xbase p a≤xbase p (dest u) ∧ ybase p (dest u)≤ybase p a ∧
    ((dest u).2=a.2 → u∈E) ∧ (u∈E → xbase p a+p≤xbase p (dest u)) ∧
    ((dest u).2≠a.2 → ybase p (dest u)+p≤ybase p a) := by
  obtain ⟨x,y⟩:=reach (dest u) (Nat.zero_lt_of_lt u.1.2.isLt)
  refine ⟨Nat.mul_le_mul_right p x,Nat.mul_le_mul_right p y,?_,?_,?_⟩
  · intro eq
    exact split'.row (mem_filter.mpr ⟨mem_univ _,eq⟩)
  · intro e
    have ne : (dest u).1≠a.1 := fun eq => disjoint_left.mp split'.col e (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have inc : a.1.val+1≤(dest u).1.val := lt_of_le_of_ne x ne.symm
    simpa [xbase,Nat.succ_mul] using Nat.mul_le_mul_right p inc
  · intro ne
    have inc : (dest u).2.val+1≤a.2.val := lt_of_le_of_ne y ne
    simpa [ybase,Nat.succ_mul] using Nat.mul_le_mul_right p inc

theorem plan_bounds {s l p b : ℕ} {d : Cell s→ℕ} {a : Cell s} {E : Finset (Ticket d)}
    (sp : Split d a l E) (reach : Reach a d) (hl : 2≤l) (hp : p=b+l) (u : Ticket d) :
    let r:=plan p b a E u
    r.start≤r.bend ∧ r.bend≤r.stop ∧ ybase p a+b≤r.hi ∧ r.hi<ceilingY p a ∧
    ybase p (dest u)+b≤r.lo ∧ r.lo<ceilingY p (dest u) ∧ r.lo≤r.hi := by
  obtain ⟨x,y,rr,ee,dd⟩:=ticket_order (p:=p) sp reach u
  by_cases aligned : (dest u).2=a.2
  · have e:=rr aligned
    have bound:=(rank_lt e).trans_le sp.east
    have ys : ybase p (dest u)=ybase p a := by simp [ybase,aligned]
    simp [plan,aligned,e,beginX,finishX,ceilingY,ys]; omega
  · have down:=dd aligned
    by_cases e : u∈E
    · have bound:=(rank_lt e).trans_le sp.east
      simp [plan,aligned,e,beginX,finishX,ceilingY]; omega
    · have other : u∈Eᶜ := by simpa using e
      have bound:=(rank_lt other).trans_le sp.south
      simp [plan,aligned,e,beginX,finishX,ceilingY]; omega

theorem east_unique {s l p b : ℕ} {d : Cell s→ℕ} {a : Cell s} {E : Finset (Ticket d)}
    (sp : Split d a l E) (reach : Reach a d) (_hl : 2≤l) (hp : p=b+l) (x y : ℕ) (u v : Ticket d)
    (hu : (plan p b a E u).crossX x y) (hv : (plan p b a E v).crossX x y) : u=v := by
  have off (w : Ticket d) (cross : (plan p b a E w).crossX x y) : (dest w).2≠a.2 := by
    intro eq
    have ew:=(ticket_order (p:=p) sp reach w).2.2.1 eq
    simp [Route.crossX,plan,eq,ew] at cross
    omega
  have ur:=off u hu
  have vr:=off v hv
  obtain ⟨xu,_⟩:=hu
  obtain ⟨xv,_⟩:=hv
  by_cases eu : u∈E <;> by_cases ev : v∈E <;> simp [plan,ur,vr,eu,ev] at xu xv
  · have ru:=(rank_lt eu).trans_le sp.east
    have rv:=(rank_lt ev).trans_le sp.east
    have same:=block_index (a:=(dest u).1.val) (c:=(dest v).1.val) (p:=p) (x:=x)
      (by change xbase p (dest u)≤x; omega) (by change x<xbase p (dest u)+p; omega)
      (by change xbase p (dest v)≤x; omega) (by change x<xbase p (dest v)+p; omega)
    have bs : xbase p (dest u)=xbase p (dest v) := by unfold xbase; rw [same]
    exact rank_inj eu ev (by omega)
  · have left:=(ticket_order (p:=p) sp reach u).2.2.2.1 eu
    have right:=(rank_lt (show v∈Eᶜ by simpa using ev)).trans_le sp.south
    omega
  · have left:=(ticket_order (p:=p) sp reach v).2.2.2.1 ev
    have right:=(rank_lt (show u∈Eᶜ by simpa using eu)).trans_le sp.south
    omega
  · exact rank_inj (show u∈Eᶜ by simpa using eu) (show v∈Eᶜ by simpa using ev) (by omega)

theorem north_levels {s l p b : ℕ} {d : Cell s→ℕ} {a : Cell s} {E : Finset (Ticket d)}
    (sp : Split d a l E) (reach : Reach a d) (hl : 2≤l) (hp : p=b+l) (x y : ℕ)
    (allowed : mesh p b x (y+1)) (u : Ticket d) (cross : (plan p b a E u).crossY x y) :
    (u∈E ∧ y=ybase p a+b+rank E u) ∨
    (u∈Eᶜ ∧ (dest u).2≠a.2 ∧ y=ybase p (dest u)+b+rank Eᶜ u) := by
  have bp : b+1<p := by omega
  by_cases eq : (dest u).2=a.2
  · have eu:=(ticket_order (p:=p) sp reach u).2.2.1 eq
    left; refine ⟨eu,?_⟩
    rcases cross with hh|hh <;> simpa [plan,eq,eu] using hh.1
  · by_cases eu : u∈E
    · left; refine ⟨eu,?_⟩
      rcases cross with hh|⟨y',lo,hi⟩
      · simpa [plan,eq,eu] using hh.1
      · simp [plan,eq,eu,finishX] at y' lo hi
        subst y
        exact False.elim (vertical_gap (a:=(dest u).2.val) (j:=(dest u).1.val) bp
          (by change xbase p (dest u)+b<x; omega) (by change x<xbase p (dest u)+p; omega) allowed)
    · have be : u∈Eᶜ := by simpa using eu
      right; refine ⟨be,eq,?_⟩
      rcases cross with ⟨y',lo,hi⟩|hh
      · simp [plan,eq,eu,beginX] at y' lo hi
        subst y
        have r:=(rank_lt be).trans_le sp.south
        exact False.elim (vertical_gap (a:=a.2.val) (j:=a.1.val) bp lo (by change x<xbase p a+p; omega) allowed)
      · simpa [plan,eq,eu] using hh.1

theorem north_unique {s l p b : ℕ} {d : Cell s→ℕ} {a : Cell s} {E : Finset (Ticket d)}
    (sp : Split d a l E) (reach : Reach a d) (hl : 2≤l) (hp : p=b+l) (x y : ℕ)
    (allowed : mesh p b x (y+1)) (u v : Ticket d) (hu : (plan p b a E u).crossY x y)
    (hv : (plan p b a E v).crossY x y) : u=v := by
  rcases north_levels sp reach hl hp x y allowed u hu with ⟨eu,yu⟩|⟨eu,ru,yu⟩ <;>
    rcases north_levels sp reach hl hp x y allowed v hv with ⟨ev,yv⟩|⟨ev,rv,yv⟩
  · exact rank_inj eu ev (by omega)
  · have below:=(ticket_order (p:=p) sp reach v).2.2.2.2 rv
    have right:=(rank_lt ev).trans_le sp.south
    omega
  · have below:=(ticket_order (p:=p) sp reach u).2.2.2.2 ru
    have left:=(rank_lt eu).trans_le sp.south
    omega
  · have left:=(rank_lt eu).trans_le sp.south
    have right:=(rank_lt ev).trans_le sp.south
    have same:=block_index (a:=(dest u).2.val) (c:=(dest v).2.val) (p:=p) (x:=y)
      (by change ybase p (dest u)≤y; omega) (by change y<ybase p (dest u)+p; omega)
      (by change ybase p (dest v)≤y; omega) (by change y<ybase p (dest v)+p; omega)
    have bs : ybase p (dest u)=ybase p (dest v) := by unfold ybase; rw [same]
    exact rank_inj eu ev (by omega)

theorem three {T : Type} [Fintype T] (g : T→ℤ) : (∑ u : T × Fin 3, g u.1)=3*∑ i, g i := by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_congr rfl (fun i _ => by simp)

noncomputable def H {s : ℕ} {d : Cell s→ℕ} (p b : ℕ) (a : Cell s) (E : Finset (Ticket d)) (x y : ℕ) : ℤ :=
  (x:ℤ)+y-2*∑ u : Ticket d, (plan p b a E u).potential x y
noncomputable def jump {s : ℕ} (p b : ℕ) (a t : Cell s) (x y : ℕ) :=
  cutValue (beginX p b a) (finishX p t) (ceilingY p a) (ceilingY p t) x y
noncomputable def J {s : ℕ} (d : Cell s→ℕ) (p b : ℕ) (a : Cell s) (x y : ℕ) :=
  ∑ q : UnitAt d, jump p b a q.1 x y
noncomputable def U {s : ℕ} {d : Cell s→ℕ} (p b : ℕ) (a : Cell s) (E : Finset (Ticket d)) (x y : ℕ) :=
  H p b a E x y+6*J d p b a x y
noncomputable def colors {s : ℕ} {d : Cell s→ℕ} (p b : ℕ) (a : Cell s) (E : Finset (Ticket d)) (x y : ℕ) :=
  modColor (H p b a E x y)

theorem adjusted {s l p b : ℕ} {d : Cell s→ℕ} {a : Cell s} {E : Finset (Ticket d)}
    (sp : Split d a l E) (reach : Reach a d) (hl : 2≤l) (hp : p=b+l) {x y : ℕ}
    (at0 : mesh p b x y) (at1 : mesh p b (x+1) y) (u : Ticket d) :
    let r:=plan p b a E u
    r.potential (x+1) y-r.potential x y=mark (r.crossX x y) +
      (jump p b a (dest u) (x+1) y-jump p b a (dest u) x y) := by
  let r:=plan p b a E u
  obtain ⟨_,_,shi,thi,slo,tlo,order⟩:=plan_bounds sp reach hl hp u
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
  have hstop : mark (x=r.stop)*mark (r.lo<y)=mark (x=finishX p (dest u))*mark (ceilingY p (dest u)≤y) := by
    change mark (x=finishX p (dest u))*_=_
    by_cases eq : x=finishX p (dest u)
    · subst x
      have away:=rem_interior (a:=(dest u).1.val) (p:=p) (b:=b) (x:=finishX p (dest u))
        (by dsimp [finishX,xbase]; omega) (by dsimp [finishX,xbase]; omega)
      have gap : y%p≤b := at0.resolve_left (by omega)
      have cut:=threshold_at_gap (a:=(dest u).2.val) (p:=p) (b:=b) (t:=r.lo) slo tlo gap
      change (r.lo<y) ↔ ceilingY p (dest u)≤y at cut
      rw [cut]
    · simp [eq]
  change r.potential (x+1) y-r.potential x y=_
  rw [Route.dx _ _ _ order,hstart,hstop,jump,jump,cut_dx]
  ring

theorem hstep {s l p b : ℕ} {d : Cell s→ℕ} {a : Cell s} {E : Finset (Ticket d)}
    (sp : Split d a l E) (reach : Reach a d) (hl : 2≤l) (hp : p=b+l) {x y : ℕ}
    (at0 : mesh p b x y) (at1 : mesh p b (x+1) y) :
    colors p b a E x y≠colors p b a E (x+1) y ∧
      step (colors p b a E x y) (colors p b a E (x+1) y)=U p b a E (x+1) y-U p b a E x y := by
  let used := fun u : Ticket d => (plan p b a E u).crossX x y
  have load:=unique_load used (east_unique sp reach hl hp x y)
  have balance : (∑ u : Ticket d, (plan p b a E u).potential (x+1) y)-
      (∑ u : Ticket d, (plan p b a E u).potential x y)=(∑ u, mark (used u))+
      3*(J d p b a (x+1) y-J d p b a x y) := by
    rw [←sum_sub_distrib]
    simp_rw [adjusted sp reach hl hp at0 at1]
    rw [sum_add_distrib,three (fun q : UnitAt d => jump p b a q.1 (x+1) y-jump p b a q.1 x y)]
    simp only [J,sum_sub_distrib,used]
  have val : U p b a E (x+1) y-U p b a E x y=1 ∨ U p b a E (x+1) y-U p b a E x y= -1 := by
    simp only [U,H,Nat.cast_add,Nat.cast_one]
    rcases load with v|v
    · left; omega
    · right; omega
  have same (z t : ℕ) : modColor (U p b a E z t)=colors p b a E z t := by
    unfold U colors
    rw [show 6*J d p b a z t=3*(2*J d p b a z t) by ring,modColor_shift]
  simpa only [same] using color_step val

theorem vstep {s l p b : ℕ} {d : Cell s→ℕ} {a : Cell s} {E : Finset (Ticket d)}
    (sp : Split d a l E) (reach : Reach a d) (hl : 2≤l) (hp : p=b+l) {x y : ℕ}
    (at1 : mesh p b x (y+1)) : colors p b a E x y≠colors p b a E x (y+1) ∧
      step (colors p b a E x y) (colors p b a E x (y+1))=H p b a E x (y+1)-H p b a E x y := by
  let used := fun u : Ticket d => (plan p b a E u).crossY x y
  have load:=unique_load used (north_unique sp reach hl hp x y at1)
  have balance : (∑ u : Ticket d, (plan p b a E u).potential x (y+1))-
      (∑ u : Ticket d, (plan p b a E u).potential x y)=∑ u, mark (used u) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro u hu
    have lim:=plan_bounds sp reach hl hp u
    exact Route.dy _ _ _ lim.1 lim.2.1
  apply color_step
  simp only [H,Nat.cast_add,Nat.cast_one]
  rcases load with v|v
  · left; omega
  · right; omega

theorem proper {s l p b D : ℕ} {d : Cell s→ℕ} {a : Cell s} {E : Finset (Ticket d)}
    (sp : Split d a l E) (reach : Reach a d) (hl : 2≤l) (hp : p=b+l) : legal D p b (colors p b a E) := by
  intro x hx y hy at0
  exact ⟨fun _ at1 => (hstep sp reach hl hp at0 at1).1,fun _ at1 => (vstep sp reach hl hp at1).1⟩

theorem pinned {s l p b : ℕ} {d : Cell s→ℕ} {a : Cell s} {E : Finset (Ticket d)}
    (sp : Split d a l E) (reach : Reach a d) (hl : 2≤l) (hp : p=b+l) : rim (s*p+b) (colors p b a E) := by
  let D:=s*p+b
  intro x hx y hy boundary
  have sufficient (val : ∃ z : ℤ, H p b a E x y=(x:ℤ)+y+3*z) :
      (colors p b a E x y).val=(x+y)%3 := by
    obtain ⟨z,eq⟩:=val
    simp only [colors,eq,modColor]
    omega
  apply sufficient
  rcases boundary with rfl|rfl|rfl|rfl
  · exact ⟨0,by simp [H,Route.potential]⟩
  · have vanish (u : Ticket d) : (plan p b a E u).potential D y=0 := by
      have end' : (plan p b a E u).stop<D := by
        have v:=dim_bound p b (dest u).1.isLt
        change xbase p (dest u)+p≤D at v
        change xbase p (dest u)+p-1<D; omega
      have lim:=plan_bounds sp reach hl hp u
      have bend : (plan p b a E u).bend<D := by omega
      have start : (plan p b a E u).start<D := by omega
      simp [Route.potential,end',bend,start]
    exact ⟨0,by change H p b a E D y=_; simp [H,vanish,D]⟩
  · exact ⟨0,by simp [H,Route.potential]⟩
  · have top (u : Ticket d) : (plan p b a E u).potential x D =
        mark (beginX p b a<x)-mark (finishX p (dest u)<x) := by
      have lim:=plan_bounds sp reach hl hp u
      have by':=dim_bound p b a.2.isLt
      change ceilingY p a≤D at by'
      have h : (plan p b a E u).hi<D := by omega
      have low : (plan p b a E u).lo<D := by omega
      simp only [Route.potential,mark_true _ h,mark_true _ low,mul_one,sub_self,mul_zero,add_zero]
      rfl
    refine ⟨-2*∑ q : UnitAt d, (mark (beginX p b a<x)-mark (finishX p q.1<x)),?_⟩
    change H p b a E x D=_
    simp only [H,top,three (fun q : UnitAt d => mark (beginX p b a<x)-mark (finishX p q.1<x))]
    ring

theorem winding_cuts {s p b l : ℕ} (a z : Cell s) (d : Cell s→ℕ) (da : d a=0)
    (hl : 2≤l) (hp : p=b+l) :
    let x:=z.1.val*p+b
    let y:=z.2.val*p+b
    J d p b a (x+l) y-J d p b a x y-J d p b a (x+l) (y+l)+J d p b a x (y+l)=singleCharge a d z := by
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
  have one : (∑ q : UnitAt d, mark (z=q.1))=(d z:ℤ) := by
    rw [Fintype.sum_sigma]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sum_eq_single z,mark_true _ rfl,mul_one]
    · intro t _ ne; simp [ne.symm]
    · simp
  change J d p b a (x+l) y-J d p b a x y-J d p b a (x+l) (y+l)+J d p b a x (y+l)=_
  unfold J
  rw [←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
  simp_rw [single]
  rw [sum_sub_distrib,one,sum_const,card_univ,count_units,nsmul_eq_mul]
  by_cases eq : z=a
  · subst z; rw [singleCharge,ite_eq_left rfl,mark_true _ rfl,da]; simp
  · rw [singleCharge,ite_eq_right eq,mark_false _ eq]; simp

theorem hole {s l p b : ℕ} {d : Cell s→ℕ} {a : Cell s} {E : Finset (Ticket d)}
    (sp : Split d a l E) (reach : Reach a d) (hl : 2≤l) (hp : p=b+l) (da : d a=0) (z : Cell s) :
    circ (colors p b a E) (z.1.val*p+b) (z.2.val*p+b) l l=6*singleCharge a d z := by
  let x:=z.1.val*p+b
  let y:=z.2.val*p+b
  have low (i : ℕ) : (i*p+b)%p≤b := by simp [Nat.add_mod,Nat.mod_eq_of_lt (show b<p by omega)]
  have high (i : ℕ) : (i*p+b+l)%p≤b := by rw [Nat.add_assoc,←hp]; simp
  have horiz (x y w : ℕ) (line : y%p≤b) :
      east (colors p b a E) x y w=U p b a E (x+w) y-U p b a E x y := by
    apply integral (P:=fun i => U p b a E i y)
    intro i hi
    exact (hstep sp reach hl hp (Or.inr line) (Or.inr line)).2
  have vert (x y h : ℕ) (line : x%p≤b) :
      north (colors p b a E) x y h=H p b a E x (y+h)-H p b a E x y := by
    apply integral (P:=fun j => H p b a E x j)
    intro i hi
    exact (vstep sp reach hl hp (Or.inl line)).2
  have charge:=winding_cuts a z d da hl hp
  change J d p b a (x+l) y-J d p b a x y-J d p b a (x+l) (y+l)+J d p b a x (y+l)=singleCharge a d z at charge
  change circ (colors p b a E) x y l l=_
  rw [circ,horiz x y l (low _),vert (x+l) y l (high _),horiz x (y+l) l (high _),vert x y l (low _)]
  simp only [U]
  linarith

def possible {s : ℕ} (b l : ℕ) (w : Cell s→ℤ) :=
  let p:=b+l
  let D:=s*p+b
  ∃ f : Coloring, legal D p b f ∧ rim D f ∧
    ∀ h : Cell s, circ f (h.1.val*p+b) (h.2.val*p+b) l l=6*w h

theorem criterion {s b l : ℕ} (hl : 2≤l) (a : Cell s) (d : Cell s→ℕ) (da : d a=0) :
    possible b l (singleCharge a d) ↔ Reach a d ∧
      3*(∑ h : Cell s, if h.2=a.2 then d h else 0)≤l ∧
      3*(∑ h : Cell s, if h.1=a.1 then d h else 0)≤l ∧ 3*(∑ h, d h)≤2*l := by
  let p:=b+l
  have bp : b<p := by dsimp [p]; omega
  constructor
  · rintro ⟨f,law,pin,winds⟩
    have caps:=axial_capacity law pin bp rfl a d da winds
    exact ⟨southeast law pin bp rfl a d winds,caps.1,caps.2,total_capacity a d winds⟩
  · rintro ⟨reach,row,col,tot⟩
    obtain ⟨E,sp⟩:=split_exists a d da row col tot
    exact ⟨colors p b a E,proper sp reach hl rfl,pinned sp reach hl rfl,hole sp reach hl rfl da⟩

end PEqualNP.Outside.L_lib_2288.General

open PEqualNP.Outside.L_lib_2288 PEqualNP.Outside.L_lib_2288.General in
theorem PEqualNP.Outside.L_lib_2288 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  ∀ (a : F) (d : F → ℕ), d a = 0 →
    let total := ∑ h : F, d h
    let row := ∑ h : F, if h.2 = a.2 then d h else 0
    let col := ∑ h : F, if h.1 = a.1 then d h else 0
    fits (fun h => if h = a then -(total : ℤ) else (d h : ℤ)) ↔
      (∀ h : F, 0 < d h → a.1 ≤ h.1 ∧ h.2 ≤ a.2) ∧
        3*row ≤ l ∧ 3*col ≤ l ∧ 3*total ≤ 2*l) := by
  intro s b l hs hb hl
  dsimp only
  intro a d da
  simpa only [possible,Reach,legal,mesh,rim,circ,east,north,path,step,single_as_fun,normalize_ite] using
    criterion (b:=b) hl a d da
