import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_691_aux

open Finset

def productCount {α : Type} (r : ℕ) (L R : α → Fin r → ℕ) (x y : α) : ℕ :=
  ∑ j : Fin r,L x j*R y j

def gapCount {α : Type} (D : ℕ) (M : α → α → ℕ) :=
  (∀ x, 7*D≤4*M x x ∧ 4*M x x≤9*D) ∧
    ∀ x y,x≠y → 4*M x y≤5*D

theorem atomsLe {α : Type} (r : ℕ) (L R : α → Fin r → ℕ) (x y : α) (j : Fin r) :
    L x j*R y j≤productCount r L R x y :=
  single_le_sum (f := fun i => L x i*R y i) (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem gapLe {α : Type} {D : ℕ} {M : α → α → ℕ} (h : gapCount D M) :
    ∀ x y, M x y≤3*D := by
  intro x y
  by_cases e : x=y
  · subst y
    have a := (h.1 x).2
    omega
  · have a := h.2 x y e
    omega

theorem binMulLe {a b d : ℕ} (p : 0<d) (h : a/d=b/d) : a<b+d ∧ b<a+d := by
  have f := Nat.mod_add_div a d
  have g := Nat.mod_add_div b d
  have ha := Nat.mod_lt a p
  have hb := Nat.mod_lt b p
  rw [h] at f
  omega

set_option maxHeartbeats 600000 in
theorem packing {α : Type} [Fintype α] [Nonempty α] {r D : ℕ} (dp : 0<D) (L R : α→Fin r→ℕ)
    (law : gapCount D (productCount r L R)) :
    Fintype.card α≤(12*r+1)^r := by
  classical
  let maxR (j : Fin r) := (univ : Finset α).sup (fun x => R x j)
  have upper (x : α) (j : Fin r) : R x j≤maxR j :=
    Finset.le_sup (f := fun x => R x j) (mem_univ x)
  have realize (j : Fin r) : ∃ y : α,R y j=maxR j := by
    have no : (univ : Finset α).Nonempty := univ_nonempty
    obtain ⟨y,_,he⟩ := Finset.sup_mem_of_nonempty (f := fun x => R x j) no
    exact ⟨y,he⟩
  have score (x : α) (j : Fin r) : L x j*maxR j≤3*D := by
    obtain ⟨y,hy⟩ := realize j
    rw [←hy]
    exact (atomsLe r L R x y j).trans (gapLe law x y)
  let f (x : α) (j : Fin r) : Fin (12*r+1) :=
    ⟨(4*r*(L x j*maxR j))/D,by
      apply Nat.lt_succ_of_le
      apply (Nat.div_le_iff_le_mul_add_pred dp).mpr
      have h := Nat.mul_le_mul_left (4*r) (score x j)
      have eq : 4*r*(3*D)=12*r*D := by ring
      rw [eq] at h
      rw [Nat.mul_comm (12*r) D] at h
      exact h.trans (Nat.le_add_right _ _)⟩
  have inj : Function.Injective f := by
    intro x y he
    by_contra ne
    have posR : 0<r := by
      by_contra e
      have er : r=0 := by omega
      subst r
      have h := (law.1 x).1
      simp [productCount] at h
      omega
    have gap (j : Fin r) :
        4*r*(L x j*R x j)≤4*r*(L y j*R x j)+D := by
      have eq := congrArg Fin.val (congrFun he j)
      change (4*r*(L x j*maxR j))/D=(4*r*(L y j*maxR j))/D at eq
      have diff := (binMulLe dp eq).1
      by_cases h : L x j≤L y j
      · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)).trans (Nat.le_add_right _ _)
      · let a := L x j-L y j
        have aL : L x j=L y j+a := by dsimp [a]; omega
        rw [aL,Nat.add_mul,Nat.mul_add] at diff
        rw [aL,Nat.add_mul,Nat.mul_add]
        have r' := Nat.mul_le_mul_left (4*r) (Nat.mul_le_mul_left a (upper x j))
        omega
    have Ls : 4*r*productCount r L R x x≤4*r*productCount r L R y x+r*D := by
      unfold productCount
      simp only [mul_sum]
      have s : (∑ j : Fin r, 4*r*(L x j*R x j))≤∑ j : Fin r, (4*r*(L y j*R x j)+D) :=
        sum_le_sum (fun j _ => gap j)
      rwa [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin] at s
    have hi := Nat.mul_le_mul_left r (law.1 x).1
    have lo := Nat.mul_le_mul_left r (law.2 y x (fun e => ne e.symm))
    rw [show r*(4*productCount r L R x x)=4*r*productCount r L R x x by ring] at hi
    rw [show r*(4*productCount r L R y x)=4*r*productCount r L R y x by ring] at lo
    rw [show r*(7*D)=7*(r*D) by ring] at hi
    rw [show r*(5*D)=5*(r*D) by ring] at lo
    have d : 0<r*D := Nat.mul_pos posR dp
    omega
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem vanishInRange {D x : ℕ} (dp : 0<D) (h : 7*D≤4*x) :
    (∏ i : Fin (5*D/4+1), ((x:ℚ)-(i.val:ℚ)))≠0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  have e := i.isLt
  have lt : i.val<x := by omega
  exact sub_ne_zero.mpr (by exact_mod_cast lt.ne')

theorem annihilates {α : Type} [Fintype α] {r D : ℕ} (dp : 0<D) (L R : α→Fin r→ℕ)
    (law : gapCount D (productCount r L R)) :
    Fintype.card α≤(r+1)^(2*D+1) := by
  classical
  let b := 5*D/4
  let I' := Fin (b+1)→Option (Fin r)
  let f (x : α) (v : I') : ℚ := ∏ i : Fin (b+1), (v i).elim (-(i.val:ℚ)) (fun j => (L x j:ℚ))
  let g (y : α) (v : I') : ℚ := ∏ i : Fin (b+1), (v i).elim 1 (fun j => (R y j:ℚ))
  have factor (x y : α) : ∑ v : I', f x v*g y v =
      ∏ i : Fin (b+1), ((productCount r L R x y:ℚ)-(i.val:ℚ)) := by
    let A (i : Fin (b+1)) (j : Option (Fin r)) : ℚ := j.elim (-(i.val:ℚ)) (fun j => (L x j:ℚ))
    let B (j : Option (Fin r)) : ℚ := j.elim 1 (fun j => (R y j:ℚ))
    have single (i : Fin (b+1)) :
        (∑ j : Option (Fin r), A i j*B j)=(productCount r L R x y:ℚ)-(i.val:ℚ) := by
      rw [Fintype.sum_option]
      simp only [A,B,Option.elim_none,Option.elim_some,mul_one,productCount,Nat.cast_sum,Nat.cast_mul]
      ring
    have ee := Fintype.prod_sum (fun i j => A i j*B j)
    simp_rw [single] at ee
    rw [ee]
    apply sum_congr rfl
    intro v _
    exact (prod_mul_distrib (f := fun i => A i (v i)) (g := fun i => B (v i))).symm
  have non (x : α) : (∑ v : I',f x v*g x v)≠0 := by
    rw [factor]
    exact vanishInRange dp (law.1 x).1
  have zero (x y : α) (ne : x≠y) : (∑ v : I',f x v*g y v)=0 := by
    rw [factor]
    have a := law.2 x y ne
    let i : Fin (b+1) := ⟨productCount r L R x y,by dsimp [b]; omega⟩
    exact prod_eq_zero (mem_univ i) (by change (_:ℚ)-_=0; exact sub_self _)
  let eval (y : α) : (I'→ℚ)→ₗ[ℚ] ℚ :=
    ∑ v : I', (g y v) • LinearMap.proj v
  have ev (x y : α) : eval y (f x)=∑ v : I', f x v*g y v := by
    simp [eval,mul_comm]
  have lin : LinearIndependent ℚ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro c se y
    have h := congrArg (eval y) se
    have eq : ∑ x : α, c x*(eval y (f x))=0 := by
      simpa only [map_sum,map_smul,map_zero,smul_eq_mul] using h
    rw [sum_eq_single y] at eq
    · have h := non y
      rw [ev] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
    · intro a _ ne
      rw [ev,zero _ _ ne,mul_zero]
    · simp
  have c := lin.fintype_card_le_finrank
  rw [Module.finrank_pi_fintype] at c
  have c' : Fintype.card α≤(r+1)^(b+1) := by
    simpa [I',Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using c
  exact c'.trans (Nat.pow_le_pow_right (by omega) (by dsimp [b]; omega))

theorem logEstimate {r k : ℕ} (h : (2:ℕ)^k≤(12*r+1)^r) (rp : 0<r) :
    k≤4*r*r := by
  have pow (r : ℕ) (hr : 0<r) : 12*r+1≤2^(4*r) := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases e : r=0
      · subst r; decide
      · have ge := ih (by omega)
        have a : 4*(r+1)=4*r+4 := by omega
        rw [a,pow_add]
        change 12*(r+1)+1≤2^(4*r)*16
        omega
  have b := h.trans (Nat.pow_le_pow_left (pow r rp) r)
  rw [←pow_mul] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp b

theorem countBounds {k r D : ℕ} (dp : 0<D) (L R : (Fin k→Bool)→Fin r→ℕ)
    (law : gapCount D (productCount r L R)) :
    k≤4*r*r ∧ 2^k≤(r+1)^(2*D+1) := by
  have p := packing dp L R law
  have a := annihilates dp L R law
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at p a
  have rp : 0<r := by
    by_contra n
    have z : r=0 := by omega
    subst r
    have h := (law.1 (fun _ => false)).1
    simp [productCount] at h
    omega
  exact ⟨logEstimate p rp,a⟩

theorem dimensionEstimate {n w D k r : ℕ} (dp : 0<D) (cover : n≤360*(k+1)) (R : r≤3^w)
    (a : k≤4*r*r) (b : 2^k≤(r+1)^(2*D+1)) :
    1+Nat.log 3 (n+1)+n/D≤10000*(w+1) := by
  have p : 0<(3:ℕ)^w := by positivity
  have R' : r+1≤2^(2*(w+1)) := by
    have h : (3:ℕ)^w≤4^w := Nat.pow_le_pow_left (by decide) _
    have hh : 4^w*4=2^(2*(w+1)) := by rw [←pow_succ,pow_mul]; rfl
    rw [←hh]
    omega
  have x := b.trans (Nat.pow_le_pow_left R' (2*D+1))
  rw [←pow_mul] at x
  have kl := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp x
  have kk : k≤6*D*(w+1) := by
    have d := Nat.mul_le_mul_left (2*(w+1)) (show 2*D+1≤3*D by omega)
    have eq : 2*(w+1)*(3*D)=6*D*(w+1) := by ring
    rw [eq] at d
    exact kl.trans d
  have nd : n/D≤2520*(w+1) := by
    apply (Nat.div_le_iff_le_mul_add_pred dp).mpr
    have t : k+1≤7*D*(w+1) := by
      have h := Nat.mul_le_mul_right (w+1) dp
      have e : 7*D*(w+1)=6*D*(w+1)+D*(w+1) := by ring
      rw [e]
      omega
    have g := Nat.mul_le_mul_left 360 t
    have u : 360*(7*D*(w+1))=2520*(w+1)*D := by ring
    rw [u] at g
    rw [Nat.mul_comm (2520*(w+1)) D] at g
    exact (cover.trans g).trans (Nat.le_add_right _ _)
  have nr : n+1<3^(2*w+8) := by
    have h := a.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 R) R)
    have z : 4*3^w*3^w=4*3^(2*w) := by rw [two_mul,pow_add]; ring
    rw [z] at h
    rw [pow_add]
    have p : 0<(3:ℕ)^(2*w) := by positivity
    change n+1<3^(2*w)*6561
    omega
  have log : Nat.log 3 (n+1)<2*w+8 := (Nat.log_lt_of_lt_pow (by omega) nr)
  omega

abbrev Edges (h n : ℕ) := (Fin (h+1)×Fin n) ⊕ (Fin h×Fin (n+1))
abbrev Face (h n : ℕ) := Fin h × Fin n
abbrev Corner (h n : ℕ) := Fin (h+1)×Fin (n+1)

def south {h n : ℕ} (s : Face h n) : Edges h n := Sum.inl (s.1.castSucc,s.2)
def north {h n : ℕ} (s : Face h n) : Edges h n := Sum.inl (s.1.succ,s.2)
def west {h n : ℕ} (s : Face h n) : Edges h n := Sum.inr (s.1,s.2.castSucc)
def east {h n : ℕ} (s : Face h n) : Edges h n := Sum.inr (s.1,s.2.succ)

def sides {h n : ℕ} (s : Face h n) : Finset (Edges h n) := {south s,north s,west s,east s}

def monoFace {h n : ℕ} (c : Edges h n→Bool) (s : Face h n) :=
  ∀ e∈sides s,c e=c (south s)

noncomputable def mixedFaces {h n : ℕ} (c : Edges h n→Bool) : Finset (Face h n) := by
  classical exact univ.filter (fun f => ¬monoFace c f)

noncomputable def badRows {h n : ℕ} (c : Edges h n→Bool) := (mixedFaces c).image Prod.fst
noncomputable def badCols {h n : ℕ} (c : Edges h n→Bool) := (mixedFaces c).image Prod.snd

theorem monoRow {h n : ℕ} (c : Edges h n→Bool) (i : Fin h) (good : i∉badRows c) :
    ∀ j k : Fin n,c (south (i,j))=c (south (i,k)) := by
  classical
  have clean (j : Fin n) : monoFace c (i,j) := by
    by_contra no
    have he : (i,j)∈mixedFaces c := mem_filter.mpr ⟨mem_univ _,no⟩
    exact good (mem_image_of_mem Prod.fst he)
  have next (j : ℕ) (lt : j+1<n) :
      c (south (i,⟨j,by omega⟩))=c (south (i,⟨j+1,lt⟩)) := by
    let a : Fin n := ⟨j,by omega⟩
    let b : Fin n := ⟨j+1,lt⟩
    have eq : east (i,a)=west (i,b) := by simp [east,west,a,b]
    have e₁ := clean a (east (i,a)) (by simp [sides])
    have e₂ := clean b (west (i,b)) (by simp [sides])
    exact e₁.symm.trans (eq ▸ e₂)
  have any (j : Fin n) : ∀ a ≤ j.val,∀ b : Fin n,b.val=a → c (south (i,b))=c (south (i,j)) := by
    intro a ha b hb
    obtain ⟨d,hd⟩ : ∃ d,j.val=a+d := ⟨j.val-a,by omega⟩
    induction d generalizing j with
    | zero => exact congrArg (fun j => c (south (i,j))) (Fin.ext (by omega))
    | succ d ih =>
      let x : Fin n := ⟨a+d,by have := j.isLt; omega⟩
      have hx : c (south (i,b))=c (south (i,x)) := ih x (by dsimp [x]; omega) rfl
      have he := next (a+d) (by have := j.isLt; omega)
      have ej : (⟨a+d+1,by have := j.isLt; omega⟩ : Fin n)=j := Fin.ext (by change a+d+1=j.val; omega)
      exact hx.trans (ej ▸ he)
  intro j k
  rcases Nat.le_total j.val k.val with h|h
  · exact any k _ h j rfl
  · exact (any j _ h k rfl).symm

theorem monoCol {h n : ℕ} (c : Edges h n→Bool) (j : Fin n) (good : j∉badCols c) :
    ∀ i k : Fin h,c (south (i,j))=c (south (k,j)) := by
  classical
  have clean (i : Fin h) : monoFace c (i,j) := by
    by_contra no
    have he : (i,j)∈mixedFaces c := mem_filter.mpr ⟨mem_univ _,no⟩
    exact good (mem_image_of_mem Prod.snd he)
  have next (i : ℕ) (lt : i+1<h) :
      c (south (⟨i,by omega⟩,j))=c (south (⟨i+1,lt⟩,j)) := by
    let a : Fin h := ⟨i,by omega⟩
    let b : Fin h := ⟨i+1,lt⟩
    have e := clean a (north (a,j)) (by simp [sides])
    have z : north (a,j)=south (b,j) := by simp [north,south,a,b]
    rw [z] at e
    exact e.symm
  have any (i : Fin h) : ∀ a ≤ i.val,∀ b : Fin h,b.val=a → c (south (b,j))=c (south (i,j)) := by
    intro a ha b hb
    obtain ⟨d,hd⟩ : ∃ d,i.val=a+d := ⟨i.val-a,by omega⟩
    induction d generalizing i with
    | zero => exact congrArg (fun i => c (south (i,j))) (Fin.ext (by omega))
    | succ d ih =>
      let y : Fin h := ⟨a+d,by have := i.isLt; omega⟩
      have hx : c (south (b,j))=c (south (y,j)) := ih y (by dsimp [y]; omega) rfl
      have he := next (a+d) (by have := i.isLt; omega)
      have ej : (⟨a+d+1,by have := i.isLt; omega⟩ : Fin h)=i := Fin.ext (by change a+d+1=i.val; omega)
      exact hx.trans (ej ▸ he)
  intro i k
  rcases Nat.le_total i.val k.val with o|o
  · exact any k _ o i rfl
  · exact (any i _ o k rfl).symm

def rowEdges {h n : ℕ} (i : Fin h) : Finset (Edges h n) :=
  (univ.image (fun j : Fin n => south (i,j))) ∪
  (univ.image (fun j : Fin n => north (i,j))) ∪
  (univ.image (fun j : Fin (n+1) => Sum.inr (i,j)))

theorem rowCount {h n : ℕ} (i : Fin h) : (rowEdges (n := n) i).card≤3*n+1 := by
  have aa : ((univ : Finset (Fin n)).image (fun j => south (i,j))).card≤n := by simpa using
    (card_image_le (s := (univ : Finset (Fin n))) (f := fun j => south (i,j)))
  have bb : ((univ : Finset (Fin n)).image (fun j => north (i,j))).card≤n := by simpa using
    (card_image_le (s := (univ : Finset (Fin n))) (f := fun j => north (i,j)))
  have cc : ((univ : Finset (Fin (n+1))).image (fun j => (Sum.inr (i,j) : Edges h n))).card≤n+1 := by
    simpa using (card_image_le (s := (univ : Finset (Fin (n+1)))) (f := fun j => (Sum.inr (i,j) : Edges h n)))
  unfold rowEdges
  have a := card_union_le ((univ : Finset (Fin n)).image (fun j => south (i,j)))
    ((univ : Finset (Fin n)).image (fun j => north (i,j)))
  have b := card_union_le (((univ : Finset (Fin n)).image (fun j => south (i,j))) ∪
    ((univ : Finset (Fin n)).image (fun j => north (i,j))))
    ((univ : Finset (Fin (n+1))).image (fun j => (Sum.inr (i,j) : Edges h n)))
  omega

theorem finEither {n : ℕ} (pos : 0<n) (j : Fin (n+1)) :
    (∃ i : Fin n, i.castSucc=j) ∨ ∃ i : Fin n,i.succ=j := by
  by_cases lt : j.val<n
  · exact .inl ⟨⟨j.val,lt⟩,Fin.ext rfl⟩
  · have jn := j.isLt
    exact .inr ⟨⟨j.val-1,by omega⟩,Fin.ext (by simp; omega)⟩

theorem edgeInRow {h n : ℕ} (hp : 0<h) (e : Edges h n) :
    ∃ i : Fin h,e∈rowEdges i := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · rcases finEither hp i with ⟨k,e⟩|⟨k,e⟩
    · subst i
      exact ⟨k,mem_union_left _ (mem_union_left _ (mem_image_of_mem (fun j => south (k,j)) (mem_univ j)))⟩
    · subst i
      exact ⟨k,mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun j => north (k,j)) (mem_univ j)))⟩
  · exact ⟨i,mem_union_right _ (mem_image_of_mem (fun j => Sum.inr (i,j)) (mem_univ j))⟩

theorem rowInFace {h n : ℕ} (np : 0<n) {i : Fin h} {e : Edges h n}
    (em : e∈rowEdges i) : ∃ j : Fin n,e∈sides (i,j) := by
  rcases mem_union.mp em with e|e
  · rcases mem_union.mp e with v|v
    · obtain ⟨j,_,rfl⟩ := mem_image.mp v
      exact ⟨j,by simp [sides]⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp v
      exact ⟨j,by simp [sides]⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp e
    rcases finEither np j with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact ⟨k,by simp [sides,west]⟩
    · exact ⟨k,by simp [sides,east]⟩

noncomputable def sideColor {h n : ℕ} (c : Edges h n→Bool) (j : Bool) : Finset (Edges h n) :=
  univ.filter (fun x => c x=j)

theorem gridMixed {h n : ℕ} (np : 0<n) (fit : n≤h) (c : Edges h n→Bool)
    (bal : ∀ b : Bool, 4*(sideColor c b).card≥Fintype.card (Edges h n)) :
    n≤8*(mixedFaces c).card := by
  classical
  let F := mixedFaces c
  by_contra few
  change ¬n≤8*F.card at few
  have hp := np.trans_le fit
  have bc : (badCols c).card<n := by
    have h : (badCols c).card≤F.card := card_image_le
    omega
  have someJ : ∃ j : Fin n,j∉badCols c := by
    by_contra no
    push Not at no
    have uni : badCols c=univ := eq_univ_of_forall no
    rw [uni,card_univ,Fintype.card_fin] at bc
    omega
  obtain ⟨j,jg⟩ := someJ
  let b := c (south (⟨0,hp⟩,j))
  have good (i : Fin h) (ig : i∉badRows c) (e : Edges h n) (em : e∈rowEdges i) : c e=b := by
    obtain ⟨k,hm⟩ := rowInFace np em
    have mono : monoFace c (i,k) := by
      by_contra no
      have he : (i,k)∈F := mem_filter.mpr ⟨mem_univ _,no⟩
      exact ig (mem_image_of_mem Prod.fst he)
    exact (mono e hm).trans ((monoRow c i ig k j).trans (monoCol c j jg i ⟨0,hp⟩))
  have sub : sideColor c (!b)⊆(badRows c).biUnion (rowEdges (n := n)) := by
    intro e em
    have eB : c e= !b := (mem_filter.mp em).2
    obtain ⟨i,ie⟩ := edgeInRow hp e
    by_cases bad : i∈badRows c
    · exact mem_biUnion.mpr ⟨i,bad,ie⟩
    · have eq := good i bad e ie
      rw [eq] at eB
      cases hb : b <;> simp [hb] at eB
  have d : (sideColor c (!b)).card≤F.card*(3*n+1) := by
    calc
      _ ≤ ((badRows c).biUnion (rowEdges (n := n))).card := card_le_card sub
      _ ≤ ∑ i∈badRows c,(rowEdges (n := n) i).card := card_biUnion_le
      _ ≤ (∑ _ ∈badRows c,(3*n+1)) := sum_le_sum (fun i _ => rowCount (n := n) i)
      _ = (badRows c).card*(3*n+1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ card_image_le
  have L := bal (!b)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at L
  have l : n*n≤h*n := Nat.mul_le_mul_right n fit
  have d' := Nat.mul_le_mul_left 4 d
  have f : 8*F.card<n := by omega
  have rr := Nat.mul_lt_mul_of_pos_right f np
  have oo : 4*(F.card*(3*n+1))≤16*(F.card*n) := by
    have a := Nat.mul_le_mul_left F.card (show 3*n+1≤4*n by omega)
    have z := Nat.mul_le_mul_left 4 a
    convert z using 1
    ring
  nlinarith

abbrev Node (m : ℕ) := Fin (m+1)

inductive Anc {m : ℕ} (p : Node m→Node m) (i : Node m) : Node m→Prop
  | here : Anc p i i
  | down {j : Node m} : j≠0 → Anc p i (p j) → Anc p i j

theorem rootAnc {m : ℕ} {p : Node m→Node m} (decr : ∀ j,j≠0→p j<j) (j : Node m) :
    Anc p 0 j := by
  have go : ∀ k : ℕ,∀ j : Node m,j.val=k → Anc p 0 j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j eq
      by_cases h : j=0
      · subst j; exact .here
      · have lt : (p j).val<k := eq ▸ decr j h
        exact .down h (ih _ lt _ rfl)
  exact go _ j rfl

theorem ancTrans {m : ℕ} {p : Node m→Node m} {i j k : Node m} (h : Anc p i j) (g : Anc p j k) :
    Anc p i k := by
  induction g with
  | here => exact h
  | down nz _ ih => exact .down nz ih

def childOf {m : ℕ} (p : Node m→Node m) (j k : Node m) := k≠0 ∧ p k=j

theorem ancChild {m : ℕ} {p : Node m→Node m} {j r : Node m} (h : Anc p j r) :
    r=j ∨ ∃ k,childOf p j k ∧ Anc p k r := by
  induction h with
  | here => exact .inl rfl
  | @down s nz _ ih =>
    rcases ih with q|⟨k,c,ak⟩
    · exact .inr ⟨s,⟨nz,q⟩,.here⟩
    · exact .inr ⟨k,c,.down nz ak⟩

def introAt {V : Type} {m : ℕ} (p : Node m→Node m) (bag : Node m→Finset V) (v : V) (j : Node m) :=
  v∈bag j ∧ (j=0 ∨ v∉bag (p j))

structure Owners {V : Type} {m : ℕ} (p : Node m→Node m) (bag : Node m→Finset V) where
  top : V→Node m
  has : ∀ v,introAt p bag v (top v)
  uniq : ∀ v j,introAt p bag v j → j=top v

noncomputable def owners {V : Type} {m : ℕ} {p : Node m→Node m} {bag : Node m→Finset V}
    (ins : ∀ v,∃! j,introAt p bag v j) : Owners p bag :=
  ⟨fun v => Classical.choose (ins v),fun v => (Classical.choose_spec (ins v)).1,
    fun v j jh => (Classical.choose_spec (ins v)).2 j jh⟩

theorem ownerUp {V : Type} {m : ℕ} {p : Node m→Node m} {bag : Node m→Finset V}
    (o : Owners p bag) {v : V} {j : Node m} (h : v∈bag j) (own : j≠o.top v) : v∈bag (p j) := by
  by_contra he
  exact own (o.uniq v j ⟨h,.inr he⟩)

theorem ownerAnc {V : Type} {m : ℕ} {p : Node m→Node m} {bag : Node m→Finset V}
    (decr : ∀ j,j≠0→p j<j) (o : Owners p bag) (v : V) (j : Node m) (h : v∈bag j) :
    Anc p (o.top v) j := by
  have go : ∀ k : ℕ,∀ j : Node m,j.val=k → v∈bag j → Anc p (o.top v) j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j eq mem
      by_cases same : j=o.top v
      · exact same.symm ▸ Anc.here
      have nz : j≠0 := fun h => same (o.uniq v j ⟨mem,.inl h⟩)
      have smaller : (p j).val<k := eq ▸ decr j nz
      exact .down nz (ih _ smaller _ rfl (ownerUp o mem same))
  exact go _ j rfl h

theorem followBag {V : Type} {m : ℕ} {p : Node m→Node m} {bag : Node m→Finset V}
    (o : Owners p bag) {v : V} {j r : Node m}
    (h : Anc p j r) (outside : ¬Anc p j (o.top v)) (rmem : v∈bag r) : v∈bag j := by
  induction h with
  | here => exact rmem
  | @down k nz ch ih =>
    have ne : k≠o.top v := fun eq => outside (eq ▸ Anc.down nz ch)
    exact ih (ownerUp o rmem ne)

def Sep {E A : Type} (G : SimpleGraph (E⊕A)) (B : Finset (E⊕A)) (S : Finset E) :=
  ∃ pick : E⊕A→Prop,
    (∀ i,pick (Sum.inl i) ↔ i∈S) ∧
      ∀ v u,G.Adj v u → pick v → ¬pick u → v∈B ∨ u∈B

theorem sepUnion {E A : Type} [DecidableEq E] {G : SimpleGraph (E⊕A)} {B : Finset (E⊕A)}
    {S T : Finset E} (s : Sep G B S) (t : Sep G B T) : Sep G B (S∪T) := by
  obtain ⟨f,fp,fs⟩ := s
  obtain ⟨g,gp,gs⟩ := t
  refine ⟨fun v => f v ∨ g v,fun i => ?_,fun v u e y n => ?_⟩
  · change (f (Sum.inl i) ∨ g (Sum.inl i)) ↔ i∈S∪T
    rw [fp,gp,mem_union]
  · exact y.elim (fun h => fs v u e h (fun i => n (.inl i))) (fun h => gs v u e h (fun i => n (.inr i)))

theorem sepPin {E A : Type} {G : SimpleGraph (E⊕A)} {B : Finset (E⊕A)}
    (i : E) (h : Sum.inl i∈B) : Sep G B {i} :=
  ⟨(· = Sum.inl i),fun j => by simp,fun _ _ _ a _ => .inl (a.symm ▸ h)⟩

noncomputable def pinsBelow {E A : Type} [Fintype E] {m : ℕ} {p : Node m→Node m}
    {bag : Node m→Finset (E⊕A)} (o : Owners p bag) (j : Node m) : Finset E := by
  classical exact univ.filter fun i => Anc p j (o.top (Sum.inl i))

theorem pinsMem {E A : Type} [Fintype E] {m : ℕ} {p : Node m→Node m}
    {bag : Node m→Finset (E⊕A)} {o : Owners p bag} {j : Node m} {i : E} :
    i∈pinsBelow o j ↔ Anc p j (o.top (Sum.inl i)) := by classical simp [pinsBelow]

theorem childSep {E A : Type} [Fintype E] {m : ℕ} {p : Node m→Node m}
    {bag : Node m→Finset (E⊕A)} (decr : ∀ j,j≠0→p j<j) (o : Owners p bag) (G : SimpleGraph (E⊕A))
    (seen : ∀ v u,G.Adj v u → ∃ j,v∈bag j ∧ u∈bag j)
    {j k : Node m} (c : childOf p j k) : Sep G (bag j) (pinsBelow o k) := by
  refine ⟨fun v => Anc p k (o.top v),fun _ => pinsMem.symm,?_⟩
  intro v u ed inK outK
  obtain ⟨r,vr,ur⟩ := seen v u ed
  have ar := ancTrans inK (ownerAnc decr o v r vr)
  have uk := followBag o ar outK ur
  have uh := ownerUp o uk (fun eq => outK (eq ▸ Anc.here))
  exact .inr (c.2 ▸ uh)

theorem balanceUnion {E A : Type} [DecidableEq E] {G : SimpleGraph (E⊕A)} {B : Finset (E⊕A)}
    {N : ℕ} (pN : 0<N) (Q : Finset (Finset E))
    (small : ∀ T∈Q,4*T.card≤N ∧ Sep G B T) :
    (4*(Q.biUnion id).card<N ∧ Sep G B (Q.biUnion id)) ∨
      ∃ S : Finset E,N≤4*S.card ∧ 2*S.card≤N ∧ Sep G B S := by
  induction Q using Finset.induction_on with
  | empty => exact .inl ⟨by simpa,⟨fun _ => False,fun _ => by simp,fun _ _ _ h _ => h.elim⟩⟩
  | @insert T Q _ ih =>
    have t := small T (mem_insert_self T Q)
    rcases ih (fun U u => small U (mem_insert_of_mem u)) with ⟨a,b⟩|hi
    · rw [biUnion_insert]
      by_cases le : 4*(T∪Q.biUnion id).card<N
      · exact .inl ⟨le,sepUnion t.2 b⟩
      · have h := card_union_le T (Q.biUnion id)
        exact .inr ⟨T∪Q.biUnion id,by omega,by omega,sepUnion t.2 b⟩
    · exact .inr hi

set_option maxHeartbeats 600000 in
theorem balancedCut {E A : Type} [Fintype E] {m : ℕ} {p : Node m→Node m} {bag : Node m→Finset (E⊕A)}
    (big : 4≤Fintype.card E) (decr : ∀ j,j≠0→p j<j) (o : Owners p bag) (G : SimpleGraph (E⊕A))
    (seen : ∀ v u,G.Adj v u → ∃ j,v∈bag j ∧ u∈bag j) :
    ∃ (j : Node m) (S : Finset E),Fintype.card E≤4*S.card ∧ 2*S.card≤Fintype.card E ∧ Sep G (bag j) S := by
  classical
  let N := Fintype.card E
  let high (j : Node m) := N≤4*(pinsBelow o j).card
  have find : ∀ r : ℕ,∀ j : Node m,m-j.val=r → high j →
      ∃ k,high k ∧ ∀ l,childOf p k l → ¬high l := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro j eq hj
      by_cases e : ∃ k,childOf p j k ∧ high k
      · obtain ⟨k,kp,hk⟩ := e
        have lt : j.val<k.val := kp.2 ▸ decr k kp.1
        have kb := k.isLt
        exact ih (m-k.val) (by omega) k rfl hk
      · exact ⟨j,hj,fun k kc kh => e ⟨k,kc,kh⟩⟩
  have all : pinsBelow o 0=univ := by ext i; simp only [mem_univ,pinsMem,iff_true]; exact rootAnc decr _
  obtain ⟨j,hj,kid⟩ := find _ 0 rfl (by dsimp [high,N]; rw [all,card_univ]; omega)
  let S := (univ : Finset E).filter (fun i => o.top (Sum.inl i)=j)
  let K := (univ : Finset (Node m)).filter (childOf p j)
  let Q := S.image (fun i => ({i} : Finset E)) ∪ K.image (pinsBelow o)
  have union : Q.biUnion id=pinsBelow o j := by
    ext i
    rw [mem_biUnion,pinsMem]
    constructor
    · rintro ⟨T,t,hi⟩
      rcases mem_union.mp t with l|r
      · obtain ⟨u,um,rfl⟩ := mem_image.mp l
        have e : i=u := mem_singleton.mp hi
        subst u
        exact ((mem_filter.mp um).2).symm ▸ Anc.here
      · obtain ⟨k,km,rfl⟩ := mem_image.mp r
        have kk := (mem_filter.mp km).2
        exact ancTrans (Anc.down kk.1 (kk.2.symm ▸ Anc.here)) (pinsMem.mp hi)
    · intro a
      rcases ancChild a with e|⟨k,kc,ka⟩
      · exact ⟨{i},mem_union_left _
          (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,e⟩)),mem_singleton_self _⟩
      · exact ⟨pinsBelow o k,mem_union_right _
          (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,kc⟩)),pinsMem.mpr ka⟩
  have small : ∀ T∈Q,4*T.card≤N ∧ Sep G (bag j) T := by
    intro T ht
    rcases mem_union.mp ht with l|r
    · obtain ⟨i,im,rfl⟩ := mem_image.mp l
      exact ⟨by simpa using big,sepPin i ((mem_filter.mp im).2 ▸ (o.has (Sum.inl i)).1)⟩
    · obtain ⟨k,km,rfl⟩ := mem_image.mp r
      have kc := (mem_filter.mp km).2
      have ksmall := kid k kc
      exact ⟨by dsimp [high] at ksmall; omega,childSep decr o G seen kc⟩
  rcases balanceUnion (N := N) (by dsimp [N]; omega) Q small with ⟨bad,_⟩|⟨U,hu,hv,hs⟩
  · rw [union] at bad
    exact (Nat.not_lt_of_ge hj bad).elim
  · exact ⟨j,U,hu,hv,hs⟩

abbrev Colour := ZMod 3

def legal {V : Type} (G : SimpleGraph V) (f : V→Colour) :=
  ∀ v u,G.Adj v u → f v≠f u

noncomputable def completions {E A : Type} [Fintype A] (G : SimpleGraph (E⊕A))
    (x : E→Colour) : Finset (A→Colour) := by
  classical exact univ.filter (fun y => legal G (Sum.elim x y))

noncomputable def splice {E : Type} (p : E→Prop) (x y : E→Colour) : E→Colour := by
  classical exact fun e => if p e then x e else y e

noncomputable def paint {V : Type} (B : Finset V) (p : V→Prop) (b : B→Colour)
    (l : {v // p v ∧ v∉B}→Colour) (r : {v // ¬p v ∧ v∉B}→Colour) : V→Colour := by
  classical
  intro v
  exact if h : v∈B then b ⟨v,h⟩ else if hp : p v then l ⟨v,hp,h⟩ else r ⟨v,hp,h⟩

def panel {V : Type} (G : SimpleGraph V) (side : V→Prop) (f : V→Colour) :=
  ∀ v u,side v → side u → G.Adj v u → f v≠f u

set_option maxHeartbeats 1500000 in
theorem factorCounts {E A α : Type} [Fintype E] [Fintype A]
    (G : SimpleGraph (E⊕A)) (B : Finset (E⊕A)) (p : E⊕A→Prop)
    (cut : ∀ v u,G.Adj v u → p v → ¬p u → v∈B ∨ u∈B) (word : α→E→Colour) :
    ∃ L R : α→Fin (3^B.card)→ℕ,∀ x y,
      (completions G (splice (fun e => p (Sum.inl e)) (word x) (word y))).card =
        productCount (3^B.card) L R x y := by
  classical
  let V := E⊕A
  let LB := {v : V // p v ∧ v∉B}
  let RB := {v : V // ¬p v ∧ v∉B}
  let Tin := B→Colour
  have hitL (b : Tin) (l : LB→Colour) (r r' : RB→Colour) (v : V)
      (ok : v∈B ∨ p v) : paint B p b l r v = paint B p b l r' v := by
    rcases ok with h|h
    · simp [paint,h]
    · simp [paint,h]
  have hitR (b : Tin) (l l' : LB→Colour) (r : RB→Colour) (v : V)
      (ok : v∈B ∨ ¬p v) : paint B p b l r v = paint B p b l' r v := by
    rcases ok with h|h
    · simp [paint,h]
    · simp [paint,h]
  let X (x : α) (b : Tin) : Finset (LB→Colour) :=
    univ.filter fun l =>
      let f := paint B p b l (fun _ => 0)
      panel G (fun v => v∈B ∨ p v) f ∧ ∀ e,p (Sum.inl e) → f (Sum.inl e)=word x e
  let Y (y : α) (b : Tin) : Finset (RB→Colour) :=
    univ.filter fun r =>
      let f := paint B p b (fun _ => 0) r
      panel G (fun v => v∈B ∨ ¬p v) f ∧ ∀ e,¬p (Sum.inl e) → f (Sum.inl e)=word y e
  let eB : Tin ≃ Fin (3^B.card) :=
    Fintype.equivFinOfCardEq (by simp [Tin,ZMod.card])
  refine ⟨fun x j => (X x (eB.symm j)).card,fun y j => (Y y (eB.symm j)).card,?_⟩
  intro x y
  let W := splice (fun e => p (Sum.inl e)) (word x) (word y)
  let S := Σ b : Tin, ↥(X x b) × ↥(Y y b)
  let F := completions G W
  let f (s : S) := paint B p s.1 s.2.1.val s.2.2.val
  have pin (s : S) (e : E) : f s (Sum.inl e)=W e := by
    by_cases hh : p (Sum.inl e)
    · rw [show W e=word x e by simp [W,splice,hh]]
      exact (hitL s.1 s.2.1.val s.2.2.val (fun _ => 0) _ (.inr hh)).trans
        ((mem_filter.mp s.2.1.property).2.2 e hh)
    · rw [show W e=word y e by simp [W,splice,hh]]
      exact (hitR s.1 s.2.1.val (fun _ => 0) s.2.2.val _ (.inr hh)).trans
        ((mem_filter.mp s.2.2.property).2.2 e hh)
  have ok (s : S) : legal G (f s) := by
    intro v u ed
    have either : ((v∈B ∨ p v) ∧ (u∈B ∨ p u)) ∨ ((v∈B ∨ ¬p v) ∧ (u∈B ∨ ¬p u)) := by
      by_cases vv : p v <;> by_cases uu : p u
      · exact .inl ⟨.inr vv,.inr uu⟩
      · rcases cut v u ed vv uu with a|a
        · exact .inr ⟨.inl a,.inr uu⟩
        · exact .inl ⟨.inr vv,.inl a⟩
      · rcases cut u v ed.symm uu vv with a|a
        · exact .inr ⟨.inr vv,.inl a⟩
        · exact .inl ⟨.inl a,.inr uu⟩
      · exact .inr ⟨.inr vv,.inr uu⟩
    rcases either with ⟨a,b⟩|⟨a,b⟩
    · change paint B p s.1 s.2.1.val s.2.2.val v ≠ paint B p s.1 s.2.1.val s.2.2.val u
      rw [hitL _ _ _ (fun _ => 0) _ a,hitL _ _ _ (fun _ => 0) _ b]
      exact (mem_filter.mp s.2.1.property).2.1 v u a b ed
    · change paint B p s.1 s.2.1.val s.2.2.val v ≠ paint B p s.1 s.2.1.val s.2.2.val u
      rw [hitR _ _ (fun _ => 0) _ _ a,hitR _ _ (fun _ => 0) _ _ b]
      exact (mem_filter.mp s.2.2.property).2.1 v u a b ed
  let g (s : S) : ↥F :=
    ⟨fun i => f s (Sum.inr i),mem_filter.mpr ⟨mem_univ _,by
      have eq : Sum.elim W (fun i => f s (Sum.inr i))=f s := by
        funext v
        cases v with
        | inl e => exact (pin s e).symm
        | inr i => rfl
      rw [eq]
      exact ok s⟩⟩
  have inj : Function.Injective g := by
    rintro ⟨b,l,r⟩ ⟨b',l',r'⟩ same
    have e : ∀ v,paint B p b l.val r.val v=paint B p b' l'.val r'.val v := by
      intro v
      cases v with
      | inl i => exact (pin ⟨b,l,r⟩ i).trans (pin ⟨b',l',r'⟩ i).symm
      | inr i => exact congrFun (congrArg Subtype.val same) i
    have eb : b=b' := funext fun v => by simpa [paint,v.property] using e v.val
    subst b'
    have el : l=l' := Subtype.ext (funext fun v => by simpa [paint,v.property.1,v.property.2] using e v.val)
    have er : r=r' := Subtype.ext (funext fun v => by simpa [paint,v.property.1,v.property.2] using e v.val)
    subst l'
    subst r'
    rfl
  have sur : Function.Surjective g := by
    intro z
    let t := Sum.elim W z.val
    have hz : legal G t := (mem_filter.mp z.property).2
    let b (v : B) := t v.val
    let l (v : LB) := t v.val
    let r (v : RB) := t v.val
    have eq (v : V) : paint B p b l r v=t v := by
      by_cases he : v∈B <;> by_cases p' : p v <;> simp [paint,b,l,r,he,p']
    have L (v : V) (ok : v∈B ∨ p v) : paint B p b l (fun _ => 0) v=t v :=
      (hitL b l r (fun _ => 0) v ok).symm.trans (eq v)
    have R (v : V) (ok : v∈B ∨ ¬p v) : paint B p b (fun _ => 0) r v=t v :=
      (hitR b l (fun _ => 0) r v ok).symm.trans (eq v)
    have lx : l∈X x b := mem_filter.mpr ⟨mem_univ _,⟨by
      intro v u vL uL ed
      rw [L v vL,L u uL]
      exact hz v u ed,fun e hp => (L _ (.inr hp)).trans (by simp [t,W,splice,hp])⟩⟩
    have ry : r∈Y y b := mem_filter.mpr ⟨mem_univ _,⟨by
      intro v u vR uR ed
      rw [R v vR,R u uR]
      exact hz v u ed,fun e hp => (R _ (.inr hp)).trans (by simp [t,W,splice,hp])⟩⟩
    exact ⟨⟨b,⟨l,lx⟩,⟨r,ry⟩⟩,Subtype.ext (funext fun i => eq (Sum.inr i))⟩
  have card := Fintype.card_congr (Equiv.ofBijective g ⟨inj,sur⟩)
  simp only [S,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe] at card
  change F.card=_
  rw [←card]
  exact (eB.symm.sum_comp (fun b => (X x b).card*(Y y b).card)).symm

def residue {h n : ℕ} (f : Face h n) : Fin 3 × Fin 3 :=
  (⟨f.1.val % 3,by omega⟩,⟨f.2.val % 3,by omega⟩)

theorem selectFaces {h n : ℕ} (np : 0<n) (fit : n≤h) (c : Edges h n→Bool)
    (bal : ∀ b : Bool, 4*(sideColor c b).card≥Fintype.card (Edges h n)) :
    ∃ (F : Finset (Face h n)) (r : Fin 3 × Fin 3),
      n≤72*F.card ∧ ∀ f∈F,¬monoFace c f ∧ residue f=r := by
  classical
  let S := mixedFaces c
  let Q (k : Fin 3 × Fin 3) := S.filter (fun f => residue f=k)
  let M := (univ : Finset (Fin 3 × Fin 3)).sup (fun k => (Q k).card)
  have le (k : Fin 3 × Fin 3) : (Q k).card≤M :=
    le_sup (f := fun k => (Q k).card) (mem_univ k)
  obtain ⟨k,_,eq⟩ := Finset.sup_mem_of_nonempty (f := fun k => (Q k).card) univ_nonempty
  have cv : (univ : Finset (Fin 3 × Fin 3)).biUnion Q=S := by
    ext f
    simp only [mem_biUnion,mem_univ,true_and,Q,mem_filter]
    exact ⟨fun ⟨k,a,_⟩ => a,fun a => ⟨residue f,a,rfl⟩⟩
  have size : S.card≤9*M := by
    rw [←cv]
    calc
      _ ≤ ∑ j : Fin 3 × Fin 3,(Q j).card := card_biUnion_le
      _ ≤ ∑ _ : Fin 3 × Fin 3,M := sum_le_sum (fun j _ => le j)
      _ = 9*M := by simp
  have low : n≤8*S.card := gridMixed np fit c bal
  refine ⟨Q k,k,by change (Q k).card=M at eq; omega,?_⟩
  intro f hf
  obtain ⟨s,r⟩ := mem_filter.mp hf
  exact ⟨(mem_filter.mp s).2,r⟩

def rowSide {h n : ℕ} (s : Face h n) (a : Bool) : Edges h n := if a then north s else south s
def colSide {h n : ℕ} (s : Face h n) (b : Bool) : Edges h n := if b then east s else west s

theorem mixedCorner {h n : ℕ} (c : Edges h n→Bool) (s : Face h n) (mix : ¬monoFace c s) :
    ∃ a b : Bool,c (rowSide s a)≠c (colSide s b) := by
  classical
  by_contra no
  push Not at no
  apply mix
  have w : c (south s)=c (west s) := no false false
  have e : c (south s)=c (east s) := no false true
  have n' : c (north s)=c (west s) := no true false
  intro i hi
  simp only [sides,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · rfl
  · exact n'.trans w.symm
  · exact w.symm
  · exact e.symm

def loc {h n : ℕ} (s : Face h n) (a b : Bool) : Corner h n :=
  (if a then s.1.succ else s.1.castSucc,if b then s.2.succ else s.2.castSucc)

def inside {h n : ℕ} (s : Face h n) (v : Corner h n) :=
  s.1.val≤v.1.val ∧ v.1.val≤s.1.val+1 ∧ s.2.val≤v.2.val ∧ v.2.val≤s.2.val+1

def near {h n : ℕ} (u v : Corner h n) :=
  u.1.val≤v.1.val+1 ∧ v.1.val≤u.1.val+1 ∧ u.2.val≤v.2.val+1 ∧ v.2.val≤u.2.val+1

theorem locInside {h n : ℕ} (s : Face h n) (a b : Bool) : inside s (loc s a b) := by
  cases a <;> cases b <;> simp [inside,loc]

theorem locEq {h n : ℕ} {s : Face h n} {a b d e : Bool} (h : loc s a b=loc s d e) :
    a=d ∧ b=e := by
  have h₁ := congrArg (fun v : Corner _ _ => v.1.val) h
  have h₂ := congrArg (fun v : Corner _ _ => v.2.val) h
  constructor
  · cases a <;> cases d <;> simp [loc] at h₁ ⊢
  · cases b <;> cases e <;> simp [loc] at h₂ ⊢

theorem nearRefl {h n : ℕ} (v : Corner h n) : near v v := by
  simp [near]

theorem faceNear {h n : ℕ} {s t : Face h n} {u v : Corner h n}
    (eq : residue s=residue t) (uI : inside s u) (vI : inside t v) (atMost : near u v) : s=t := by
  have a := congrArg (fun r : Fin 3 × Fin 3 => r.1.val) eq
  have b := congrArg (fun r : Fin 3 × Fin 3 => r.2.val) eq
  change s.1.val % 3=t.1.val % 3 at a
  change s.2.val % 3=t.2.val % 3 at b
  rcases uI with ⟨u₁,u₂,u₃,u₄⟩
  rcases vI with ⟨v₁,v₂,v₃,v₄⟩
  rcases atMost with ⟨x₁,x₂,x₃,x₄⟩
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def lo {h n : ℕ} : Edges h n→Corner h n
  | .inl (i,j) => (i,j.castSucc)
  | .inr (i,j) => (i.castSucc,j)

def hi {h n : ℕ} : Edges h n→Corner h n
  | .inl (i,j) => (i,j.succ)
  | .inr (i,j) => (i.succ,j)

theorem rowLo {h n : ℕ} (s : Face h n) (a : Bool) : lo (rowSide s a)=loc s a false := by cases a <;> rfl
theorem rowHi {h n : ℕ} (s : Face h n) (a : Bool) : hi (rowSide s a)=loc s a true := by cases a <;> rfl
theorem colLo {h n : ℕ} (s : Face h n) (b : Bool) : lo (colSide s b)=loc s false b := by cases b <;> rfl
theorem colHi {h n : ℕ} (s : Face h n) (b : Bool) : hi (colSide s b)=loc s true b := by cases b <;> rfl

def evenCorner {h n : ℕ} (v : Corner h n) := (v.1.val+v.2.val)%2=0

theorem edgeNear {h n : ℕ} (e : Edges h n) : near (lo e) (hi e) := by
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> simp [near,lo,hi] <;> omega

theorem edgeDistinct {h n : ℕ} (e : Edges h n) : lo e≠hi e := by
  rintro h
  have a := congrArg (fun v : Corner _ _ => v.1.val) h
  have b := congrArg (fun v : Corner _ _ => v.2.val) h
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> dsimp [lo,hi] at a b <;> omega

theorem edgeParity {h n : ℕ} (e : Edges h n) : evenCorner (lo e) ↔ ¬evenCorner (hi e) := by
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> simp only [evenCorner,lo,hi,Fin.val_castSucc,Fin.val_succ] <;> omega

noncomputable def level {h n : ℕ} (t : Corner h n→Prop) (v : Corner h n) : ℤ := by
  classical
  exact if evenCorner v then (if t v then 2 else 0) else (if t v then -1 else 1)

theorem unitDelta {h n : ℕ} (t : Corner h n→Prop) (e : Edges h n) (no : ¬(t (lo e) ∧ t (hi e))) :
    level t (hi e)-level t (lo e)=-1 ∨ level t (hi e)-level t (lo e)=1 := by
  by_cases a : evenCorner (lo e)
  · have b := (edgeParity e).mp a
    by_cases c : t (lo e)
    · have d : ¬t (hi e) := fun h => no ⟨c,h⟩
      norm_num [level,a,b,c,d]
    · by_cases d : t (hi e) <;> norm_num [level,a,b,c,d]
  · have b : evenCorner (hi e) := Classical.not_not.mp (fun h => a ((edgeParity e).mpr h))
    by_cases c : t (lo e)
    · have d : ¬t (hi e) := fun h => no ⟨c,h⟩
      norm_num [level,a,b,c,d]
    · by_cases d : t (hi e) <;> norm_num [level,a,b,c,d]

def delta {h n : ℕ} (H : Corner h n→ℤ) (e : Edges h n) := H (hi e)-H (lo e)

noncomputable def sign (z : Colour) : ℤ := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  exact if z=0 then -1 else 1

def heights {h n : ℕ} (x : Edges h n→Colour) :=
  ∃ H : Corner h n→ℤ, ∀ e, delta H e=sign (x e)

def cycle {h n : ℕ} (s : Face h n) (z : Edges h n→ℤ) :=
  z (south s)+z (east s)=z (west s)+z (north s)

theorem deltaCycle {h n : ℕ} (H : Corner h n→ℤ) (s : Face h n) : cycle s (delta H) := by
  rcases s with ⟨i,j⟩
  simp only [cycle,delta,lo,hi,south,east,west,north]
  ring

theorem signCycle {h n : ℕ} {x : Edges h n→Colour} (good : heights x) (s : Face h n) :
    cycle s (fun e => sign (x e)) := by
  obtain ⟨H,hy⟩ := good
  have h := deltaCycle H s
  simpa only [cycle,hy] using h

theorem cycleIsolate {h n : ℕ} {s : Face h n} {z z' : Edges h n→ℤ}
    (cz : cycle s z) (cz' : cycle s z') (a b : Bool)
    (row : z (rowSide s (!a))=z' (rowSide s (!a))) (col : z (colSide s (!b))=z' (colSide s (!b))) :
    (z (rowSide s a)=z' (rowSide s a)) ↔ (z (colSide s b)=z' (colSide s b)) := by
  unfold cycle at cz cz'
  cases a <;> cases b <;> simp [rowSide,colSide] at row col ⊢ <;> omega

set_option maxHeartbeats 1500000 in
theorem matchHeights {h n k : ℕ} (c : Edges h n→Bool) (f : Fin k→Face h n)
    (inj : Function.Injective f) (res : ∀ i j,residue (f i)=residue (f j))
    (a b : Fin k→Bool) (mixed : ∀ i,c (rowSide (f i) (a i))≠c (colSide (f i) (b i))) :
    ∃ W : (Fin k→Bool)→Edges h n→Colour,
      (∀ x e,W x e=0 ∨ W x e=1) ∧
      ∀ x y, heights (splice (fun e => c e=true) (W x) (W y)) ↔ x=y := by
  classical
  let P (i : Fin k) := loc (f i) (a i) (b i)
  let T (x : Fin k→Bool) (v : Corner h n) := ∃ i,P i=v ∧ x i=true
  let H (x : Fin k→Bool) := level (T x)
  have inP (i : Fin k) : inside (f i) (P i) := locInside _ _ _
  have no (x : Fin k→Bool) (e : Edges h n) : ¬(T x (lo e) ∧ T x (hi e)) := by
    rintro ⟨⟨j,hj,bj⟩,⟨i,hi',bi⟩⟩
    have lj : inside (f j) (lo e) := hj ▸ inP j
    have li : inside (f i) (hi e) := hi' ▸ inP i
    have ji := inj (faceNear (res j i) lj li (edgeNear e))
    subst i
    exact edgeDistinct e (hj.symm.trans hi')
  let W (x : Fin k→Bool) (e : Edges h n) : Colour := if delta (H x) e= -1 then 0 else 1
  have Wsign (x : Fin k→Bool) (e : Edges h n) : sign (W x e)=delta (H x) e := by
    have u : delta (H x) e= -1 ∨ delta (H x) e=1 := unitDelta (T x) e (no x e)
    have ne : (1 : Colour)≠0 := by decide
    rcases u with h|h
    · simp [W,h,sign]
    · norm_num [W,h,sign,ne]
  refine ⟨W,fun x e => by unfold W; split <;> simp,?_⟩
  intro x y
  constructor
  · intro ht
    funext i
    by_contra diff
    have tog (z : Fin k→Bool) (v : Corner h n) (vI : inside (f i) v) :
        T z v ↔ P i=v ∧ z i=true := by
      constructor
      · rintro ⟨j,hj,hz⟩
        have jI : inside (f j) v := hj ▸ inP j
        have eq := inj (faceNear (res j i) jI vI (nearRefl v))
        subst j
        exact ⟨hj,hz⟩
      · exact fun h => ⟨i,h⟩
    have vSame (v : Corner h n) (vI : inside (f i) v) : H x v=H y v ↔ P i≠v := by
      by_cases vv : P i=v
      · subst v
        cases hx : x i <;> cases hy : y i
        · exact (diff (hx.trans hy.symm)).elim
        · by_cases ev : evenCorner (P i) <;> norm_num [H,level,tog x _ vI,tog y _ vI,hx,hy,ev]
        · by_cases ev : evenCorner (P i) <;> norm_num [H,level,tog x _ vI,tog y _ vI,hx,hy,ev]
        · exact (diff (hx.trans hy.symm)).elim
      · simp [H,level,tog x v vI,tog y v vI,vv]
    let X := delta (H x)
    let Y := delta (H y)
    let Z (e : Edges h n) := sign (splice (fun e => c e=true) (W x) (W y) e)
    have edgeCmp (e : Edges h n) (aL : inside (f i) (lo e)) (aH : inside (f i) (hi e)) :
        X e=Y e ↔ P i≠lo e ∧ P i≠hi e := by
      by_cases eL : P i=lo e
      · have eH : P i≠hi e := fun g => edgeDistinct e (eL.symm.trans g)
        have hl : H x (lo e)≠H y (lo e) := fun h => ((vSame _ aL).mp h) eL
        have hh := (vSame _ aH).mpr eH
        constructor
        · intro z
          exfalso
          change H x (hi e)-H x (lo e)=H y (hi e)-H y (lo e) at z
          exact hl (by omega)
        · exact fun h => (h.1 eL).elim
      · have hl := (vSame _ aL).mpr eL
        constructor
        · intro z
          change H x (hi e)-H x (lo e)=H y (hi e)-H y (lo e) at z
          exact ⟨eL,(vSame _ aH).mp (by omega)⟩
        · intro z
          have hh := (vSame _ aH).mpr z.2
          change H x (hi e)-H x (lo e)=H y (hi e)-H y (lo e)
          rw [hh,hl]
    have cmpZ (e : Edges h n) : Z e=X e ↔ c e=true ∨ X e=Y e := by
      by_cases hh : c e=true
      · simp [Z,splice,hh,Wsign,X]
      · have hz : Z e=Y e := by simp [Z,splice,hh,Wsign,Y]
        rw [hz]
        exact ⟨fun h => .inr h.symm,fun h => h.elim (fun h => (hh h).elim) Eq.symm⟩
    have hRow (u : Bool) : Z (rowSide (f i) u)=X (rowSide (f i) u) ↔
        c (rowSide (f i) u)=true ∨ u≠a i := by
      rw [cmpZ,edgeCmp _ (by rw [rowLo]; apply locInside) (by rw [rowHi]; apply locInside),rowLo,rowHi]
      apply or_congr_right
      change (loc (f i) (a i) (b i)≠loc (f i) u false ∧
        loc (f i) (a i) (b i)≠loc (f i) u true) ↔ u≠a i
      constructor
      · intro hc eq
        subst u
        cases hb : b i
        · exact hc.1 (by rw [hb])
        · exact hc.2 (by rw [hb])
      · intro he
        exact ⟨fun h => he (locEq h).1.symm,fun h => he (locEq h).1.symm⟩
    have hCol (u : Bool) : Z (colSide (f i) u)=X (colSide (f i) u) ↔
        c (colSide (f i) u)=true ∨ u≠b i := by
      rw [cmpZ,edgeCmp _ (by rw [colLo]; apply locInside) (by rw [colHi]; apply locInside),colLo,colHi]
      apply or_congr_right
      change (loc (f i) (a i) (b i)≠loc (f i) false u ∧
        loc (f i) (a i) (b i)≠loc (f i) true u) ↔ u≠b i
      constructor
      · intro hc eq
        subst u
        cases ha : a i
        · exact hc.1 (by rw [ha])
        · exact hc.2 (by rw [ha])
      · intro he
        exact ⟨fun h => he (locEq h).2.symm,fun h => he (locEq h).2.symm⟩
    have other (d : Bool) : (!d)≠d := by cases d <;> decide
    have hrow := (hRow (!(a i))).mpr (.inr (other _))
    have hcol := (hCol (!(b i))).mpr (.inr (other _))
    have iso := cycleIsolate (signCycle ht (f i)) (deltaCycle (H x) (f i)) (a i) (b i) hrow hcol
    rw [hRow,hCol] at iso
    simp only [ne_self_iff_false,or_false] at iso
    have m := mixed i
    cases er : c (rowSide (f i) (a i)) <;> cases ec : c (colSide (f i) (b i)) <;>
      simp [er,ec] at m iso
  · rintro rfl
    exact ⟨H x,fun e => by simp [splice,Wsign]⟩

noncomputable def ideal {h n : ℕ} (D : ℕ) (x : Edges h n→Colour) : ℕ := by
  classical exact if heights x then 2*D else D

def approx {h n a : ℕ} (G : SimpleGraph (Edges h n⊕Fin a)) (D : ℕ) :=
  ∀ x : Edges h n→Colour, (∀ e,x e=0 ∨ x e=1) →
    4*(completions G x).card≤4*(ideal D x)+D ∧ 4*(ideal D x)≤4*(completions G x).card+D

set_option maxHeartbeats 1500000 in
theorem layoutBound {h n a m w D : ℕ} (np : 0<n) (fit : n≤h) (dp : 0<D)
    (G : SimpleGraph (Edges h n⊕Fin a)) (p : Node m→Node m) (bag : Node m→Finset (Edges h n⊕Fin a))
    (down : ∀ j,j≠0→p j<j) (cap : ∀ j,(bag j).card≤w)
    (ins : ∀ v,∃! j,introAt p bag v j) (seen : ∀ v u,G.Adj v u → ∃ j,v∈bag j ∧ u∈bag j)
    (ap : approx G D) : 1+Nat.log 3 (n+1)+n/D≤10000*(w+1) := by
  classical
  have size : 4≤Fintype.card (Edges h n) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have a : 2≤(h+1)*n := by simpa using Nat.mul_le_mul (show 2≤h+1 by omega) (show 1≤n by omega)
    have b : 2≤h*(n+1) := by simpa using Nat.mul_le_mul (show 1≤h by omega) (show 2≤n+1 by omega)
    omega
  obtain ⟨j,S,l,u,cut⟩ := balancedCut size down (owners ins) G seen
  obtain ⟨p',pins,sep⟩ := cut
  let c (e : Edges h n) : Bool := decide (p' (Sum.inl e))
  have bal : ∀ b : Bool, 4*(sideColor c b).card≥Fintype.card (Edges h n) := by
    have T : sideColor c true=S := by ext i; simp [sideColor,c,pins i]
    have F : sideColor c false=univ\S := by ext i; simp [sideColor,c,pins i]
    intro b
    cases b
    · rw [F,card_sdiff_of_subset (subset_univ _),card_univ]
      omega
    · simpa only [T] using l
  obtain ⟨F,t,cf,ff⟩ := selectFaces np fit c bal
  let eF : ↥F ≃ Fin F.card := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  let f (i : Fin F.card) : Face h n := (eF.symm i).val
  have jf : Function.Injective f := fun _ _ he => eF.symm.injective (Subtype.ext he)
  have hf (i : Fin F.card) := ff (f i) (eF.symm i).property
  have hc' (i : Fin F.card) := mixedCorner c (f i) (hf i).1
  choose a' b' mc using hc'
  obtain ⟨W,bw,hw⟩ := matchHeights c f jf (fun i j => (hf i).2.trans (hf j).2.symm) a' b' mc
  have cp : (fun e => c e=true)=(fun e => p' (Sum.inl e)) := funext (fun e => propext (by simp [c]))
  simp only [cp] at hw
  obtain ⟨L,R,eq⟩ := factorCounts G (bag j) p' sep W
  have law : gapCount D (productCount (3^(bag j).card) L R) := by
    let word (x y : Fin F.card→Bool) := splice (fun e => p' (Sum.inl e)) (W x) (W y)
    have bin (x y : Fin F.card→Bool) (e : Edges h n) :
        word x y e=0 ∨ word x y e=1 := by
      by_cases he : p' (Sum.inl e)
      · simpa [word,splice,he] using bw x e
      · simpa [word,splice,he] using bw y e
    constructor
    · intro x
      have h := ap (word x x) (bin x x)
      have ht : heights (word x x) := (hw x x).mpr rfl
      simp only [ideal,ite_eq_left ht] at h
      have e : (completions G (word x x)).card=_ := eq x x
      rw [e] at h
      omega
    · intro x y ne
      have h := (ap (word x y) (bin x y)).1
      have ht : ¬heights (word x y) := fun h => ne ((hw x y).mp h)
      simp only [ideal,ite_eq_right ht] at h
      have e : (completions G (word x y)).card=_ := eq x y
      rw [e] at h
      omega
  have lo : n≤360*(F.card+1) := by omega
  have wr : (3:ℕ)^(bag j).card≤3^w := Nat.pow_le_pow_right (by decide) (cap j)
  obtain ⟨ha,hb⟩ := countBounds dp L R law
  exact dimensionEstimate dp lo wr ha hb

theorem filtersAgree {K : Type} (P Q : K→Prop) (pq : ∀ i,P i ↔ Q i)
    (f g : Fintype K) (dP : DecidablePred P) (dQ : DecidablePred Q) :
    @Finset.filter K P dP (@Finset.univ K f) = @Finset.filter K Q dQ (@Finset.univ K g) := by
  ext i
  have p := (@Finset.mem_filter K P dP (@Finset.univ K f) i).trans
    (show (i∈@Finset.univ K f ∧ P i) ↔ P i from
      ⟨And.right,fun h => ⟨@Finset.mem_univ K f i,h⟩⟩)
  have q := (@Finset.mem_filter K Q dQ (@Finset.univ K g) i).trans
    (show (i∈@Finset.univ K g ∧ Q i) ↔ Q i from
      ⟨And.right,fun h => ⟨@Finset.mem_univ K g i,h⟩⟩)
  exact p.trans ((pq i).trans q.symm)

end PEqualNP.Outside.L_pcx_691_aux

open PEqualNP.Outside.L_pcx_691_aux

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
theorem PEqualNP.Outside.L_pcx_691 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∃ C : ℕ, 0 < C ∧ ∀ h n : ℕ, 0 < n → n ≤ h →
    let E := (Fin (h+1) × Fin n) ⊕ (Fin h × Fin (n+1))
    let sign := fun z : ZMod 3 => if z = 0 then (-1 : ℤ) else 1
    let heights := fun x : E → ZMod 3 =>
      ∃ H : Fin (h+1) → Fin (n+1) → ℤ,
        (∀ i j, H i j.succ - H i j.castSucc = sign (x (Sum.inl (i,j)))) ∧
        (∀ i j, H i.succ j - H i.castSucc j = sign (x (Sum.inr (i,j))))
    ∀ (a m w D : ℕ) (G : SimpleGraph (E ⊕ Fin a))
        (parent : Fin (m+1) → Fin (m+1)) (bag : Fin (m+1) → Finset (E ⊕ Fin a)),
      (∀ j, j ≠ 0 → parent j < j) → (∀ j, (bag j).card ≤ w) →
      (∀ v, ∃! j, v ∈ bag j ∧ (j = 0 ∨ v ∉ bag (parent j))) →
      (∀ v u, G.Adj v u → ∃ j, v ∈ bag j ∧ u ∈ bag j) → 0 < D →
      let count := fun x : E → ZMod 3 => (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
          ∀ v u, G.Adj v u → Sum.elim x y v ≠ Sum.elim x y u)).card
      (∀ x, (∀ i, x i = 0 ∨ x i = 1) →
        let d := if heights x then 2*D else D
        4 * count x ≤ 4*d+D ∧ 4*d ≤ 4 * count x + D) →
      1+Nat.log 3 (n+1)+n/D ≤ C*(w+1) := by
  classical
  refine ⟨10000,by decide,?_⟩
  intro h n np fit E sg ht a m w D G parent bag dec cap ow seen dp count ap
  have hs (x : E→Colour) : ht x ↔ heights x := by
    constructor
    · rintro ⟨H,hr,hc⟩
      refine ⟨fun v => H v.1 v.2,?_⟩
      rintro (⟨i,j⟩|⟨i,j⟩)
      · exact hr i j
      · exact hc i j
    · rintro ⟨H,Hh⟩
      exact ⟨fun i j => H (i,j),fun i j => Hh (Sum.inl (i,j)),fun i j => Hh (Sum.inr (i,j))⟩
  have ce (x : E→Colour) : count x=(completions G x).card := by
    dsimp only [count,completions]
    apply congrArg Finset.card
    apply filtersAgree
    intro y
    rfl
  apply layoutBound np fit dp G parent bag dec cap ow seen
  intro x bin
  have e := ap x bin
  change 4*count x≤4*(if ht x then 2*D else D)+D ∧ 4*(if ht x then 2*D else D)≤4*count x+D at e
  rw [ce x] at e
  by_cases hh : heights x
  · have hh' := (hs x).mpr hh
    simpa only [ideal,ite_eq_left hh,ite_eq_left hh'] using e
  · have hh' : ¬ht x := fun he => hh ((hs x).mp he)
    simpa only [ideal,ite_eq_right hh,ite_eq_right hh'] using e
