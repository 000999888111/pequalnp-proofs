import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60356

abbrev F := ZMod 2
abbrev W := F × F × F × F
abbrev Vec (n : ℕ) := Fin n → F
abbrev Tri (n : ℕ) := Vec n × Vec n × Vec n
abbrev Space (n : ℕ) := W × Tri n

def tag (h : Nat) : W := (if h.testBit 0 then 1 else 0, if h.testBit 1 then 1 else 0,
  if h.testBit 2 then 1 else 0, if h.testBit 3 then 1 else 0)
def quad (x : W) : F := (1+x.1)*(1+x.2.1)+x.2.2.1*x.2.2.2
def scales (a : W) : F →ₗ[F] W := LinearMap.smulRight LinearMap.id a
def cols (a b c d : W) : W →ₗ[F] W := (scales a).coprod ((scales b).coprod ((scales c).coprod (scales d)))
lemma cols_app (a b c d x : W) : cols a b c d x = x.1 • a + (x.2.1 • b + (x.2.2.1 • c + x.2.2.2 • d)) := rfl

def standard : W →ₗ[F] W := cols (1,1,0,1) (1,1,1,0) (0,1,0,0) (1,0,0,0)
abbrev Good (x : W) := quad (standard x) = 0
def acode : Fin 10 → Nat := ![17,18,20,24,3,5,9,6,10,12]
def anchor (i : Fin 10) := tag (acode i)
lemma decomp : ∀ x : W, x = x.1 • tag 17 + (x.2.1 • tag 18 + (x.2.2.1 • tag 20 + x.2.2.2 • tag 24)) := by decide +kernel
lemma anchor_good : ∀ i, Good (anchor i) := by decide +kernel
lemma expandCols (l : W →ₗ[F] W) (x : W) : l x = cols (l (tag 17)) (l (tag 18)) (l (tag 20)) (l (tag 24)) x := by
  calc l x = l (x.1 • tag 17 + (x.2.1 • tag 18 + (x.2.2.1 • tag 20 + x.2.2.2 • tag 24))) := congrArg l (decomp x)
       _ = _ := by simp only [map_add,map_smul,cols_app]

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 0 in
lemma basisAudit : ∀ a : W, quad a=0 → ∀ b : W, quad b=0 → quad (a+b)=0 →
    ∀ c : W, quad c=0 → quad (a+c)=0 → quad (b+c)=0 →
    ∀ d : W, quad d=0 → quad (a+d)=0 → quad (b+d)=0 → quad (c+d)=0 →
    ∀ x : W, (quad (cols a b c d x)=0 ↔ Good x) ∧ (cols a b c d x=0 → x=0) := by decide +kernel

lemma atlas (l : W →ₗ[F] W) (h : ∀ i, quad (l (anchor i))=0) :
    Function.Bijective l ∧ ∀ x, quad (l x)=0 ↔ Good x := by
  let a := l (tag 17); let b := l (tag 18); let c := l (tag 20); let d := l (tag 24)
  have t (i : Fin 10) (u v : W) (e : u+v=anchor i) : quad (l u + l v)=0 := by rw [← map_add,e]; exact h i
  have p := basisAudit a (h 0) b (h 1) (t 4 _ _ (by decide +kernel)) c (h 2)
    (t 5 _ _ (by decide +kernel)) (t 7 _ _ (by decide +kernel)) d (h 3)
    (t 6 _ _ (by decide +kernel)) (t 8 _ _ (by decide +kernel)) (t 9 _ _ (by decide +kernel))
  have inj := (injective_iff_map_eq_zero l).mpr (fun x hx => (p x).2 ((expandCols l x).symm.trans hx))
  exact ⟨⟨inj,Finite.surjective_of_injective inj⟩,fun x => (expandCols l x) ▸ (p x).1⟩

abbrev Shape := W × F × F × F
def shape : Fin 14 → Shape := ![(tag 5,1,0,0),(tag 6,1,0,0),(tag 9,1,0,0),(tag 17,1,0,0),
  (tag 3,0,1,0),(tag 6,0,1,0),(tag 9,0,1,0),(tag 17,0,1,0),
  (tag 3,0,0,1),(tag 5,0,0,1),(tag 6,0,0,1),(tag 9,0,0,1), (tag 20,1,0,1),(tag 18,0,1,1)]
def applyShape (s : Shape) (a b c : W) := s.1 + (s.2.1 • a + (s.2.2.1 • b + s.2.2.2 • c))
lemma axisA : ∀ a : W, (∀ j, (shape j).2.2.1=0 → (shape j).2.2.2=0 → Good ((shape j).1+(shape j).2.1 • a)) → ∃ r : F, a=r • tag 3 := by decide +kernel
lemma axisB : ∀ b : W, (∀ j, (shape j).2.1=0 → (shape j).2.2.2=0 → Good ((shape j).1+(shape j).2.2.1 • b)) → ∃ r : F, b=r • tag 5 := by decide +kernel
lemma axisC : ∀ c : W, (∀ j, (shape j).2.1=0 → (shape j).2.2.1=0 → Good ((shape j).1+(shape j).2.2.2 • c)) → ∃ r : F, c=r • tag 15 := by decide +kernel
lemma links : ∀ a b c : F, (∀ j, Good (applyShape (shape j) (a • tag 3) (b • tag 5) (c • tag 15))) ↔ a=b ∧ b=c := by decide +kernel
lemma localAudit (a b c : W) : (∀ j, Good (applyShape (shape j) a b c)) ↔
    ∃ r : F, a=r • tag 3 ∧ b=r • tag 5 ∧ c=r • tag 15 := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := axisA a (fun j h1 h2 => by simpa only [applyShape,h1,h2,zero_smul,zero_add,add_zero] using h j)
    obtain ⟨y,rfl⟩ := axisB b (fun j h1 h2 => by simpa only [applyShape,h1,h2,zero_smul,zero_add,add_zero] using h j)
    obtain ⟨z,rfl⟩ := axisC c (fun j h1 h2 => by simpa only [applyShape,h1,h2,zero_smul,zero_add,add_zero] using h j)
    obtain ⟨rfl,rfl⟩ := (links x y z).mp h
    exact ⟨_,rfl,rfl,rfl⟩
  · rintro ⟨r,rfl,rfl,rfl⟩; exact (links r r r).mpr ⟨rfl,rfl⟩
lemma productAudit : ∀ a b c : F, Good (tag 30 + (a • tag 3 + (b • tag 5 + c • tag 15))) ↔ c=1+a*b := by decide +kernel

def pinTag (b : Bool) := tag (if b then 23 else 17)
lemma pinAudit : ∀ b : Bool, ∀ c : F, Good (pinTag b + c • tag 15) ↔ c=(if b then 1 else 0) := by decide +kernel

end PEqualNP.Outside.L_meta_60356

namespace PEqualNP.Outside.L_meta_60356

variable {n : ℕ}
abbrev Idx (n : ℕ) := Fin 10 ⊕ (Fin n × Fin 14)
def blank (w : W) : Shape := (w,0,0,0)
def bare (w : W) : Space n := (w,0,0,0)
def atRow (x : Space n) (i : Fin n) : Shape := (x.1,x.2.1 i,x.2.2.1 i,x.2.2.2 i)
def place (i : Fin n) (s : Shape) : Space n := (s.1, Pi.single i s.2.1, Pi.single i s.2.2.1, Pi.single i s.2.2.2)
def mark (b : Bool) : Shape := (pinTag b,0,0,1)
def basePt : Idx n → Space n := Sum.elim (fun a => bare (anchor a)) (fun ij => place ij.1 (shape ij.2))
def pinPt (p : Fin n × Bool) : Space n := place p.1 (mark p.2)
def reqPt (e : Tri n) : Space n := (tag 30,e)

lemma read_self (s : Shape) (i : Fin n) : atRow (place i s) i=s := by simp [atRow,place]
lemma read_other (s : Shape) {i j : Fin n} (h : i ≠ j) : atRow (place j s) i=blank s.1 := by
  simp [atRow,place,blank,Pi.single_eq_of_ne h]
lemma place_eq {s t : Shape} {i j : Fin n} (hs : s ≠ blank s.1) (eq : place i s=place j t) : i=j ∧ s=t := by
  have p := congrArg (fun x => atRow x i) eq
  rw [read_self] at p
  by_cases same : i=j
  · subst j; exact ⟨rfl,p.trans (read_self _ _)⟩
  · rw [read_other _ same] at p
    have fst : s.1=t.1 := congrArg (fun z : Space n => z.1) eq
    exact (hs (p.trans (congrArg blank fst.symm))).elim
lemma place_ne_bare {s : Shape} (hs : s ≠ blank s.1) (i : Fin n) (v : W) : place i s ≠ bare v := by
  intro eq; have e := congrArg (fun x => atRow x i) eq
  rw [read_self] at e
  exact hs (e.trans (congrArg blank (congrArg Prod.fst eq).symm))

lemma distinctShape : Function.Injective shape := by decide +kernel
lemma distinctMark : Function.Injective mark := by decide +kernel
lemma distinctAnchor : Function.Injective anchor := by decide +kernel
lemma shapeLive : ∀ i, shape i ≠ blank (shape i).1 := by decide +kernel
lemma markLive : ∀ b, mark b ≠ blank (mark b).1 := by decide +kernel
lemma marksApart : ∀ b i, mark b ≠ shape i := by decide +kernel
lemma labels1 : ∀ i, (anchor i ≠ 0 ∧ tag 30 ≠ anchor i) := by decide +kernel
lemma labels2 : ∀ i, ((shape i).1 ≠ 0 ∧ tag 30 ≠ (shape i).1) := by decide +kernel
lemma labels3 : ∀ b, ((mark b).1 ≠ 0 ∧ tag 30 ≠ (mark b).1) := by decide +kernel
lemma nonzeroRequest : tag 30 ≠ 0 := by decide +kernel

lemma base_inj : Function.Injective (basePt (n:=n)) := by
  intro x y eq
  rcases x with a|⟨i,s⟩ <;> rcases y with b|⟨j,t⟩
  · exact congrArg Sum.inl (distinctAnchor (congrArg Prod.fst eq))
  · exact (place_ne_bare (shapeLive t) j _ eq.symm).elim
  · exact (place_ne_bare (shapeLive s) i _ eq).elim
  · obtain ⟨rfl, e⟩ := place_eq (shapeLive s) eq
    exact congrArg (fun s => Sum.inr (i,s)) (distinctShape e)
lemma pin_inj : Function.Injective (pinPt (n:=n)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  obtain ⟨rfl,e⟩ := place_eq (markLive b) eq
  exact Prod.ext rfl (distinctMark e)
lemma req_inj : Function.Injective (reqPt (n:=n)) := fun _ _ h => congrArg Prod.snd h
lemma base_nz : ∀ i : Idx n, basePt i ≠ 0
  | .inl a => fun eq => (labels1 a).1 (congrArg Prod.fst eq)
  | .inr (_,j) => fun eq => (labels2 j).1 (congrArg Prod.fst eq)
lemma pin_nz (p : Fin n × Bool) : pinPt p ≠ 0 := fun eq => (labels3 p.2).1 (congrArg Prod.fst eq)
lemma req_nz (e : Tri n) : reqPt e ≠ 0 := fun eq => nonzeroRequest (congrArg Prod.fst eq)
lemma req_sep (e : Tri n) : ∀ a : Idx n, reqPt e ≠ basePt a
  | .inl a => fun eq => (labels1 a).2 (congrArg Prod.fst eq)
  | .inr (_,j) => fun eq => (labels2 j).2 (congrArg Prod.fst eq)
lemma req_pin (e : Tri n) (p : Fin n × Bool) : reqPt e ≠ pinPt p := fun eq => (labels3 p.2).2 (congrArg Prod.fst eq)
lemma pin_sep (p : Fin n × Bool) : ∀ a : Idx n, pinPt p ≠ basePt a
  | .inl a => place_ne_bare (markLive _) _ _
  | .inr (_,j) => fun eq => marksApart p.2 j (place_eq (markLive _) eq).2

end PEqualNP.Outside.L_meta_60356

namespace PEqualNP.Outside.L_meta_60356
variable {n : ℕ}

def dot (x v : Vec n) : F := ∑ i, v i * x i
def evalX (x : Vec n) : Vec n →ₗ[F] F := Fintype.linearCombination F x
lemma evalX_app (x v : Vec n) : evalX x v=dot x v := rfl
lemma evalX_single (i : Fin n) (c : F) (x : Vec n) : evalX x (Pi.single i c)=c*x i := by
  simp [evalX,Fintype.linearCombination_apply_single]

def checkRows (P : Space n → Prop) (C : Finset (Tri n)) (T : Finset (Fin n × Bool)) :=
  (∀ a, P (basePt a)) ∧ (∀ e∈C, P (reqPt e)) ∧ (∀ p∈T,P (pinPt p))
def solves (x : Vec n) (C : Finset (Tri n)) (T : Finset (Fin n × Bool)) :=
  (∀ e∈C, dot x e.2.2=1+dot x e.1*dot x e.2.1) ∧ (∀ p∈T, x p.1=(if p.2 then 1 else 0))

def assign (x : Vec n) : Space n →ₗ[F] W := (LinearMap.id : W →ₗ[F] W).coprod
  (((evalX x).smulRight (tag 3)).coprod (((evalX x).smulRight (tag 5)).coprod ((evalX x).smulRight (tag 15))))
lemma assign_app (x : Vec n) (a : W) (u v w : Vec n) : assign x (a,u,v,w)=
    a + (dot x u • tag 3 + (dot x v • tag 5 + dot x w • tag 15)) := rfl
lemma assign_place (x : Vec n) (i : Fin n) (s : Shape) : assign x (place i s) = applyShape s (x i • tag 3) (x i • tag 5) (x i • tag 15) := by
  simp only [place,assign_app,← evalX_app,evalX_single,applyShape,smul_smul]

lemma forwardModel (C : Finset (Tri n)) (T : Finset (Fin n × Bool)) (x : Vec n) (h : solves x C T) :
  checkRows (fun u => quad ((standard ∘ₗ assign x) u)=0) C T := by
  change checkRows (fun u => Good (assign x u)) C T
  refine ⟨?_,fun e he => (productAudit ..).mpr (h.1 e he),?_⟩
  · rintro (a|⟨i,j⟩)
    · simpa only [basePt,Sum.elim_inl,bare,assign_app,← evalX_app,map_zero,zero_smul,add_zero] using anchor_good a
    · change Good (assign x (place i (shape j)))
      rw [assign_place]; exact (localAudit ..).mpr ⟨x i,rfl,rfl,rfl⟩ j
  · intro p hp
    change Good (assign x (place p.1 (mark p.2)))
    rw [assign_place]; simpa only [mark,applyShape,zero_smul,one_smul,zero_add] using (pinAudit p.2 (x p.1)).mpr (h.2 p hp)

abbrev inclA : W →ₗ[F] Space n := LinearMap.inl F W (Tri n)
abbrev inclX : Vec n →ₗ[F] Space n := (LinearMap.inr F W (Tri n)) ∘ₗ LinearMap.inl F (Vec n) (Vec n × Vec n)
abbrev inclY : Vec n →ₗ[F] Space n := (LinearMap.inr F W (Tri n)) ∘ₗ (LinearMap.inr F (Vec n) (Vec n × Vec n)) ∘ₗ LinearMap.inl F (Vec n) (Vec n)
abbrev inclZ : Vec n →ₗ[F] Space n := (LinearMap.inr F W (Tri n)) ∘ₗ (LinearMap.inr F (Vec n) (Vec n × Vec n)) ∘ₗ LinearMap.inr F (Vec n) (Vec n)

lemma decompose (L : Space n →ₗ[F] W) (a : W) (u v w : Vec n) : L (a,u,v,w)=
    L (inclA a) + (L (inclX u)+(L (inclY v)+L (inclZ w))) := by
  rw [← map_add,← map_add,← map_add]; congr 1
  simp [inclA,inclX,inclY,inclZ]
lemma single_smul (i : Fin n) (c : F) : Pi.single i c = c • (Pi.single i 1 : Vec n) := by
  funext j; by_cases eq : j=i
  · subst j; simp
  · simp [Pi.single_eq_of_ne eq]
lemma atPlace (L : Space n →ₗ[F] W) (idA : ∀ a,L (inclA a)=a) (i : Fin n) (s : Shape) :
    L (place i s) = applyShape s (L (inclX (Pi.single i 1))) (L (inclY (Pi.single i 1))) (L (inclZ (Pi.single i 1))) := by
  unfold place; rw [decompose,idA]; simp only [single_smul i s.2.1,single_smul i s.2.2.1,single_smul i s.2.2.2,map_smul,applyShape]
lemma linear_eval (L : Vec n →ₗ[F] W) (x : Vec n) (a : W) (h : ∀ i,L (Pi.single i 1)=x i • a) (v : Vec n) : L v=dot x v • a := by
  have hv : (∑ i, v i • (Pi.single i 1 : Vec n)) = v := by
    funext j; simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  calc L v = L (∑ i, v i • (Pi.single i 1 : Vec n)) := congrArg L hv.symm
       _ = _ := by simp only [map_sum,map_smul,h,smul_smul,dot,Finset.sum_smul]

lemma reverseModel (C : Finset (Tri n)) (T : Finset (Fin n × Bool)) (P : Space n →ₗ[F] W)
    (ok : checkRows (fun u => quad (P u)=0) C T) : ∃ x, solves x C T := by
  let b := P ∘ₗ (inclA (n:=n))
  obtain ⟨hb,hcrit⟩ := atlas b (fun j => ok.1 (Sum.inl j))
  let bij := LinearEquiv.ofBijective b hb
  let L := bij.symm.toLinearMap ∘ₗ P
  have idA (a) : L (inclA a)=a := bij.symm_apply_apply a
  have good (t : Space n) (h : quad (P t)=0) : Good (L t) := (hcrit (L t)).mp (by rwa [show b (L t)=P t from bij.apply_symm_apply _])
  have rows (i : Fin n) (j : Fin 14) := good _ (ok.1 (.inr (i,j)))
  have coord (i : Fin n) := (localAudit (L (inclX (Pi.single i 1))) (L (inclY (Pi.single i 1))) (L (inclZ (Pi.single i 1)))).mp (fun j => by
    rw [← atPlace L idA]; exact rows i j)
  choose x hX hY hZ using coord
  have eval (a : W) (u v w : Vec n) : L (a,u,v,w) = a + (dot x u • tag 3 + (dot x v • tag 5 + dot x w • tag 15)) := by
    rw [decompose,idA]; exact congrArg (a + ·) (congrArg₂ (·+·) (linear_eval (L ∘ₗ inclX) x _ hX u) (congrArg₂ (·+·) (linear_eval (L ∘ₗ inclY) x _ hY v) (linear_eval (L ∘ₗ inclZ) x _ hZ w)))
  refine ⟨x,fun e he => (productAudit ..).mp ?_,fun p hp => (pinAudit p.2 _).mp ?_⟩
  · rw [← eval]; exact good _ (ok.2.1 e he)
  · have hh := good _ (ok.2.2 p hp)
    change Good (L (place p.1 (mark p.2))) at hh
    rw [atPlace L idA,hX,hY,hZ] at hh
    simpa only [applyShape,mark,zero_smul,one_smul,zero_add] using hh

end PEqualNP.Outside.L_meta_60356

namespace PEqualNP.Outside.L_meta_60356
open Module

def poly4 (a b c d : F) : F := a + d + a*d + b*c
def sq (a b c d : ZMod 2) : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) :=
  Matrix.of fun i j => if i.2 = 0 then (if j.2 = 0 then a else b) else (if j.2 = 0 then c else d)

theorem sq_sum : ∀ a b c d : ZMod 2,
    (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = (Finset.univ : Finset (Fin 1)))),
      Matrix.det (Matrix.submatrix (sq a b c d) (fun i : ↥J => i.val) (fun j : ↥J => j.val)))
      = poly4 a b c d := by
  decide +kernel

theorem test_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    poly4 (H (0,0) (0,0)) (H (0,0) (0,1)) (H (0,1) (0,0)) (H (0,1) (0,1)) = 1 := by
  have hH : H = sq (H (0,0) (0,0)) (H (0,0) (0,1)) (H (0,1) (0,0)) (H (0,1) (0,1)) := by
    ext ⟨i, p⟩ ⟨j, q⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    fin_cases p <;> fin_cases q <;> rfl
  have hs := sq_sum (H (0,0) (0,0)) (H (0,0) (0,1)) (H (0,1) (0,0)) (H (0,1) (0,1))
  rw [← hH] at hs
  have h01 : ∀ t : ZMod 2, t ≠ 0 ↔ t = 1 := by decide +kernel
  have hU : ∀ U : Finset (Fin 1), U.Nonempty → U = Finset.univ := by decide +kernel
  constructor
  · rintro ⟨U, hne, h⟩
    rw [hU U hne, hs] at h
    exact (h01 _).mp h
  · intro h
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    rw [hs]
    exact (h01 _).mpr h

theorem interpolate {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {N : Type} [AddCommGroup N] [Module F N] [Module.Finite F N]
    (ι : N →ₗ[F] K) (hι : Function.Injective ι)
    (hdim : 2 * finrank F N < finrank F K) (Ψ : N →ₗ[F] W) :
    ∃ (t : K) (f0 f1 : K →ₗ[F] F), ∀ n,
      (f0 (ι n * 1), f1 (ι n * t), f0 (ι n * t), f1 (ι n * 1)) = Ψ n := by
  have : Finite K := Module.finite_of_finite F
  have : Finite N := Module.finite_of_finite F
  have hcard : Nat.card (N × N) < Nat.card K := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F) (V := N),
      Module.natCard_eq_pow_finrank (K := F) (V := K), ← pow_add, Nat.card_zmod]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t : K, ∀ x y : N, ι x * (ι y)⁻¹ ≠ t := by
    by_contra hcon
    push_neg at hcon
    have hsurj : Function.Surjective (fun p : N × N => ι p.1 * (ι p.2)⁻¹) := fun t => by
      obtain ⟨x, y, h⟩ := hcon t
      exact ⟨(x, y), h⟩
    exact absurd (Nat.card_le_card_of_surjective _ hsurj) (not_le.mpr hcard)
  let T : N × N →ₗ[F] K := ι.coprod ((LinearMap.mulRight F t) ∘ₗ ι)
  have hT : ∀ x y, T (x, y) = ι x + ι y * t := fun x y => by
    simp [T, LinearMap.coprod_apply]
  have hTker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ h
    rw [hT] at h
    by_cases hy : ι y = 0
    · rw [hy, zero_mul, add_zero] at h
      rw [hι (h.trans (map_zero ι).symm), hι (hy.trans (map_zero ι).symm)]
      rfl
    · exfalso
      apply ht (-x) y
      rw [map_neg, eq_comm]
      field_simp
      linear_combination h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T hTker
  have hg' : ∀ p, g (T p) = p := fun p => LinearMap.congr_fun hg p
  refine ⟨t, ((LinearMap.fst F F (F × F × F) ∘ₗ Ψ).coprod (LinearMap.fst F F F ∘ₗ
      LinearMap.snd F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ Ψ)) ∘ₗ g,
    ((LinearMap.snd F F F ∘ₗ LinearMap.snd F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ
      Ψ).coprod (LinearMap.fst F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ Ψ)) ∘ₗ g, ?_⟩
  intro n
  have e1 : ι n * 1 = T (n, 0) := by rw [hT, map_zero, zero_mul, add_zero, mul_one]
  have e2 : ι n * t = T (0, n) := by rw [hT, map_zero, zero_add]
  rw [e1, e2]
  simp [hg', LinearMap.coprod_apply]

end PEqualNP.Outside.L_meta_60356

namespace PEqualNP.Outside.L_meta_60356
open Module
abbrev PairIx := Fin 1 × Fin 2
def minorOk (H : Matrix PairIx PairIx F) := ∃ U : Finset (Fin 1), U.Nonempty ∧
  (∑ J ∈ (Finset.univ.powerset.filter (fun J : Finset PairIx => J.image Prod.fst = U)),
    Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0
lemma criterion (H : Matrix PairIx PairIx F) : minorOk H ↔ quad (H (0,0) (0,0),H (0,1) (0,1),H (0,0) (0,1),H (0,1) (0,0)) = 0 := by
  have t : ∀ a b c d : F, poly4 a b c d = 1 ↔ quad (a,d,b,c) = 0 := by decide +kernel
  exact (test_iff H).trans (t ..)

variable {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
variable {n : ℕ}

def sample (Y : Finset K) := ∃ (u : PairIx → K) (f : PairIx → (K →ₗ[F] F)),
    ∀ z ∈ Y, minorOk (fun i j => f i (z⁻¹ * u j))
def items (C : Finset (Tri n)) (T : Finset (Fin n × Bool)) : Finset (Space n) :=
    (Finset.univ.image basePt ∪ C.image reqPt) ∪ T.image pinPt
lemma on_items (C : Finset (Tri n)) (T : Finset (Fin n × Bool)) (P : Space n → Prop) :
  (∀ y ∈ items C T, P y) ↔ checkRows P C T := by
  simp only [items,checkRows,Finset.forall_mem_union,Finset.forall_mem_image,Finset.mem_univ,true_implies,and_assoc]
lemma spaceDim (n : ℕ) : finrank F (Space n) = 4+3*n := by simp [Space,Tri,W,Vec,finrank_prod]; omega

theorem imageCriterion (iota : Space n →ₗ[F] K) (hi : Function.Injective iota)
    (bound : 2*finrank F (Space n) < finrank F K) (Y : Finset (Space n)) :
    sample (Y.image fun d => (iota d)⁻¹) ↔ ∃ P : Space n →ₗ[F] W, ∀ d ∈ Y, quad (P d)=0 := by
  constructor
  · rintro ⟨u,f,ok⟩
    let l (a b : PairIx) := f a ∘ₗ LinearMap.mulRight F (u b) ∘ₗ iota
    let P : Space n →ₗ[F] W := (l (0,0) (0,0)).prod ((l (0,1) (0,1)).prod ((l (0,0) (0,1)).prod (l (0,1) (0,0))))
    refine ⟨P,fun d hd => ?_⟩
    have hh := (criterion _).mp (ok ((iota d)⁻¹) (Finset.mem_image_of_mem _ hd))
    simpa [P,l] using hh
  · rintro ⟨P,hP⟩
    obtain ⟨t,f0,f1,h⟩ := interpolate iota hi bound P
    let u : PairIx → K := fun a => if a.2=0 then 1 else t
    let f : PairIx → (K →ₗ[F] F) := fun a => if a.2=0 then f0 else f1
    refine ⟨u,f,?_⟩
    intro z hz; obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    apply (criterion _).mpr
    have H := hP d hd; rw [← h d] at H
    simpa only [f,u,inv_inv,ite_true,show (1:Fin 2) ≠ 0 by decide +kernel,ite_false] using H

theorem buildData (hodd : finrank F K % 2=1) (hk : 2*(4+3*n)≤finrank F K) :
    ∃ (base : Finset K) (req : Tri n → K) (pin : Fin n × Bool → K),
      base.card=10+14*n ∧ (0 : K)∉base ∧ Function.Injective req ∧ Function.Injective pin ∧
      (∀ e,req e≠0 ∧ req e∉base) ∧ (∀ p,pin p≠0 ∧ pin p∉base) ∧ (∀ e p,req e≠pin p) ∧
      ∀ C : Finset (Tri n), ∀ T : Finset (Fin n × Bool), sample ((base ∪ C.image req) ∪ T.image pin) ↔ ∃ x, solves x C T := by
  have dim := spaceDim n
  obtain ⟨iota,hi⟩ := finrank_le_iff_exists_linearMap.mp (show finrank F (Space n) ≤ finrank F K by omega)
  let enc := fun d : Space n => (iota d)⁻¹
  have inj : Function.Injective enc := inv_injective.comp hi
  have nz (d : Space n) (hd : d≠0) : enc d ≠ 0 := inv_ne_zero (fun h => hd (hi (h.trans (map_zero iota).symm)))
  let base := Finset.univ.image (enc ∘ basePt (n:=n))
  let req := enc ∘ reqPt (n:=n)
  let pin := enc ∘ pinPt (n:=n)
  have dis (d : Space n) (h : ∀ a, d ≠ basePt a) : enc d ∉ base := by
    rintro hh; obtain ⟨a,_,ea⟩ := Finset.mem_image.mp hh; exact h a (inj ea).symm
  refine ⟨base,req,pin,?_,?_,inj.comp req_inj,inj.comp pin_inj,
    fun e => ⟨nz _ (req_nz e),dis _ (req_sep e)⟩,fun p => ⟨nz _ (pin_nz p),dis _ (pin_sep p)⟩,
    fun e p h => req_pin e p (inj h),?_⟩
  · rw [show base.card=(Finset.univ : Finset (Idx n)).card from Finset.card_image_of_injective _ (inj.comp base_inj)]
    simp [Idx,Nat.mul_comm]
  · intro h; obtain ⟨a,_,e⟩ := Finset.mem_image.mp h; exact nz _ (base_nz a) e
  · intro C T
    have eq : ((base ∪ C.image req) ∪ T.image pin) = (items C T).image enc := by simp [base,req,pin,items,Finset.image_union,Finset.image_image,Function.comp_def]
    rw [eq,imageCriterion iota hi (by omega)]
    constructor
    · rintro ⟨P,h⟩; exact reverseModel C T P ((on_items C T _).mp h)
    · rintro ⟨x,h⟩; exact ⟨_,(on_items C T _).mpr (forwardModel C T x h)⟩

end PEqualNP.Outside.L_meta_60356

theorem PEqualNP.Outside.L_meta_60356 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  k % 2 = 1 → ∀ n : ℕ, 2*(4+3*n) ≤ k →
    let V := Fin n → F
    let val := fun (u x : V) => ∑ i, u i * x i
    ∃ (base : Finset K) (req : V × V × V → K) (pin : Fin n × Bool → K),
      base.card = 10+14*n ∧ (0 : K) ∉ base ∧
      Function.Injective req ∧ Function.Injective pin ∧
      (∀ e, req e ≠ 0 ∧ req e ∉ base) ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ base) ∧
      (∀ e p, req e ≠ pin p) ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ (C : Finset (V × V × V)) (T : Finset (Fin n × Bool)),
          (serves basis bit ((base ∪ C.image req) ∪ T.image pin) ↔
            ∃ x : V, (∀ e ∈ C, val e.2.2 x = 1 + val e.1 x * val e.2.1 x) ∧
              ∀ p ∈ T, x p.1 = (if p.2 then 1 else 0))
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves odd n hk V val
  obtain ⟨base,req,pin,sz,bz,ri,pi,rp,pp,rr,ok⟩ := PEqualNP.Outside.L_meta_60356.buildData (K:=K) (n:=n) odd hk
  refine ⟨base,req,pin,sz,bz,ri,pi,rp,pp,rr,?_⟩
  intro basis bit nonzero C T
  let Y := (base ∪ C.image req) ∪ T.image pin
  have hz : (0 : K) ∉ Y := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact bz h
      · obtain ⟨e,_,he⟩ := Finset.mem_image.mp h; exact (rp e).1 he
    · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h; exact (pp p).1 hp
  exact (PEqualNP.Outside.L_meta_29768 K k basis bit nonzero odd 1 Y hz).trans (ok C T)
