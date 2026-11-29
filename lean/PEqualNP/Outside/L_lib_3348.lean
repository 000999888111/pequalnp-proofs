import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_3348_aux.Gadget
abbrev Color := ZMod 3
abbrev Tuple (r : ℕ) := Fin r → Color
def compatible {r : ℕ} (x y : Tuple r) := ∀ j,x j≠y j
def proper {r : ℕ} (f : Tuple r → Color) := ∀ x y, compatible x y → f x≠f y

lemma third_exists : ∀ a b : Color, ∃ c : Color, c≠a ∧ c≠b := by decide +kernel
lemma add_row {a b : Color} (h : a≠b) (x : Color) : x+a≠x+b := fun e => h (add_left_cancel e)
lemma adjacent_slices : ∀ f g : Color → Color,
    (∀ a b,a≠b → f a≠g b) → Function.Bijective f → g=f := by decide +kernel
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 20000 in
lemma triangle_slice : ∀ f g h : Color → Color,
    (∀ a b,a≠b → f a≠g b) → (∀ a b,a≠b → g a≠h b) → (∀ a b,a≠b → h a≠f b) →
    (∀ a,f a=f 0) ∨ Function.Bijective f := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem projection (r : ℕ) (f : Tuple r → Color) (legal : proper f) :
    ∃ i : Fin r, ∃ perm : Color ≃ Color, ∀ x,f x=perm (x i) := by
  classical
  induction r with
  | zero =>
    have bad := legal (fun _ => 0) (fun _ => 0) (fun j => j.elim0)
    exact (bad rfl).elim
  | succ r ih =>
    let row (x : Tuple r) (a : Color) := f (Fin.cons a x)
    have adj {x y : Tuple r} (h : compatible x y) :
        ∀ a b : Color,a≠b → row x a≠row y b := by
      intro a b ab
      apply legal
      unfold compatible
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using ab
      · simpa using h i
    have homogeneous (x : Tuple r) : (∀ a,row x a=row x 0) ∨ Function.Bijective (row x) := by
      let y : Tuple r := fun i => x i+1
      let z : Tuple r := fun i => x i+2
      apply triangle_slice (row x) (row y) (row z)
      · exact adj (fun i => by simp [y])
      · exact adj (fun i => add_row (by decide : (1:Color)≠2) (x i))
      · exact adj (fun i => by simpa [z] using (show (2 : Color)≠0 by decide))
    by_cases ex : ∃ x, Function.Bijective (row x)
    · obtain ⟨x,hx⟩ := ex
      let perm := Equiv.ofBijective (row x) hx
      have equal (y : Tuple r) : row y=row x := by
        let z : Tuple r := fun i => (third_exists (x i) (y i)).choose
        have xz : compatible x z := fun i => ((third_exists (x i) (y i)).choose_spec.1).symm
        have zy : compatible z y := fun i => (third_exists (x i) (y i)).choose_spec.2
        have hz := adjacent_slices (row x) (row z) (adj xz) hx
        exact (adjacent_slices (row z) (row y) (adj zy) (hz ▸ hx)).trans hz
      refine ⟨0,perm,?_⟩
      intro u
      have e := congrFun (equal (Fin.tail u)) (u 0)
      simpa [row,perm] using e
    · have const (x : Tuple r) (a : Color) : row x a=row x 0 :=
        ((homogeneous x).resolve_right fun h => ex ⟨x,h⟩) a
      let g (x : Tuple r) := row x 0
      have hg : proper g := by
        intro x y xy
        have ne := adj xy 0 1 (by decide)
        rwa [const y 1] at ne
      obtain ⟨i,perm,hp⟩ := ih g hg
      refine ⟨i.succ,perm,?_⟩
      intro u
      have h := (const (Fin.tail u) (u 0)).trans (hp (Fin.tail u))
      simpa [row,Fin.tail] using h
end PEqualNP.Outside.L_lib_3348_aux.Gadget

namespace PEqualNP.Outside.L_lib_3348_aux.Gadget
namespace CSP
open scoped Classical
variable {r : ℕ}
abbrev Table (r : ℕ) := Tuple r → Color
def edge (a b : Table r) := ∀ i,a i≠b i
def properTable (c : Table r → Color) := ∀ a b,edge a b → c a≠c b
def pin (c : Table r → Color) (a : Table r) (v : Color) := ∀ b,edge a b → v≠c b
theorem three_values : ∀ a b c d : Color, (a==b || a==c || d==b || d==c || b==c || a==d)=true := by decide +kernel
theorem pin_eq {c : Table r → Color} (h : properTable c) (a : Table r) (v : Color) : pin c a v ↔ v=c a := by
  constructor
  · intro hp
    let b : Table r := fun i => a i+1
    let d : Table r := fun i => a i+2
    have ab : edge a b := fun i => by simp [b]
    have ad : edge a d := fun i => by simp [d];decide
    have bd : edge b d := fun i => add_row (by decide : (1:Color)≠2) _
    simpa [Bool.or_eq_true,hp _ ab,hp _ ad,h _ _ ab,h _ _ ad,h _ _ bd] using three_values v (c b) (c d) (c a)
  · rintro rfl b e;exact h _ _ e
theorem projectTable (c : Table r → Color) (h : properTable c) :
    ∃ i : Tuple r,∃ e : Color ≃ Color,∀ s,c s=e (s i) := by
  classical
  let E := Fintype.equivFin (Tuple r)
  let f (x : Tuple (Fintype.card (Tuple r))) := c (fun i => x (E i))
  obtain ⟨j,e,hp⟩ := projection _ f (fun a b h' => h _ _ (fun k => h' (E k)))
  exact ⟨E.symm j,e,fun s => by simpa [f] using hp (fun k => s (E.symm k))⟩
theorem determine (c : Table r → Color) (h : properTable c) (e : Color ≃ Color) (u : Tuple r)
    (pal : ∀ k,pin c (fun _ => k) (e k)) (inputs : ∀ j,pin c (fun i => i j) (e (u j))) :
    c=fun site => e (site u) := by
  obtain ⟨i,d,eq⟩ := projectTable c h
  have ed : e=d := Equiv.ext fun k => ((pin_eq h _ _).mp (pal k)).trans (eq _)
  subst d
  have ii : u=i := funext fun j => e.injective (((pin_eq h _ _).mp (inputs j)).trans (eq _))
  subst i
  exact funext eq
variable {X S J : Type} (vars : J → Fin r → X ⊕ S) (R : J → Tuple r → Prop)
abbrev Aux (S J : Type) (r : ℕ) := S ⊕ (Color ⊕ (J × Table r))
abbrev Vert (X S J : Type) (r : ℕ) := X ⊕ Aux S J r
def port : X ⊕ S → Vert X S J r := Sum.elim Sum.inl (fun s => .inr (.inl s))
def pal (k : Color) : Vert X S J r := .inr (.inr (.inl k))
def node (j : J) (k : Table r) : Vert X S J r := .inr (.inr (.inr (j,k)))
noncomputable def test (j : J) : Table r := fun i => if R j i then 0 else 1
inductive Link : Vert X S J r → Vert X S J r → Prop
  | triangle (a b : Color) (ne : a≠b) : Link (pal a) (pal b)
  | internal (j : J) (a b : Table r) (e : edge a b) : Link (node j a) (node j b)
  | setPal (j : J) (k : Color) (s : Table r) (e : edge (fun _ => k) s) : Link (pal k) (node j s)
  | read (j : J) (k : Fin r) (s : Table r) (e : edge (fun i => i k) s) : Link (port (vars j k)) (node j s)
  | requireTrue (j : J) (s : Table r) (e : edge (test R j) s) : Link (pal 0) (node j s)
theorem link_ne {v w} (h : Link vars R v w) : v≠w := by
  cases h with
  | triangle a b ne => simpa [pal] using ne
  | internal j a b e =>
    intro eq
    have ab : a=b := by simpa [node] using eq
    exact e (fun _ => 0) (congrFun ab _)
  | setPal => simp [pal,node]
  | read j k s _ => cases e : vars j k <;> simp [port,node]
  | requireTrue => simp [pal,node]
def graph : SimpleGraph (Vert X S J r) where
  Adj v w := Link vars R v w ∨ Link vars R w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => link_ne vars R e rfl) (fun e => link_ne vars R e rfl)⟩
def valid (c : Vert X S J r → Color) := ∀ v w,(graph vars R).Adj v w → c v≠c w
def input (x : X → Color) (a : S → Color) (e : Color ≃ Color) (j : J) : Tuple r :=
  fun k => (vars j k).elim (fun i => e.symm (x i)) a
def satisfied (x : X → Color) (a : S → Color) (e : Color ≃ Color) := ∀ j,R j (input vars x a e j)
def paint (x : X → Color) (a : S → Color) (e : Color ≃ Color) : Vert X S J r → Color
  | .inl i => x i
  | .inr (.inl s) => e (a s)
  | .inr (.inr (.inl k)) => e k
  | .inr (.inr (.inr (j,s))) => e (s (input vars x a e j))
theorem paint_port (x : X → Color) (a : S → Color) (e : Color ≃ Color) (j : J) (k : Fin r) :
    paint vars x a e (port (vars j k))=e (input vars x a e j k) := by
  cases h : vars j k <;> simp [paint,input,port,h]
theorem paint_valid (x : X → Color) (a : S → Color) (e : Color ≃ Color) (sat : satisfied vars R x a e) :
    valid vars R (paint vars x a e) := by
  have one {v w} (h : Link vars R v w) : paint vars x a e v≠paint vars x a e w := by
    cases h with
    | triangle i j ne => exact e.injective.ne ne
    | internal j s t edge => exact e.injective.ne (edge _)
    | setPal j k s edge => exact e.injective.ne (edge (input vars x a e j))
    | read j k s edge => rw [paint_port];exact e.injective.ne (edge _)
    | requireTrue j s edge =>
      have ne := edge (input vars x a e j)
      simp [test,sat j] at ne
      exact e.injective.ne ne
  exact fun _ _ h => h.elim one (fun h => (one h).symm)
end CSP
end PEqualNP.Outside.L_lib_3348_aux.Gadget

namespace PEqualNP.Outside.L_lib_3348_aux.Gadget.CSP
open Finset
open scoped Classical
variable {X S J : Type} {r : ℕ} (vars : J → Fin r → X ⊕ S) (R : J → Tuple r → Prop)
theorem classify (x : X → Color) (y : Aux S J r → Color) (h : valid vars R (Sum.elim x y)) :
    ∃ (e : Color ≃ Color) (a : S → Color),satisfied vars R x a e ∧ Sum.elim x y=paint vars x a e := by
  let c := Sum.elim x y
  have one {v w} (link : Link vars R v w) : c v≠c w := h _ _ (.inl link)
  have inj : Function.Injective (fun k => c (pal k)) := by
    intro i j eq;by_contra ne;exact one (.triangle i j ne) eq
  let e := Equiv.ofBijective _ inj.bijective_of_finite
  let a (s : S) := e.symm (y (.inl s))
  have input_eq (j : J) (k : Fin r) : e (input vars x a e j k)=c (port (vars j k)) := by
    cases v : vars j k <;> simp [input,v,c,port,a]
  have pr (j : J) : properTable (fun t => c (node j t)) :=
    fun s t ed => one (.internal j s t ed)
  have loc (j : J) : (fun s => c (node j s))=fun s => e (s (input vars x a e j)) := by
    apply determine _ (pr j)
    · intro k s ed;exact one (.setPal j k s ed)
    · intro k s ed;rw [input_eq];exact one (.read j k s ed)
  refine ⟨e,a,?_,?_⟩
  · intro j
    have z := (pin_eq (pr j) (test R j) (e 0)).mp (fun s ed => one (.requireTrue j s ed))
    have eq := e.injective (z.trans (congrFun (loc j) (test R j)))
    by_contra bad
    simp [test,bad] at eq
  · funext v
    rcases v with xi|v
    · rfl
    rcases v with s|v
    · exact (e.apply_symm_apply _).symm
    rcases v with k|⟨j,s⟩
    · rfl
    · exact congrFun (loc j) s
end PEqualNP.Outside.L_lib_3348_aux.Gadget.CSP

namespace PEqualNP.Outside.L_lib_3348_aux
open Finset
open scoped Classical
abbrev Pal := Fin 3
def Proper {V : Type} (G : SimpleGraph V) (f : V → Pal) := ∀ u v,G.Adj u v → f u≠f v
def Bank {V : Type} {K : ℕ} (G : SimpleGraph V) (a b : Fin K → V) :=
  Function.Injective a ∧ Function.Injective b ∧ ∀ i j,a i≠b j ∧ ¬G.Adj (a i) (b j)
def DataOK {V : Type} {K : ℕ} (a b : Fin K → V) (X : Finset (Fin K × Fin K)) (f : V → Pal) :=
  ∀ i j,(i,j)∉X → f (a i)≠f (b j)
def HostOn (V : Type) (K w : ℕ) (unique : Bool) :=
  ∃ (G H : SimpleGraph V) (a b c d : Fin K → V) (l r : Fin w → V),
    Bank G a b ∧ Bank H c d ∧ Function.Injective l ∧ Function.Injective r ∧
    (unique=true → ∀ f g : V → Pal,Proper G f → Proper H g →
      (univ.filter (fun p : Equiv.Perm Pal => ∀ i,p (f (l i))≠g (r i))).card≤1) ∧
    ∀ X Y : Finset (Fin K × Fin K),(∃ f g : V → Pal, Proper G f ∧ Proper H g ∧ DataOK a b X f ∧ DataOK c d Y g ∧
      ∀ i,f (l i)≠g (r i)) ↔ ∃ u∈X,u∈Y
theorem host_transport {V W : Type} {K w : ℕ} {unique : Bool} (e : V ≃ W) :
    HostOn V K w unique → HostOn W K w unique := by
  classical
  rintro ⟨G,H,a,b,c,d,l,r,ab,cd,li,ri,uniq,ok⟩
  have bank {G : SimpleGraph V} {a b : Fin K → V} (h : Bank G a b) :
      Bank (G.comap e.symm) (e ∘ a) (e ∘ b) := by
    refine ⟨e.injective.comp h.1,e.injective.comp h.2.1,fun i j => ⟨e.injective.ne (h.2.2 i j).1,?_⟩⟩
    simpa [Function.comp_def,SimpleGraph.comap] using (h.2.2 i j).2
  have pr {G : SimpleGraph V} {f : W → Pal} (h : Proper (G.comap e.symm) f) : Proper G (f ∘ e) := by
    intro u v ed;apply h
    simpa [SimpleGraph.comap] using ed
  have rev {G : SimpleGraph V} {f : V → Pal} (h : Proper G f) : Proper (G.comap e.symm) (f ∘ e.symm) :=
    fun _ _ => h _ _
  refine ⟨G.comap e.symm,H.comap e.symm,e ∘ a,e ∘ b,e ∘ c,e ∘ d,e ∘ l,e ∘ r,bank ab,bank cd,e.injective.comp li,e.injective.comp ri,?_,?_⟩
  · intro hu f g hf hg;exact uniq hu (f ∘ e) (g ∘ e) (pr hf) (pr hg)
  · intro X Y;constructor
    · rintro ⟨f,g,hf,hg,dx,dy,sep⟩
      exact (ok X Y).mp ⟨f ∘ e,g ∘ e,pr hf,pr hg,dx,dy,sep⟩
    · intro hit
      obtain ⟨f,g,hf,hg,dx,dy,sep⟩ := (ok X Y).mpr hit
      refine ⟨f ∘ e.symm,g ∘ e.symm,rev hf,rev hg,?_,?_,?_⟩
      · simpa [DataOK,Function.comp_def] using dx
      · simpa [DataOK,Function.comp_def] using dy
      · simpa [Function.comp_def] using sep
end PEqualNP.Outside.L_lib_3348_aux


namespace PEqualNP.Outside.L_lib_3348_aux
open Finset Matrix
open scoped Classical
abbrev F := ZMod 2
abbrev C := Fin 3
abbrev P := Equiv.Perm C
def ubit (c : C) (b : Fin 2) : F := if (b.val=0 ∧ c.val≠1) ∨ (b.val=1 ∧ c.val≠0) then 1 else 0
def vbit (c : C) (b : Fin 2) : F := ubit c (1-b)
theorem colour_dot : ∀ c d : C, (∑ b : Fin 2,ubit c b*vbit d b)=(if c≠d then 1 else 0) := by decide +kernel
def separated {w : ℕ} (x y : Fin w → C) := ∀ i,x i≠y i
noncomputable def kernel {w : ℕ} (x y : Fin w → C) : F := if separated x y then 1 else 0
def Lvec {w : ℕ} (x : Fin w → C) (z : Fin w → Fin 2) : F := ∏ i,ubit (x i) (z i)
def Rvec {w : ℕ} (y : Fin w → C) (z : Fin w → Fin 2) : F := ∏ i,vbit (y i) (z i)
theorem factor {w : ℕ} (x y : Fin w → C) : kernel x y=∑ z,Lvec x z*Rvec y z := by
  classical
  simp_rw [Lvec,Rvec,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i : Fin w) (b : Fin 2) => ubit (x i) b*vbit (y i) b)]
  simp_rw [colour_dot]
  by_cases s : separated x y
  · simp [kernel,s,show ∀ i,x i≠y i from s]
  · obtain ⟨i,h⟩ : ∃ i,x i=y i := by simpa [separated] using s
    rw [kernel,if_neg s]
    symm;apply prod_eq_zero (mem_univ i);simp [h]

theorem rank_bound {Q R : Type} [Fintype Q] [Fintype R] {w : ℕ}
    (x : Q → Fin w → C) (y : R → Fin w → C) (D : Matrix Q R F)
    (eq : ∀ i j,D i j=kernel (x i) (y j)) : D.rank≤2^w := by
  classical
  let L : Matrix Q (Fin w → Fin 2) F := fun i => Lvec (x i)
  let M : Matrix (Fin w → Fin 2) R F := fun z j => Rvec (y j) z
  have mul : D=L*M := by ext i j;exact (eq i j).trans (factor _ _)
  rw [mul];exact (Matrix.rank_mul_le_left _ _).trans (by simpa using L.rank_le_card_width)
end PEqualNP.Outside.L_lib_3348_aux

namespace PEqualNP.Outside.L_lib_3348_aux.Orbit
abbrev I := Fin 6
abbrev C := Fin 3
abbrev P := Equiv.Perm C
abbrev Board := C → C → Bool
def codeCell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 2
  | 5 => 1
  | 6 => 1
  | 7 => 0
  | 8 => 2
  | 9 => 1
  | 10 => 2
  | 11 => 0
  | 12 => 2
  | 13 => 0
  | 14 => 1
  | 15 => 2
  | 16 => 1
  | 17 => 0
  | _ => 0

def overlap : ℕ → ℕ
  | 0 => 273
  | 1 => 161
  | 2 => 266
  | 3 => 140
  | 4 => 98
  | 5 => 84
  | 6 => 161
  | 7 => 273
  | 8 => 98
  | 9 => 84
  | 10 => 266
  | 11 => 140
  | 12 => 266
  | 13 => 140
  | 14 => 273
  | 15 => 161
  | 16 => 84
  | 17 => 98
  | 18 => 98
  | 19 => 84
  | 20 => 161
  | 21 => 273
  | 22 => 140
  | 23 => 266
  | 24 => 140
  | 25 => 266
  | 26 => 84
  | 27 => 98
  | 28 => 273
  | 29 => 161
  | 30 => 84
  | 31 => 98
  | 32 => 140
  | 33 => 266
  | 34 => 161
  | 35 => 273
  | _ => 0

theorem cell_bound : ∀ j : I,∀ i : C,codeCell (3*j.val+i.val) < 3 := by decide +kernel
def cell (j : I) (i : C) : C := ⟨codeCell (3*j.val+i.val),cell_bound j i⟩
theorem cell_inj : ∀ j : I, Function.Injective (cell j) := by unfold Function.Injective;decide +kernel
noncomputable def perm (j : I) : P := Equiv.ofBijective (cell j) (cell_inj j).bijective_of_finite
theorem list_inj : Function.Injective perm := by
  have h : ∀ a b : I,(∀ i : C,cell a i=cell b i) → a=b := by decide +kernel
  intro a b eq
  exact h a b (fun i => congrArg (fun e : P => e i) eq)
noncomputable def enum : I ≃ P := Equiv.ofBijective perm ((Fintype.bijective_iff_injective_and_card _).mpr ⟨list_inj,by simp [Fintype.card_perm,Nat.factorial]⟩)
theorem first : enum 0=Equiv.refl C := by apply Equiv.ext;exact (by decide +kernel : ∀ i : C,cell 0 i=i)
def ov (x y : I) := overlap (6*x.val+y.val)
theorem bit_ov : ∀ x y : I,∀ i j : C,(ov x y).testBit (3*i.val+j.val)=decide (cell x i=cell y j) := by decide +kernel
theorem ov_bound : ∀ x y : I,ov x y < 512 := by decide +kernel
def board (m : ℕ) (i j : C) := m.testBit (3*i.val+j.val)
def link (B : Board) (x y : P) := ∀ i j,B i j=true → x i≠y j
theorem bit_link (m : ℕ) (x y : I) : link (board m) (enum x) (enum y) ↔ m &&& ov x y=0 := by
  constructor
  · intro keep
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_land]
    by_cases low : k < 9
    · let i : C := ⟨k/3,by omega⟩
      let j : C := ⟨k%3,by omega⟩
      have pos : 3*i.val+j.val=k := by dsimp [i,j];omega
      rw [←pos,bit_ov]
      cases b : m.testBit (3*i.val+j.val) with
      | false => simp
      | true =>
        have ne : cell x i≠cell y j := keep i j b
        simp [ne]
    · have hi := Nat.testBit_eq_false_of_lt ((ov_bound x y).trans_le (show 2^9 ≤ 2^k from Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi]
  · intro zero i j mask eq
    have test := congrArg (fun m : ℕ => m.testBit (3*i.val+j.val)) zero
    have row : cell x i=cell y j := eq
    change m.testBit (3*i.val+j.val)=true at mask
    simp [mask,bit_ov,row] at test
def encode (B : Board) : Fin 64 :=
  (BitVec.ofBoolListLE [B 0 1,B 0 2,B 1 0,B 1 2,B 2 0,B 2 1]).toFin
def spread (s : Fin 64) : ℕ := (s.val &&& 7)*2+(s.val/8)*32
def expand (s : Fin 64) (i j : C) := board (spread s) i j
theorem expand_bits : ∀ s : Fin 64,∀ i j : C, expand s i j =
    (if i=j then false else s.val.testBit (if 3*i.val+j.val<4 then 3*i.val+j.val-1 else 3*i.val+j.val-2)) := by decide +kernel
theorem encode_bit (B : Board) (k : ℕ) : (encode B).val.testBit k = [B 0 1,B 0 2,B 1 0,B 1 2,B 2 0,B 2 1].getD k false := by
  exact BitVec.getLsbD_ofBoolListLE
theorem expand_encode (B : Board) (h : ∀ i,B i i=false) : expand (encode B)=B := by
  funext i j
  rw [expand_bits]
  fin_cases i <;> fin_cases j <;> first | exact (h _).symm | exact encode_bit B _
end PEqualNP.Outside.L_lib_3348_aux.Orbit

namespace PEqualNP.Outside.L_lib_3348_aux
open Orbit Finset
def records : Array ℕ := #[0, 106562, 106626, 276963395, 135490, 71701315, 138810179, 276963395, 69698, 71503939, 140578883, 73537608700989510, 71372867, 71372867, 73537608700989510, 73537608700989510, 168194, 54858435, 54694339, 276963395, 276963395, 276963395, 276963395, 276963395, 155554307, 71503939, 140578883, 73537608700989510, 73537608700989510, 73537608700989510, 73537608700989510, 73537608700989510, 69698, 71372867, 323032195, 73537608700989510, 104927299, 71372867, 104927299, 73537608700989510, 306255043, 71372867, 140578883, 73537608700989510, 71372867, 71372867, 73537608700989510, 73537608700989510, 140578883, 73537608700989510, 140578883, 73537608700989510, 73537608700989510, 73537608700989510, 73537608700989510, 73537608700989510, 140578883, 73537608700989510, 140578883, 73537608700989510, 73537608700989510, 73537608700989510, 73537608700989510, 73537608700989510]
def record (s : Fin 64) := records[s.val]?.getD 0
def credit (s : Fin 64) := record s % 8
def row (s : Fin 64) (i : ℕ) : Fin 6 := Fin.ofNat _ (record s / 2^(3+9*i)%8)
def dual (s : Fin 64) (i : ℕ) := record s / 2^(6+9*i)%64
def entry (s : Fin 64) (p q : Fin 6) : F := if spread s &&& ov p q=0 then 1 else 0
def weight (s : Fin 64) (j : ℕ) (q : Fin 6) : F := if (dual s j).testBit q.val then 1 else 0
theorem cert_small : ∀ s : Fin 64,s≠0 → 2≤credit s := by decide +kernel
theorem cert_rare : ∀ s : Fin 64,s≠0 → credit s<3 → ∃ c : Fin 3,∀ i j : Fin 3,expand s i j=true → i=c := by decide +kernel
theorem cert_unique : ∀ s : Fin 64,s≠0 → (∀ p : Fin 6,spread s &&& ov p 0=0 → p=0) → credit s=6 := by decide +kernel
theorem bound_credit : ∀ s : Fin 64,credit s≤6 := by decide +kernel
def good (s : Fin 64) := ∀ i j : Fin 6,i.val<credit s → j.val<credit s →
    (∑ q : Fin 6,entry s (row s i.val) q*weight s j.val q) = if i=j then 1 else 0
instance (s : Fin 64) : Decidable (good s) := by unfold good;infer_instance
end PEqualNP.Outside.L_lib_3348_aux

namespace PEqualNP.Outside.L_lib_3348_aux
theorem good0 : good 0 := by decide +kernel
theorem good1 : good 1 := by decide +kernel
theorem good2 : good 2 := by decide +kernel
theorem good3 : good 3 := by decide +kernel
theorem good4 : good 4 := by decide +kernel
theorem good5 : good 5 := by decide +kernel
theorem good6 : good 6 := by decide +kernel
theorem good7 : good 7 := by decide +kernel
end PEqualNP.Outside.L_lib_3348_aux

namespace PEqualNP.Outside.L_lib_3348_aux
theorem good8 : good 8 := by decide +kernel
theorem good9 : good 9 := by decide +kernel
theorem good10 : good 10 := by decide +kernel
theorem good11 : good 11 := by decide +kernel
theorem good12 : good 12 := by decide +kernel
theorem good13 : good 13 := by decide +kernel
theorem good14 : good 14 := by decide +kernel
theorem good15 : good 15 := by decide +kernel
end PEqualNP.Outside.L_lib_3348_aux

namespace PEqualNP.Outside.L_lib_3348_aux
theorem good16 : good 16 := by decide +kernel
theorem good17 : good 17 := by decide +kernel
theorem good18 : good 18 := by decide +kernel
theorem good19 : good 19 := by decide +kernel
theorem good20 : good 20 := by decide +kernel
theorem good21 : good 21 := by decide +kernel
theorem good22 : good 22 := by decide +kernel
theorem good23 : good 23 := by decide +kernel
end PEqualNP.Outside.L_lib_3348_aux

namespace PEqualNP.Outside.L_lib_3348_aux
theorem good24 : good 24 := by decide +kernel
theorem good25 : good 25 := by decide +kernel
theorem good26 : good 26 := by decide +kernel
theorem good27 : good 27 := by decide +kernel
theorem good28 : good 28 := by decide +kernel
theorem good29 : good 29 := by decide +kernel
theorem good30 : good 30 := by decide +kernel
theorem good31 : good 31 := by decide +kernel
end PEqualNP.Outside.L_lib_3348_aux

namespace PEqualNP.Outside.L_lib_3348_aux
theorem good32 : good 32 := by decide +kernel
theorem good33 : good 33 := by decide +kernel
theorem good34 : good 34 := by decide +kernel
theorem good35 : good 35 := by decide +kernel
theorem good36 : good 36 := by decide +kernel
theorem good37 : good 37 := by decide +kernel
theorem good38 : good 38 := by decide +kernel
theorem good39 : good 39 := by decide +kernel
end PEqualNP.Outside.L_lib_3348_aux

namespace PEqualNP.Outside.L_lib_3348_aux
theorem good40 : good 40 := by decide +kernel
theorem good41 : good 41 := by decide +kernel
theorem good42 : good 42 := by decide +kernel
theorem good43 : good 43 := by decide +kernel
theorem good44 : good 44 := by decide +kernel
theorem good45 : good 45 := by decide +kernel
theorem good46 : good 46 := by decide +kernel
theorem good47 : good 47 := by decide +kernel
end PEqualNP.Outside.L_lib_3348_aux

namespace PEqualNP.Outside.L_lib_3348_aux
theorem good48 : good 48 := by decide +kernel
theorem good49 : good 49 := by decide +kernel
theorem good50 : good 50 := by decide +kernel
theorem good51 : good 51 := by decide +kernel
theorem good52 : good 52 := by decide +kernel
theorem good53 : good 53 := by decide +kernel
theorem good54 : good 54 := by decide +kernel
theorem good55 : good 55 := by decide +kernel
end PEqualNP.Outside.L_lib_3348_aux

namespace PEqualNP.Outside.L_lib_3348_aux
theorem good56 : good 56 := by decide +kernel
theorem good57 : good 57 := by decide +kernel
theorem good58 : good 58 := by decide +kernel
theorem good59 : good 59 := by decide +kernel
theorem good60 : good 60 := by decide +kernel
theorem good61 : good 61 := by decide +kernel
theorem good62 : good 62 := by decide +kernel
theorem good63 : good 63 := by decide +kernel
end PEqualNP.Outside.L_lib_3348_aux

namespace PEqualNP.Outside.L_lib_3348_aux
theorem certified (s : Fin 64) : good s := by
  fin_cases s
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13
  · exact good14
  · exact good15
  · exact good16
  · exact good17
  · exact good18
  · exact good19
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38
  · exact good39
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
  · exact good49
  · exact good50
  · exact good51
  · exact good52
  · exact good53
  · exact good54
  · exact good55
  · exact good56
  · exact good57
  · exact good58
  · exact good59
  · exact good60
  · exact good61
  · exact good62
  · exact good63
end PEqualNP.Outside.L_lib_3348_aux

namespace PEqualNP.Outside.L_lib_3348_aux
open Finset Orbit Matrix
open scoped Classical
section
variable {w : ℕ}
noncomputable def seen (x y : Fin w → C) : Board := fun c d => decide (∃ k,x k=c ∧ y k=d)
theorem seen_diagonal {x y : Fin w → C} (h : separated x y) : ∀ i,seen x y i i=false := by
  intro i
  simp only [seen,decide_eq_false_iff_not]
  rintro ⟨k,e,f⟩
  exact h k (e.trans f.symm)
theorem block {x y : Fin w → C} (h : separated x y) (p q : Fin 6) :
    kernel (fun k => enum p (x k)) (fun k => enum q (y k))=entry (encode (seen x y)) p q := by
  let s:=encode (seen x y)
  have eq : expand s=seen x y := expand_encode _ (seen_diagonal h)
  have one : separated (fun k => enum p (x k)) (fun k => enum q (y k)) ↔ link (seen x y) (enum p) (enum q) := by
    constructor
    · intro h i j hseen
      obtain ⟨k,rfl,rfl⟩ := of_decide_eq_true hseen
      exact h k
    · intro z k;exact z _ _ (by exact decide_eq_true ⟨k,rfl,rfl⟩)
  rw [← eq] at one
  change _ ↔ link (board (spread s)) _ _ at one
  simp only [bit_link] at one
  simp only [kernel,entry,one,s]
theorem encode_pos {x y : Fin w → C} (hw : 0<w) (h : separated x y) : encode (seen x y) ≠ 0 := by
  intro e
  have eq := expand_encode _ (seen_diagonal h)
  rw [e] at eq
  let k : Fin w := ⟨0,hw⟩
  have tr : seen x y (x k) (y k)=true := decide_eq_true ⟨k,rfl,rfl⟩
  rw [←eq] at tr
  have empty : ∀ i j : Fin 3,expand 0 i j=false := by decide +kernel
  rw [empty] at tr
  contradiction
end
section
variable {T : Type} [Fintype T] [DecidableEq T] {w : ℕ}
theorem all_budget (x y : T → Fin w → C) (di : ∀ i,separated (x i) (y i))
    (off : ∀ i j,i≠j → ∀ p q : P,¬separated (p ∘ x i) (q ∘ y j)) :
    (∑ i,credit (encode (seen (x i) (y i))))≤2^w := by
  classical
  let s (i : T) := encode (seen (x i) (y i))
  let Q := (i : T) × Fin (credit (s i))
  let R := T × Fin 6
  let l (i : Q) := enum (row (s i.1) i.2.val) ∘ x i.1
  let r (j : R) := enum j.2 ∘ y j.1
  let D : Matrix Q R F := fun i j => kernel (l i) (r j)
  let E : Matrix R Q F := fun j i => if j.1=i.1 then weight (s i.1) i.2.val j.2 else 0
  have eq : D*E=1 := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change (∑ t : T × Fin 6,D ⟨i,a⟩ t * E t ⟨j,b⟩)=_
    rw [Fintype.sum_prod_type]
    simp only [E,mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',mem_univ,ite_true]
    by_cases ij : i=j
    · subst j
      let a' : Fin 6 := ⟨a.val,lt_of_lt_of_le a.isLt (bound_credit _)⟩
      let b' : Fin 6 := ⟨b.val,lt_of_lt_of_le b.isLt (bound_credit _)⟩
      have loc := certified (s i) a' b' a.isLt b.isLt
      have en (q : Fin 6) : D ⟨i,a⟩ (i,q)=entry (s i) (row (s i) a.val) q := block (di i) _ _
      simp only [en,Matrix.one_apply]
      convert loc using 1
      simp [a',b',Fin.ext_iff]
    · have en (q : Fin 6) : D ⟨i,a⟩ (j,q)=0 := if_neg (off i j ij _ _)
      have ne : (⟨i,a⟩:Q)≠⟨j,b⟩ := fun h => ij (congrArg Sigma.fst h)
      simp [en,Matrix.one_apply,ne]
  have rank := rank_bound l r D (fun _ _ => rfl)
  have size := Matrix.rank_mul_le_left D E
  rw [eq,Matrix.rank_one] at size
  simpa [Q,s,Fintype.card_sigma] using size.trans rank
end
end PEqualNP.Outside.L_lib_3348_aux


namespace PEqualNP.Outside.L_lib_3348_aux
open Finset Orbit
open scoped Classical
theorem lower {V : Type} {h w : ℕ} {u : Bool} (hh : 0<h) (host : HostOn V (2^h) w u) :
    2*h+2≤w ∧ (u=true → 2*h+3≤w) := by
  classical
  obtain ⟨G,H,a,b,c,d,l,r,_,_,_,_,align,test⟩ := host
  let T:=Fin (2^h) × Fin (2^h)
  have cell (i : T) := (test {i} {i}).mpr ⟨i,mem_singleton_self _,mem_singleton_self _⟩
  choose f g hf hg df dg lane using cell
  let x (i : T) := f i ∘ l
  let y (i : T) := g i ∘ r
  have di (i : T) : separated (x i) (y i) := lane i
  have off (i j : T) (ne : i≠j) (p q : P) : ¬separated (p ∘ x i) (q ∘ y j) := by
    intro sep
    have witness := (test {i} {j}).mp ⟨p ∘ f i,q ∘ g j,fun v w e => p.injective.ne (hf i v w e),
      fun v w e => q.injective.ne (hg j v w e),fun v w e => p.injective.ne (df i v w e),
      fun v w e => q.injective.ne (dg j v w e),sep⟩
    obtain ⟨k,ki,kj⟩ := witness
    exact ne ((mem_singleton.mp ki).symm.trans (mem_singleton.mp kj))
  have K2 : 2≤2^h := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hh
  have two : ∃ i j : T,i≠j := by
    exact ⟨(⟨0,by omega⟩,⟨0,by omega⟩),(⟨1,by omega⟩,⟨0,by omega⟩),by intro eq;exact Nat.zero_ne_one (congrArg (fun q : T => q.1.val) eq)⟩
  have hw : 0<w := by
    by_contra! z
    obtain ⟨i,j,ne⟩ := two
    exact off i j ne (Equiv.refl _) (Equiv.refl _) (fun k => by have := k.isLt;omega)
  let s (i : T) := encode (seen (x i) (y i))
  have nz i : s i ≠ 0 := encode_pos hw (di i)
  have bu : (∑ i:T,credit (s i))≤2^w := all_budget x y di off
  have car : Fintype.card T=2^(2*h) := by simp [T,two_mul,pow_add]
  have power : 1<2^(2*h) := Nat.one_lt_pow (by omega) (by decide)
  have exc (i : T) (hsmall : credit (s i)<3) : ∃ c,∀ k,x i k=c := by
    obtain ⟨z,hz⟩ := cert_rare (s i) (nz i) hsmall
    refine ⟨z,fun k => hz (x i k) (y i k) ?_⟩
    rw [show expand (s i)=seen (x i) (y i) from expand_encode _ (seen_diagonal (di i))]
    exact decide_eq_true ⟨k,rfl,rfl⟩
  have one (i j : T) (hi : credit (s i)<3) (hj : credit (s j)<3) : i=j := by
    by_contra ne
    obtain ⟨c,hc⟩ := exc i hi
    obtain ⟨d,hd⟩ := exc j hj
    apply off i j ne (Equiv.swap c d) (Equiv.refl _)
    intro k
    simpa [Function.comp_def,hc,hd] using (show d≠y j k from hd k ▸ di j k)
  have arith : 3*2^(2*h)≤2^w+1 := by
    by_cases bad : ∃ j,credit (s j)<3
    · obtain ⟨j,hj⟩ := bad
      have each (i : T) : 3≤credit (s i)+(if i=j then 1 else 0) := by
        by_cases ij:i=j
        · subst j;have := cert_small _ (nz i);simp;omega
        · have ok : 3≤credit (s i) := by by_contra! small;exact ij (one i j small hj)
          simpa [ij] using ok
      have total := Finset.sum_le_sum (s:=univ) (fun i _ => each i)
      simp [Finset.sum_add_distrib,car] at total
      omega
    · push Not at bad
      have total := Finset.sum_le_sum (s:=univ) (fun i _ => bad i)
      simp [car] at total
      omega
  constructor
  · by_contra! lt
    have bd := Nat.pow_le_pow_right (by decide : 0<2) (show w≤2*h+1 by omega)
    rw [pow_succ] at bd
    omega
  · intro unique
    have each (i : T) : credit (s i)=6 := by
      apply cert_unique _ (nz i)
      intro p pass
      have keep : separated (fun k => enum p (x i k)) (fun k => enum 0 (y i k)) := by
        by_contra bad
        have z:=block (di i) p 0
        simpa [kernel,bad,entry,s,pass] using z
      let choices := univ.filter (fun p : P => ∀ k,p (f i (l k))≠g i (r k))
      have maxone : choices.card≤1 := align unique _ _ (hf i) (hg i)
      have idmem : enum 0 ∈ choices := mem_filter.mpr ⟨mem_univ _,by simpa [first] using lane i⟩
      have pmem : enum p ∈ choices := mem_filter.mpr ⟨mem_univ _,by simpa [first,separated,x,y,Function.comp_def] using keep⟩
      exact enum.injective ((card_le_one.mp maxone) _ pmem _ idmem)
    simp only [each,sum_const,card_univ,car,smul_eq_mul] at bu
    by_contra! lt
    have bd := Nat.pow_le_pow_right (by decide : 0<2) (show w≤2*h+2 by omega)
    rw [pow_succ,pow_succ] at bd
    omega
end PEqualNP.Outside.L_lib_3348_aux


namespace PEqualNP.Outside.L_lib_3348_aux.Address
open Finset
abbrev Addr (h : ℕ) := Fin h → Bool
abbrev BitPorts (h : ℕ) := Bool × Fin h
abbrev Prefixes (h : ℕ) := (d : Fin (h+1)) × Addr d.val
abbrev Signal (h : ℕ) := BitPorts h ⊕ ((Bool × Prefixes h) ⊕ ((Bool × Addr h) ⊕ Fin 3))
def bit {h} (u : Bool) (k : Fin h) : Signal h := .inl (u,k)
def node {h} (u : Bool) (d : ℕ) (hd : d≤h) (p : Addr d) : Signal h :=
  .inr (.inl (u,⟨⟨d,by omega⟩,p⟩))
def out {h} (u : Bool) (p : Addr h) : Signal h := .inr (.inr (.inl (u,p)))
def guard {h : ℕ} (k : Fin 3) : Signal h := .inr (.inr (.inr k))
def flag (b : Bool) : Pal := if b then 1 else 0
def wire (side b : Bool) : Pal := flag (b != side)
def output (u : Bool) (active : Bool) : Pal := if active then 2 else flag u
def guardVal (side : Bool) (k : Fin 3) : Pal :=
  if side then (if k=0 then 1 else 2) else (if k=2 then 1 else 0)
def truncateAddr {h} (z : Addr h) (d : ℕ) (hd : d≤h) : Addr d :=
  fun j => z ⟨j.val,by have := j.isLt;omega⟩
theorem extend {h d : ℕ} (hd : d<h) (z : Addr h) (p : Addr (d+1)) :
    p=truncateAddr z (d+1) hd ↔ Fin.init p=truncateAddr z d hd.le ∧ p (Fin.last d)=z ⟨d,hd⟩ := by
  constructor
  · rintro rfl;exact ⟨rfl,rfl⟩
  · rintro ⟨a,b⟩;funext j
    refine Fin.lastCases b (fun k => congrFun a k) j
def assign {h} (side : Bool) (z : Bool → Addr h) : Signal h → Pal
  | .inl (u,k) => wire side (z u k)
  | .inr (.inl (u,⟨d,p⟩)) => flag (decide (p=truncateAddr (z u) d.val (by have := d.isLt;omega)))
  | .inr (.inr (.inl (u,p))) => output u (decide (p=z u))
  | .inr (.inr (.inr k)) => guardVal side k
def spec {h} (side : Bool) (j : Signal h) : (Fin 3 → Signal h) × ((Fin 3 → Pal) → Prop) :=
  match j with
  | .inl (u,k) => (fun _ => bit u k,fun t => ∃ b,t 0=wire side b)
  | .inr (.inl (u,⟨⟨0,_⟩,p⟩)) => (fun _ => node u 0 (by omega) p,fun t => t 0=1)
  | .inr (.inl (u,⟨⟨d+1,hd⟩,p⟩)) =>
    (![node u (d+1) (by omega) p,node u d (by omega) (Fin.init p),bit u ⟨d,by omega⟩],
      fun t => t 0=flag (decide (t 1=1 ∧ t 2=wire side (p (Fin.last d)))))
  | .inr (.inr (.inl (u,p))) =>
    (![out u p,node u h (by omega) p,out u p],fun t => t 0=output u (decide (t 1=1)))
  | .inr (.inr (.inr k)) => (fun _ => guard k,fun t => t 0=guardVal side k)
def legal {h} (side : Bool) (a : Signal h → Pal) :=
  ∀ j,(spec side j).2 (a ∘ (spec side j).1)
@[simp] theorem flag_true (b : Bool) : flag b=1 ↔ b=true := by cases b <;> decide
theorem wire_inj (s : Bool) : Function.Injective (wire s) := by
  cases s <;> intro a b <;> cases a <;> cases b <;> decide
@[simp] theorem prefix_full {h} (z : Addr h) : truncateAddr z h (le_refl _)=z := rfl
theorem assign_legal {h} (side : Bool) (z : Bool → Addr h) : legal side (assign side z) := by
  intro j
  rcases j with ⟨u,k⟩| (⟨u,⟨⟨d,hd⟩,p⟩⟩| (⟨u,p⟩|k))
  · exact ⟨z u k,rfl⟩
  · cases d with
    | zero =>
      have e : p=truncateAddr (z u) 0 (by omega) := Subsingleton.elim _ _
      change flag (decide (p=truncateAddr (z u) 0 (by omega)))=1
      simp [e]
    | succ d =>
      change flag (decide (p=truncateAddr (z u) (d+1) _))=flag (decide (flag (decide (Fin.init p=truncateAddr (z u) d _))=1 ∧ wire side (z u ⟨d,_⟩)=wire side (p (Fin.last d))))
      apply congrArg flag
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,flag_true,(wire_inj side).eq_iff,extend]
      tauto
  · change output u (decide (p=z u))=output u (decide (flag (decide (p=truncateAddr (z u) h _))=1))
    apply congrArg (output u)
    apply Bool.eq_iff_iff.mpr
    simp_all only [decide_eq_true_eq,flag_true,prefix_full]
    all_goals first | exact ⟨fun a => decide_eq_true a,fun a => of_decide_eq_true a⟩ | exact ⟨fun a => of_decide_eq_true a,fun a => decide_eq_true a⟩
  · rfl
theorem legal_assign {h} (side : Bool) (a : Signal h → Pal) (good : legal side a) :
    ∃ z : Bool → Addr h,a=assign side z := by
  have inp (u : Bool) (k : Fin h) : ∃ b,a (bit u k)=wire side b := good (bit u k)
  choose z hz using inp
  have pre (u : Bool) (d : ℕ) (hd : d≤h) (p : Addr d) :
      a (node u d hd p)=flag (decide (p=truncateAddr (z u) d hd)) := by
    induction d with
    | zero =>
      have e : p=truncateAddr (z u) 0 hd := Subsingleton.elim _ _
      simpa [e,flag] using (show a (node u 0 hd p)=1 from good (node u 0 hd p))
    | succ d ih =>
      have g := good (node u (d+1) hd p)
      change a (node u (d+1) hd p)=flag (decide (a (node u d (by omega) (Fin.init p))=1 ∧ a (bit u ⟨d,by omega⟩)=wire side (p (Fin.last d)))) at g
      rw [g,ih,hz]
      apply congrArg flag
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,flag_true,(wire_inj side).eq_iff,extend]
      tauto
  refine ⟨z,?_⟩
  funext j
  rcases j with ⟨u,k⟩| (⟨u,⟨⟨d,hd⟩,p⟩⟩| (⟨u,p⟩|k))
  · exact hz u k
  · exact pre u d _ p
  · have g:=good (out u p)
    change a (out u p)=output u (decide (a (node u h (le_refl _) p)=1)) at g
    change a (out u p)=output u (decide (p=z u))
    rw [g,pre];change output u _=output u _
    apply congrArg (output u)
    apply Bool.eq_iff_iff.mpr
    simp_all only [decide_eq_true_eq,flag_true,prefix_full]
    all_goals first | exact ⟨fun a => decide_eq_true a,fun a => of_decide_eq_true a⟩ | exact ⟨fun a => of_decide_eq_true a,fun a => decide_eq_true a⟩
  · exact good (guard k)
end PEqualNP.Outside.L_lib_3348_aux.Address


namespace PEqualNP.Outside.L_lib_3348_aux.Address
open PEqualNP.Outside.L_lib_3348_aux.Gadget
open Finset
abbrev Vtx (h : ℕ) := CSP.Vert Empty (Signal h) (Signal h) 3
def vertex {h : ℕ} (s : Signal h) : Vtx h := Sum.inr (.inl s)
theorem v_inj {h} : Function.Injective (@vertex h) := fun _ _ a => Sum.inl.inj (Sum.inr.inj a)
def refs {h} (side : Bool) (j : Signal h) (k : Fin 3) : Empty ⊕ Signal h := .inr ((spec side j).1 k)
def rule {h} (side : Bool) (j : Signal h) := (spec side j).2
def network (h : ℕ) (side : Bool) : SimpleGraph (Vtx h) := CSP.graph (refs side) (rule side)
theorem no_edge {h} (side : Bool) (s t : Signal h) : ¬ (network h side).Adj (vertex s) (vertex t) := by
  have none (s t : Signal h) : ¬ CSP.Link (refs side) (rule side) (vertex s) (vertex t) := by
    intro k;cases k
  exact fun e => e.elim (none s t) (none t s)
theorem realize {h} (side : Bool) (z : Bool → Addr h) (e : Equiv.Perm Pal) :
    ∃ f : Vtx h → Pal, Proper (network h side) f ∧ ∀ s,f (vertex s)=e (assign side z s) := by
  let emp : Empty → Color := Empty.elim
  exact ⟨CSP.paint (refs side) emp (assign side z) e,
    CSP.paint_valid (refs side) (rule side) emp _ e (assign_legal side z),fun _ => rfl⟩
theorem decode {h} (side : Bool) (f : Vtx h → Pal) (hf : Proper (network h side) f) :
    ∃ (e : Equiv.Perm Pal) (z : Bool → Addr h),∀ s,f (vertex s)=e (assign side z s) := by
  let emp : Empty → Color := Empty.elim
  let y (v : CSP.Aux (Signal h) (Signal h) 3) : Color := f (.inr v)
  have eq : Sum.elim emp y=f := by funext v;cases v with
                                    | inl i => exact i.elim
                                    | inr v => rfl
  have valid : CSP.valid (refs side) (rule side) (Sum.elim emp y) := eq.symm ▸ hf
  obtain ⟨e,a,sat,ident⟩ := CSP.classify (refs side) (rule side) emp y valid
  obtain ⟨z,rfl⟩ := legal_assign side a sat
  exact ⟨e,z,fun s => (congrFun eq (vertex s)).symm.trans (congrFun ident (vertex s))⟩
noncomputable def label (h : ℕ) : Fin (2^h) ≃ Addr h := Fintype.equivOfCardEq (by simp [Addr])
abbrev Lanes (h : ℕ) := BitPorts h ⊕ Fin 3
noncomputable def lanes (h : ℕ) : Fin (2*h+3) ≃ Lanes h := Fintype.equivOfCardEq (by simp [Lanes,BitPorts])
def lane {h : ℕ} : Lanes h → Signal h
  | .inl j => .inl j
  | .inr k => guard k
theorem lane_inj {h} : Function.Injective (@lane h) := by
  rintro (j|k) (j'|k') eq <;> simp_all [lane,guard]
noncomputable def addrPort {h} (u : Bool) (i : Fin (2^h)) : Vtx h := vertex (out u (label h i))
theorem bank_net {h} (side : Bool) : Bank (network h side) (addrPort false) (addrPort true) := by
  have inj (u : Bool) : Function.Injective (@addrPort h u) := by
    intro i j eq
    have a := v_inj eq
    simpa [out,(label h).injective.eq_iff] using a
  refine ⟨inj _,inj _,fun i j => ⟨?_,no_edge _ _ _⟩⟩
  intro eq
  have x:=v_inj eq
  simp [out] at x
noncomputable def matchPort {h} (i : Fin (2*h+3)) : Vtx h := vertex (lane (lanes h i))
theorem match_inj {h} : Function.Injective (@matchPort h) := v_inj.comp (lane_inj.comp (lanes h).injective)
end PEqualNP.Outside.L_lib_3348_aux.Address


namespace PEqualNP.Outside.L_lib_3348_aux.Address
open Finset
open scoped Classical
theorem guards_force : ∀ a : Pal → Pal,Function.Injective a →
    (∀ k:Fin 3,a (guardVal false k)≠guardVal true k) → ∀ c,a c=c := by
  unfold Function.Injective;decide +kernel
theorem same_perm {e g : Equiv.Perm Pal} (h : ∀ k,e (guardVal false k)≠g (guardVal true k)) : e=g := by
  let a := e.trans g.symm
  have guard (k) : a (guardVal false k)≠guardVal true k := by
    intro eq;apply h k
    exact (g.symm_apply_eq.mp eq)
  exact Equiv.ext fun c => g.symm_apply_eq.mp (guards_force a a.injective guard c)
theorem wire_sep : ∀ a b : Bool,wire false a≠wire true b ↔ a=b := by decide +kernel
theorem output_eq : ∀ a b : Bool,output false a=output true b ↔ a=true ∧ b=true := by decide +kernel
variable {h : ℕ}
noncomputable def picked (z : Bool → Addr h) : Fin (2^h) × Fin (2^h) := ((label h).symm (z false),(label h).symm (z true))
theorem data_test (side : Bool) (f : Vtx h → Pal) (e : Equiv.Perm Pal) (z : Bool → Addr h)
    (values : ∀ s,f (vertex s)=e (assign side z s)) (X : Finset (Fin (2^h) × Fin (2^h))) :
    DataOK (addrPort false) (addrPort true) X f ↔ picked z∈X := by
  have eq (i j : Fin (2^h)) : f (addrPort false i)=f (addrPort true j) ↔ (i,j)=picked z := by
    simp only [addrPort,values,e.injective.eq_iff,out,assign,output_eq,decide_eq_true_eq,
      picked,Prod.mk.injEq,Equiv.apply_eq_iff_eq_symm_apply]
  constructor
  · intro ok
    by_contra bad
    exact ok _ _ bad ((eq _ _).mpr rfl)
  · intro hit i j miss same
    exact miss ((eq _ _).mp same ▸ hit)
theorem consistent {f g : Vtx h → Pal} {e d : Equiv.Perm Pal} {z v : Bool → Addr h}
    (fv : ∀ s,f (vertex s)=e (assign false z s)) (gv : ∀ s,g (vertex s)=d (assign true v s))
    (sep : ∀ k,f (matchPort k)≠g (matchPort k)) : e=d ∧ z=v := by
  have all (j : Lanes h) : e (assign false z (lane j))≠d (assign true v (lane j)) := by
    have k:=sep ((lanes h).symm j)
    simpa [matchPort,fv,gv] using k
  have ed : e=d := same_perm (fun k => all (.inr k))
  subst d
  refine ⟨rfl,funext fun b => funext fun k => wire_sep _ _ |>.mp ?_⟩
  exact e.injective.ne_iff.mp (all (.inl (b,k)))
theorem aligned {f g : Vtx h → Pal} {e : Equiv.Perm Pal} {z : Bool → Addr h}
    (fv : ∀ s,f (vertex s)=e (assign false z s)) (gv : ∀ s,g (vertex s)=e (assign true z s)) :
    ∀ k,f (matchPort k)≠g (matchPort k) := by
  intro k
  simp only [matchPort,fv,gv,e.injective.ne_iff]
  cases t : lanes h k with
  | inl v => exact (wire_sep _ _).mpr rfl
  | inr j => exact (by decide +kernel : ∀ i : Fin 3,guardVal false i≠guardVal true i) j
theorem existsHost (h : ℕ) : HostOn (Vtx h) (2^h) (2*h+3) true := by
  classical
  refine ⟨network h false,network h true,addrPort false,addrPort true,addrPort false,addrPort true,
    matchPort,matchPort,bank_net _,bank_net _,match_inj,match_inj,?_,?_⟩
  · intro _ f g hf hg
    obtain ⟨e,z,fv⟩ := decode _ _ hf
    obtain ⟨d,v,gv⟩ := decode _ _ hg
    apply card_le_one.mpr
    intro p hp q hq
    have align (t : Equiv.Perm Pal) (sep : ∀ k,t (f (matchPort k))≠g (matchPort k)) : e.trans t=d :=
      (consistent (f:=t ∘ f) (e:=e.trans t) (fun s => congrArg t (fv s)) gv sep).1
    have eq := (align p (mem_filter.mp hp).2).trans (align q (mem_filter.mp hq).2).symm
    apply Equiv.ext;intro c;obtain ⟨k,rfl⟩:=e.surjective c
    exact DFunLike.congr_fun eq k
  · intro X Y;constructor
    · rintro ⟨f,g,hf,hg,dx,dy,sep⟩
      obtain ⟨e,z,fv⟩ := decode _ _ hf
      obtain ⟨d,v,gv⟩ := decode _ _ hg
      obtain ⟨rfl,rfl⟩:=consistent fv gv sep
      exact ⟨picked z,(data_test _ _ _ _ fv _).mp dx,(data_test _ _ _ _ gv _).mp dy⟩
    · rintro ⟨⟨i,j⟩,hx,hy⟩
      let z (b : Bool) : Addr h := if b then label h j else label h i
      have pz : picked z=(i,j) := by simp [picked,z]
      obtain ⟨f,hf,fv⟩ := realize false z (Equiv.refl _)
      obtain ⟨g,hg,gv⟩ := realize true z (Equiv.refl _)
      exact ⟨f,g,hf,hg,(data_test _ _ _ _ fv _).mpr (pz ▸ hx),
        (data_test _ _ _ _ gv _).mpr (pz ▸ hy),aligned fv gv⟩
end PEqualNP.Outside.L_lib_3348_aux.Address


namespace PEqualNP.Outside.L_lib_3348_aux.Address
open Finset PEqualNP.Outside.L_lib_3348_aux.Gadget
theorem geometric (h : ℕ) : (∑ d : Fin (h+1),2^d.val : ℕ)+1=2*2^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ d : Fin (h+1),2^d.val)+2^(h+1)+1=2*2^(h+1)
    omega
theorem vertex_bound (h : ℕ) : Fintype.card (Vtx h)≤(14*(1+Fintype.card (CSP.Table 3))+3)*2^h := by
  have geo : Fintype.card (Prefixes h)+1=2*2^h := by
    simpa [Prefixes,Fintype.card_sigma,Addr] using geometric h
  have step : h≤2^h := Nat.lt_two_pow_self.le
  have pos:=Nat.two_pow_pos h
  have size : Fintype.card (Signal h)≤14*2^h := by
    change Fintype.card (BitPorts h ⊕ ((Bool × Prefixes h) ⊕ ((Bool × Addr h) ⊕ Fin 3)))≤_
    simp only [BitPorts,Addr,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fun] at *
    omega
  have c : Fintype.card Color=3 := by decide
  have cnt (S J : Type) [Fintype S] [Fintype J] : Fintype.card (Empty ⊕ (S ⊕ (Color ⊕ (S × J)))) =
      Fintype.card S+(3+Fintype.card S*Fintype.card J) := by simp only [Fintype.card_sum,Fintype.card_empty,Fintype.card_prod,zero_add,c]
  have ar (s j k : ℕ) (hs : s≤14*k) (hk : 0<k) : s+(3+s*j)≤(14*(1+j)+3)*k := by
    nlinarith [Nat.mul_le_mul_right j hs]
  exact (cnt (Signal h) (CSP.Table 3)).le.trans (ar _ _ _ size pos)
end PEqualNP.Outside.L_lib_3348_aux.Address

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_3348 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ C : Nat, ∀ h : Nat, 0 < h →
  let K := 2^h
  let I := Fin K × Fin K
  let host := fun (n w : Nat) (unique : Bool) =>
    let V := Fin n
    let proper := fun (G : SimpleGraph V) (f : V → Fin 3) => ∀ u v, G.Adj u v → f u ≠ f v
    let bank := fun (G : SimpleGraph V) (a b : Fin K → V) =>
      Function.Injective a ∧ Function.Injective b ∧ ∀ i j, a i ≠ b j ∧ ¬ G.Adj (a i) (b j)
    let data := fun (a b : Fin K → V) (X : Finset I) (f : V → Fin 3) =>
      ∀ i j, (i,j) ∉ X → f (a i) ≠ f (b j)
    ∃ (G H : SimpleGraph V) (a b c d : Fin K → V) (l r : Fin w → V),
      bank G a b ∧ bank H c d ∧ Function.Injective l ∧ Function.Injective r ∧
      (unique = true → ∀ f g : V → Fin 3, proper G f → proper H g →
        ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter
          (fun p => ∀ i, p (f (l i)) ≠ g (r i))).card ≤ 1) ∧
      ∀ X Y : Finset I, (∃ f g : V → Fin 3,
        proper G f ∧ proper H g ∧ data a b X f ∧ data c d Y g ∧
        ∀ i, f (l i) ≠ g (r i)) ↔ ∃ u ∈ X, u ∈ Y
  (∃ n, n ≤ C*K ∧ host n (2*h+3) true) ∧
    (∀ n w, host n w true → 2*h+3 ≤ w) ∧
    (∀ n w, host n w false → 2*h+2 ≤ w)) := by
  classical
  let C := 14*(1+Fintype.card (PEqualNP.Outside.L_lib_3348_aux.Gadget.CSP.Table 3))+3
  refine ⟨C,fun h hh => ?_⟩
  let V:=PEqualNP.Outside.L_lib_3348_aux.Address.Vtx h
  intro K I host
  have toHost (n w : ℕ) (u : Bool) : host n w u ↔ PEqualNP.Outside.L_lib_3348_aux.HostOn (Fin n) K w u := by
    constructor <;> rintro ⟨G,H,a,b,c,d,l,r,ab,cd,li,ri,uniq,hit⟩
    all_goals
      refine ⟨G,H,a,b,c,d,l,r,ab,cd,li,ri,?_,hit⟩
      intro hu f g hf hg
      have one := uniq hu f g hf hg
      simp only [Finset.card_le_one,Finset.mem_filter,Finset.mem_univ,true_and] at one ⊢
      exact one
  simp only [toHost]
  change (∃ n,n≤C*K ∧ PEqualNP.Outside.L_lib_3348_aux.HostOn (Fin n) K (2*h+3) true) ∧
    (∀ n w,PEqualNP.Outside.L_lib_3348_aux.HostOn (Fin n) K w true → 2*h+3≤w) ∧
    (∀ n w,PEqualNP.Outside.L_lib_3348_aux.HostOn (Fin n) K w false → 2*h+2≤w)
  exact ⟨⟨Fintype.card V,PEqualNP.Outside.L_lib_3348_aux.Address.vertex_bound h,
    PEqualNP.Outside.L_lib_3348_aux.host_transport (Fintype.equivFin V) (PEqualNP.Outside.L_lib_3348_aux.Address.existsHost h)⟩,
    fun _ _ host => (PEqualNP.Outside.L_lib_3348_aux.lower hh host).2 rfl,
    fun _ _ host => (PEqualNP.Outside.L_lib_3348_aux.lower hh host).1⟩

