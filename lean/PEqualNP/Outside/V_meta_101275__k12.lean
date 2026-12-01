import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101275__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]

theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]

theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩

theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩

theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)

theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))

theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]

theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩

theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r

theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _

theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]

theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]

theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl

theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]

theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h

def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S

def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv

theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))

theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w

def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2

def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws

theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]

theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]

theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp

def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p

def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))

theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h

theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he

def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))

theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h

def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [←Nat.eq_of_beq_eq_true h]
    exact hP x hx
  · have e := hP x hx
    rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e
    rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega

theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3

abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop

def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
def cvr (u : Bool) (s v : Nat) : Nat :=
  bif u then Nat.xor v (Nat.shiftLeft v s) else Nat.xor v (Nat.land v (Nat.shiftLeft v s))
def covr (u : Bool) (s : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.lor (cvr u s v) (covr u s l)
def autoKill (u : Bool) (a b z : Nat) (ka kb : Bool) (q : Nat × Nat) : Bool :=
  !(Nat.beq (Nat.land q.2 (Nat.lor (cvr u q.1 z)
    (Nat.lor (bif ka then cvr u q.1 a else 0) (bif kb then cvr u q.1 b else 0)))) q.2)
def autoOK (T : Nat) (q : Nat × Nat) : Bool :=
  Nat.beq (Nat.land q.2 (Nat.xor T (Nat.land T (Nat.shiftLeft T q.1)))) q.2 && Nat.beq (Nat.mod q.2 (2^q.1)) 0
theorem cvr_bit (u : Bool) (s v x : Nat) (h : s ≤ x) : (cvr u s v).testBit x = !(same u (x,x-s) v) := by
  have e : (Nat.shiftLeft v s).testBit x = v.testBit (x-s) := by
    change (v <<< s).testBit x = _
    rw [Nat.testBit_shiftLeft]
    simp [h]
  cases u
  · change (Nat.xor v (Nat.land v (Nat.shiftLeft v s))).testBit x = _
    rw [tb_xor,tb_land,e]
    simp only [same,cond_false]
    cases v.testBit x <;> cases v.testBit (x-s) <;> rfl
  · change (Nat.xor v (Nat.shiftLeft v s)).testBit x = _
    rw [tb_xor,e]
    simp only [same,cond_true]
    cases v.testBit x <;> cases v.testBit (x-s) <;> rfl
theorem covr_bit (u : Bool) (s x : Nat) (h : s ≤ x) (l : List Nat) (hc : (covr u s l).testBit x = false) :
    l.all (same u (x,x-s)) = true := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    change (Nat.lor (cvr u s v) (covr u s l)).testBit x = false at hc
    rw [tb_lor,Bool.or_eq_false_iff,cvr_bit u s v x h] at hc
    simp only [List.all_cons,Bool.and_eq_true]
    exact ⟨by simpa using hc.1,ih hc.2⟩
def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
theorem frc_eq {α : Type} (z : Nat) (k : Nat → α) : frc z k = k z := by cases z <;> rfl
def fL {α : Type} : List Nat → (List Nat → α) → α
  | [],k => k []
  | x::l,k => frc x fun x => fL l fun l => k (x::l)
theorem fL_eq {α : Type} (l : List Nat) (k : List Nat → α) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fL,frc_eq,ih]
def fR (u : Bool) (rest : List Nat) : List (Nat × Nat) → (List (Nat × Nat) → Bool) → Bool
  | [],c => c []
  | q::l,c => frc (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))) fun m =>
      bif Nat.beq m 0 then fR u rest l c else fR u rest l fun L => c ((q.1,m)::L)
def RP (u : Bool) (T : Nat) (rest : List Nat) (q : Nat × Nat) : Prop :=
  ∀ x, q.2.testBit x = true → q.1 ≤ x ∧ T.testBit x = true ∧ T.testBit (x-q.1) = false ∧ rest.all (same u (x,x-q.1)) = true
theorem auto_bits {T s m : Nat} (hT : autoOK T (s,m) = true) (x : Nat) (hx : m.testBit x = true) :
    s ≤ x ∧ T.testBit x = true ∧ T.testBit (x-s) = false := by
  simp only [autoOK,Bool.and_eq_true] at hT
  have hm := Nat.eq_of_beq_eq_true hT.1
  have hz := Nat.eq_of_beq_eq_true hT.2
  have sx : s ≤ x := by
    by_contra! hlt
    have e : (m % 2^s).testBit x = true := by
      rw [Nat.testBit_mod_two_pow]
      simp [hlt,hx]
    have hz' : m % 2^s = 0 := hz
    rw [hz',Nat.zero_testBit] at e
    exact Bool.noConfusion e
  have hb : (Nat.land m (Nat.xor T (Nat.land T (Nat.shiftLeft T s)))).testBit x = true := by rw [hm]; exact hx
  rw [tb_land,tb_xor,tb_land,hx] at hb
  have es : (Nat.shiftLeft T s).testBit x = T.testBit (x-s) := by
    change (T <<< s).testBit x = _
    rw [Nat.testBit_shiftLeft]
    simp [sx]
  rw [es] at hb
  have t1 : T.testBit x = true := by
    cases h1 : T.testBit x
    · rw [h1] at hb; simp at hb
    · rfl
  refine ⟨sx,t1,?_⟩
  cases h2 : T.testBit (x-s)
  · rfl
  · rw [t1,h2] at hb; simp at hb
theorem fR_ok {u : Bool} {T : Nat} {rest : List Nat} {l : List (Nat × Nat)} {c : List (Nat × Nat) → Bool}
    (hl : ∀ q ∈ l, autoOK T q = true) (h : fR u rest l c = true) : ∃ A, c A = true ∧ ∀ q ∈ A, RP u T rest q := by
  induction l generalizing c with
  | nil => exact ⟨[],h,by simp⟩
  | cons q l ih =>
    simp only [fR,frc_eq] at h
    have hl' : ∀ q ∈ l, autoOK T q = true := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    cases hb : Nat.beq (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))) 0
    · rw [hb,cond_false] at h
      obtain ⟨A,h1,h2⟩ := ih hl' h
      refine ⟨_,h1,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · intro x hx
        change (Nat.xor q.2 (Nat.land q.2 (covr u q.1 rest))).testBit x = true at hx
        rw [tb_xor,tb_land] at hx
        have m1 : q.2.testBit x = true := by
          cases h1 : q.2.testBit x
          · rw [h1] at hx; simp at hx
          · rfl
        have m2 : (covr u q.1 rest).testBit x = false := by
          cases h2 : (covr u q.1 rest).testBit x
          · rfl
          · rw [m1,h2] at hx; simp at hx
        obtain ⟨a1,a2,a3⟩ := auto_bits (s:=q.1) (m:=q.2) (hl q (by simp)) x m1
        exact ⟨a1,a2,a3,covr_bit u q.1 x a1 rest m2⟩
      · exact h2 r hr
    · rw [hb,cond_true] at h
      exact ih hl' h
theorem auto_sound {u T k rest a b o ka kb q} (lt : T < 2^128) (hT : RP u T rest q)
    (h : autoKill u a b (nb o a b) ka kb q = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨s,m⟩ := q
  simp only [autoKill,Bool.not_eq_true'] at h
  have ex : ∃ x, m.testBit x = true ∧ (Nat.lor (cvr u s (nb o a b))
      (Nat.lor (bif ka then cvr u s a else 0) (bif kb then cvr u s b else 0))).testBit x = false := by
    by_contra hne
    push Not at hne
    have eq : Nat.land m (Nat.lor (cvr u s (nb o a b))
      (Nat.lor (bif ka then cvr u s a else 0) (bif kb then cvr u s b else 0))) = m := by
      apply Nat.eq_of_testBit_eq
      intro x
      rw [tb_land]
      cases hx : m.testBit x
      · rfl
      · have := hne x hx
        rw [Bool.ne_false_iff] at this
        rw [this]
        rfl
    rw [eq,Nat.beq_refl] at h
    exact Bool.noConfusion h
  obtain ⟨x,hx,hc⟩ := ex
  obtain ⟨sx,t1,t2,r⟩ := hT x hx
  have x1 : x < 128 := by
    by_contra! hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) hge))
    rw [this] at t1
    exact Bool.noConfusion t1
  rw [tb_lor,tb_lor,Bool.or_eq_false_iff,Bool.or_eq_false_iff] at hc
  obtain ⟨c2,c3,c4⟩ := hc
  apply sep_sound (p:=(x,x-s))
  · simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true']
    exact ⟨⟨⟨x1,by omega⟩,t1⟩,t2⟩
  · rw [cvr_bit u s _ x sx] at c2
    simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
    refine ⟨⟨⟨by simpa using c2,?_⟩,?_⟩,r⟩
    · cases ka
      · exact Or.inl rfl
      · rw [cond_true,cvr_bit u s _ x sx] at c3
        exact Or.inr (by simpa using c3)
    · cases kb
      · exact Or.inl rfl
      · rw [cond_true,cvr_bit u s _ x sx] at c4
        exact Or.inr (by simpa using c4)
abbrev Tabs := List CutV × List (Nat × Nat) × List KwD × List (Nat × Nat)
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.seps (t : Tabs) : List (Nat × Nat) := t.2.1
def Tabs.kws (t : Tabs) : List KwD := t.2.2.1
def Tabs.perms (t : Tabs) : List (Nat × Nat) := t.2.2.2
def hintOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 124 then (match t.cuts[i]? with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i 142 then (match t.seps[i-124]? with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt i 192 then (match t.kws[i-142]? with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
  else next.any (beqL (kidN rest a b z ka kb))
def cut2 (u : Bool) (k a b z : Nat) (ka kb : Bool) (q : CutV × Nat) : Bool :=
  keepB u q.1.1 q.1.2.2.2 ka a && keepB u q.1.1 q.1.2.2.2 kb b &&
  (bif av u q.1.1 q.1.2.2.2 z then
    Nat.blt (Nat.add k q.1.2.2.1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b))))
  else av u q.1.1 q.1.2.2.2 a && av u q.1.1 q.1.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k q.1.2.2.1) 1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b)))))
def sep2 (u : Bool) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b)
def fH (u : Bool) (t : Tabs) (rest : List Nat) : List Nat → (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool
  | [],c => c [] [] []
  | i::l,c => bif Nat.blt i 124 then (match t.cuts[i]? with
      | some q => bif rest.all (av u q.1 q.2.2.2) then
          frc (sumc q.1 rest) fun m => fH u t rest l fun x y z => c ((q,m)::x) y z
        else fH u t rest l c
      | none => fH u t rest l c)
    else bif Nat.blt i 142 then (match t.seps[i-124]? with
      | some q => bif rest.all (same u q) then fH u t rest l fun x y z => c x (q::y) z else fH u t rest l c
      | none => fH u t rest l c)
    else fH u t rest l fun x y z => c x y (i::z)
theorem fH_ok {u : Bool} {t : Tabs} {rest : List Nat} {l : List Nat} {c} (h : fH u t rest l c = true) :
    ∃ x y z, c x y z = true ∧ (∀ q ∈ x, q.1 ∈ t.cuts ∧ rest.all (av u q.1.1 q.1.2.2.2) = true ∧ q.2 = sumc q.1.1 rest) ∧
      (∀ q ∈ y, q ∈ t.seps ∧ rest.all (same u q) = true) := by
  induction l generalizing c with
  | nil => exact ⟨[],[],[],h,by simp,by simp⟩
  | cons i l ih =>
    unfold fH at h
    cases h1 : Nat.blt i 124
    · rw [h1,cond_false] at h
      cases h2 : Nat.blt i 142
      · rw [h2,cond_false] at h
        obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
        exact ⟨x,y,i::z,g1,g2,g3⟩
      · rw [h2,cond_true] at h
        cases hg : t.seps[i-124]? with
        | none => rw [hg] at h; exact ih h
        | some q =>
          rw [hg] at h
          cases hr : rest.all (same u q)
          · simp only [hr,cond_false] at h; exact ih h
          · simp only [hr,cond_true] at h
            obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
            refine ⟨x,q::y,z,g1,g2,?_⟩
            intro r hr'
            rcases List.mem_cons.mp hr' with rfl | hr'
            · exact ⟨List.mem_of_getElem? hg,hr⟩
            · exact g3 r hr'
    · rw [h1,cond_true] at h
      cases hg : t.cuts[i]? with
      | none => rw [hg] at h; exact ih h
      | some q =>
        rw [hg] at h
        cases hr : rest.all (av u q.1 q.2.2.2)
        · simp only [hr,cond_false] at h; exact ih h
        · simp only [hr,cond_true,frc_eq] at h
          obtain ⟨x,y,z,g1,g2,g3⟩ := ih h
          refine ⟨(q,sumc q.1 rest)::x,y,z,g1,?_,g3⟩
          intro r hr'
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨List.mem_of_getElem? hg,hr,rfl⟩
          · exact g2 r hr'
def kidOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  A.any (autoKill u a b z kk.1 kk.2) || y.any (sep2 u a b z kk.1 kk.2) || x.any (cut2 u k a b z kk.1 kk.2) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => fR u rest t.perms fun A => fH u t rest hints fun x y h =>
  (opsOf u).all fun o => frc (nb o a b) fun z =>
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t rest A x y h a b z)
def allZip (f : Nat × Nat × List Nat → List Nat → Bool) : List (Nat × Nat × List Nat) → List (List Nat) → Bool
  | [],_ => true
  | p::ps,[] => f p [] && allZip f ps []
  | p::ps,h::hs => f p h && allZip f ps hs
theorem allZip_ok {f ps hs} (h : allZip f ps hs = true) : ∀ p ∈ ps, ∃ x, f p x = true := by
  induction ps generalizing hs with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    cases hs with
    | nil =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
    | cons x hs =>
      simp only [allZip,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_,h.1⟩
      · exact ih h.2 p hp
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (st : StD) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  allZip (pairOK u k next t st.1) (pairs st.1) st.2
def levelOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  D.all (stOK u T t k next)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.seps.all (sepOK T) = true ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (autoOK T) = true
theorem TabsP.c {u R T t} (h : TabsP u R T t) : ∀ c ∈ t.cuts, CutP u R T c := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.all (sepOK T) = true := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.all (kwOK T) = true := h.2.2.1
theorem TabsP.p {u R T t} (h : TabsP u R T t) : t.perms.all (autoOK T) = true := h.2.2.2
def LevelN (u : Bool) (T k : Nat) (D : List StD) : Prop :=
  ∀ st ∈ D, Impossible u (W T) k (st.1.map W).toFinset
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1

theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x0,hx0⟩ := allZip_ok hz p hp
  simp only [pairOK,frc_eq,fL_eq] at hx0
  obtain ⟨A,hA,hAP⟩ := fR_ok (T:=T) (fun q hq => List.all_eq_true.mp ht.p q hq) hx0
  obtain ⟨cx,cy,x,hx,hcx,hcy⟩ := fH_ok hA

  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,if_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with (((hk | hk) | hk) | hk) | hk
    rotate_left
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      exact auto_sound b.lt (hAP q hq) ha
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      obtain ⟨g1,g2⟩ := hcy q hq
      refine sep_sound (List.all_eq_true.mp ht.s q g1) ?_
      simp only [sepEval,Bool.and_eq_true]
      simp only [sep2,Bool.and_eq_true] at ha
      exact ⟨ha,g2⟩
    · obtain ⟨q,hq,ha⟩ := List.any_eq_true.mp hk
      obtain ⟨g1,g2,g3⟩ := hcx q hq
      refine cut_sound (ht.c q.1 g1) (opk ho4) nk ?_
      unfold cut2 at ha
      unfold cutEval
      rw [g2,Bool.true_and,←g3]
      exact ha
    rotate_left
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [cond_true,cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h1 : Nat.blt i 124
      · rw [h1,cond_false] at hi
        cases h2 : Nat.blt i 142
        · rw [h2,cond_false] at hi
          cases h3 : Nat.blt i 192
          · rw [h3,cond_false] at hi
            obtain ⟨s,hs',e⟩ := List.any_eq_true.mp hi
            rw [←kid_fin,beqL_ok e]
            exact hn s hs'
          · rw [h3,cond_true] at hi
            cases hg : t.kws[i-142]? with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (List.all_eq_true.mp ht.k q (List.mem_of_getElem? hg)) hkw
        · rw [h2,cond_true] at hi
          cases hg : t.seps[i-124]? with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (List.all_eq_true.mp ht.s q (List.mem_of_getElem? hg)) hi
      · rw [h1,cond_true] at hi
        cases hg : t.cuts[i]? with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some q =>
          rw [hg] at hi
          exact cut_sound (ht.c q (List.mem_of_getElem? hg)) (opk ho4) nk hi
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r

def bo (a b : Bool) : Bool := Bool.rec b true a
def bn (a b : Bool) : Bool := Bool.rec false b a
def bi {α : Type} (c : Bool) (a b : α) : α := Bool.rec b a c
theorem bo_eq (a b : Bool) : bo a b = (a || b) := by cases a <;> rfl
theorem bn_eq (a b : Bool) : bn a b = (a && b) := by cases a <;> rfl
theorem bi_eq {α : Type} (c : Bool) (a b : α) : bi c a b = bif c then a else b := by cases c <;> rfl
def anyF {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec false (fun x _ ih => Bool.rec ih true (p x)) l
def allF {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec true (fun x _ ih => Bool.rec false ih (p x)) l
theorem anyF_eq {α : Type} (p : α → Bool) (l : List α) : anyF p l = l.any p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec (anyF p l) true (p x) : Bool) = _
    rw [ih,List.any_cons]
    cases p x <;> rfl
theorem allF_eq {α : Type} (p : α → Bool) (l : List α) : allF p l = l.all p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec false (allF p l) (p x) : Bool) = _
    rw [ih,List.all_cons]
    cases p x <;> rfl
def tb (v p : Nat) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight v p)) 1
theorem tb_eq (v p : Nat) : tb v p = v.testBit p := by
  change Nat.beq (1 &&& (v >>> p)) 1 = (1 &&& (v >>> p) != 0)
  rw [Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (v >>> p) with h | h <;> rw [h] <;> rfl
def sameF (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bi u (Bool.rec (Bool.rec true false (tb v p.2)) (tb v p.2) (tb v p.1)) (Bool.rec true (tb v p.2) (tb v p.1))
theorem sameF_eq : sameF = same := by
  funext u p v
  simp only [sameF,same,tb_eq,bi_eq]
  cases u <;> cases v.testBit p.1 <;> cases v.testBit p.2 <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  frc (Nat.land v d) fun m => bo (Nat.beq m 0) (bo (Nat.beq m d)
    (anyF (fun x => bo (Nat.beq x m) (bn u (Nat.beq x (Nat.xor d m)))) P))
theorem avF_eq : avF = av := by
  funext u d P v
  simp only [avF,av,frc_eq,bo_eq,bn_eq,anyF_eq,Bool.or_assoc]
def cnF (d v : Nat) : Nat := frc (Nat.land v d) fun m => bi (bo (Nat.beq m 0) (Nat.beq m d)) 1 0
theorem cnF_eq : cnF = cn := by
  funext d v
  simp only [cnF,cn,frc_eq,bo_eq,bi_eq]
def sumcF (d : Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.add (cnF d v) ih) l
theorem sumcF_eq : sumcF = sumc := by
  funext d l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.add (cnF d v) (sumcF d l) = Nat.add (cn d v) (sumc d l)
    rw [ih,cnF_eq]
def cvrF (u : Bool) (s v : Nat) : Nat := bi u (Nat.xor v (Nat.shiftLeft v s)) (Nat.xor v (Nat.land v (Nat.shiftLeft v s)))
theorem cvrF_eq : cvrF = cvr := by
  funext u s v
  simp only [cvrF,cvr,bi_eq]
def covrF (u : Bool) (s : Nat) (l : List Nat) : Nat := List.rec 0 (fun v _ ih => Nat.lor (cvrF u s v) ih) l
theorem covrF_eq : covrF = covr := by
  funext u s l
  induction l with
  | nil => rfl
  | cons v l ih =>
    change Nat.lor (cvrF u s v) (covrF u s l) = Nat.lor (cvr u s v) (covr u s l)
    rw [ih,cvrF_eq]
def autoKillF (u : Bool) (a b z : Nat) (ka kb : Bool) (q : Nat × Nat) : Bool :=
  Bool.rec true false (Nat.beq (Nat.land q.2 (Nat.lor (cvrF u q.1 z)
    (Nat.lor (bi ka (cvrF u q.1 a) 0) (bi kb (cvrF u q.1 b) 0)))) q.2)
theorem autoKillF_eq : autoKillF = autoKill := by
  funext u a b z ka kb q
  simp only [autoKillF,autoKill,bi_eq,cvrF_eq]
  cases Nat.beq (Nat.land q.2 (Nat.lor (cvr u q.1 z)
    (Nat.lor (bif ka then cvr u q.1 a else 0) (bif kb then cvr u q.1 b else 0)))) q.2 <;> rfl
def cut2F (u : Bool) (k a b z : Nat) (ka kb : Bool) (q : CutV × Nat) : Bool :=
  bn (bi ka (avF u q.1.1 q.1.2.2.2 a) true) (bn (bi kb (avF u q.1.1 q.1.2.2.2 b) true)
  (bi (avF u q.1.1 q.1.2.2.2 z)
    (Nat.blt (Nat.add k q.1.2.2.1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cnF q.1.1 z)) (Nat.add (bi ka (cnF q.1.1 a) 0) (bi kb (cnF q.1.1 b) 0)))))
    (bn (avF u q.1.1 q.1.2.2.2 a) (bn (avF u q.1.1 q.1.2.2.2 b)
    (Nat.blt (Nat.add (Nat.add k q.1.2.2.1) 1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cnF q.1.1 z)) (Nat.add (bi ka (cnF q.1.1 a) 0) (bi kb (cnF q.1.1 b) 0)))))))))
theorem cut2F_eq : cut2F = cut2 := by
  funext u k a b z ka kb q
  simp only [cut2F,cut2,keepB,keepC,bn_eq,bi_eq,avF_eq,cnF_eq,Bool.and_assoc]
def sep2F (u : Bool) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  bn (sameF u p z) (bn (bi ka (sameF u p a) true) (bi kb (sameF u p b) true))
theorem sep2F_eq : sep2F = sep2 := by
  funext u a b z ka kb p
  simp only [sep2F,sep2,bn_eq,bi_eq,sameF_eq]
  cases ka <;> cases kb <;> simp [Bool.and_assoc]
def atF {α β : Type} (l : List α) (n : β) (s : α → β) : Nat → β :=
  List.rec (motive := fun _ => Nat → β) (fun _ => n) (fun x _ ih i => Bool.rec (ih (Nat.pred i)) (s x) (Nat.beq i 0)) l
theorem atF_eq {α β : Type} (l : List α) (n : β) (s : α → β) (i : Nat) :
    atF l n s i = match l[i]? with | some c => s c | none => n := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih =>
    change (Bool.rec (atF l n s (Nat.pred i)) (s x) (Nat.beq i 0) : β) = _
    cases i with
    | zero => rfl
    | succ i =>
      change atF l n s i = _
      rw [ih,List.getElem?_cons_succ]
def fRF (u : Bool) (rest : List Nat) (l : List (Nat × Nat)) : (List (Nat × Nat) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun c => c [])
    (fun q _ ih c => frc (Nat.xor q.2 (Nat.land q.2 (covrF u q.1 rest))) fun m =>
      bi (Nat.beq m 0) (ih c) (ih fun L => c ((q.1,m)::L))) l
theorem fRF_eq : fRF = fR := by
  funext u rest l c
  induction l generalizing c with
  | nil => rfl
  | cons q l ih =>
    change frc (Nat.xor q.2 (Nat.land q.2 (covrF u q.1 rest))) (fun m =>
      bi (Nat.beq m 0) (fRF u rest l c) (fRF u rest l fun L => c ((q.1,m)::L))) = _
    simp only [fR,frc_eq,bi_eq,covrF_eq,ih]
def fHF (u : Bool) (t : Tabs) (rest : List Nat) (l : List Nat) :
    (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List (CutV × Nat) → List (Nat × Nat) → List Nat → Bool) → Bool) (fun c => c [] [] [])
    (fun i _ ih c => bi (Nat.blt i 124)
      (atF t.cuts (ih c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => ih fun x y z => c ((q,m)::x) y z) (ih c)) i)
      (bi (Nat.blt i 142)
        (atF t.seps (ih c) (fun q => bi (allF (sameF u q) rest) (ih fun x y z => c x (q::y) z) (ih c)) (Nat.sub i 124))
        (ih fun x y z => c x y (i::z)))) l
theorem fHF_eq : fHF = fH := by
  funext u t rest l c
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    change bi (Nat.blt i 124)
      (atF t.cuts (fHF u t rest l c) (fun q => bi (allF (avF u q.1 q.2.2.2) rest)
        (frc (sumcF q.1 rest) fun m => fHF u t rest l fun x y z => c ((q,m)::x) y z) (fHF u t rest l c)) i)
      (bi (Nat.blt i 142)
        (atF t.seps (fHF u t rest l c) (fun q => bi (allF (sameF u q) rest) (fHF u t rest l fun x y z => c x (q::y) z) (fHF u t rest l c)) (Nat.sub i 124))
        (fHF u t rest l fun x y z => c x y (i::z))) = _
    have es : Nat.sub i 124 = i - 124 := rfl
    rw [es]
    simp only [atF_eq,bi_eq,allF_eq,avF_eq,sameF_eq,sumcF_eq,ih]
    rw [fH]
    cases t.cuts[i]? <;> cases t.seps[i-124]? <;> rfl
def keyOf (l : List Nat) : Nat := List.rec 0 (fun x _ ih => Nat.add x ih) l
def hintF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bi (Nat.blt i 192) (hintOK u k [] t rest a b z ka kb i)
    (fL (kidN rest a b z ka kb) fun kd => frc (keyOf kd) fun key => anyF (fun q => bn (Nat.beq q.1 key) (beqL kd q.2)) nk)
def withKey (l : List Nat) : Nat × List Nat := (keyOf l,l)
theorem key_any (kd : List Nat) (next : List (List Nat)) :
    (next.map withKey).any (fun q => Nat.beq q.1 (keyOf kd) && beqL kd q.2) = next.any (beqL kd) := by
  induction next with
  | nil => rfl
  | cons l next ih =>
    rw [List.map_cons,List.any_cons,List.any_cons,ih]
    congr 1
    change (Nat.beq (keyOf l) (keyOf kd) && beqL kd l) = beqL kd l
    cases h : beqL kd l
    · simp
    · rw [beqL_ok h,Nat.beq_refl]
      rfl
theorem hintF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) :
    hintF u k (next.map withKey) t rest a b z ka kb i = hintOK u k next t rest a b z ka kb i := by
  unfold hintF
  rw [bi_eq]
  cases h : Nat.blt i 192
  · have g : ¬ i < 192 := by
      intro g
      rw [← Nat.blt_eq] at g
      rw [g] at h
      exact Bool.noConfusion h
    have h1 : Nat.blt i 124 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    have h2 : Nat.blt i 142 = false := by
      rw [Bool.eq_false_iff]
      intro g'
      rw [Nat.blt_eq] at g'
      omega
    unfold hintOK
    rw [h1,h2,h]
    simp only [cond_false,fL_eq,frc_eq,anyF_eq,bn_eq,key_any]
  · unfold hintOK
    rw [h]
    simp only [cond_true]
def kidF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (rest : List Nat) (rl : Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  bo (Nat.blt k (Nat.add (Nat.add rl (Nat.add (bl kk.1) (bl kk.2))) 0))
  (bo (anyF (autoKillF u a b z kk.1 kk.2) A) (bo (anyF (sep2F u a b z kk.1 kk.2) y) (bo (anyF (cut2F u k a b z kk.1 kk.2) x)
  (anyF (hintF u k nk t rest a b z kk.1 kk.2) hints))))
def pairF (u : Bool) (k : Nat) (nk : List (Nat × List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  frc p.1 fun a => frc p.2.1 fun b => fL p.2.2 fun rest => frc rest.length fun rl => fRF u rest t.perms fun A => fHF u t rest hints fun x y h =>
  allF (fun o => frc (nb o a b) fun z =>
    bo (anyF (fun x => Nat.beq x z) s) (bo (Nat.beq z 0) (bo (Nat.beq z full)
      (allF (kidF u k nk t rest rl A x y h a b z) keeps)))) (opsOf u)
theorem kidF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (rest : List Nat) (A : List (Nat × Nat))
    (x : List (CutV × Nat)) (y : List (Nat × Nat)) (hints : List Nat) (a b z : Nat) :
    kidF u k (next.map withKey) t rest rest.length A x y hints a b z = kidOK u k next t rest A x y hints a b z := by
  funext kk
  have e : hintF u k (next.map withKey) t rest a b z kk.1 kk.2 = hintOK u k next t rest a b z kk.1 kk.2 := by
    funext i
    exact hintF_eq u k next t rest a b z kk.1 kk.2 i
  simp only [kidF,kidOK,bo_eq,anyF_eq,autoKillF_eq,sep2F_eq,cut2F_eq,e,Bool.or_assoc]
theorem pairF_eq (u : Bool) (k : Nat) (next : List (List Nat)) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) :
    pairF u k (next.map withKey) t s p hints = pairOK u k next t s p hints := by
  simp only [pairF,pairOK,frc_eq,fL_eq,fRF_eq,fHF_eq,allF_eq,anyF_eq,bo_eq,kidF_eq,mem1,Bool.or_assoc]
def fC {α : Type} : List CutV → (List CutV → α) → α
  | [],k => k []
  | c::l,k => frc c.1 fun d => frc c.2.1 fun L => frc c.2.2.1 fun p => fL c.2.2.2 fun P => fC l fun l => k ((d,L,p,P)::l)
theorem fC_eq {α : Type} (l : List CutV) (k : List CutV → α) : fC l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fC,frc_eq,fL_eq,ih]
def fN {α : Type} : List (List Nat) → (List (Nat × List Nat) → α) → α
  | [],k => k []
  | l::ls,k => fL l fun l => frc (keyOf l) fun q => fN ls fun r => k ((q,l)::r)
theorem fN_eq {α : Type} (l : List (List Nat)) (k : List (Nat × List Nat) → α) : fN l k = k (l.map withKey) := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fN,fL_eq,frc_eq,ih,List.map_cons,withKey]
def stF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (nk : List (Nat × List Nat)) (st : StD) : Bool :=
  fL st.1 fun s => asc s && !(mem1 T s) && allZip (pairF u k nk t s) (pairs s) st.2
def levelF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : List (List Nat)) (D : List StD) : Bool :=
  fC t.cuts fun c => fN next fun nk => allF (stF u T (c,t.2) k nk) D
theorem levelF_ok {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} {D : List StD}
    (h : levelF u T t k next D = true) : levelOK u T t k next D = true := by
  have e : ∀ s : List Nat, pairF u k (next.map withKey) t s = pairOK u k next t s := by
    intro s
    funext p hints
    exact pairF_eq u k next t s p hints
  have e2 : stF u T t k (next.map withKey) = stOK u T t k next := by
    funext st
    simp only [stF,stOK,fL_eq,e]
  simp only [levelF,fC_eq,fN_eq,allF_eq] at h
  change D.all (stF u T t k (next.map withKey)) = true at h
  rw [e2] at h
  exact h
theorem levelStep {u R T E t k D' D} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelN u T k D') (h : levelOK u T t k (D'.map Prod.fst) D = true) : LevelN u T (k+1) D := by
  intro st hst
  refine stStep hB ht ?_ (List.all_eq_true.mp h st hst)
  intro s hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  exact hI q hq
theorem chunks {u : Bool} {T : Nat} {t : Tabs} {k : Nat} {next : List (List Nat)} (c : Nat) (D : List StD) (n : Nat) (hc : 0 < c)
    (hl : Nat.ble D.length (n*c) = true)
    (h : ∀ i, i < n → levelOK u T t k next ((D.drop (i*c)).take c) = true) : levelOK u T t k next D = true := by
  rw [levelOK,List.all_eq_true]
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have hl' := Nat.le_of_ble_eq_true hl
  have hi : j / c < n := by
    rw [Nat.div_lt_iff_lt_mul hc]
    omega
  refine List.all_eq_true.mp (h _ hi) _ ?_
  have hm : j / c * c + j % c = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j c
  have hmod := Nat.mod_lt j hc
  refine List.mem_of_getElem? (i := j % c) ?_
  rw [List.getElem?_take_of_lt hmod,List.getElem?_drop,hm]
  exact List.getElem?_eq_getElem hj
theorem lowSearch {u R T E K D} (hB : baseOK T R E = true) (hI : LevelN u T K D)
    (h : (D.map Prod.fst).contains (R.map xN) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨q,hq,e⟩ := List.mem_map.mp h
  have := hI q hq
  rw [e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this


def nth : List Nat → Nat → Nat
  | [],_ => 0
  | x::l,i => bif Nat.beq i 0 then x else nth l (Nat.pred i)
def rv {α : Type} (x : Nat) (k : Nat → Nat → α) : α :=
  frc (Nat.mod x 16) fun a => bif Nat.blt a 8 then k a (Nat.div x 16) else
    frc (Nat.mod (Nat.div x 16) 16) fun b => bif Nat.blt b 8 then k (Nat.add (Nat.sub a 8) (Nat.mul 8 b)) (Nat.div x 256) else
      k (Nat.add (Nat.add (Nat.sub a 8) (Nat.mul 8 (Nat.sub b 8))) (Nat.mul 64 (Nat.mod (Nat.div x 256) 16))) (Nat.div x 4096)
def rdS (P d : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0,_,_ => []
  | f+1,x,acc => frc x fun x => bif Nat.beq x 0 then [] else rv x fun v y =>
      frc v fun v => bif Nat.beq v 0 then acc :: rdS P d f y d else frc (nth P (Nat.pred v)) fun h => rdS P d f y (h :: acc)

def w0 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccccccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def w4 : Nat := 0x88888888888888888888888888888888
def w5 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w6 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def w7 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w8 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def w9 : Nat := 0xf000f000f000f000f000f000f000f000
def wa : Nat := 0x80808080808080808080808080808080
def wb : Nat := 0x70707070707070707070707070707070
def wc : Nat := 0x88008800880088008800880088008800
def wd : Nat := 0x77007700770077007700770077007700
def we : Nat := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def wf : Nat := 0xa000a000a000a000a000a000a000a000
def wg0 : Nat := 0x5f005f005f005f005f005f005f005f00
def wh : Nat := 0x44cc44cc44cc44cc44cc44cc44cc44cc
def wi : Nat := 0x50f050f050f050f050f050f050f050f0
def wj : Nat := 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def wk : Nat := 0xc000c000c000c000c000c000c000c000
def wl : Nat := 0x3f003f003f003f003f003f003f003f00
def wm : Nat := 0x22aa22aa22aa22aa22aa22aa22aa22aa
def wn : Nat := 0x30f030f030f030f030f030f030f030f0
def wo : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def wp : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def wq : Nat := 0x7f007f007f007f007f007f007f007f00
def wr : Nat := 0x70f070f070f070f070f070f070f070f0
def ws : Nat := 0x4ccc4ccc4ccc4ccc4ccc4ccc4ccc4ccc
def wt : Nat := 0x2aaa2aaa2aaa2aaa2aaa2aaa2aaa2aaa
def wu : Nat := 0xffff0000ffff0000ffff0000ffff0000
def wv : Nat := 0xff000000ff000000ff000000ff000000
def ww : Nat := 0xffffff00ffffff00ffffff00ffffff00
def wx : Nat := 0xff000000ff000000ff000000ff00
def wy : Nat := 0xff000000ff000000ff000000ff0000
def wz : Nat := 0xcccccc00cccccc00cccccc00cccccc
def wA : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f0
def wB : Nat := 0xcccccc00cccccc00cccccc00cccccc00
def wC : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000
def wD : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def wE : Nat := 0x22222222222222222222222222222222
def wF : Nat := 0x44444444444444444444444444444444
def wG : Nat := 0xfafafafafafafafafafafafafafafafa
def wH : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def wI : Nat := 0x50505050505050505050505050505050
def wJ : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa
def wK : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def wL : Nat := 0x55005500550055005500550055005500
def wM : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def wN : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def wO : Nat := 0x30303030303030303030303030303030
def wP : Nat := 0xffccffccffccffccffccffccffccffcc
def wQ : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc
def wR : Nat := 0x33003300330033003300330033003300
def wS : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0
def wT : Nat := 0xf000f000f000f000f000f000f000f0
def wU : Nat := 0xf000f000f000f000f000f000f000f00
def wV : Nat := 0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def wW : Nat := 0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def wX : Nat := 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def wY : Nat := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def wZ : Nat := 0xcececececececececececececececece
def w10 : Nat := 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w11 : Nat := 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w12 : Nat := 0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w13 : Nat := 0xeecceecceecceecceecceecceecceecc
def w14 : Nat := 0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w15 : Nat := 0xcc88cc88cc88cc88cc88cc88cc88cc88
def w16 : Nat := 0x33223322332233223322332233223322
def w17 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w18 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w19 : Nat := 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w1a : Nat := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w1b : Nat := 0xbabababababababababababababababa
def w1c : Nat := 0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w1d : Nat := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w1e : Nat := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w1f : Nat := 0xaa88aa88aa88aa88aa88aa88aa88aa88
def w1g : Nat := 0x55445544554455445544554455445544
def w1h : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w1i : Nat := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w1j : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w1k : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc
def w1l : Nat := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w1m : Nat := 0x55505550555055505550555055505550
def w1n : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w1o : Nat := 0x33303330333033303330333033303330
def w1p : Nat := 0x66666666666666666666666666666666
def w1q : Nat := 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w1r : Nat := 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w1s : Nat := 0xffffffff00000000ffffffff00000000
def w1t : Nat := 0x55555555000000005555555500000000
def w1u : Nat := 0xcccc0000cccc0000cccc0000cccc0000
def w1v : Nat := 0xcccccccc00000000cccccccc00000000
def w1w : Nat := 0xcccccccc00000000cccccccc
def w1x : Nat := 0xf0f00000f0f00000f0f00000f0f00000
def w1y : Nat := 0xf0f0f0f000000000f0f0f0f000000000
def w1z : Nat := 0xf0f0f0f000000000f0f0f0f0
def w1A : Nat := 0xffff000000000000ffff000000000000
def w1B : Nat := 0xffff000000000000ffff0000
def w1C : Nat := 0xc0c00000c0c00000c0c00000c0c00000
def w1D : Nat := 0xc0c0c0c000000000c0c0c0c000000000
def w1E : Nat := 0x3030f0f03030f0f03030f0f03030f0f0
def w1F : Nat := 0xcccc000000000000cccc000000000000
def w1G : Nat := 0xffffffffcccc0000ffffffffcccc0000
def w1H : Nat := 0xcccc000000000000cccc0000
def w1I : Nat := 0x3333ffff000000003333ffff00000000
def w1J : Nat := 0x30303030f0f0f0f030303030f0f0f0f0
def w1K : Nat := 0x33330000ffff000033330000ffff0000
def w1L : Nat := 0xf0f0f0f030303030f0f0f0f030303030
def w1M : Nat := 0xffff000033330000ffff000033330000
def w1N : Nat := 0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w1O : Nat := 0xf0f0000000000000f0f0000000000000
def w1P : Nat := 0xfffffffff0f00000fffffffff0f00000
def w1Q : Nat := 0xf0f0000000000000f0f00000
def w1R : Nat := 0xf0fffff000000000f0fffff00000000
def w1S : Nat := 0xc0c0c0ccccccccc0c0c0c0ccccccccc
def w1T : Nat := 0xf0f0000ffff00000f0f0000ffff0000
def w1U : Nat := 0xcccccccc0c0c0c0ccccccccc0c0c0c0c
def w1V : Nat := 0xffff00000f0f0000ffff00000f0f0000
def w1W : Nat := 0xcccccccccccc0000cccccccccccc
def w1X : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f0
def w1Y : Nat := 0xcccccccc0000cccccccccccc0000cccc
def w1Z : Nat := 0xf0f0f0f00000f0f0f0f0f0f00000f0f0
def w20 : Nat := 0xc0c0000000000000c0c0000000000000
def w21 : Nat := 0x3f3fffff000000003f3fffff00000000
def w22 : Nat := 0xeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa
def w23 : Nat := 0x3f3f0000ffff00003f3f0000ffff0000
def w24 : Nat := 0xc0c0c0c0c0c00000c0c0c0c0c0c0
def w25 : Nat := 0xc0c0c0c00000c0c0c0c0c0c00000c0c0
def w26 : Nat := 0x3030f0f0000000003030f0f000000000
def w27 : Nat := 0xcfcf0f0f00000000cfcf0f0f00000000
def w28 : Nat := 0x3030f0f0f0f0f0f03030f0f0f0f0f0f0
def w29 : Nat := 0x3300ff00ff00ff003300ff00ff00ff00
def w2a : Nat := 0xfcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0
def w2b : Nat := 0xf0f0f0f0c0c00000f0f0f0f0c0c00000
def w2c : Nat := 0xff00ff00cc000000ff00ff00cc000000
def w2d : Nat := 0xc0c00000f0f0f0f0c0c00000f0f0f0f0
def w2e : Nat := 0xfcfcf0f0cccc0000fcfcf0f0cccc0000
def w2f : Nat := 0xc0c0000cccc00000c0c0000cccc0000
def w2g : Nat := 0xcccc0000fcfcf0f0cccc0000fcfcf0f0
def w2h : Nat := 0xcccc00000c0c0000cccc00000c0c0000
def w2i : Nat := 0x30300000f0f0000030300000f0f00000
def w2j : Nat := 0xcfcf00000f0f0000cfcf00000f0f0000
def w2k : Nat := 0xc0c0f0f00000f0f0c0c0f0f00000f0f0
def w2l : Nat := 0xfcfcccccf0f00000fcfcccccf0f00000
def w2m : Nat := 0xc0ccccc000000000c0ccccc00000000
def w2n : Nat := 0xf0f0000030300000f0f0000030300000
def w2o : Nat := 0xf0f0000cfcf00000f0f0000cfcf0000
def w2p : Nat := 0xf0f0c0c0f0f00000f0f0c0c0f0f0
def w2q : Nat := 0xf0f00000fcfcccccf0f00000fcfccccc
def w2r : Nat := 0xf3f3333300000000f3f3333300000000
def w2s : Nat := 0xc0ccccccccccccc0c0ccccccccccccc
def w2t : Nat := 0xf00ff00ff00ff000f00ff00ff00ff00
def w2u : Nat := 0xfcfcccccccccccccfcfccccccccccccc
def w2v : Nat := 0xccccccccc0c00000ccccccccc0c00000
def w2w : Nat := 0xff00ff00f0000000ff00ff00f0000000
def w2x : Nat := 0xc0c00000ccccccccc0c00000cccccccc
def w2y : Nat := 0xf3f3000033330000f3f3000033330000
def w2z : Nat := 0xc0c0cccc0000ccccc0c0cccc0000cccc
def w2A : Nat := 0x33330000f3f3000033330000f3f30000
def w2B : Nat := 0xccccc0c0cccc0000ccccc0c0cccc
def w2C : Nat := 0xf0f0303030303030f0f0303030303030
def w2D : Nat := 0xcccc0c0c0c0c0c0ccccc0c0c0c0c0c0c
def w2E : Nat := 0x30303030f0f0303030303030f0f03030
def w2F : Nat := 0xc0c0c0ccccc0c0c0c0c0c0ccccc0c0c
def w2G : Nat := 0x3f00ff00ff00ff003f00ff00ff00ff00
def w2H : Nat := 0x3333ffffcccc00003333ffffcccc0000
def w2I : Nat := 0x3300ff00f300ff003300ff00f300ff00
def w2J : Nat := 0xf00ff00cf00ff000f00ff00cf00ff00
def w2K : Nat := 0xf0ffffff0f000000f0ffffff0f00000
def w2L : Nat := 0xffffffffffffffff0000000000000000
def w2M : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0
def w2N : Nat := 0xf0f00000f0f00000f0f00000f0f0
def w2O : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def w2P : Nat := 0xfff00000fff00000fff00000fff00000
def w2Q : Nat := 0xfff00000fff00000fff00000fff0
def w2R : Nat := 0xfff0ff00fff0ff00fff0ff00fff0ff00
def w2S : Nat := 0xf00ff000f00ff000f00ff000f00ff00
def w2T : Nat := 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w2U : Nat := 0xff00f000ff00f000ff00f000ff00f000
def w2V : Nat := 0xff00f000ff00f000ff00f000ff00f0
def w2W : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w2X : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f00
def w2Y : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff0
def w2Z : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def w30 : Nat := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w31 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa
def w32 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def w33 : Nat := 0xffffffffaaaaaaaaffffffffaaaaaaaa
def w34 : Nat := 0xfffffffff0f0f0f0fffffffff0f0f0f0
def w35 : Nat := 0xff00ff0000000000ff00ff0000000000
def w36 : Nat := 0xffffffffff00ff00ffffffffff00ff00
def w37 : Nat := 0xffffffffffff0000ffffffffffff0000
def w38 : Nat := 0x88880000888800008888000088880000
def w39 : Nat := 0x88888888000000008888888800000000
def w3a : Nat := 0xecececececececececececececececec
def w3b : Nat := 0xa0a00000a0a00000a0a00000a0a00000
def w3c : Nat := 0xa0a0a0a000000000a0a0a0a000000000
def w3d : Nat := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w3e : Nat := 0xfa00fa00fa00fa00fa00fa00fa00fa00
def w3f : Nat := 0xfafa0000fafa0000fafa0000fafa0000
def w3g : Nat := 0xfafafafa00000000fafafafa00000000
def w3h : Nat := 0xaa000000aa000000aa000000aa000000
def w3i : Nat := 0xffffaa00ffffaa00ffffaa00ffffaa00
def w3j : Nat := 0xaa00aa0000000000aa00aa0000000000
def w3k : Nat := 0xffffffffaa00aa00ffffffffaa00aa00
def w3l : Nat := 0xffaa0000ffaa0000ffaa0000ffaa0000
def w3m : Nat := 0xffaaffaa00000000ffaaffaa00000000
def w3n : Nat := 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w3o : Nat := 0xffaaff00ffaaff00ffaaff00ffaaff00
def w3p : Nat := 0xaaaa000000000000aaaa000000000000
def w3q : Nat := 0xffffffffaaaa0000ffffffffaaaa0000
def w3r : Nat := 0xcccc8888cccc8888cccc8888cccc8888
def w3s : Nat := 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w3t : Nat := 0xff00aa00ff00aa00ff00aa00ff00aa00
def w3u : Nat := 0xffffaaaa00000000ffffaaaa00000000
def w3v : Nat := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0
def w3w : Nat := 0xffaaffaaff00ff00ffaaffaaff00ff00
def w3x : Nat := 0xffffaaaaffff0000ffffaaaaffff0000
def w3y : Nat := 0xcccccccc88888888cccccccc88888888
def w3z : Nat := 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w3A : Nat := 0xff00ff00aa00aa00ff00ff00aa00aa00
def w3B : Nat := 0xffff0000aaaa0000ffff0000aaaa0000
def w3C : Nat := 0xcc000000cc000000cc000000cc000000
def w3D : Nat := 0xcc00cc0000000000cc00cc0000000000
def w3E : Nat := 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w3F : Nat := 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
def w3G : Nat := 0xffccffccff00ff00ffccffccff00ff00
def w3H : Nat := 0xffffccccffff0000ffffccccffff0000
def w3I : Nat := 0xf0000000f0000000f0000000f0000000
def w3J : Nat := 0xfffff000fffff000fffff000fffff000
def w3K : Nat := 0xf000f00000000000f000f00000000000
def w3L : Nat := 0xfffffffff000f000fffffffff000f000
def w3M : Nat := 0xfff0fff000000000fff0fff000000000
def w3N : Nat := 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w3O : Nat := 0xfffff0f000000000fffff0f000000000
def w3P : Nat := 0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w3Q : Nat := 0xfff0fff0ff00ff00fff0fff0ff00ff00
def w3R : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000
def w3S : Nat := 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w3T : Nat := 0xccccccccc0c0c0c0ccccccccc0c0c0c0
def w3U : Nat := 0xff00ff00f000f000ff00ff00f000f000
def w3V : Nat := 0xffff0000f0f00000ffff0000f0f00000
def w3W : Nat := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w3X : Nat := 0xff00000000000000ff00000000000000
def w3Y : Nat := 0xffffffffff000000ffffffffff000000
def w3Z : Nat := 0xffffff0000000000ffffff0000000000
def w40 : Nat := 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w41 : Nat := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0
def w42 : Nat := 0xffffff00ffff0000ffffff00ffff0000
def w43 : Nat := 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00
def w44 : Nat := 0xcccccccccc00cc00cccccccccc00cc00
def w45 : Nat := 0xf0f0f0f0f000f000f0f0f0f0f000f000
def w46 : Nat := 0xffff0000ff000000ffff0000ff000000
def w47 : Nat := 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa
def w48 : Nat := 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0
def w49 : Nat := 0xffffff00ff00ff00ffffff00ff00ff00
def w4a : Nat := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000
def w4b : Nat := 0xcccccccccccc0000cccccccccccc0000
def w4c : Nat := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000
def w4d : Nat := 0xff00ff00ff000000ff00ff00ff000000
def w4e : Nat := 0xecececec00000000ecececec00000000
def w4f : Nat := 0xeccceccceccceccceccceccceccceccc
def w4g : Nat := 0xa0000000a0000000a0000000a0000000
def w4h : Nat := 0xa000a00000000000a000a00000000000
def w4i : Nat := 0xececccccececccccececccccececcccc
def w4j : Nat := 0xffa0ff00ffa0ff00ffa0ff00ffa0ff00
def w4k : Nat := 0xa0a0000000000000a0a0000000000000
def w4l : Nat := 0xececececccccccccececececcccccccc
def w4m : Nat := 0xececececa0a0a0a0ececececa0a0a0a0
def w4n : Nat := 0xa0a0a000a0a0a000a0a0a000a0a0a000
def w4o : Nat := 0xa0a0a0a0a000a000a0a0a0a0a000a000
def w4p : Nat := 0xa0a0a0a0a0a00000a0a0a0a0a0a00000
def w4q : Nat := 0xfa000000fa000000fa000000fa000000
def w4r : Nat := 0xfa00fa0000000000fa00fa0000000000
def w4s : Nat := 0xfffffffffa00fa00fffffffffa00fa00
def w4t : Nat := 0xfafa000000000000fafa000000000000
def w4u : Nat := 0xfafafafafa00fa00fafafafafa00fa00
def w4v : Nat := 0xfaf0faf000000000faf0faf000000000
def w4w : Nat := 0xaa00000000000000aa00000000000000
def w4x : Nat := 0xcccc8800cccc8800cccc8800cccc8800
def w4y : Nat := 0xffffaa0000000000ffffaa0000000000
def w4z : Nat := 0xffffaa00ffff0000ffffaa00ffff0000
def w4A : Nat := 0xcccccccc88008800cccccccc88008800
def w4B : Nat := 0xf0f0f0f0a000a000f0f0f0f0a000a000
def w4C : Nat := 0xffff0000aa000000ffff0000aa000000
def w4D : Nat := 0xeeccaa00eeccaa00eeccaa00eeccaa00
def w4E : Nat := 0xeecceeccaa00aa00eecceeccaa00aa00
def w4F : Nat := 0xaa00a000aa00a000aa00a000aa00a000
def w4G : Nat := 0xfaf0faf0aa00aa00faf0faf0aa00aa00
def w4H : Nat := 0xaa00aa00a000a000aa00aa00a000a000
def w4I : Nat := 0xffffaa00aa00aa00ffffaa00aa00aa00
def w4J : Nat := 0xaa00aa00aa000000aa00aa00aa000000
def w4K : Nat := 0xf0a00000f0a00000f0a00000f0a00000
def w4L : Nat := 0xf0a0f0a000000000f0a0f0a000000000
def w4M : Nat := 0xffaa000000000000ffaa000000000000
def w4N : Nat := 0xffaaffaaffaa0000ffaaffaaffaa0000
def w4O : Nat := 0xf0a0f000f0a0f000f0a0f000f0a0f000
def w4P : Nat := 0xffaaff0000000000ffaaff0000000000
def w4Q : Nat := 0xffaaff00ff00ff00ffaaff00ff00ff00
def w4R : Nat := 0xcccccccc88880000cccccccc88880000
def w4S : Nat := 0xf0f0f0f0a0a00000f0f0f0f0a0a00000
def w4T : Nat := 0xff00ff00aa000000ff00ff00aa000000
def w4U : Nat := 0xeeeeccccaaaa0000eeeeccccaaaa0000
def w4V : Nat := 0xfaaaf000faaaf000faaaf000faaaf000
def w4W : Nat := 0xaaa00000aaa00000aaa00000aaa00000
def w4X : Nat := 0xfafaf0f0aaaa0000fafaf0f0aaaa0000
def w4Y : Nat := 0xaaaa0000a0a00000aaaa0000a0a00000
def w4Z : Nat := 0xffaaff00aaaa0000ffaaff00aaaa0000
def w50 : Nat := 0xaaaa0000aa000000aaaa0000aa000000
def w51 : Nat := 0xcccc888800000000cccc888800000000
def w52 : Nat := 0xf000a000f000a000f000a000f000a000
def w53 : Nat := 0xf0f0a0a000000000f0f0a0a000000000
def w54 : Nat := 0xff00aa0000000000ff00aa0000000000
def w55 : Nat := 0xffffaaaaff00aa00ffffaaaaff00aa00
def w56 : Nat := 0xf8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0
def w57 : Nat := 0xfa00fa00f000f000fa00fa00f000f000
def w58 : Nat := 0xf0a0f0a0f000f000f0a0f0a0f000f000
def w59 : Nat := 0xcccc8888cccc0000cccc8888cccc0000
def w5a : Nat := 0xeeeeaaaacccc0000eeeeaaaacccc0000
def w5b : Nat := 0xfaaafaaaf000f000faaafaaaf000f000
def w5c : Nat := 0xaaa0aaa000000000aaa0aaa000000000
def w5d : Nat := 0xaaaaa0a000000000aaaaa0a000000000
def w5e : Nat := 0xffaaaaaaff000000ffaaaaaaff000000
def w5f : Nat := 0xaaaaaa0000000000aaaaaa0000000000
def w5g : Nat := 0xf000f000a000a000f000f000a000a000
def w5h : Nat := 0xf0f00000a0a00000f0f00000a0a00000
def w5i : Nat := 0xff000000aa000000ff000000aa000000
def w5j : Nat := 0xffffff00aaaaaa00ffffff00aaaaaa00
def w5k : Nat := 0xffffff00ffffaa00ffffff00ffffaa00
def w5l : Nat := 0xffffff00ffaaff00ffffff00ffaaff00
def w5m : Nat := 0xfcccf000fcccf000fcccf000fcccf000
def w5n : Nat := 0xffccff00cccc0000ffccff00cccc0000
def w5o : Nat := 0xfcccfcccf000f000fcccfcccf000f000
def w5p : Nat := 0xffccccccff000000ffccccccff000000
def w5q : Nat := 0xee00ee00aa00aa00ee00ee00aa00aa00
def w5r : Nat := 0xeeee0000aaaa0000eeee0000aaaa0000
def w5s : Nat := 0xa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0
def w5t : Nat := 0xfc00fc00f000f000fc00fc00f000f000
def w5u : Nat := 0xfcfc0000f0f00000fcfc0000f0f00000
def w5v : Nat := 0xaa88aa88aa00aa00aa88aa88aa00aa00
def w5w : Nat := 0xf0c0f0c0f000f000f0c0f0c0f000f000
def w5x : Nat := 0xffcc0000ff000000ffcc0000ff000000
def w5y : Nat := 0xeeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaa
def w5z : Nat := 0xffccff00ff00ff00ffccff00ff00ff00
def w5A : Nat := 0xaaaa8888aaaa0000aaaa8888aaaa0000
def w5B : Nat := 0xf0f0c0c0f0f00000f0f0c0c0f0f00000
def w5C : Nat := 0xff00cc00ff000000ff00cc00ff000000
def w5D : Nat := 0xfcfcfcfc00000000fcfcfcfc00000000
def w5E : Nat := 0xcccccc0000000000cccccc0000000000
def w5F : Nat := 0xfaaafaaa00000000faaafaaa00000000
def w5G : Nat := 0xfcccfccc00000000fcccfccc00000000
def w5H : Nat := 0xfcccccccfcccccccfcccccccfccccccc
def w5I : Nat := 0xf000000000000000f000000000000000
def w5J : Nat := 0xfaaafaaaaaaaaaaafaaafaaaaaaaaaaa
def w5K : Nat := 0xfffff000ffff0000fffff000ffff0000
def w5L : Nat := 0xfcccfcccccccccccfcccfccccccccccc
def w5M : Nat := 0xaaaaaaaaa000a000aaaaaaaaa000a000
def w5N : Nat := 0xccccccccc000c000ccccccccc000c000
def w5O : Nat := 0xffff0000f0000000ffff0000f0000000
def w5P : Nat := 0xfffff000f000f000fffff000f000f000
def w5Q : Nat := 0xf000f000f0000000f000f000f0000000
def w5R : Nat := 0xfff0000000000000fff0000000000000
def w5S : Nat := 0xf0f00000f0000000f0f00000f0000000
def w5T : Nat := 0xff00f00000000000ff00f00000000000
def w5U : Nat := 0xfffff0f0ff00f000fffff0f0ff00f000
def w5V : Nat := 0xfa00fa00aa00aa00fa00fa00aa00aa00
def w5W : Nat := 0xaaa0aaa0aa00aa00aaa0aaa0aa00aa00
def w5X : Nat := 0xfff0f0f0ff000000fff0f0f0ff000000
def w5Y : Nat := 0xf0f0f00000000000f0f0f00000000000
def w5Z : Nat := 0xff000000f0000000ff000000f0000000
def w60 : Nat := 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
def w61 : Nat := 0xaaaaaaaaaa000000aaaaaaaaaa000000
def w62 : Nat := 0xcccccccccc000000cccccccccc000000
def w63 : Nat := 0xf0f0f0f0f0000000f0f0f0f0f0000000
def w64 : Nat := 0xffffffffaaaaaa00ffffffffaaaaaa00
def w65 : Nat := 0xffffffaaaaaaaaaaffffffaaaaaaaaaa
def w66 : Nat := 0xf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0
def w67 : Nat := 0xaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0
def w68 : Nat := 0xaaaaaa00aaaa0000aaaaaa00aaaa0000
def w69 : Nat := 0xcccccc00cccc0000cccccc00cccc0000
def w6a : Nat := 0xf0f0f000f0f00000f0f0f000f0f00000
def w6b : Nat := 0xfafafafafaf0faf0fafafafafaf0faf0
def w6c : Nat := 0xffffaaaaffffaa00ffffaaaaffffaa00
def w6d : Nat := 0xfafafafafaaafaaafafafafafaaafaaa
def w6e : Nat := 0xfffff0f0fffff000fffff0f0fffff000
def w6f : Nat := 0xffffaaaaffaaaaaaffffaaaaffaaaaaa
def w6g : Nat := 0xfffff0f0fff0f0f0fffff0f0fff0f0f0
def w6h : Nat := 0xcccc888888888888cccc888888888888
def w6i : Nat := 0xaaaaaa00aa00aa00aaaaaa00aa00aa00
def w6j : Nat := 0xcccccc00cc00cc00cccccc00cc00cc00
def w6k : Nat := 0xf0f0f000f000f000f0f0f000f000f000
def w6l : Nat := 0xffaaffaaffaaff00ffaaffaaffaaff00
def w6m : Nat := 0xffccffccffccff00ffccffccffccff00
def w6n : Nat := 0xffaaffaaffaaaaaaffaaffaaffaaaaaa
def w6o : Nat := 0xeccceccca000a000eccceccca000a000
def w6p : Nat := 0xececcccca0a00000ececcccca0a00000
def w6q : Nat := 0xffa0ff00a0a00000ffa0ff00a0a00000
def w6r : Nat := 0xffff0000fa000000ffff0000fa000000
def w6s : Nat := 0xf0a0f0a0f0a00000f0a0f0a0f0a00000
def w6t : Nat := 0xf0a0f000a0a00000f0a0f000a0a00000
def w6u : Nat := 0xf0f0f000a0a0a000f0f0f000a0a0a000
def w6v : Nat := 0xf0f0f000f0f0a000f0f0f000f0f0a000
def w6w : Nat := 0xf0f0f000f0a0f000f0f0f000f0a0f000
def w6x : Nat := 0xeeee000000000000eeee000000000000
def w6y : Nat := 0xfcccccccf0000000fcccccccf0000000
def w6z : Nat := 0xa8a88888a0a00000a8a88888a0a00000
def w6A : Nat := 0xfcccfcccfcccf000fcccfcccfcccf000
def w6B : Nat := 0xf0f0f0f0a0a0a000f0f0f0f0a0a0a000
def w6C : Nat := 0xf0f0f0a0a0a0a0a0f0f0f0a0a0a0a0a0
def w6D : Nat := 0xcccc8888cccc8800cccc8888cccc8800
def w6E : Nat := 0xcccc8888cc888888cccc8888cc888888
def w6F : Nat := 0xf0a0f0a0f0a0f000f0a0f0a0f0a0f000
def w6G : Nat := 0xf0a0f0a0f0a0a0a0f0a0f0a0f0a0a0a0
def w6H : Nat := 0xfcccfc00f000f000fcccfc00f000f000
def b0_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def b0_R : List Nat := [0, 1, 2]
def b0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem b0_B : baseOK b0_T b0_R b0_E = true := by decide +kernel
def b0_Z : List SliceD := []
theorem b0_Y : ∀ s ∈ b0_Z, SliceN true b0_R b0_T s := by
  intro s h; cases h
def b0_C : List (Nat × List (Nat × Nat × Nat)) := []
def b0_t : Tabs := (b0_C.map (mkCut true b0_Z),[],[],[(1,0x28282828282828282828282828282828),(2,0x48484848484848484848484848484848),(4,0x60606060606060606060606060606060)])
theorem b0_W : TabsP true b0_R b0_T b0_t := ⟨cutsGood b0_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b0_d : List Nat := []
def b0_P : List Nat := []
noncomputable def b0_D3 : List StD := ([
([w0,w1,w2],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b0_P b0_d 900 p.2 b0_d)
def b0_D2 : List StD := []
theorem b0_I2 : LevelN true b0_T 2 b0_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b0_C3x0 : levelOK true b0_T b0_t 2 (b0_D2.map Prod.fst) ((b0_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b0_I3 : LevelN true b0_T 3 b0_D3 := levelStep b0_B b0_W b0_I2 (chunks 16 b0_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b0_C3x0
  ))
theorem b0_L : LowN true b0_R b0_T 4 := lowSearch b0_B b0_I3 (by decide +kernel)
def b1_T : Nat := 0xe880e880e880e880e880e880e880e880
def b1_R : List Nat := [0, 1, 2, 3]
def b1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem b1_B : baseOK b1_T b1_R b1_E = true := by decide +kernel
theorem b1_S0 : SliceN true b1_R b1_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S1 : SliceN true b1_R b1_T (0xcccc,4,[0, 2, 3]) := mkSlice (w:=2) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S2 : SliceN true b1_R b1_T (0xf0f0,4,[0, 1, 3]) := mkSlice (w:=4) b1_B b0_B b0_L (by decide +kernel)
theorem b1_S3 : SliceN true b1_R b1_T (0xff00,4,[0, 1, 2]) := mkSlice (w:=8) b1_B b0_B b0_L (by decide +kernel)
def b1_Z : List SliceD := [(0xaaaa,4,[1, 2, 3]),(0xcccc,4,[0, 2, 3]),(0xf0f0,4,[0, 1, 3]),(0xff00,4,[0, 1, 2])]
theorem b1_Y : ∀ s ∈ b1_Z, SliceN true b1_R b1_T s := by
  unfold b1_Z
  simp only [List.forall_mem_cons]
  exact ⟨b1_S0,b1_S1,b1_S2,b1_S3,by simp⟩
def b1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def b1_t : Tabs := (b1_C.map (mkCut true b1_Z),[],[],[(1,0x28802880288028802880288028802880),(2,0x48804880488048804880488048804880),(4,0x60806080608060806080608060806080),(8,0x68006800680068006800680068006800)])
theorem b1_W : TabsP true b1_R b1_T b1_t := ⟨cutsGood b1_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b1_d : List Nat := [0,1,2,3,192]
def b1_P : List Nat := []
noncomputable def b1_D6 : List StD := ([
([w0,w1,w2,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D5 : List StD := ([
([w4,w0,w1,w2,w3],0x10000000000),
([w5,w0,w1,w2,w3],0x10000000000),
([w6,w0,w1,w2,w3],0x10000000000),
([w0,w7,w1,w2,w3],0x10000000000),
([w0,w8,w1,w2,w3],0x10000000000),
([w0,w1,w9,w2,w3],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D4 : List StD := ([
([wa,w0,w1,w2,w3],0x10000000000),
([wb,w0,w1,w2,w3],0x10000000000),
([wc,w0,w1,w2,w3],0x10000000000),
([wd,w0,w1,w2,w3],0x10000000000),
([w4,w5,w1,w2,w3],0x10000000000),
([w4,w6,w1,w2,w3],0x10000000000),
([w4,w0,w7,w2,w3],0x10000000000),
([w4,w0,w8,w2,w3],0x10000000000),
([we,w0,w1,w2,w3],0x10000000000),
([wf,w0,w1,w2,w3],0x10000000000),
([wg0,w0,w1,w2,w3],0x10000000000),
([w5,w6,w1,w2,w3],0x10000000000),
([w5,w0,w7,w1,w3],0x10000000000),
([w5,w0,w1,w9,w3],0x10000000000),
([wh,w0,w1,w2,w3],0x10000000000),
([wi,w0,w1,w2,w3],0x10000000000),
([w6,w0,w8,w1,w2],0x10000000000),
([w6,w0,w1,w9,w2],0x10000000000),
([wj,w0,w1,w2,w3],0x10000000000),
([w0,wk,w1,w2,w3],0x10000000000),
([wl,w0,w1,w2,w3],0x10000000000),
([w0,w7,w8,w2,w3],0x10000000000),
([w0,w7,w1,w9,w3],0x10000000000),
([wm,w0,w1,w2,w3],0x10000000000),
([wn,w0,w1,w2,w3],0x10000000000),
([w0,w8,w1,w9,w2],0x10000000000),
([wo,w0,w1,w2,w3],0x10000000000),
([wp,w0,w1,w2,w3],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
noncomputable def b1_D3 : List StD := ([
([wq,w0,w1,w2],0x1000000),
([wr,w0,w1,w3],0x1000000),
([w4,w5,w7,w3],0x1000000),
([w4,w6,w8,w2],0x1000000),
([ws,w0,w2,w3],0x1000000),
([w5,w6,w1,w9],0x1000000),
([wt,w1,w2,w3],0x1000000),
([w0,w7,w8,w9],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b1_P b1_d 900 p.2 b1_d)
def b1_D2 : List StD := []
theorem b1_I2 : LevelN true b1_T 2 b1_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b1_C3x0 : levelOK true b1_T b1_t 2 (b1_D2.map Prod.fst) ((b1_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I3 : LevelN true b1_T 3 b1_D3 := levelStep b1_B b1_W b1_I2 (chunks 16 b1_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C3x0
  ))
set_option maxRecDepth 100000 in
theorem b1_C4x0 : levelOK true b1_T b1_t 3 (b1_D3.map Prod.fst) ((b1_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_C4x1 : levelOK true b1_T b1_t 3 (b1_D3.map Prod.fst) ((b1_D4.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I4 : LevelN true b1_T 4 b1_D4 := levelStep b1_B b1_W b1_I3 (chunks 16 b1_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C4x0
  · exact b1_C4x1
  ))
set_option maxRecDepth 100000 in
theorem b1_C5x0 : levelOK true b1_T b1_t 4 (b1_D4.map Prod.fst) ((b1_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I5 : LevelN true b1_T 5 b1_D5 := levelStep b1_B b1_W b1_I4 (chunks 16 b1_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b1_C6x0 : levelOK true b1_T b1_t 5 (b1_D5.map Prod.fst) ((b1_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b1_I6 : LevelN true b1_T 6 b1_D6 := levelStep b1_B b1_W b1_I5 (chunks 16 b1_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b1_C6x0
  ))
theorem b1_L : LowN true b1_R b1_T 7 := lowSearch b1_B b1_I6 (by decide +kernel)
def b2_T : Nat := 0xfc808000fc808000fc808000fc808000
def b2_R : List Nat := [0, 1, 2, 3, 4]
def b2_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,7,23)]
theorem b2_B : baseOK b2_T b2_R b2_E = true := by decide +kernel
theorem b2_S0 : SliceN true b2_R b2_T (0xaaaaaaaa,7,[1, 2, 3, 4]) := mkSlice (w:=1) b2_B b1_B b1_L (by decide +kernel)
def b2_Z : List SliceD := [(0xaaaaaaaa,7,[1, 2, 3, 4])]
theorem b2_Y : ∀ s ∈ b2_Z, SliceN true b2_R b2_T s := by
  unfold b2_Z
  simp only [List.forall_mem_cons]
  exact ⟨b2_S0,by simp⟩
def b2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b2_t : Tabs := (b2_C.map (mkCut true b2_Z),[],[],[(1,0x808000008080000080800000808000),(2,0xc8080000c8080000c8080000c808000),(4,0x30808000308080003080800030808000),(8,0x7c0080007c0080007c0080007c008000),(16,0x7c8000007c8000007c8000007c800000)])
theorem b2_W : TabsP true b2_R b2_T b2_t := ⟨cutsGood b2_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b2_d : List Nat := []
def b2_P : List Nat := [0]
noncomputable def b2_D7 : List StD := ([
([w0,w1,w2,w3,wu],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b2_P b2_d 900 p.2 b2_d)
def b2_D6 : List StD := []
theorem b2_I6 : LevelN true b2_T 6 b2_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b2_C7x0 : levelOK true b2_T b2_t 6 (b2_D6.map Prod.fst) ((b2_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b2_I7 : LevelN true b2_T 7 b2_D7 := levelStep b2_B b2_W b2_I6 (chunks 16 b2_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b2_C7x0
  ))
theorem b2_L : LowN true b2_R b2_T 8 := lowSearch b2_B b2_I7 (by decide +kernel)
def b3_T : Nat := 0xffe0c000ffe0c000ffe0c000ffe0c000
def b3_R : List Nat := [0, 1, 2, 3, 4]
def b3_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b3_B : baseOK b3_T b3_R b3_E = true := by decide +kernel
theorem b3_S0 : SliceN true b3_R b3_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S1 : SliceN true b3_R b3_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b3_B b0_B b0_L (by decide +kernel)
theorem b3_S2 : SliceN true b3_R b3_T (0x50505050,4,[1, 3, 4]) := mkSlice (w:=4) b3_B b0_B b0_L (by decide +kernel)
def b3_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0x88888888,4,[2, 3, 4]),(0x50505050,4,[1, 3, 4])]
theorem b3_Y : ∀ s ∈ b3_Z, SliceN true b3_R b3_T s := by
  unfold b3_Z
  simp only [List.forall_mem_cons]
  exact ⟨b3_S0,b3_S1,b3_S2,by simp⟩
def b3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def b3_t : Tabs := (b3_C.map (mkCut true b3_Z),[(21,13)],[],[(1,0x200000002000000020000000200000),(2,0x40c0000040c0000040c0000040c000),(4,0xe0c00000e0c00000e0c00000e0c000),(8,0x1f00c0001f00c0001f00c0001f00c000),(16,0x3fe000003fe000003fe000003fe00000)])
theorem b3_W : TabsP true b3_R b3_T b3_t := ⟨cutsGood b3_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b3_d : List Nat := [0,1,2,124,192]
def b3_P : List Nat := []
noncomputable def b3_D6 : List StD := ([
([w0,w1,w2,w3,wu],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D5 : List StD := ([
([w0,w1,w2,wv,w3,wu],0x1000000000000000),
([w0,w1,w2,w3,wu,ww],0x1000000000000000),
([wx,w0,w1,w2,w3,wu],0x1000000000000000),
([wy,w0,w1,w2,w3,wu],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
noncomputable def b3_D4 : List StD := ([
([wz,w0,w2,w3,wu],0x10000000000),
([wA,w0,w1,w3,wu],0x10000000000),
([w0,wB,w2,w3,wu],0x10000000000),
([w0,w1,wC,w3,wu],0x10000000000),
([wx,wy,w0,w1,w2],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b3_P b3_d 900 p.2 b3_d)
def b3_D3 : List StD := []
theorem b3_I3 : LevelN true b3_T 3 b3_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b3_C4x0 : levelOK true b3_T b3_t 3 (b3_D3.map Prod.fst) ((b3_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I4 : LevelN true b3_T 4 b3_D4 := levelStep b3_B b3_W b3_I3 (chunks 16 b3_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C4x0
  ))
set_option maxRecDepth 100000 in
theorem b3_C5x0 : levelOK true b3_T b3_t 4 (b3_D4.map Prod.fst) ((b3_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I5 : LevelN true b3_T 5 b3_D5 := levelStep b3_B b3_W b3_I4 (chunks 16 b3_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b3_C6x0 : levelOK true b3_T b3_t 5 (b3_D5.map Prod.fst) ((b3_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b3_I6 : LevelN true b3_T 6 b3_D6 := levelStep b3_B b3_W b3_I5 (chunks 16 b3_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b3_C6x0
  ))
theorem b3_L : LowN true b3_R b3_T 7 := lowSearch b3_B b3_I6 (by decide +kernel)
def b4_T : Nat := 0xfeeac000feeac000feeac000feeac000
def b4_R : List Nat := [0, 1, 2, 3, 4]
def b4_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17)]
theorem b4_B : baseOK b4_T b4_R b4_E = true := by decide +kernel
theorem b4_S0 : SliceN true b4_R b4_T (0x55555555,7,[1, 2, 3, 4]) := mkSlice (w:=0) b4_B b1_B b1_L (by decide +kernel)
def b4_Z : List SliceD := [(0x55555555,7,[1, 2, 3, 4])]
theorem b4_Y : ∀ s ∈ b4_Z, SliceN true b4_R b4_T s := by
  unfold b4_Z
  simp only [List.forall_mem_cons]
  exact ⟨b4_S0,by simp⟩
def b4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b4_t : Tabs := (b4_C.map (mkCut true b4_Z),[],[],[(1,0x22a0000022a0000022a0000022a0000),(2,0x440c0000440c0000440c0000440c000),(4,0x1040c0001040c0001040c0001040c000),(8,0x1400c0001400c0001400c0001400c000),(16,0x3eea00003eea00003eea00003eea0000)])
theorem b4_W : TabsP true b4_R b4_T b4_t := ⟨cutsGood b4_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b4_d : List Nat := []
def b4_P : List Nat := [0]
noncomputable def b4_D7 : List StD := ([
([w0,w1,w2,w3,wu],0x101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b4_P b4_d 900 p.2 b4_d)
def b4_D6 : List StD := []
theorem b4_I6 : LevelN true b4_T 6 b4_D6 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b4_C7x0 : levelOK true b4_T b4_t 6 (b4_D6.map Prod.fst) ((b4_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b4_I7 : LevelN true b4_T 7 b4_D7 := levelStep b4_B b4_W b4_I6 (chunks 16 b4_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b4_C7x0
  ))
theorem b4_L : LowN true b4_R b4_T 8 := lowSearch b4_B b4_I7 (by decide +kernel)
def b5_T : Nat := 0xfe80fe80fe80fe80fe80fe80fe80fe80
def b5_R : List Nat := [0, 1, 2, 3]
def b5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
theorem b5_B : baseOK b5_T b5_R b5_E = true := by decide +kernel
def b5_Z : List SliceD := []
theorem b5_Y : ∀ s ∈ b5_Z, SliceN true b5_R b5_T s := by
  intro s h; cases h
def b5_C : List (Nat × List (Nat × Nat × Nat)) := []
def b5_t : Tabs := (b5_C.map (mkCut true b5_Z),[(10,3),(9,3),(9,5)],[],[(1,0x2800280028002800280028002800280),(2,0x4800480048004800480048004800480),(4,0x10801080108010801080108010801080),(8,0x7e007e007e007e007e007e007e007e00)])
theorem b5_W : TabsP true b5_R b5_T b5_t := ⟨cutsGood b5_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b5_d : List Nat := [124,125,126,192]
def b5_P : List Nat := []
noncomputable def b5_D5 : List StD := ([
([w0,w1,w2,w3],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D4 : List StD := ([
([w4,w0,w1,w2,w3],0x10000000000),
([w0,w1,wD,w2,w3],0x10000000000),
([wE,w0,w1,w2,w3],0x10000000000),
([wF,w0,w1,w2,w3],0x10000000000),
([w5,w0,w1,w2,w3],0x10000000000),
([w0,w1,w2,wG,w3],0x10000000000),
([wH,w0,w1,w2,w3],0x10000000000),
([wI,w0,w1,w2,w3],0x10000000000),
([w6,w0,w1,w2,w3],0x10000000000),
([w0,w1,w2,w3,wJ],0x10000000000),
([wK,w0,w1,w2,w3],0x10000000000),
([wL,w0,w1,w2,w3],0x10000000000),
([w0,w7,w1,w2,w3],0x10000000000),
([w0,w1,w2,wM,w3],0x10000000000),
([wN,w0,w1,w2,w3],0x10000000000),
([wO,w0,w1,w2,w3],0x10000000000),
([w0,w8,w1,w2,w3],0x10000000000),
([w0,w1,w2,w3,wP],0x10000000000),
([wQ,w0,w1,w2,w3],0x10000000000),
([wR,w0,w1,w2,w3],0x10000000000),
([w0,w1,w9,w2,w3],0x10000000000),
([w0,w1,w2,w3,wS],0x10000000000),
([wT,w0,w1,w2,w3],0x10000000000),
([wU,w0,w1,w2,w3],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D3 : List StD := ([
([w4,wD,w2,w3],0x1000000),
([w0,w1,wV,w3],0x1000000),
([w0,w1,wW,w3],0x1000000),
([wE,wF,w2,w3],0x1000000),
([w0,w1,wX,w3],0x1000000),
([w0,wY,w1,w3],0x1000000),
([w5,w1,wG,w3],0x1000000),
([w0,wZ,w2,w3],0x1000000),
([w0,w10,w2,w3],0x1000000),
([wH,wI,w1,w3],0x1000000),
([w0,w11,w2,w3],0x1000000),
([w12,w0,w2,w3],0x1000000),
([w0,w13,w2,w3],0x1000000),
([wh,w0,w2,w3],0x1000000),
([w0,w1,w14,w3],0x1000000),
([wi,w0,w1,w3],0x1000000),
([w0,w15,w2,w3],0x1000000),
([w16,w0,w2,w3],0x1000000),
([w0,w1,w17,w3],0x1000000),
([w18,w0,w1,w3],0x1000000),
([wK,wL,w1,w2],0x1000000),
([w0,w7,wM,w3],0x1000000),
([w19,w1,w2,w3],0x1000000),
([w1a,w1,w2,w3],0x1000000),
([wN,wO,w0,w3],0x1000000),
([w1b,w1,w2,w3],0x1000000),
([w1c,w1,w2,w3],0x1000000),
([w1,w1d,w2,w3],0x1000000),
([wm,w1,w2,w3],0x1000000),
([w0,w1,w1e,w3],0x1000000),
([wn,w0,w1,w3],0x1000000),
([w1f,w1,w2,w3],0x1000000),
([w1g,w1,w2,w3],0x1000000),
([w0,w1,w1h,w3],0x1000000),
([w1i,w0,w1,w3],0x1000000),
([wQ,wR,w0,w2],0x1000000),
([w1,w2,w1j,w3],0x1000000),
([wo,w1,w2,w3],0x1000000),
([w0,w2,w1k,w3],0x1000000),
([wp,w0,w2,w3],0x1000000),
([w1l,w1,w2,w3],0x1000000),
([w1m,w1,w2,w3],0x1000000),
([w0,w1n,w2,w3],0x1000000),
([w1o,w0,w2,w3],0x1000000),
([wT,wU,w0,w1],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
noncomputable def b5_D2 : List StD := ([
([w1p,w2,w3],0x1000),
([w1q,w1,w3],0x1000),
([w1r,w0,w3],0x1000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b5_P b5_d 900 p.2 b5_d)
def b5_D1 : List StD := []
theorem b5_I1 : LevelN true b5_T 1 b5_D1 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b5_C2x0 : levelOK true b5_T b5_t 1 (b5_D1.map Prod.fst) ((b5_D2.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I2 : LevelN true b5_T 2 b5_D2 := levelStep b5_B b5_W b5_I1 (chunks 16 b5_D2 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C2x0
  ))
set_option maxRecDepth 100000 in
theorem b5_C3x0 : levelOK true b5_T b5_t 2 (b5_D2.map Prod.fst) ((b5_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C3x1 : levelOK true b5_T b5_t 2 (b5_D2.map Prod.fst) ((b5_D3.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C3x2 : levelOK true b5_T b5_t 2 (b5_D2.map Prod.fst) ((b5_D3.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I3 : LevelN true b5_T 3 b5_D3 := levelStep b5_B b5_W b5_I2 (chunks 16 b5_D3 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C3x0
  · exact b5_C3x1
  · exact b5_C3x2
  ))
set_option maxRecDepth 100000 in
theorem b5_C4x0 : levelOK true b5_T b5_t 3 (b5_D3.map Prod.fst) ((b5_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_C4x1 : levelOK true b5_T b5_t 3 (b5_D3.map Prod.fst) ((b5_D4.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I4 : LevelN true b5_T 4 b5_D4 := levelStep b5_B b5_W b5_I3 (chunks 16 b5_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C4x0
  · exact b5_C4x1
  ))
set_option maxRecDepth 100000 in
theorem b5_C5x0 : levelOK true b5_T b5_t 4 (b5_D4.map Prod.fst) ((b5_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b5_I5 : LevelN true b5_T 5 b5_D5 := levelStep b5_B b5_W b5_I4 (chunks 16 b5_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b5_C5x0
  ))
theorem b5_L : LowN true b5_R b5_T 6 := lowSearch b5_B b5_I5 (by decide +kernel)
def b6_T : Nat := 0xffe8ffe8ffe8ffe8ffe8ffe8ffe8ffe8
def b6_R : List Nat := [0, 1, 2, 3]
def b6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem b6_B : baseOK b6_T b6_R b6_E = true := by decide +kernel
theorem b6_S0 : SliceN true b6_R b6_T (0xff,4,[0, 1, 2]) := mkSlice (w:=0) b6_B b0_B b0_L (by decide +kernel)
def b6_Z : List SliceD := [(0xff,4,[0, 1, 2])]
theorem b6_Y : ∀ s ∈ b6_Z, SliceN true b6_R b6_T s := by
  unfold b6_Z
  simp only [List.forall_mem_cons]
  exact ⟨b6_S0,by simp⟩
def b6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b6_t : Tabs := (b6_C.map (mkCut true b6_Z),[],[],[(1,0x280028002800280028002800280028),(2,0x480048004800480048004800480048),(4,0x600060006000600060006000600060),(8,0x17001700170017001700170017001700)])
theorem b6_W : TabsP true b6_R b6_T b6_t := ⟨cutsGood b6_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b6_d : List Nat := []
def b6_P : List Nat := [0]
noncomputable def b6_D4 : List StD := ([
([w0,w1,w2,w3],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b6_P b6_d 900 p.2 b6_d)
def b6_D3 : List StD := []
theorem b6_I3 : LevelN true b6_T 3 b6_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b6_C4x0 : levelOK true b6_T b6_t 3 (b6_D3.map Prod.fst) ((b6_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b6_I4 : LevelN true b6_T 4 b6_D4 := levelStep b6_B b6_W b6_I3 (chunks 16 b6_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b6_C4x0
  ))
theorem b6_L : LowN true b6_R b6_T 5 := lowSearch b6_B b6_I4 (by decide +kernel)
def b7_T : Nat := 0xfefcea00c0000000fefcea00c0000000
def b7_R : List Nat := [0, 1, 2, 3, 4, 5]
def b7_E : List (Nat × Nat × Nat) := [(0,40,41),(1,28,30),(2,26,30),(3,22,30),(4,14,30),(5,9,41)]
theorem b7_B : baseOK b7_T b7_R b7_E = true := by decide +kernel
theorem b7_S0 : SliceN true b7_R b7_T (0x5555555555555555,8,[3, 1, 2, 4, 5]) := mkSlice (w:=0) b7_B b2_B b2_L (by decide +kernel)
theorem b7_S1 : SliceN true b7_R b7_T (0xcccccccccccccccc,7,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b7_B b3_B b3_L (by decide +kernel)
theorem b7_S2 : SliceN true b7_R b7_T (0xf0f0f0f0f0f0f0f0,7,[0, 1, 3, 4, 5]) := mkSlice (w:=4) b7_B b3_B b3_L (by decide +kernel)
theorem b7_S3 : SliceN true b7_R b7_T (0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5]) := mkSlice (w:=8) b7_B b4_B b4_L (by decide +kernel)
theorem b7_S4 : SliceN true b7_R b7_T (0xaaaa0000aaaa0000,6,[1, 2, 3, 5]) := mkSlice (w:=17) b7_B b5_B b5_L (by decide +kernel)
theorem b7_S5 : SliceN true b7_R b7_T (0x4040404040404040,4,[3, 4, 5]) := mkSlice (w:=6) b7_B b0_B b0_L (by decide +kernel)
theorem b7_S6 : SliceN true b7_R b7_T (0xff00ff0000000000,5,[1, 2, 4, 0]) := mkSlice (w:=40) b7_B b6_B b6_L (by decide +kernel)
def b7_Z : List SliceD := [(0x5555555555555555,8,[3, 1, 2, 4, 5]),(0xcccccccccccccccc,7,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0,7,[0, 1, 3, 4, 5]),(0xff00ff00ff00ff00,8,[0, 1, 2, 4, 5]),(0xaaaa0000aaaa0000,6,[1, 2, 3, 5]),(0x4040404040404040,4,[3, 4, 5]),(0xff00ff0000000000,5,[1, 2, 4, 0])]
theorem b7_Y : ∀ s ∈ b7_Z, SliceN true b7_R b7_T s := by
  unfold b7_Z
  simp only [List.forall_mem_cons]
  exact ⟨b7_S0,b7_S1,b7_S2,b7_S3,b7_S4,b7_S5,b7_S6,by simp⟩
def b7_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(4,[]),(6,[]),(1,[]),(2,[]),(0,[]),(4,[(0,0,1)]),(4,[(0,0,3)]),(4,[(0,1,3)]),(3,[]),(1,[(0,3,4)]),(2,[(0,3,4)]),(3,[(3,0,4)]),(1,[(3,0,4)]),(2,[(3,0,4)]),(3,[(0,1,2)]),(0,[(0,1,3)]),(3,[(0,1,3)]),(3,[(0,1,4)]),(0,[(0,1,4)]),(0,[(2,1,4)]),(4,[(2,0,3)]),(0,[(0,2,3)]),(3,[(0,2,3)]),(3,[(0,2,4)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(4,[(2,1,3)]),(0,[(0,3,4)]),(3,[(0,3,4)]),(1,[(2,3,4)]),(2,[(2,3,4)]),(3,[(3,0,4),(0,1,2)]),(3,[(0,1,2),(0,3,5)]),(3,[(0,1,2),(0,4,5)]),(3,[(0,1,2),(0,1,3)]),(3,[(0,1,2),(0,1,4)]),(3,[(0,1,2),(0,2,3)]),(3,[(0,1,2),(0,2,4)]),(0,[(2,3,4)]),(4,[(3,0,1)]),(3,[(0,1,3),(2,2,5)]),(0,[(0,1,3),(0,4,5)]),(3,[(0,1,3),(0,4,5)]),(4,[(1,0,3)]),(0,[(0,1,3),(1,4,5)]),(0,[(0,1,3),(3,4,5)]),(4,[(3,0,3)]),(0,[(0,1,3),(2,4,5)]),(3,[(0,1,3),(2,4,5)]),(1,[(3,3,4)]),(0,[(0,1,3),(0,1,4)]),(3,[(0,1,3),(0,1,4)]),(3,[(0,1,3),(0,2,3)]),(0,[(0,1,3),(0,3,4)]),(3,[(0,1,3),(0,3,4)]),(3,[(0,1,4),(2,2,5)]),(4,[(0,0,3),(2,1,4)]),(3,[(0,1,4),(2,3,5)]),(0,[(0,1,4),(2,3,5)]),(0,[(0,1,4),(0,3,4)]),(4,[(2,0,1)]),(3,[(0,2,3),(2,1,5)]),(0,[(0,2,3),(0,4,5)]),(3,[(0,2,3),(0,4,5)]),(4,[(1,1,3)]),(0,[(0,2,3),(1,4,5)]),(0,[(0,2,3),(3,4,5)]),(4,[(3,1,3)]),(0,[(0,2,3),(2,4,5)]),(3,[(0,2,3),(2,4,5)]),(2,[(3,3,4)]),(0,[(0,2,3),(0,2,4)]),(3,[(0,2,3),(0,2,4)]),(0,[(0,2,3),(0,3,4)]),(3,[(0,2,3),(0,3,4)]),(3,[(0,2,4),(2,1,5)]),(4,[(0,1,3),(2,0,4)]),(3,[(0,2,4),(2,3,5)]),(0,[(0,2,4),(2,3,5)]),(0,[(0,2,4),(0,3,4)]),(3,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(2,1,5)]),(2,[(0,3,4),(2,1,5)]),(3,[(0,3,4),(2,2,5)]),(0,[(0,3,4),(2,2,5)]),(1,[(0,3,4),(2,1,5)]),(3,[(0,1,2),(0,1,3),(0,2,3)]),(0,[(0,1,3),(0,4,5),(2,2,6)]),(4,[(0,0,3),(2,2,4)]),(0,[(0,1,3),(0,4,5),(2,0,6)]),(1,[(0,3,4),(1,3,4)]),(4,[(0,0,3),(1,1,4)]),(3,[(0,1,3),(0,4,5),(1,2,6)]),(3,[(0,1,3),(0,4,5),(2,2,6)]),(4,[(1,0,3),(0,0,3)]),(4,[(1,0,3),(0,1,4)]),(0,[(0,1,3),(1,4,5),(0,2,6)]),(4,[(1,0,3),(0,2,4)]),(0,[(0,1,3),(1,4,5),(0,0,6)]),(0,[(0,1,3),(1,4,5),(0,3,4)]),(1,[(2,3,4),(3,3,4)]),(0,[(0,1,3),(0,1,4),(0,3,4)]),(1,[(0,3,4),(2,2,5)]),(0,[(0,2,3),(0,4,5),(2,1,6)]),(4,[(0,1,3),(2,2,4)]),(0,[(0,2,3),(0,4,5),(2,0,6)]),(2,[(0,3,4),(1,3,4)]),(4,[(0,1,3),(1,0,4)]),(3,[(0,2,3),(0,4,5),(1,1,6)]),(3,[(0,2,3),(0,4,5),(2,1,6)]),(4,[(1,1,3),(0,0,4)]),(0,[(0,2,3),(1,4,5),(0,1,6)]),(4,[(1,1,3),(0,1,3)]),(4,[(1,1,3),(0,2,4)]),(0,[(0,2,3),(1,4,5),(0,0,6)]),(0,[(0,2,3),(1,4,5),(0,3,4)]),(2,[(2,3,4),(3,3,4)]),(0,[(0,2,3),(0,2,4),(0,3,4)]),(2,[(0,3,4),(2,2,5)]),(1,[(0,3,4),(1,3,4),(3,5,6)]),(0,[(0,1,3),(1,4,5),(0,0,6),(0,3,4)]),(2,[(0,3,4),(1,3,4),(3,5,6)]),(0,[(0,2,3),(1,4,5),(0,0,6),(0,3,4)])]
def b7_t : Tabs := (b7_C.map (mkCut true b7_Z),[(52,23),(50,23)],[],[(1,0x2002a000000000002002a0000000000),(2,0x40c4000c0000000040c4000c0000000),(4,0x10304000c000000010304000c0000000),(8,0x200ea00c00000000200ea00c0000000),(16,0x14fc0000c000000014fc0000c0000000),(32,0x3efcea00000000003efcea0000000000)])
theorem b7_W : TabsP true b7_R b7_T b7_t := ⟨cutsGood b7_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b7_d : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,192]
def b7_P : List Nat := [57,77,21,27,86,89,105,30,17,47,23,68,83,28,31,18,24,29,90,106,13,40,42,63,15,98,114,88,44,104,65,14,41,48,49,51,54,55,56,58,61,62,69,70,72,74,75,76,78,12,16,22,94,96,110,111,32,34,36,38,43,50,52,53,64,71,73,81,84,120,121,122,123,87,91,92,93,124,95,97,99,100,101,102,103,107,108,109,112,125,113,115,116,117,118,119,33,35,37,39,45,46,59,60,66,67,79,80,82,85,19,20,25,26]
noncomputable def b7_D9 : List StD := ([
([w0,w1,w2,w3,wu,w1s],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D8 : List StD := ([
([w1t,w1,w2,w3,wu,w1s],0x1000048006a02d006a02d480006a00),
([w0,w7,w1,w2,w3,wu,w1s],0x100390390000000000390000039000),
([w0,w1u,w1,w2,w3,wu,w1s],0x10019000019000190000190006b006b0006b),
([w0,w1v,w1,w2,w3,wu,w1s],0x10002800028000280000280001df0028000),
([w1w,w0,w1,w2,w3,wu,w1s],0x100000300000001e8000000000),
([w0,w1,w1x,w2,w3,wu,w1s],0x1001b00001b0001b00001b0006c006c006c0),
([w0,w1,w1y,w2,w3,wu,w1s],0x10002900029000290000290001e90029000),
([w1z,w0,w1,w2,w3,wu,w1s],0x100000000400001ea000000000),
([w0,w1,w2,w3,w1A,wu,w1s],0x100002a02a02a00002a00002a001e0001e00),
([w1B,w0,w1,w2,w3,wu,w1s],0x10000000000181f00000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D7 : List StD := ([
([w1t,w7,w1,w2,w3,wu,w1s],0x100000000002d000790000079000),
([w1t,w1v,w1,w2,w3,wu,w1s],0x100000000002d00000000000),
([w1t,w1,w1y,w2,w3,wu,w1s],0x100000000000000480000000),
([w0,w1C,w1,w2,w3,wu,w1s],0x100000000000001c900000000),
([w0,w1D,w1,w2,w3,wu,w1s],0x100000000000007a000007a000),
([w0,w7,w1u,w2,w3,wu,w1s],0x100000000000001ca00000000),
([w0,w7,w1v,w2,w3,wu,w1s],0x100000000000007b000007b000),
([w0,w7,w1,w1x,w3,wu,w1s],0x100000000000001cb00000000),
([w0,w7,w1,w1y,w3,wu,w1s],0x100000000000007c000007c000),
([w0,w7,w1,w2,w3,w1A,wu,w1s],0x100000000000000000000000000001e),
([w1B,w0,w7,w1,w2,w3,wu,w1s],0x1000000000018000000000001cc0000000),
([w0,w1C,w1u,w1,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w1E,w0,w1u,w1,w2,w3,wu,w1s],0x10000000000000000000002e0000000),
([w1E,w0,w1,w2,w3,wu,w1s],0x102e00002e049000002e00490000049000),
([w0,w1F,w1u,w1,w2,w3,wu,w1s],0x1000000000000000000190000000002f0),
([w0,w1F,w1,w2,w3,wu,w1s],0x10000000007d00007d0002f002f0002f),
([w0,w1u,w1,w2,w3,wu,w1s,w1G],0x10000190000000003d0000000000000003d1cd),
([w1H,w0,w1u,w1,w2,w3,wu,w1s],0x10000000018000000000000031ce0000000),
([w1I,w0,w1u,w1,w2,w3,wu,w1s],0x1000000001a00000000000001a4a0000000),
([w1I,w0,w1,w2,w3,wu,w1s],0x101a00001a007e004b07e04a1a004b000004b0004a1a),
([w0,w1u,w1v,w2,w3,wu,w1s],0x10000000007f00007f0004c004c0004c),
([w0,w1u,w1,w1x,w2,w3,w1s],0x1000188000001880000000000000),
([w0,w1u,w1,w1y,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w1z,w0,w1u,w1,w2,w3,wu,w1s],0x100000000000000000000040000000),
([w0,w1u,w1,w2,w3,w1A,w1s],0x1004e00000004e00004e0004d004d0004d),
([w0,w1D,w1v,w1,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w1J,w0,w1v,w1,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w1J,w0,w1,w2,w3,wu,w1s],0x100000104f00000004f000004f000),
([w0,w1F,w1v,w1,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w1K,w0,w1v,w1,w2,w3,wu,w1s],0x1000000018000000000000000000000),
([w1K,w0,w1,w2,w3,wu,w1s],0x10000000005801801cf00580000058000),
([w0,w1v,w1,w1x,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w0,w1v,w1,w1y,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w0,w1v,w1,w2,w3,w1A,wu,w1s],0x100000000000000000000001d8000000),
([w0,w1,w1L,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w3,w1M,wu,w1s],0x10000000030000000000000),
([w1w,w0,w1,w1x,w2,w3,wu,w1s],0x100000000000000000000300000000),
([w0,w1C,w1,w1x,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w1N,w0,w1,w1x,w2,w3,wu,w1s],0x1000000000000000000005900000000),
([w1N,w0,w1,w2,w3,wu,w1s],0x1059000000005a0059005a000005a000),
([w0,w1,w1O,w1x,w2,w3,wu,w1s],0x100000000000001b00000000000003800),
([w0,w1,w1O,w2,w3,wu,w1s],0x1000000189000189000000038003800380),
([w0,w1,w1x,w2,w3,wu,w1s,w1P],0x100001b000003f0000000000000000003f1d90),
([w1Q,w0,w1,w1x,w2,w3,wu,w1s],0x1000001f00000000000000041da00000000),
([w1R,w0,w1,w1x,w2,w3,wu,w1s],0x1000001c0000000000000001c5b00000000),
([w1R,w0,w1,w2,w3,wu,w1s],0x101c00018a005c001c0018a05b1c005c000005c0005b1c),
([w0,w1,w1x,w1y,w3,wu,w1s],0x100000018b00018b00000005d005d005d0),
([w0,w1,w1x,w2,w3,w1A,w1s],0x1005f00005f0005f00000005e005e005e0),
([w0,w1D,w1,w1y,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w1S,w0,w1,w1y,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w1S,w0,w1,w2,w3,wu,w1s],0x10000000020680000680000068000),
([w0,w1,w1O,w1y,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w1T,w0,w1,w1y,w2,w3,wu,w1s],0x100001f000000000000000000000000),
([w1T,w0,w1,w2,w3,wu,w1s],0x10000006900001f01db00690000069000),
([w0,w1,w1y,w2,w3,w1A,wu,w1s],0x100000000000000000000001dc000000),
([w0,w1U,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w3,w1V,wu,w1s],0x10000000000004000000000),
([w0,w1F,w1,w2,w3,w1A,wu,w1s],0x100000000000000000000000000001e),
([w1W,w0,w1,w2,w3,w1A,wu,w1s],0x103000000000000000000000000000),
([w1W,w0,w1,w2,w3,wu,w1s],0x1000003000001d031dd0018c0000018c000),
([w0,w1,w1O,w2,w3,w1A,wu,w1s],0x10000000000000000000000000001e0),
([w1X,w0,w1,w2,w3,w1A,wu,w1s],0x104000000000000000000000000000),
([w1X,w0,w1,w2,w3,wu,w1s],0x1000000004005041de0018d0000018d000),
([w0,w1Y,w1,w2,w3,wu,w1s],0x100000000001800000000000),
([w0,w1,w1Z,w2,w3,wu,w1s],0x1000000000000001f0000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D6 : List StD := ([
([w1t,w1D,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w1t,w7,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([w1t,w7,w1,w1y,w3,wu,w1s],0x1000000000000000000000),
([w1J,w1t,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w1S,w1t,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w1N,w0,w1C,w2,w3,wu,w1s],0x1000000000000000000000),
([w1E,w0,w1C,w1,w3,wu,w1s],0x1000000000000000000000),
([w0,w20,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w21,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1C,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1C,w1,w1y,w3,wu,w1s],0x1000000000000000000000),
([w0,w1C,w1,w2,w3,w1A,w1s],0x1000000000000000000000),
([w1D,w1,w22,w2,w3,wu,w1s],0x1000000000000000000000),
([w1S,w0,w1D,w2,w3,wu,w1s],0x1000000000000000000000),
([w1J,w0,w1D,w1,w3,wu,w1s],0x1000000000000000000000),
([w23,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1D,w1u,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1D,w1,w1x,w3,wu,w1s],0x1000000000000000000000),
([w1E,w0,w7,w1u,w3,wu,w1s],0x1000000000000000000000),
([w0,w7,w1F,w2,w3,wu,w1s],0x1000000000000000000000),
([w1I,w0,w7,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w7,w1u,w1x,w3,w1s],0x10000000019a0000000),
([w0,w7,w1u,w1y,w3,wu,w1s],0x1000000000000000000000),
([w0,w7,w1u,w2,w3,w1A,w1s],0x1000000000000000000000),
([w1J,w0,w7,w1v,w3,wu,w1s],0x1000000000000000000000),
([w1K,w0,w7,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w7,w1v,w1x,w3,wu,w1s],0x1000000000000000000000),
([w0,w7,w1v,w1y,w3,wu,w1s],0x1000000000000000000000),
([w1N,w0,w7,w1x,w3,wu,w1s],0x1000000000000000000000),
([w0,w7,w1,w1O,w3,wu,w1s],0x1000000000000000000000),
([w1R,w0,w7,w1,w3,wu,w1s],0x1000000000000000000000),
([w0,w7,w1,w1x,w3,w1A,w1s],0x1000000000000000000000),
([w1S,w0,w7,w1y,w3,wu,w1s],0x1000000000000000000000),
([w1T,w0,w7,w1,w3,wu,w1s],0x1000000000000000000000),
([w24,w0,w1,w2,w3,wu,w1s],0x10000000000500000000000),
([w0,w25,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w7,w1Y,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w7,w1,w1Z,w3,wu,w1s],0x1000000000000000000000),
([w1N,w0,w1u,w2,w3,wu,w1s],0x1000000000000000000000),
([w1E,w0,w1u,w1,w1x,w3,w1s],0x1000000000000000000000),
([w26,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w27,w2,w3,wu,w1s],0x1000000000000000000000),
([w1E,w0,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([w1z,w1E,w0,w1,w3,wu,w1s],0x1000000000000000000000),
([w1E,w0,w1,w2,w3,w1A,w1s],0x1000000000000000000000),
([w1W,w0,w1u,w2,w3,wu,w1s],0x1000000000000000000000),
([w28,w0,w1u,w1,w3,wu,w1s],0x1000005000000000013c000000),
([w29,w0,w1u,w1,w2,wu,w1s],0x1000006000000000062b000000),
([w1K,w0,w1u,w1,w2,w3,w1s],0x1000000000000000000000),
([w0,w1F,w1,w2,w3,wu,w1G],0x10000000019b0000000000000),
([w1I,w0,w1F,w1,w2,w3,wu],0x1000000000000000000000),
([w1W,w0,w1F,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1F,w1,w2a,w3,wu,w1s],0x1000000000000019d0000000019c),
([w28,w0,w1F,w1,w3,wu,w1s],0x10000000006d0000003c1000000),
([w28,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w28,w0,w1,w3,wu,w1s],0x100000003c1006d000000),
([w29,w0,w1F,w1,w2,wu,w1s],0x10000000000000002b6000000),
([w29,w0,w1,w2,wu,w1s],0x100000002b6000000002b6),
([w1K,w0,w1F,w1,w2,w3,w1s],0x1000000000000000000000),
([w1I,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1F,w1,w1x,w2,w3,w1s],0x1000000000000000000000),
([w0,w1u,w1v,w2,w3,wu,w1G],0x100000000000000000000019e19f),
([w0,w1u,w1,w2b,w3,wu,w1s],0x1000000006e00000000000006e1a8),
([w0,w1u,w1,w2,w2c,wu,w1s],0x1000000003a00000000000003a1a9),
([w0,w1u,w1,w2,w3,w1A,w1G],0x10000000000000000000003d1aa),
([w1H,w1I,w0,w1,w2,w3,wu],0x100001ab00000000000000000),
([w1I,w0,w1u,w1v,w2,w3,wu],0x1000000000000000000000),
([w1I,w0,w1u,w1,w2,w3,w1A],0x1000000000000000000000),
([w0,w2d,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w1I,w0,w1,w1x,w2,w3,w1s],0x1000000000000000000000),
([w1J,w0,w1u,w2,w3,wu,w1s],0x10000010000000000000000),
([w1K,w0,w1u,w1v,w2,w3,w1s],0x1000000000000000000000),
([w0,w1u,w1v,w1x,w2,w3,w1s],0x1000000000000000000000),
([w0,w1u,w1v,w2,w3,w1A,w1s],0x100000000000000001ac00000),
([w1N,w0,w1u,w1x,w2,w3,w1s],0x1000000000000000000000),
([w0,w1u,w1,w1O,w2,w3,w1s],0x1000000000000000000000),
([w1R,w0,w1u,w1,w2,w3,w1s],0x1000000000000000000000),
([w0,w1u,w1,w1x,w1y,w3,w1s],0x1000000000000000000000),
([w0,w1,w2,w2e,w3,wu,w1s],0x1000000000000000000000),
([w2f,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w2g,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w2h,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1u,w1U,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1u,w1,w2,w3,w1V,w1s],0x1000000000000000000000),
([w1W,w0,w1u,w2,w3,w1A,w1s],0x1000000000000000000000),
([w1X,w0,w1u,w1,w2,w3,w1s],0x10000005000000000000000),
([w1S,w0,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([w2i,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2j,w2,w3,wu,w1s],0x10000010000000000000000),
([w1J,w0,w1,w1y,w3,wu,w1s],0x1000000000000000000000),
([w1W,w0,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([w28,w0,w1v,w1,w3,wu,w1s],0x10000500000000000000000),
([w29,w0,w1v,w1,w2,wu,w1s],0x100001ad00000000000000000),
([w1I,w0,w1v,w1,w2,w3,wu],0x1000000000000000000000),
([w0,w2k,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w1K,w0,w1,w2,w3,w1A,w1s],0x1000000000000000000000),
([w0,w1,w2,w2l,w3,wu,w1s],0x1000000000000000000000),
([w2m,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2n,w2,w3,wu,w1s],0x1000000000000000000000),
([w2o,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w1x,w1L,w3,wu,w1s],0x1000000000000000000000),
([w2p,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w1x,w2,w3,w1M,w1s],0x1000000000000000000000),
([w0,w1,w2q,w2,w3,wu,w1s],0x1000000000000000000000),
([w1w,w1N,w0,w2,w3,wu,w1s],0x1000000000000000000000),
([w1E,w0,w1,w1x,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w2r,w3,wu,w1s],0x1000000000000000000000),
([w1N,w0,w1,w1y,w3,wu,w1s],0x1000000000000000000000),
([w1N,w0,w1,w2,w3,w1A,w1s],0x1000000000000000000000),
([w2s,w0,w1x,w2,w3,wu,w1s],0x1000001d000000000023e000000),
([w1X,w0,w1,w1x,w3,wu,w1s],0x1000000000000000000000),
([w2t,w0,w1,w1x,w2,wu,w1s],0x100070000000000072c0000000),
([w1T,w0,w1,w1x,w2,w3,w1s],0x1000000000000000000000),
([w0,w1,w1O,w2,w3,wu,w1P],0x1000001ae0000000000000000),
([w1R,w0,w1,w1O,w2,w3,wu],0x1000000000000000000000),
([w0,w1O,w2,w2u,w3,wu,w1s],0x100000000000001b8000000001af),
([w2s,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w2s,w0,w1O,w2,w3,wu,w1s],0x10000000006f0000003e2000000),
([w2s,w0,w2,w3,wu,w1s],0x100000003e2006f000000),
([w1X,w0,w1,w1O,w3,wu,w1s],0x1000000000000000000000),
([w2t,w0,w1,w1O,w2,wu,w1s],0x1000000000000002c70000000),
([w2t,w0,w1,w2,wu,w1s],0x100000002c7000000002c7),
([w1T,w0,w1,w1O,w2,w3,w1s],0x1000000000000000000000),
([w1R,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w2v,w1x,w2,w3,wu,w1s],0x10000078000000000000000781b90),
([w0,w1,w1x,w1y,w3,wu,w1P],0x1000000000000000000001ba1bb0),
([w0,w1,w1x,w2,w2w,wu,w1s],0x1000003b0000000000000003b1bc0),
([w0,w1,w1x,w2,w3,w1A,w1P],0x1000000000000000000003f1bd0),
([w1Q,w1R,w0,w1,w2,w3,wu],0x1001be0000000000000000000),
([w1R,w0,w1,w1x,w1y,w3,wu],0x1000000000000000000000),
([w1R,w0,w1,w1x,w2,w3,w1A],0x1000000000000000000000),
([w0,w2x,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w1S,w0,w1,w1x,w3,wu,w1s],0x10000000020000000000000),
([w1T,w0,w1,w1x,w1y,w3,w1s],0x1000000000000000000000),
([w0,w1,w1x,w1y,w3,w1A,w1s],0x100000000000000001bf00000),
([w1W,w0,w1,w1x,w2,w3,w1s],0x10000000001d000000000000),
([w1X,w0,w1,w1x,w3,w1A,w1s],0x1000000000000000000000),
([w0,w1,w2,w2y,w3,wu,w1s],0x10000000000002000000000),
([w2s,w0,w1y,w2,w3,wu,w1s],0x100001d00000000000000000),
([w1X,w0,w1,w1y,w3,wu,w1s],0x1000000000000000000000),
([w2t,w0,w1,w1y,w2,wu,w1s],0x1001c80000000000000000000),
([w1R,w0,w1,w1y,w2,w3,wu],0x1000000000000000000000),
([w0,w2z,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w1T,w0,w1,w2,w3,w1A,w1s],0x1000000000000000000000),
([w2A,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w2B,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w28,w0,w1,w3,w1A,wu,w1s],0x10100000000000000000000),
([w29,w0,w1,w2,w1A,wu,w1s],0x10600000000000000000000),
([w1I,w0,w1,w2,w3,w1A,wu],0x1000000000000000000000),
([w0,w1,w2C,w2,w3,wu,w1s],0x1000000000000001d0000000),
([w2s,w0,w2,w3,w1A,wu,w1s],0x10200000000000000000000),
([w2t,w0,w1,w2,w1A,wu,w1s],0x10700000000000000000000),
([w1R,w0,w1,w2,w3,w1A,wu],0x1000000000000000000000),
([w0,w2D,w1,w2,w3,wu,w1s],0x10000000000500000000000),
([w2E,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w2F,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
noncomputable def b7_D5 : List StD := ([
([w1N,w1E,w0,w3,wu,w1s],0x1000000000000000),
([w2s,w0,w2,w3,wu,w1s],0x1000000000000000),
([w28,w0,w1,w3,wu,w1s],0x1000000000000000),
([w2G,w0,w1,w2,wu,w1s],0x1000000000000000),
([w1S,w22,w2,w3,wu,w1s],0x1000000000000000),
([w1J,w1,w22,w3,wu,w1s],0x1000000000000000),
([w1S,w1J,w0,w3,wu,w1s],0x1000000000000000),
([w0,w1D,w1u,w1x,w3,w1s],0x1000000000000000),
([w0,w7,w1F,w1x,w3,w1s],0x1000000000000000),
([w1I,w0,w7,w1x,w3,w1s],0x1000000000000000),
([w0,w7,w1u,w1O,w3,w1s],0x1000000000000000),
([w1R,w0,w7,w1u,w3,w1s],0x1000000000000000),
([w0,w7,w2e,w3,wu,w1s],0x1000000000000000),
([w0,w7,w2l,w3,wu,w1s],0x1000000000000000),
([w1z,w0,w1,w27,w3,wu],0x1000000000000000),
([w1E,w0,w1U,w3,wu,w1s],0x1000000000000000),
([w1E,w0,w1,w3,w1V,w1s],0x1000000000000000),
([w1W,w1I,w0,w2,w3,wu],0x1000000000000000),
([w1K,w1I,w0,w1,w2,w3],0x1000000000000000),
([w2H,w0,w1,w2,w3,wu],0x1000018e00000000000),
([w1W,w0,w2a,w3,wu,w1s],0x1000000000000000),
([w1W,w1K,w0,w2,w3,w1s],0x1000000000000000),
([w29,w0,w1,w2a,wu,w1s],0x1000000000000000),
([w28,w29,w0,w1,wu,w1s],0x1000000000000000),
([w0,w1u,w1,w2,w2c,w1A],0x10000000000000003a18f),
([w0,w1u,w2,w2l,w3,w1s],0x1000000000000000),
([w0,w1,w1x,w2e,w3,w1s],0x1000000000000000),
([w2I,w0,w1,w2,wu,w1s],0x1000000000000000),
([w2J,w0,w1,w2,wu,w1s],0x1000000000000000),
([w1N,w0,w1L,w3,wu,w1s],0x1000000000000000),
([w1N,w0,w2,w3,w1M,w1s],0x1000000000000000),
([w1w,w0,w2,w2r,w3,wu],0x1000000000000000),
([w1X,w1R,w0,w1,w3,wu],0x1000000000000000),
([w1T,w1R,w0,w1,w2,w3],0x1000000000000000),
([w2K,w0,w1,w2,w3,wu],0x1001980000000000000),
([w1X,w0,w2u,w3,wu,w1s],0x1000000000000000),
([w2t,w0,w2,w2u,wu,w1s],0x1000000000000000),
([w2s,w2t,w0,w2,wu,w1s],0x1000000000000000),
([w1X,w1T,w0,w1,w3,w1s],0x1000000000000000),
([w0,w1,w1x,w2,w2w,w1A],0x1000000000000003b1990)] : List (List Nat × Nat)).map fun p => (p.1, rdS b7_P b7_d 900 p.2 b7_d)
def b7_D4 : List StD := []
theorem b7_I4 : LevelN true b7_T 4 b7_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b7_C5x0 : levelOK true b7_T b7_t 4 (b7_D4.map Prod.fst) ((b7_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C5x1 : levelOK true b7_T b7_t 4 (b7_D4.map Prod.fst) ((b7_D5.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C5x2 : levelOK true b7_T b7_t 4 (b7_D4.map Prod.fst) ((b7_D5.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I5 : LevelN true b7_T 5 b7_D5 := levelStep b7_B b7_W b7_I4 (chunks 16 b7_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C5x0
  · exact b7_C5x1
  · exact b7_C5x2
  ))
set_option maxRecDepth 100000 in
theorem b7_C6x0 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C6x1 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C6x2 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C6x3 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C6x4 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C6x5 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C6x6 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C6x7 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C6x8 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C6x9 : levelOK true b7_T b7_t 5 (b7_D5.map Prod.fst) ((b7_D6.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I6 : LevelN true b7_T 6 b7_D6 := levelStep b7_B b7_W b7_I5 (chunks 16 b7_D6 10 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C6x0
  · exact b7_C6x1
  · exact b7_C6x2
  · exact b7_C6x3
  · exact b7_C6x4
  · exact b7_C6x5
  · exact b7_C6x6
  · exact b7_C6x7
  · exact b7_C6x8
  · exact b7_C6x9
  ))
set_option maxRecDepth 100000 in
theorem b7_C7x0 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C7x1 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C7x2 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C7x3 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_C7x4 : levelOK true b7_T b7_t 6 (b7_D6.map Prod.fst) ((b7_D7.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I7 : LevelN true b7_T 7 b7_D7 := levelStep b7_B b7_W b7_I6 (chunks 16 b7_D7 5 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C7x0
  · exact b7_C7x1
  · exact b7_C7x2
  · exact b7_C7x3
  · exact b7_C7x4
  ))
set_option maxRecDepth 100000 in
theorem b7_C8x0 : levelOK true b7_T b7_t 7 (b7_D7.map Prod.fst) ((b7_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I8 : LevelN true b7_T 8 b7_D8 := levelStep b7_B b7_W b7_I7 (chunks 16 b7_D8 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C8x0
  ))
set_option maxRecDepth 100000 in
theorem b7_C9x0 : levelOK true b7_T b7_t 8 (b7_D8.map Prod.fst) ((b7_D9.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b7_I9 : LevelN true b7_T 9 b7_D9 := levelStep b7_B b7_W b7_I8 (chunks 16 b7_D9 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b7_C9x0
  ))
theorem b7_L : LowN true b7_R b7_T 10 := lowSearch b7_B b7_I9 (by decide +kernel)
def b8_T : Nat := 0xffffc8c0f8008800f000000000000000
def b8_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b8_E : List (Nat × Nat × Nat) := [(0,74,75),(1,73,75),(2,56,60),(3,52,60),(4,44,60),(5,28,60),(6,11,75)]
theorem b8_B : baseOK b8_T b8_R b8_E = true := by decide +kernel
theorem b8_S0 : SliceN true b8_R b8_T (0xcccccccccccccccccccccccccccccccc,10,[0, 2, 4, 3, 5, 6]) := mkSlice (w:=2) b8_B b7_B b7_L (by decide +kernel)
def b8_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,10,[0, 2, 4, 3, 5, 6])]
theorem b8_Y : ∀ s ∈ b8_Z, SliceN true b8_R b8_T s := by
  unfold b8_Z
  simp only [List.forall_mem_cons]
  exact ⟨b8_S0,by simp⟩
def b8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b8_t : Tabs := (b8_C.map (mkCut true b8_Z),[],[],[(1,0x800080088000000000000000000),(2,0xc8c0080088000000000000000000),(4,0x40c070000000f000000000000000),(8,0x800f8008800f000000000000000),(16,0x373f000070000000f000000000000000),(32,0x7ff40c000000000f000000000000000),(64,0xfffc8c0f80088000000000000000000)])
theorem b8_W : TabsP true b8_R b8_T b8_t := ⟨cutsGood b8_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b8_d : List Nat := []
def b8_P : List Nat := [0]
noncomputable def b8_D10 : List StD := ([
([w0,w1,w2,w3,wu,w1s,w2L],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b8_P b8_d 900 p.2 b8_d)
def b8_D9 : List StD := []
theorem b8_I9 : LevelN true b8_T 9 b8_D9 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b8_C10x0 : levelOK true b8_T b8_t 9 (b8_D9.map Prod.fst) ((b8_D10.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b8_I10 : LevelN true b8_T 10 b8_D10 := levelStep b8_B b8_W b8_I9 (chunks 16 b8_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b8_C10x0
  ))
theorem b8_L : LowN true b8_R b8_T 11 := lowSearch b8_B b8_I10 (by decide +kernel)
def b9_T : Nat := 0xeee0c000eee0c000eee0c000eee0c000
def b9_R : List Nat := [0, 1, 2, 3, 4]
def b9_E : List (Nat × Nat × Nat) := [(0,20,21),(1,12,14),(2,10,14),(3,6,14),(4,5,21)]
theorem b9_B : baseOK b9_T b9_R b9_E = true := by decide +kernel
theorem b9_S0 : SliceN true b9_R b9_T (0x44444444,4,[2, 3, 4]) := mkSlice (w:=2) b9_B b0_B b0_L (by decide +kernel)
theorem b9_S1 : SliceN true b9_R b9_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b9_B b0_B b0_L (by decide +kernel)
def b9_Z : List SliceD := [(0x44444444,4,[2, 3, 4]),(0x88888888,4,[2, 3, 4])]
theorem b9_Y : ∀ s ∈ b9_Z, SliceN true b9_R b9_T s := by
  unfold b9_Z
  simp only [List.forall_mem_cons]
  exact ⟨b9_S0,b9_S1,by simp⟩
def b9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def b9_t : Tabs := (b9_C.map (mkCut true b9_Z),[(25,13),(21,13)],[],[(1,0x22200000222000002220000022200000),(2,0x4440c0004440c0004440c0004440c000),(4,0xe0c00000e0c00000e0c00000e0c000),(8,0xe00c0000e00c0000e00c0000e00c000),(16,0x2ee000002ee000002ee000002ee00000)])
theorem b9_W : TabsP true b9_R b9_T b9_t := ⟨cutsGood b9_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b9_d : List Nat := [0,1,124,125,192]
def b9_P : List Nat := []
noncomputable def b9_D6 : List StD := ([
([w0,w1,w2,w3,wu],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D5 : List StD := ([
([w0,w1,w9,w2,w3,wu],0x1000000000000000),
([w0,w1,w2,w3,wS,wu],0x1000000000000000),
([wT,w0,w1,w2,w3,wu],0x1000000000000000),
([wU,w0,w1,w2,w3,wu],0x1000000000000000),
([w0,w1,w1x,w2,w3,wu],0x1000000000000000),
([w0,w1,w2,w3,wu,w2M],0x1000000000000000),
([w2N,w0,w1,w2,w3,wu],0x1000000000000000),
([w2O,w0,w1,w2,w3,wu],0x1000000000000000),
([w0,w1,w2,wv,w3,wu],0x1000000000000000),
([w0,w1,w2,w3,wu,ww],0x1000000000000000),
([wx,w0,w1,w2,w3,wu],0x1000000000000000),
([wy,w0,w1,w2,w3,wu],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D4 : List StD := ([
([w0,w1,w9,wS,wu],0x10000000000),
([w0,w1n,w2,w3,wu],0x10000000000),
([w0,w1,w2,w3,w2P],0x10000000000),
([w2Q,w0,w1,w2,w3],0x10000000000),
([wT,wU,w0,w1,wu],0x10000000000),
([w0,w1,w2,w2R,wu],0x10000000000),
([w2S,w0,w1,w2,wu],0x10000000000),
([w0,w2T,w2,w3,wu],0x10000000000),
([w0,w1,w2,w2U,wu],0x10000000000),
([w2V,w0,w1,w2,wu],0x10000000000),
([w2N,w2O,w0,w1,w3],0x10000000000),
([w0,w1,w3,w2W,wu],0x10000000000),
([wA,w0,w1,w3,wu],0x10000000000),
([w0,wB,w2,w3,wu],0x10000000000),
([w0,w1,wC,w3,wu],0x10000000000),
([w2X,w0,w1,w3,wu],0x10000000000),
([wx,wy,w0,w1,w2],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
noncomputable def b9_D3 : List StD := ([
([w2Y,w0,w1,wu],0x1000000),
([w0,w1,w9,w2P],0x1000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b9_P b9_d 900 p.2 b9_d)
def b9_D2 : List StD := []
theorem b9_I2 : LevelN true b9_T 2 b9_D2 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b9_C3x0 : levelOK true b9_T b9_t 2 (b9_D2.map Prod.fst) ((b9_D3.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I3 : LevelN true b9_T 3 b9_D3 := levelStep b9_B b9_W b9_I2 (chunks 16 b9_D3 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C3x0
  ))
set_option maxRecDepth 100000 in
theorem b9_C4x0 : levelOK true b9_T b9_t 3 (b9_D3.map Prod.fst) ((b9_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_C4x1 : levelOK true b9_T b9_t 3 (b9_D3.map Prod.fst) ((b9_D4.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I4 : LevelN true b9_T 4 b9_D4 := levelStep b9_B b9_W b9_I3 (chunks 16 b9_D4 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C4x0
  · exact b9_C4x1
  ))
set_option maxRecDepth 100000 in
theorem b9_C5x0 : levelOK true b9_T b9_t 4 (b9_D4.map Prod.fst) ((b9_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I5 : LevelN true b9_T 5 b9_D5 := levelStep b9_B b9_W b9_I4 (chunks 16 b9_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b9_C6x0 : levelOK true b9_T b9_t 5 (b9_D5.map Prod.fst) ((b9_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b9_I6 : LevelN true b9_T 6 b9_D6 := levelStep b9_B b9_W b9_I5 (chunks 16 b9_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b9_C6x0
  ))
theorem b9_L : LowN true b9_R b9_T 7 := lowSearch b9_B b9_I6 (by decide +kernel)
def b10_T : Nat := 0xffe08000ffe08000ffe08000ffe08000
def b10_R : List Nat := [0, 1, 2, 3, 4]
def b10_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,5,21)]
theorem b10_B : baseOK b10_T b10_R b10_E = true := by decide +kernel
theorem b10_S0 : SliceN false b10_R b10_T (0xf0f0f0f0,6,[0, 1, 3, 4]) := mkSlice (w:=4) b10_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b10_S1 : SliceN false b10_R b10_T (0x88888888,4,[2, 3, 4]) := mkSlice (w:=3) b10_B b0_B (lower_down b0_L) (by decide +kernel)
def b10_Z : List SliceD := [(0xf0f0f0f0,6,[0, 1, 3, 4]),(0x88888888,4,[2, 3, 4])]
theorem b10_Y : ∀ s ∈ b10_Z, SliceN false b10_R b10_T s := by
  unfold b10_Z
  simp only [List.forall_mem_cons]
  exact ⟨b10_S0,b10_S1,by simp⟩
def b10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,2,3)]),(0,[(0,0,2)]),(0,[(0,0,3)]),(0,[(0,1,2)]),(0,[(0,1,3)])]
def b10_t : Tabs := (b10_C.map (mkCut false b10_Z),[(21,13)],[(21,11,19,15,13,24),(22,13,20,15,7,21),(15,20,14,21,13,22),(21,14,20,15,7,22),(22,13,20,15,7,24),(22,11,19,15,14,24)],[(1,0x208000002080000020800000208000),(2,0x408000004080000040800000408000),(4,0xe0800000e0800000e0800000e08000),(8,0x1f0080001f0080001f0080001f008000),(16,0x7fe000007fe000007fe000007fe00000)])
theorem b10_W : TabsP false b10_R b10_T b10_t := ⟨cutsGood b10_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b10_d : List Nat := [0,142,1,143,2,144,3,4,5,145,6,124,192]
def b10_P : List Nat := [146,147]
noncomputable def b10_D7 : List StD := ([
([w0,w1,w2,w3,wu],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D6 : List StD := ([
([w6,w0,w1,w2,w3,wu],0x10000000100000000),
([w2Z,w0,w1,w2,w3,wu],0x10000000010000000),
([w0,w8,w1,w2,w3,wu],0x10000000200000000),
([w0,w1u,w1,w2,w3,wu],0x1000000000000000),
([w0,w1,w2,wv,w3,wu],0x1000000000000000),
([w0,w1,w2,w3,wu,ww],0x1000000000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
noncomputable def b10_D5 : List StD := ([
([w30,w1,w2,w3,wu],0x10000000000),
([w0,wB,w2,w3,wu],0x10000000000),
([w0,w1,wC,w3,wu],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b10_P b10_d 900 p.2 b10_d)
def b10_D4 : List StD := []
theorem b10_I4 : LevelN false b10_T 4 b10_D4 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b10_C5x0 : levelOK false b10_T b10_t 4 (b10_D4.map Prod.fst) ((b10_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I5 : LevelN false b10_T 5 b10_D5 := levelStep b10_B b10_W b10_I4 (chunks 16 b10_D5 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C5x0
  ))
set_option maxRecDepth 100000 in
theorem b10_C6x0 : levelOK false b10_T b10_t 5 (b10_D5.map Prod.fst) ((b10_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I6 : LevelN false b10_T 6 b10_D6 := levelStep b10_B b10_W b10_I5 (chunks 16 b10_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C6x0
  ))
set_option maxRecDepth 100000 in
theorem b10_C7x0 : levelOK false b10_T b10_t 6 (b10_D6.map Prod.fst) ((b10_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b10_I7 : LevelN false b10_T 7 b10_D7 := levelStep b10_B b10_W b10_I6 (chunks 16 b10_D7 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b10_C7x0
  ))
theorem b10_L : LowN false b10_R b10_T 8 := lowSearch b10_B b10_I7 (by decide +kernel)
def b11_T : Nat := 0xfef08800fef08800fef08800fef08800
def b11_R : List Nat := [0, 1, 2, 3, 4]
def b11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
theorem b11_B : baseOK b11_T b11_R b11_E = true := by decide +kernel
theorem b11_S0 : SliceN false b11_R b11_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) b11_B b0_B (lower_down b0_L) (by decide +kernel)
def b11_Z : List SliceD := [(0xf000f00,4,[0, 1, 4])]
theorem b11_Y : ∀ s ∈ b11_Z, SliceN false b11_R b11_T s := by
  unfold b11_Z
  simp only [List.forall_mem_cons]
  exact ⟨b11_S0,by simp⟩
def b11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b11_t : Tabs := (b11_C.map (mkCut false b11_Z),[],[(25,7,19,11,13,20),(26,13,24,11,14,20),(26,7,19,11,14,20)],[(1,0x2008800020088000200880002008800),(2,0x4008800040088000400880004008800),(4,0x10f0000010f0000010f0000010f00000),(8,0xe0088000e0088000e0088000e008800),(16,0x76f0000076f0000076f0000076f00000)])
theorem b11_W : TabsP false b11_R b11_T b11_t := ⟨cutsGood b11_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b11_d : List Nat := []
def b11_P : List Nat := [0,142,143,144]
noncomputable def b11_D6 : List StD := ([
([w0,w1,w2,w3,wu],0x10101010240101023010102)] : List (List Nat × Nat)).map fun p => (p.1, rdS b11_P b11_d 900 p.2 b11_d)
def b11_D5 : List StD := []
theorem b11_I5 : LevelN false b11_T 5 b11_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b11_C6x0 : levelOK false b11_T b11_t 5 (b11_D5.map Prod.fst) ((b11_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b11_I6 : LevelN false b11_T 6 b11_D6 := levelStep b11_B b11_W b11_I5 (chunks 16 b11_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b11_C6x0
  ))
theorem b11_L : LowN false b11_R b11_T 7 := lowSearch b11_B b11_I6 (by decide +kernel)
def b12_T : Nat := 0xfcecf800fcecf800fcecf800fcecf800
def b12_R : List Nat := [0, 1, 2, 3, 4]
def b12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11),(4,2,18)]
theorem b12_B : baseOK b12_T b12_R b12_E = true := by decide +kernel
def b12_Z : List SliceD := []
theorem b12_Y : ∀ s ∈ b12_Z, SliceN false b12_R b12_T s := by
  intro s h; cases h
def b12_C : List (Nat × List (Nat × Nat × Nat)) := []
def b12_t : Tabs := (b12_C.map (mkCut false b12_Z),[],[(21,10,25,12,7,18),(11,20,25,18,7,12),(11,20,10,21,7,12),(11,20,10,21,25,18)],[(1,0x200800002008000020080000200800),(2,0xc4c08000c4c08000c4c08000c4c0800),(4,0x30207000302070003020700030207000),(8,0x1000f8001000f8001000f8001000f800),(16,0x4ec000004ec000004ec000004ec0000)])
theorem b12_W : TabsP false b12_R b12_T b12_t := ⟨cutsGood b12_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b12_d : List Nat := []
def b12_P : List Nat := [142,143,144,145]
noncomputable def b12_D6 : List StD := ([
([w0,w1,w2,w3,wu],0x10402014030101302010201)] : List (List Nat × Nat)).map fun p => (p.1, rdS b12_P b12_d 900 p.2 b12_d)
def b12_D5 : List StD := []
theorem b12_I5 : LevelN false b12_T 5 b12_D5 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b12_C6x0 : levelOK false b12_T b12_t 5 (b12_D5.map Prod.fst) ((b12_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b12_I6 : LevelN false b12_T 6 b12_D6 := levelStep b12_B b12_W b12_I5 (chunks 16 b12_D6 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b12_C6x0
  ))
theorem b12_L : LowN false b12_R b12_T 7 := lowSearch b12_B b12_I6 (by decide +kernel)
def b13_T : Nat := 0xfc80fc80fc80fc80fc80fc80fc80fc80
def b13_R : List Nat := [0, 1, 2, 3]
def b13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
theorem b13_B : baseOK b13_T b13_R b13_E = true := by decide +kernel
theorem b13_S0 : SliceN true b13_R b13_T (0xaaaa,4,[1, 2, 3]) := mkSlice (w:=1) b13_B b0_B b0_L (by decide +kernel)
def b13_Z : List SliceD := [(0xaaaa,4,[1, 2, 3])]
theorem b13_Y : ∀ s ∈ b13_Z, SliceN true b13_R b13_T s := by
  unfold b13_Z
  simp only [List.forall_mem_cons]
  exact ⟨b13_S0,by simp⟩
def b13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b13_t : Tabs := (b13_C.map (mkCut true b13_Z),[],[],[(1,0x800080008000800080008000800080),(2,0xc800c800c800c800c800c800c800c80),(4,0x30803080308030803080308030803080),(8,0x7c007c007c007c007c007c007c007c00)])
theorem b13_W : TabsP true b13_R b13_T b13_t := ⟨cutsGood b13_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b13_d : List Nat := []
def b13_P : List Nat := [0]
noncomputable def b13_D4 : List StD := ([
([w0,w1,w2,w3],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b13_P b13_d 900 p.2 b13_d)
def b13_D3 : List StD := []
theorem b13_I3 : LevelN true b13_T 3 b13_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b13_C4x0 : levelOK true b13_T b13_t 3 (b13_D3.map Prod.fst) ((b13_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b13_I4 : LevelN true b13_T 4 b13_D4 := levelStep b13_B b13_W b13_I3 (chunks 16 b13_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b13_C4x0
  ))
theorem b13_L : LowN true b13_R b13_T 5 := lowSearch b13_B b13_I4 (by decide +kernel)
def b14_T : Nat := 0xe800e800e800e800e800e800e800e800
def b14_R : List Nat := [0, 1, 2, 3]
def b14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11)]
theorem b14_B : baseOK b14_T b14_R b14_E = true := by decide +kernel
theorem b14_S0 : SliceN true b14_R b14_T (0xff00,4,[0, 1, 2]) := mkSlice (w:=8) b14_B b0_B b0_L (by decide +kernel)
def b14_Z : List SliceD := [(0xff00,4,[0, 1, 2])]
theorem b14_Y : ∀ s ∈ b14_Z, SliceN true b14_R b14_T s := by
  unfold b14_Z
  simp only [List.forall_mem_cons]
  exact ⟨b14_S0,by simp⟩
def b14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b14_t : Tabs := (b14_C.map (mkCut true b14_Z),[],[],[(1,0x28002800280028002800280028002800),(2,0x48004800480048004800480048004800),(4,0x60006000600060006000600060006000),(8,0xe800e800e800e800e800e800e800e800)])
theorem b14_W : TabsP true b14_R b14_T b14_t := ⟨cutsGood b14_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b14_d : List Nat := []
def b14_P : List Nat := [0]
noncomputable def b14_D4 : List StD := ([
([w0,w1,w2,w3],0x1010100100)] : List (List Nat × Nat)).map fun p => (p.1, rdS b14_P b14_d 900 p.2 b14_d)
def b14_D3 : List StD := []
theorem b14_I3 : LevelN true b14_T 3 b14_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b14_C4x0 : levelOK true b14_T b14_t 3 (b14_D3.map Prod.fst) ((b14_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b14_I4 : LevelN true b14_T 4 b14_D4 := levelStep b14_B b14_W b14_I3 (chunks 16 b14_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b14_C4x0
  ))
theorem b14_L : LowN true b14_R b14_T 5 := lowSearch b14_B b14_I4 (by decide +kernel)
def b15_T : Nat := 0xfec0fec0fec0fec0fec0fec0fec0fec0
def b15_R : List Nat := [0, 1, 2, 3]
def b15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem b15_B : baseOK b15_T b15_R b15_E = true := by decide +kernel
theorem b15_S0 : SliceN true b15_R b15_T (0x5555,4,[1, 2, 3]) := mkSlice (w:=0) b15_B b0_B b0_L (by decide +kernel)
def b15_Z : List SliceD := [(0x5555,4,[1, 2, 3])]
theorem b15_Y : ∀ s ∈ b15_Z, SliceN true b15_R b15_T s := by
  unfold b15_Z
  simp only [List.forall_mem_cons]
  exact ⟨b15_S0,by simp⟩
def b15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b15_t : Tabs := (b15_C.map (mkCut true b15_Z),[],[],[(1,0x2000200020002000200020002000200),(2,0x4c004c004c004c004c004c004c004c0),(4,0x10c010c010c010c010c010c010c010c0),(8,0x3e003e003e003e003e003e003e003e00)])
theorem b15_W : TabsP true b15_R b15_T b15_t := ⟨cutsGood b15_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b15_d : List Nat := []
def b15_P : List Nat := [0]
noncomputable def b15_D4 : List StD := ([
([w0,w1,w2,w3],0x1000010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b15_P b15_d 900 p.2 b15_d)
def b15_D3 : List StD := []
theorem b15_I3 : LevelN true b15_T 3 b15_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b15_C4x0 : levelOK true b15_T b15_t 3 (b15_D3.map Prod.fst) ((b15_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b15_I4 : LevelN true b15_T 4 b15_D4 := levelStep b15_B b15_W b15_I3 (chunks 16 b15_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b15_C4x0
  ))
theorem b15_L : LowN true b15_R b15_T 5 := lowSearch b15_B b15_I4 (by decide +kernel)
def b16_T : Nat := 0xfcecf800a0000000fcecf800a0000000
def b16_R : List Nat := [0, 1, 2, 3, 4, 5]
def b16_E : List (Nat × Nat × Nat) := [(0,28,29),(1,41,43),(2,25,29),(3,21,29),(4,13,29),(5,11,43)]
theorem b16_B : baseOK b16_T b16_R b16_E = true := by decide +kernel
theorem b16_S0 : SliceN false b16_R b16_T (0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]) := mkSlice (w:=1) b16_B b9_B (lower_down b9_L) (by decide +kernel)
theorem b16_S1 : SliceN false b16_R b16_T (0xcccccccccccccccc,8,[0, 2, 3, 4, 5]) := mkSlice (w:=2) b16_B b10_B b10_L (by decide +kernel)
theorem b16_S2 : SliceN false b16_R b16_T (0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]) := mkSlice (w:=4) b16_B b3_B (lower_down b3_L) (by decide +kernel)
theorem b16_S3 : SliceN false b16_R b16_T (0xffff0000ffff0000,7,[0, 3, 1, 2, 5]) := mkSlice (w:=16) b16_B b11_B b11_L (by decide +kernel)
theorem b16_S4 : SliceN false b16_R b16_T (0xffffffff00000000,7,[0, 1, 2, 3, 4]) := mkSlice (w:=32) b16_B b12_B b12_L (by decide +kernel)
theorem b16_S5 : SliceN false b16_R b16_T (0x8888888888888888,5,[2, 3, 4, 5]) := mkSlice (w:=3) b16_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b16_S6 : SliceN false b16_R b16_T (0x2020202020202020,4,[3, 4, 5]) := mkSlice (w:=5) b16_B b0_B (lower_down b0_L) (by decide +kernel)
theorem b16_S7 : SliceN false b16_R b16_T (0xc0c0c0c0c0c0c0c0,5,[0, 3, 4, 5]) := mkSlice (w:=6) b16_B b13_B (lower_down b13_L) (by decide +kernel)
theorem b16_S8 : SliceN false b16_R b16_T (0xcc00cc00cc00cc00,6,[0, 2, 4, 5]) := mkSlice (w:=10) b16_B b5_B (lower_down b5_L) (by decide +kernel)
theorem b16_S9 : SliceN false b16_R b16_T (0x3333000033330000,5,[0, 3, 5, 2]) := mkSlice (w:=16) b16_B b14_B (lower_down b14_L) (by decide +kernel)
theorem b16_S10 : SliceN false b16_R b16_T (0xf0f00000f0f00000,5,[1, 0, 3, 5]) := mkSlice (w:=20) b16_B b15_B (lower_down b15_L) (by decide +kernel)
def b16_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1, 2, 3, 4, 5]),(0xcccccccccccccccc,8,[0, 2, 3, 4, 5]),(0xf0f0f0f0f0f0f0f0,7,[1, 0, 4, 3, 5]),(0xffff0000ffff0000,7,[0, 3, 1, 2, 5]),(0xffffffff00000000,7,[0, 1, 2, 3, 4]),(0x8888888888888888,5,[2, 3, 4, 5]),(0x2020202020202020,4,[3, 4, 5]),(0xc0c0c0c0c0c0c0c0,5,[0, 3, 4, 5]),(0xcc00cc00cc00cc00,6,[0, 2, 4, 5]),(0x3333000033330000,5,[0, 3, 5, 2]),(0xf0f00000f0f00000,5,[1, 0, 3, 5])]
theorem b16_Y : ∀ s ∈ b16_Z, SliceN false b16_R b16_T s := by
  unfold b16_Z
  simp only [List.forall_mem_cons]
  exact ⟨b16_S0,b16_S1,b16_S2,b16_S3,b16_S4,b16_S5,b16_S6,b16_S7,b16_S8,b16_S9,b16_S10,by simp⟩
def b16_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(8,[]),(10,[]),(9,[]),(4,[]),(0,[]),(1,[]),(2,[]),(3,[]),(5,[]),(1,[(0,0,1)]),(1,[(0,0,3)]),(1,[(0,0,4)]),(7,[]),(1,[(0,1,3)]),(1,[(0,1,4)]),(1,[(0,3,4)]),(1,[(1,3,4)]),(8,[(0,0,1)]),(1,[(0,0,1),(0,0,4)]),(10,[(0,0,3)]),(8,[(1,0,1)]),(0,[(0,2,4)]),(3,[(0,0,1)]),(3,[(0,0,4)]),(8,[(0,0,3)]),(8,[(0,1,2)]),(8,[(0,1,3)]),(1,[(0,0,3),(0,0,4)]),(4,[(0,1,4)]),(8,[(1,1,3)]),(8,[(1,1,2)]),(0,[(0,2,3)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(1,[(0,1,3),(0,3,4)]),(0,[(1,2,3)]),(1,[(1,3,4),(0,0,5)]),(1,[(1,3,4),(0,1,5)]),(1,[(1,3,4),(0,2,5)]),(10,[(1,0,1)]),(8,[(1,2,3)]),(8,[(0,1,3),(1,0,4)]),(8,[(1,1,3),(0,0,4)]),(8,[(1,1,3),(0,2,4)]),(8,[(0,0,3),(1,1,4)]),(9,[(0,1,3)]),(0,[(1,3,4),(0,2,5)]),(0,[(1,2,3),(0,4,5)]),(9,[(0,0,3)]),(8,[(1,2,3),(0,1,4)]),(1,[(1,3,4),(0,2,5),(0,0,6)]),(1,[(1,3,4),(0,2,5),(0,1,6)]),(9,[(0,1,3),(0,2,3)]),(9,[(0,0,3),(0,1,3)]),(1,[(1,3,4),(0,2,5),(0,0,6),(0,1,6)])]
def b16_t : Tabs := (b16_C.map (mkCut false b16_Z),[(44,57),(44,39),(50,39),(44,15),(43,39),(43,15),(44,52),(50,27),(43,27),(50,42),(53,57),(50,57),(44,42),(43,57),(50,30),(29,57),(50,52),(50,23)],[(43,52,42,53,57,50),(44,27,42,29,15,43),(43,52,57,50,39,44),(53,42,57,44,39,50),(53,30,52,29,23,50),(43,23,39,29,15,50),(29,52,30,53,23,44),(44,27,42,29,15,50),(53,27,57,29,23,43),(50,15,39,29,23,43),(29,42,30,43,27,44),(29,39,23,44,15,50),(50,15,39,29,23,44),(50,15,39,29,27,43),(44,23,52,29,15,50),(44,23,52,29,15,53),(50,15,39,29,30,43),(50,15,42,29,23,43),(53,27,57,29,23,50),(44,27,57,29,15,43),(53,15,39,29,23,44),(43,30,42,29,27,44),(29,42,27,44,15,50),(29,39,23,43,15,50),(43,30,42,29,15,50),(53,30,52,29,23,44),(29,42,30,43,15,50),(29,42,23,43,15,50),(29,42,23,44,15,50),(43,23,42,29,15,44),(44,23,42,29,15,43),(53,15,52,29,23,43),(53,30,57,29,23,43),(53,15,57,29,23,43),(43,23,42,53,57,50),(53,42,23,44,39,50),(29,57,30,53,23,44),(53,15,52,29,23,44),(29,42,23,43,27,44),(29,39,30,43,15,50),(53,42,52,43,57,44),(29,39,27,44,15,50),(43,30,39,29,15,44),(43,52,57,50,15,44),(53,42,57,44,23,50),(53,15,57,44,39,29),(43,30,57,50,39,44),(53,27,52,29,23,44),(29,42,23,43,57,44),(44,27,39,29,15,53)],[(1,0x200800a000000000200800a0000000),(2,0xc4c0800000000000c4c080000000000),(4,0x30207000a000000030207000a0000000),(8,0x1000f800a00000001000f800a0000000),(16,0x4ec0000a000000004ec0000a0000000),(32,0x5cecf800000000005cecf80000000000)])
theorem b16_W : TabsP false b16_R b16_T b16_t := ⟨cutsGood b16_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b16_d : List Nat := [0,142,1,2,143,144,3,4,145,146,147,5,192]
def b16_P : List Nat := [151,124,148,18,125,126,152,8,131,132,150,7,9,153,130,149,129,154,128,27,160,165,127,26,20,168,180,134,25,24,15,6,158,170,156,13,169,164,167,173,157,163,138,22,16,11,171,172,166,159,176,23,12,141,181,133,186,46,175,14,135,155,21,41,30,162,39,10,40,50,189,161,188,137,37,38,17,191,43,44,139,174,177,183,185,187,53,31,178,179,184,42,28,136,140,29,54,49,190,33,34,47,48,19,35,55,51,52,182,45,32,36]
noncomputable def b16_D10 : List StD := ([
([w0,w1,w2,w3,wu,w1s],0x10000000480480480480000048)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D9 : List StD := ([
([w4,w0,w1,w2,w3,wu,w1s],0x10000000000000004801d018001c00),
([w5,w0,w1,w2,w3,wu,w1s],0x1000000018c018c018c000001c200018000480),
([w0,w1,w2,wG,w3,wu,w1s],0x100000001c001c001d001d000000021c0),
([w6,w0,w1,w2,w3,wu,w1s],0x100000000000005000018001c00),
([w0,w1,w2,w3,wJ,wu,w1s],0x10000000000000000000500),
([w2Z,w0,w1,w2,w3,wu,w1s],0x101800180018005e05e05e05e0018600000001c05e0),
([w0,w1,w2,w3,wu,w31,w1s],0x10018000018000001d0001d0000618000),
([w32,w0,w1,w2,w3,wu,w1s],0x1000000006d06d06d02f00000018001c06d0),
([w0,w1,w2,w3,wu,w1s,w33],0x100000000000001d01d0002f0000),
([w0,w7,w1,w2,w3,wu,w1s],0x100000000004804c018000000000),
([w0,w8,w1,w2,w3,wu,w1s],0x10000000005000000000000),
([w0,w1u,w1,w2,w3,wu,w1s],0x10000000048004800001c0000000),
([w0,w1v,w1,w2,w3,wu,w1s],0x100000002f0480480480018001c000000480),
([w0,w1v,w2,w3,wu,w1s],0x1000000000000000),
([w0,w1,w9,w2,w3,wu,w1s],0x100001c01c02b001800000004800001c00),
([w0,w1,w2,w3,wS,wu,w1s],0x100000001c0002b00000000000),
([w0,w1,w1x,w2,w3,wu,w1s],0x100000260000007c007c000000007c),
([w0,w1,w2,w3,wu,w2M,w1s],0x101c0180001c01801c002601c04c0004c000018000),
([w0,w1,w1y,w2,w3,wu,w1s],0x100002901c01c001800003f03f03f03f00001c003f),
([w0,w1,w2,w3,wu,w1s,w34],0x10000000029001c00004c0000000),
([w0,w1,w2,wv,w3,wu,w1s],0x1018001f0000018001c0000000180000),
([w0,w1,w2,w3,wu,ww,w1s],0x1001800001f00000000000018000),
([w0,w1,w2,w35,w3,wu,w1s],0x1001900018000001c00000000000),
([w0,w1,w2,w3,wu,w1s,w36],0x100000190000000000000000),
([w0,w1,w2,w3,w1A,wu,w1s],0x101a0000180001801c0005d05d05d05d001800005d),
([w0,w1,w2,w3,wu,w1s,w37],0x10001a000180000000019d00001800019d)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D8 : List StD := ([
([wa,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([wc,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w38,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w39,w0,w1,w2,w3,wu,w1s],0x100000000000000000001c00),
([w4,w5,w1,w2,w3,wu,w1s],0x10304000000000000000001c00),
([w4,w6,w0,w1,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w4,w2Z,w0,w1,w2,w3,wu,w1s],0x10000000000028000000000000600000),
([w4,w2Z,w1,w2,w3,wu,w1s],0x1000000000001b00005e00600005e),
([w4,w32,w0,w1,w2,w3,wu,w1s],0x1000000000000280000000000000000),
([w4,w0,w1u,w2,w3,wu,w1s],0x100000000000000000180000),
([w4,w0,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([w4,w0,w1,w9,w2,w3,wu,w1s],0x1000010000000000000000000001c01d00),
([w4,w0,w1,w1x,w2,w3,wu,w1s],0x103000000000000000000007c0000000),
([w4,w0,w1,w1y,w2,w3,wu,w1s],0x100000010000000000000003f000001d00),
([w4,w0,w1,w2,wv,w3,wu,w1s],0x100000000000000000000000001d000),
([w4,w0,w1,w2,w35,w3,wu,w1s],0x100000000000000000000000001d000),
([w4,w0,w1,w2,w3,w1A,wu,w1s],0x1000000003000000000000305d0001d0000),
([w5,w0,w3a,w2,w3,wu,w1s],0x100040000000000020000000),
([wf,w5,w0,w1,w2,w3,wu,w1s],0x10000001000000010200000000000018c00),
([wf,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w3b,w5,w0,w1,w2,w3,wu,w1s],0x1000000000000002000000000040018c00),
([w3b,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w3c,w5,w0,w1,w2,w3,wu,w1s],0x100000010000000102000000000040018c00),
([w3c,w0,w1,w2,w3,wu,w1s],0x100700001000000000000000),
([w5,w6,w0,w1,w2,w3,wu,w1s],0x100001001000002a000001e000000000000),
([w5,w6,w1,w2,w3,wu,w1s],0x10040401001040404002a7e0002104010010001),
([w5,w2Z,w0,w1,w2,w3,wu,w1s],0x10000000000000000004000000005e00),
([w5,w1,w2,w3,wu,w31,w1s],0x1000000000000000000000),
([w5,w32,w0,w1,w2,w3,wu,w1s],0x10000002a00000002a0000041e000000006d00),
([w5,w32,w1,w2,w3,wu,w1s],0x10004b0002a0001d800002a0201d8000000),
([w5,w0,w1v,w2,w3,wu,w1s],0x1000590000000000020000000),
([w5,w0,w1,w9,w2,w3,wu,w1s],0x1000010000000000018c102a00101c0001000000),
([w5,w0,w1,w9,w3,wu,w1s],0x1004040149000404040402a001010010010100),
([w5,w0,w1,w1x,w2,w3,wu,w1s],0x10000000000000000000000000007c0),
([w5,w0,w1,w1y,w2,w3,wu,w1s],0x10000001000000000000101c000000003f0),
([w5,w0,w1,w1y,w3,wu,w1s],0x10006a0000000000100000000),
([w5,w0,w1,w2,wv,w3,wu,w1s],0x10007800000000000000000200000000),
([w5,w0,w1,w2,w3,wu,ww,w1s],0x10000007806a0004059000004b010040000000040),
([w5,w0,w1,w2,w35,w3,wu,w1s],0x10019000000002d0000000001e02007000000),
([w5,w0,w1,w2,w3,wu,w1s,w36],0x10000019000004000000000402040000000),
([w5,w0,w1,w2,w3,w1A,wu,w1s],0x101a000004000000000000002030000005d0),
([w5,w0,w1,w2,w3,wu,w1s,w37],0x10001a00000000000000000000000019d0),
([w2Z,w1,w2,wG,w3,wu,w1s],0x10000000000000000001b000),
([w0,w3d,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w2,wG,w3,wu,w1s],0x1000390000000000000000020),
([w0,w1,w2,w3e,w3,wu,w1s],0x1019807f007e0001c001c00001d000000021c0),
([w0,w1,w2,w3e,wu,w1s],0x100001c001c01d001d0000021c0),
([w0,w1,w2,w3f,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w3g,w3,wu,w1s],0x10000000001c00001d000000021c0),
([w0,w1,w2,wG,wv,w3,wu,w1s],0x100000000000000000000000000020),
([w0,w1,w2,wG,w35,w3,wu,w1s],0x1001900000000000000000000005c00020),
([w0,w1,w2,wG,w3,wu,w1s,w36],0x10000019000007f0000000000000000020),
([w0,w1,w2,wG,w3,w1A,wu,w1s],0x10000007f00001980000000000000000020),
([wc,w6,w0,w1,w2,w3,wu,w1s],0x10000000000000000000000000000),
([wf,w6,w0,w1,w2,w3,wu,w1s],0x100000010000000501000002000000000),
([w6,w0,w1,w2,w14,w3,wu,w1s],0x1002d00000003c00000002a01b0002000000200),
([w3h,w6,w0,w1,w2,w3,wu,w1s],0x100000000000005000000000000000),
([w3h,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w0,w1,w2,w3,wu,w3i,w1s],0x100002d0000100000000280005000000000),
([w3j,w6,w0,w1,w2,w3,wu,w1s],0x10000002a000000280502a002f000000000000),
([w3j,w0,w1,w2,w3,wu,w1s],0x10300030000000028001e000180000),
([w6,w0,w1,w2,w3,wu,w1s,w3k],0x100000190010007e00000002f00507e0002f00000),
([w6,w2Z,w0,w1,w2,w3,wu,w1s],0x1002d00000000028000000000002801800000),
([w6,w2Z,w1,w2,w3,wu,w1s],0x106c02d0006c0000001b0001b0028018001b0018),
([w6,w32,w0,w1,w2,w3,wu,w1s],0x10000002a00000028002a0000000003e00000),
([w6,w32,w1,w2,w3,wu,w1s],0x10003d002a02a0028003d00280502a002f028002a00),
([w6,w0,w7,w1,w2,w3,wu,w1s],0x10000000000000000000000000004c0),
([w6,w0,w1u,w1,w2,w3,wu,w1s],0x1002d0000000000000028000000000000),
([w6,w0,w1v,w1,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w6,w0,w1v,w2,w3,wu,w1s],0x100000018a0000000500000000),
([w6,w0,w1,w9,w2,w3,wu,w1s],0x1000010001b06c00018a000002a000101000003c000),
([w6,w0,w1,w9,w2,wu,w1s],0x1001004900000002a0001002a7e003c1011c00),
([w6,w0,w1,w1x,w2,w3,wu,w1s],0x10000020000000000000538000380000000),
([w6,w0,w1,w2,w3,wu,w2M,w1s],0x100002d01b0000200000002a006c0000000000),
([w6,w0,w1,w1y,w2,w3,wu,w1s],0x1000029001006c01b00000000052c010102c030000100),
([w6,w0,w1,w2,w3,wu,w1s,w34],0x1000000002900000000000000000000),
([w6,w0,w1,w2,wv,w3,wu,w1s],0x1000000000000000000000001800000),
([w6,w0,w1,w2,w35,w3,wu,w1s],0x1000006c000001b00000002d00000000000),
([w6,w0,w1,w2,w35,wu,w1s],0x10002d002d02d002d00002d005c001902d002d00),
([w6,w0,w1,w2,w3,w1A,wu,w1s],0x101a00000000000000000050003000000),
([w6,w0,w1,w2,w3,wu,w1s,w37],0x10001a0000000000000006c05000000000),
([w0,w1v,w2,w3,wJ,wu,w1s],0x107000000000000000000500),
([w0,w1,w17,w2,w3,wu,w1s],0x105a000000000000000005000),
([w0,w1,w17,w3,wu,w1s],0x10000000000000500),
([w0,w1,w1x,w2,w3,wJ,wu,w1s],0x105a00000000038000000000000000538000),
([w0,w1,w1y,w2,w3,wJ,wu,w1s],0x1001e000000002c00000000000000052c000),
([w0,w1,w2,w3,w3l,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w3,w3m,wu,w1s],0x10700700001e001e0000000000500),
([w0,w1,w2,w3,wJ,w1A,wu,w1s],0x101a0007000000005a005a0070000000000500),
([w0,w1,w2,w3,wJ,wu,w1s,w37],0x10001a000000000005a000000000000500),
([w38,w2Z,w0,w1,w2,w3,wu,w1s],0x1000000000000000000005e00000000),
([w3b,w2Z,w0,w1,w2,w3,wu,w1s],0x100000000000060000000200000005e00),
([w2Z,w0,w1,w2,w3n,w3,wu,w1s],0x10000001b0000000000001b0000001b00200),
([w3h,w2Z,w0,w1,w2,w3,wu,w1s],0x100000000000060000000000000000),
([w2Z,w0,w1,w2,w3,w3o,wu,w1s],0x100000000000000002806018001b001b00001b00),
([w3p,w2Z,w0,w1,w2,w3,wu,w1s],0x1000000000000600001a000000000000),
([w3p,w0,w1,w2,w3,wu,w1s],0x1007000010700000000000000),
([w2Z,w0,w1,w2,w3,wu,w1s,w3q],0x10001a01b0000000001b000180190601b001b001a001b000),
([w2Z,w32,w0,w1,w2,w3,wu,w1s],0x100000000000002800280060280000003d0000),
([w2Z,w32,w1,w2,w3,wu,w1s],0x10003e000002802801bd00602800280190028001bd018),
([w2Z,w0,w7,w1,w2,w3,wu,w1s],0x100000000005e000000000000000004c0),
([w2Z,w0,w8,w1,w2,w3,wu,w1s],0x10000000005000000028000000000000),
([w2Z,w0,w1u,w1,w2,w3,wu,w1s],0x1000000005e00000000280000001c8000000),
([w2Z,w0,w1u,w1,w2,w3,w1s],0x102d0000000000000001b0005e00),
([w2Z,w0,w1v,w1,w2,w3,wu,w1s],0x100000002f005e0000000000000700005e00),
([w2Z,w0,w1v,w2,w3,wu,w1s],0x1000000000000600000000590),
([w2Z,w0,w1,w9,w2,w3,wu,w1s],0x10000002b001800000005e0060000010000100),
([w2Z,w0,w1,w2,w3,wS,wu,w1s],0x100000000002b000000000000000000),
([w2Z,w0,w1,w1x,w2,w3,wu,w1s],0x10000020000000000000000000380000),
([w2Z,w0,w1,w1y,w2,w3,wu,w1s],0x10000290000000000000600000002c0000),
([w2Z,w0,w1,w2,w3,wu,w1s,w34],0x1000000002900000000000000000189000),
([w2Z,w0,w1,w2,wv,w3,wu,w1s],0x10001f00000000000000600000000000),
([w2Z,w0,w1,w2,w35,w3,wu,w1s],0x1001900000000002d00000602d02800070002d000),
([w2Z,w0,w1,w2,w3,wu,w1s,w36],0x10000019000000000000060000000000),
([w2Z,w0,w1,w2,w3,w1A,wu,w1s],0x101a00000000000000001800000000000),
([w2Z,w0,w1,w2,w3,w1A,w1s],0x100000000000000001a00000),
([w0,w3r,w1,w2,w3,wu,w1s],0x100000001d001d0000000060000),
([w0,w3r,w2,w3,wu,w1s],0x1018001800001d001d000618000),
([w0,w1v,w2,w3,wu,w31,w1s],0x10000000000000000006000),
([w0,w1,w9,w2,w3,wu,w31,w1s],0x100000001000000000000001d00060000),
([w0,w1,w3s,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w1y,w2,w3,wu,w31,w1s],0x10000010000010000000000000060000),
([w0,w1,w2,w3t,w3,wu,w1s],0x1000000010000000000180000),
([w0,w1,w2,w35,w3,wu,w31,w1s],0x100001900000000000000000000605c000),
([w0,w1,w2,w3,wu,w31,w1s,w36],0x10000000019000000000000000006000),
([w0,w1,w2,w3,wu,w3u,w1s],0x10000030000000001d0000618000),
([w39,w32,w0,w1,w2,w3,wu,w1s],0x10000000000002800000280006d00000000),
([w3c,w32,w0,w1,w2,w3,wu,w1s],0x100000028000002f002800000280200000006d00),
([w32,w0,w1,w2,w3v,w3,wu,w1s],0x10000002a0000000000002a0020000100200),
([w3j,w32,w0,w1,w2,w3,wu,w1s],0x10000001e000002f028001e000280502800003e00000),
([w32,w0,w1,w2,w3,w3w,wu,w1s],0x1000003d00002a00000002f02800502a0000050100),
([w3p,w32,w0,w1,w2,w3,wu,w1s],0x1000000000002f002800006028002800003d0000),
([w32,w0,w1,w2,w3,wu,w3x,w1s],0x10000003e00000000002f0060280000060000),
([w32,w0,w7,w1,w2,w3,wu,w1s],0x100000000006d000000000000000004c0),
([w32,w0,w8,w1,w2,w3,wu,w1s],0x100000000050003e000002800000000000),
([w32,w0,w1u,w1,w2,w3,wu,w1s],0x1000000006d00000000028028000000000280),
([w32,w0,w1v,w1,w2,w3,wu,w1s],0x100000000000000000000000700000),
([w32,w0,w1v,w2,w3,wu,w1s],0x10004e00000000000000000480),
([w32,w0,w1,w9,w2,w3,wu,w1s],0x10004b0003c02e00000003d06d2a02f002a02a0000101e028102a00),
([w32,w0,w1,w2,w3,wS,wu,w1s],0x100000000003c000000000000000000),
([w32,w0,w1,w1x,w2,w3,wu,w1s],0x100000200003d0000006d02f00000000380000),
([w32,w0,w1,w2,w3,wu,w2M,w1s],0x1000002a0000200000000002a0000001b8000),
([w32,w0,w1,w1y,w2,w3,wu,w1s],0x10000000002e0000006d0000000002c301c000),
([w32,w0,w1,w2,wv,w3,wu,w1s],0x10001f00000000000002f000000000000),
([w32,w0,w1,w2,w3,wu,ww,w1s],0x104e000001f003e004b04e03e00002f02803e03d04b0002803e03d000),
([w32,w0,w1,w2,w35,w3,wu,w1s],0x1000003e000002e00000000000007000700),
([w32,w0,w1,w2,w3,w1A,wu,w1s],0x10000003d0000000000000000018003000),
([w0,w3y,w1,w2,w3,wu,w1s],0x10000000001d000000000000),
([w0,w3y,w2,w3,wu,w1s],0x10000000001d000000),
([w0,w1,w9,w2,w3,wu,w1s,w33],0x10000000000000000000001d002f00000),
([w0,w1,w1x,w2,w3,wu,w1s,w33],0x1000000000000000000000002f00000),
([w0,w1,w3z,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w3z,w3,wu,w1s],0x1000000001d01d000000),
([w0,w1,w2,wv,w3,wu,w1s,w33],0x10000001f000000000000000002f00000),
([w0,w1,w2,w3,wu,ww,w1s,w33],0x100000000001f00000000000002f00000),
([w0,w1,w2,w3A,w3,wu,w1s],0x100000000000001d00000000),
([w0,w1,w2,w3A,wu,w1s],0x1000000001d01d000000),
([w0,w1,w2,w3,w3B,wu,w1s],0x10000000000001d000000000),
([w0,w1,w2,w3,w3B,w1s],0x1000000001d01d000000),
([w0,wk,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1C,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1D,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w7,w1v,w2,w3,wu,w1s],0x100000000001c00000000000),
([w0,w7,w1,w9,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w0,w7,w1,w1x,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w0,w7,w1,w1y,w2,w3,wu,w1s],0x1000000000000003f00000000000000),
([w0,w7,w1,w2,wv,w3,wu,w1s],0x100000000000000000004c000000000),
([w0,w7,w1,w2,w35,w3,wu,w1s],0x100000000000000000004c000000000),
([w0,w7,w1,w2,w3,w1A,wu,w1s],0x10000000000000005d0004c0000000000),
([w0,w3C,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w3D,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w8,w1u,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w8,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w8,w1,w9,w2,wu,w1s],0x1030004900000000000000000),
([w0,w8,w1,w1x,w2,w3,wu,w1s],0x10300030000000005000000000000000),
([w0,w8,w1,w1y,w2,w3,wu,w1s],0x100000302c00000003f000000000000000),
([w0,w8,w1,w2,w3,w1A,wu,w1s],0x10000000030030000500000000000000),
([w0,w1F,w1,w2,w3,wu,w1s],0x10070000000000001c0000000),
([w0,w1u,w1,w2,w3,wu,w1s,w1G],0x1000000000000019d000000000000000),
([w0,w1u,w1v,w2,w3,wu,w1s],0x1007000000180000000000000),
([w0,w1u,w1,w9,w2,w3,wu,w1s],0x10000690001c80000000000001c000000000),
([w0,w1u,w1,w1x,w2,w3,wu,w1s],0x103000000000000000000000000000),
([w0,w1u,w1,w1x,w2,w3,w1s],0x1038000000000000600000000),
([w0,w1u,w1,w1y,w2,w3,wu,w1s],0x1000000690000003f0000002c0000000000),
([w0,w1u,w1,w2,wv,w3,wu,w1s],0x100001c8000000000000000000000000),
([w0,w1u,w1,w2,w35,w3,wu,w1s],0x100000000000700000700000002d02d00005c),
([w0,w1u,w1,w2,w3,w1A,wu,w1s],0x100000000300005d0000000000000000),
([w0,w1v,w1,w9,w2,w3,wu,w1s],0x1003a003a04f002e0000000000001c000000000),
([w0,w1v,w1,w1x,w2,w3,wu,w1s],0x1030003004f0300002f007c007c0000000000000),
([w0,w1v,w1,w1y,w2,w3,wu,w1s],0x10303a000303a00302e00003f003f0002c01c03f00000000),
([w0,w1v,w1,w1y,w2,w3,wu],0x106900002c003f03f003f0002903f0000000),
([w0,w1v,w1,w2,wv,w3,wu,w1s],0x1000000069000000000000000000000),
([w0,w1v,w1,w2,w35,w3,wu,w1s],0x1070000003a003a02e00700000700000000000),
([w0,w1v,w1,w2,w3,w1A,wu,w1s],0x10000700030303000005d05d0018000000070005d0),
([w39,w0,w1v,w2,w3,wu,w1s],0x10000000000000007d000000),
([w0,w1v,w3E,w2,w3,wu,w1s],0x1000000048000000000000007d),
([w0,w1D,w1v,w2,w3,wu,w1s],0x100000000001be00000000000),
([w0,w1v,w2,w3F,w3,wu,w1s],0x10303a04f048000000000001be000000),
([w0,w3D,w1v,w2,w3,wu,w1s],0x10000000005000000000000),
([w0,w1v,w2,w3,w3G,wu,w1s],0x107048000003a04f00000050000000),
([w0,w1F,w1v,w2,w3,wu,w1s],0x100700000019a0000000000000),
([w0,w1v,w2,w3,wu,w3H,w1s],0x104800000000000019a00000000),
([w0,w1v,w9,w2,w3,wu,w1s],0x10000002b00000000018a00018a000),
([w0,w1v,w2,w3,wS,wu,w1s],0x100000000002b00000000000),
([w0,w1v,w1x,w2,w3,wu,w1s],0x1000002000000004f0039000000),
([w0,w1v,w2,w3,wu,w2M,w1s],0x10000000002000000000000),
([w0,w1v,w1y,w2,w3,wu,w1s],0x100000000000003a00483000000),
([w0,w1v,w1y,w2,w3,wu],0x100000000004800000),
([w0,w1v,w2,wv,w3,wu,w1s],0x10001f0000000000004f000000),
([w0,w1v,w2,w3,wu,ww,w1s],0x10000001f00000000004e0000590),
([w0,w1v,w2,w35,w3,wu,w1s],0x10000000000007004803a000000),
([w0,w1v,w2,w3,w1A,wu,w1s],0x100000000000004807030000700),
([wf,w0,w1,w9,w2,w3,wu,w1s],0x10000002b0000000040000101000000000),
([w0,w1,w9,w2,w1j,w3,wu,w1s],0x10006a005a01c0100004900000000001d100010000),
([w0,wk,w1,w9,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w0,w9,w2,w1k,w3,wu,w1s],0x100000000000000002a0000101d1),
([w0,w1,w3I,w9,w2,w3,wu,w1s],0x10000002b0000000000000000000000),
([w0,w1,w3I,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w9,w2,w3,wu,w3J,w1s],0x100000000000000000000000100000),
([w0,w1,w3K,w9,w2,w3,wu,w1s],0x10000002b02900000000000000000101000),
([w0,w1,w3K,w2,w3,wu,w1s],0x100000000180002e000002e001b000),
([w0,w1,w9,w2,w3,wu,w1s,w3L],0x100001c05b00029002b00290000000490189001000490490490),
([w0,w1,w9,w1x,w2,w3,wu,w1s],0x100000600000000000000007c0000000),
([w0,w1,w9,w1x,w3,wu,w1s],0x10000000020004f00000003800038),
([w0,w1,w9,w1y,w2,w3,wu,w1s],0x1000029002b00000000000001c003f0001010100),
([w0,w1,w9,w1y,w3,wu,w1s],0x10000002b02900003a06902c02c02c00101010101),
([w0,w1,w9,w2,wv,w3,wu,w1s],0x100000000003c0018001c00000000000001df0),
([w0,w1,w9,w2,wu,ww,w1s],0x100000000000000004b00006a0),
([w0,w1,w9,w2,w35,w3,wu,w1s],0x100000000003c000000000000000005c0),
([w0,w1,w9,w2,w35,wu,w1s],0x10000003c05b001c003a0000000000),
([w0,w1,w9,w2,w3,w1A,wu,w1s],0x101a0000000002b0000000003005d00010001cc0),
([w0,w1,w9,w2,w3,wu,w1s,w37],0x10001a00000000000000000019d0000001cd0),
([w1l,w0,w1,w2,w3,wu,w1s],0x10000002b000000000000000),
([w1l,w1,w2,w3,wu,w1s],0x100001c002b000000000),
([w0,w1,w2,w3,w2P,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w3,w3M,wu,w1s],0x100000000002b00000000000),
([w0,w1,w2,w3,wS,w1A,wu,w1s],0x10000000000000002b0000000000000),
([w3b,w0,w1,w1x,w2,w3,wu,w1s],0x10000020000000000000000000380007c0),
([w0,w1C,w1,w1x,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w0,w1,w3I,w1x,w2,w3,wu,w1s],0x100000200000000000000007c0000000),
([w0,w1,w1O,w1x,w2,w3,wu,w1s],0x100000200000000000000000000000),
([w0,w1,w1O,w2,w3,wu,w1s],0x10000000000030000000000),
([w0,w1,w1x,w1y,w2,w3,wu,w1s],0x100000600000000000000000000000),
([w0,w1,w1x,w1y,w3,wu,w1s],0x1000006000000300300000000),
([w0,w1,w1x,w2,wv,w3,wu,w1s],0x100000000200000000000000000000),
([w0,w1,w1x,w2,w35,w3,wu,w1s],0x10019000000200000000000000000000),
([w0,w1,w1x,w2,w3,wu,w1s,w36],0x1000001900002000000000380000000000),
([w0,w1,w1x,w2,w3,w1A,wu,w1s],0x1000000002000000000300000000000),
([w0,w1,w1x,w2,w3,w1A,w1s],0x100000200000030301d93000005a00031d9),
([w3N,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w2T,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w2U,w3,wu,w1s],0x1000000002000000002a01801b000),
([w0,w1,w2,w35,w3,wu,w2M,w1s],0x100001900000000020000000000002d000),
([w0,w1,w2,w3,wu,w2M,w1s,w36],0x10000000019000000200000000000000),
([w0,w1,w2,w3,wu,w3O,w1s],0x100000000026000004c0000000),
([w3c,w0,w1,w1y,w2,w3,wu,w1s],0x100002900100000000000010000002c0003f0),
([w0,w1,w1y,w2,w3P,w3,wu,w1s],0x1000000100010000000000000000000),
([w0,w1D,w1,w1y,w2,w3,wu,w1s],0x10000000000000003f0000000000000),
([w0,w1,w3K,w1y,w2,w3,wu,w1s],0x1000029000002b0000000000003f0000000),
([w0,w1,w1y,w2,w3,w3Q,wu,w1s],0x10000000290002b00002b002c000000000000),
([w0,w1,w1O,w1y,w2,w3,wu,w1s],0x10000290000600000000000000000000),
([w0,w1,w1y,w2,w3,wu,w3R,w1s],0x1000000000600006000000000000000),
([w0,w1,w1y,w2,wv,w3,wu,w1s],0x10001f00002900000000069000000000000),
([w0,w1,w1y,w2,w3,wu,ww,w1s],0x10000001f00000000002c000000010006a01e80),
([w0,w1,w1y,w2,w35,w3,wu,w1s],0x100000000001c0000003a0000000003005c70),
([w0,w1,w1y,w2,w3,w1A,wu,w1s],0x10000000001c0001801c0003000000000000),
([w3S,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w3S,w1,w2,w3,wu,w1s],0x10000001c0004c000000),
([w0,w3T,w1,w2,w3,wu,w1s],0x10000000004c000000000000),
([w0,w3T,w2,w3,wu,w1s],0x1000029001c0004c000000),
([w0,w1,w2,wv,w3,wu,w1s,w34],0x1000000000000290000000000000000),
([w0,w1,w2,w3U,w3,wu,w1s],0x10000000001c00004c00000000),
([w0,w1,w2,w3U,wu,w1s],0x10000001c0004c000000),
([w0,w1,w2,w3,w3V,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w3,w3V,w1s],0x10000001c0004c000000),
([w3h,w0,w1,w2,wv,w3,wu,w1s],0x10001f0000000000000000000000000),
([w0,w1,w2,wv,w3,w3W,wu,w1s],0x1000001f00000000000000000000000),
([w0,w3C,w1,w2,wv,w3,wu,w1s],0x10000000000000000000000000000),
([w0,w1,w3I,w2,wv,w3,wu,w1s],0x10001f00000002000000000000000000),
([w0,w1,w2,wv,w3,w2W,wu,w1s],0x100000000000000020000000000000),
([w0,w1,w2,w3X,wv,w3,wu,w1s],0x10001f01a000000000000000000000000),
([w0,w1,w2,w3X,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,wv,w3,wu,w1s,w3Y],0x10001a01801901f001a00000000000000000000),
([w0,w1,w2,wv,w35,w3,wu,w1s],0x1000007800000000000000000000000),
([w0,w1,w2,wv,w35,wu,w1s],0x1000780190018000000000000000),
([w0,w1,w2,wv,w3,w1A,wu,w1s],0x101a00001f00000000000000000000000),
([w0,w1,w2,wv,w3,w1A,w1s],0x10001f01a00000000000000000),
([w30,w0,w1,w2,w3,wu,w1s],0x1000010000000280180010028000100),
([w30,w1,w2,w3,wu,w1s],0x10180000000000018000),
([w0,wB,w2,w3,wu,w1s],0x10180000000000018000),
([w0,w1,wC,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,wC,w3,wu,w1s],0x10180000000000018000),
([w0,w1,w2,w3,wu,w3Z,w1s],0x1001800001f00000000004e04e018000),
([w0,w1,w2,w3,wu,w3Z],0x1018001f00000000018000),
([w3j,w0,w1,w2,w35,w3,wu,w1s],0x1001900000000000000000000000000),
([w0,w1,w2,w35,w3,w40,wu,w1s],0x10002d01900001b00000000000000000000),
([w0,w3D,w1,w2,w35,w3,wu,w1s],0x10000000000000000000000000000),
([w0,w1,w3K,w2,w35,w3,wu,w1s],0x10019000000003c000000000000002d002d05c0),
([w0,w1,w2,w35,w3,w41,wu,w1s],0x100001900000000003c03c0000000000000),
([w0,w1,w2,w3X,w35,w3,wu,w1s],0x100190007800000000000000000000000),
([w0,w1,w2,w35,w3,wu,w42,w1s],0x1000019007800078000000000000002d002d01b00),
([w0,w1,w2,w35,w3,w1A,wu,w1s],0x100000000180000000070070000005c700300),
([w0,w1,w2,w35,w3,w1A,wu],0x100001a0180000000000000000),
([w43,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w43,w1,w2,w3,wu,w1s],0x1000000000000000),
([w0,w44,w2,w3,wu,w1s],0x1000000000000000),
([w0,w1,w45,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w45,w3,wu,w1s],0x1000000000000000),
([w0,w1,w2,w3,w46,wu,w1s],0x100001900000000000000000),
([w0,w1,w2,w3,w46,w1s],0x100190000000000000),
([w3p,w0,w1,w2,w3,w1A,wu,w1s],0x101a000000000000000000000000000),
([w0,w1,w2,w3,w1A,wu,w47,w1s],0x1001a00000000000000000000000000),
([w0,w1F,w1,w2,w3,w1A,wu,w1s],0x10000000030000019a000000000000000),
([w0,w1,w1O,w2,w3,w1A,wu,w1s],0x101a0000000020000000000000000000),
([w0,w1,w2,w3,w1A,wu,w48,w1s],0x1000000000000020200000000000000),
([w0,w1,w2,w3X,w3,w1A,wu,w1s],0x101a000001f0000000000000000000000),
([w0,w1,w2,w3,w1A,wu,w49,w1s],0x101801a00000001f01f000000000000000000),
([w4a,w0,w1,w2,w3,wu,w1s],0x10000000000001800019b000000),
([w4a,w1,w2,w3,wu,w1s],0x10001800000019b0001800019b),
([w0,w4b,w1,w2,w3,wu,w1s],0x100000000019d000000000000),
([w0,w4b,w2,w3,wu,w1s],0x10001800000000018000),
([w0,w1,w4c,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w4c,w3,wu,w1s],0x10001800000019c0001800019c),
([w0,w1,w2,w4d,w3,wu,w1s],0x101a0018000000000018b0000180000),
([w0,w1,w2,w4d,wu,w1s],0x101a001800000018b0001800018b)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D7 : List StD := ([
([w4,w3b,w1,w2,w3,wu,w1s],0x10300000000000000000000),
([w4,w5,w1,w9,w3,wu,w1s],0x100000000000000000001d00),
([w4,w5,w1,w1y,w3,wu,w1s],0x100000000000000000001d00),
([w4,w2Z,w1u,w2,w3,w1s],0x100000001b0000000019a),
([w4,w2Z,w1,w2,w3,w1A,w1s],0x100000000000000300060000),
([wf,w0,w3a,w2,w3,wu,w1s],0x1000000400000004020000000),
([w3b,w0,w3a,w2,w3,wu,w1s],0x10000000000000020000000),
([w3c,w0,w3a,w2,w3,wu,w1s],0x1000000000000000000000),
([w5,w6,w3a,w2,w3,wu,w1s],0x1004d001004000001e018d00000040004),
([w5,w32,w3a,w2,w3,wu,w1s],0x10000002a00000001e00000000),
([w5,w0,w4e,w2,w3,wu,w1s],0x100000000000000201e000000),
([w5,w0,w3a,w9,w3,wu,w1s],0x1004a04000000002a0040000040400),
([w5,w0,w3a,w1y,w3,wu,w1s],0x10000000000000100000000),
([w5,w0,w3a,w2,w35,w3,wu,w1s],0x10000000004a0000000004d01e0200000000),
([wf,w0,w4f,w2,w3,wu,w1s],0x1000000000000000000000),
([w4g,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w4h,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([wf,w32,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([wf,w0,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([wf,w0,w1,w1y,w3,wu,w1s],0x1000000000000000000000),
([wf,w0,w1,w2,w35,wu,w1s],0x1000000000000000000000),
([w3b,w5,w6,w1,w2,w3,wu,w1s],0x1000000000000000000000000400400),
([w3b,w5,w0,w1,w9,w3,wu,w1s],0x1000000000000000000000000400400),
([w3b,w0,w4i,w2,w3,wu,w1s],0x1000000000000000000000),
([w3b,w0,w1,w2,w3,w4j,wu,w1s],0x10000000000680000000005f000000000),
([w4k,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w3b,w6,w0,w1,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w3b,w6,w1,w2,w3,wu,w1s],0x1000000000000580000005f000),
([w3b,w32,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w3b,w0,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([w3b,w0,w1,w9,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w3b,w0,w1,w9,w3,wu,w1s],0x1000007b0000000001aa000068000),
([w3b,w0,w1,w1y,w3,wu,w1s],0x1000000000000000000000),
([w3b,w0,w1,w2,w35,w3,wu,w1s],0x10000000000000000000000000000),
([w3b,w0,w1,w2,w3,w1A,w1s],0x10000000000000003000000),
([w3c,w0,w4l,w2,w3,wu,w1s],0x1000000000000000000000),
([w3c,w6,w1,w2,w3,wu,w1s],0x1007000010700000000000000),
([w3c,w0,w1v,w2,w3,wu,w1s],0x1007000070000000700000000),
([w3c,w0,w1,w9,w3,wu,w1s],0x100700000700000000000000),
([wf,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w5,w6,w2Z,w1,w2,w3,wu,w1s],0x100000000000004000000000000000),
([w5,w6,w0,w1,w9,wu,w1s],0x1000000102a001001e0000000000),
([w5,w6,w0,w1,w2,w35,wu,w1s],0x100000000000000200000000000000),
([w5,w3h,w6,w1,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w5,w6,w1,w2,w3,wu,w3i,w1s],0x10000000000000000000000040580000),
([w5,w3j,w1,w2,w3,wu,w1s],0x100003000300000000000001e0),
([w5,w6,w1v,w2,w3,wu,w1s],0x1004d000018a0000030390000700000),
([w5,w6,w1,w9,w2,wu,w1s],0x10010000000010001000100000),
([w5,w6,w1,w9,w3,wu,w1s],0x10040401b00018a004040000000010040),
([w5,w6,w1,w9,wu,w1s],0x10049004040402a7e0011c0401001001),
([w5,w6,w1,w1x,w2,w3,wu,w1s],0x1000000000000000000000000000380),
([w5,w6,w1,w1y,w3,wu,w1s],0x1004d00001b000003000200000010),
([w5,w6,w1,w2,wv,w3,wu,w1s],0x10001f0000000000000000000000000),
([w5,w6,w1,w2,w35,w3,wu,w1s],0x10019000000001b000000000000000000),
([w5,w6,w1,w2,w35,wu,w1s],0x105f0004d002d04d000019000200700004d0),
([w5,w6,w1,w2,w3,w1A,wu,w1s],0x101a0005f000000000000000000000000),
([w5,w6,w1,w2,w3,wu,w1s,w37],0x10001a0000000000000000000000001880),
([w3b,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w5,w2Z,w0,w1,w9,w3,wu,w1s],0x100000000000000000040000000000),
([w5,w3r,w2,w3,wu,w1s],0x1000000000000000),
([w5,w1,w9,w3,wu,w31,w1s],0x1000000000000000000000),
([w5,w1,w1y,w3,wu,w31,w1s],0x10000010000000000000000),
([w5,w1,w2,w3t,w3,wu,w1s],0x10000000100000000000000),
([w5,w1,w2,w3,wu,w3u,w1s],0x1000000000000000000000),
([w3c,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w5,w32,w1v,w2,w3,wu,w1s],0x1006b00000000000300000000),
([w5,w32,w1,w9,w3,wu,w1s],0x1004a04b02e0000002a0001e0210000002a0),
([w5,w32,w1,w1y,w3,wu,w1s],0x10000002e0000000300000000),
([w5,w32,w1,w2,w35,w3,wu,w1s],0x10000000004a02e06b00000000000000000),
([w0,w4m,w2,w3,wu,w1s],0x10004b029000000000020),
([w5,w0,w1v,w9,w3,wu,w1s],0x1004a05902e0000004900018a000700000),
([w5,w0,w1v,w1y,w3,wu,w1s],0x1001ab00002e000000000000000),
([w5,w0,w1v,w1y,w3,wu],0x10590000000000000290),
([w5,w0,w1v,w2,w35,w3,wu,w1s],0x100000001ab004a02e0000006b004d0302007000000),
([w5,w0,w1,w9,w1x,w3,wu,w1s],0x1000000000000000000000000000380),
([w5,w0,w1,w9,w2,w35,wu,w1s],0x10000000000000000000000000000),
([w5,w1,w9,w1j,w3,wu,w1s],0x1001b906a0001c020200000001d1001aa0000),
([w5,w0,w9,w1k,w3,wu,w1s],0x1004a040004000002a0010401d1000000),
([w5,w0,w1,w3I,w9,w3,wu,w1s],0x1000000000000000400002000002b000380),
([w5,w0,w1,w9,w3,wu,w3J,w1s],0x100000000000000000000000407b02b001b80),
([w5,w0,w1,w3K,w3,wu,w1s],0x100000002e00002e001b00000000),
([w5,w0,w1,w9,wv,w3,wu,w1s],0x10007800000000000000000200000000),
([w5,w0,w1,w9,wu,ww,w1s],0x104a00000059000404b01006a00000040),
([w5,w0,w1,w9,w35,w3,wu,w1s],0x10019000000000000000000200000000),
([w5,w0,w1,w9,w35,wu,w1s],0x10680005b0004a0004a04a001e01b9007003c004a0),
([w5,w0,w1,w9,w3,w1A,wu,w1s],0x101a0006800400000000000000200000000),
([w5,w0,w1,w9,w3,wu,w1s,w37],0x10001a000000000000000002000002b001880),
([w5,w1,w1y,w3P,w3,wu,w1s],0x10000001000000000000000),
([w5,w0,w1,w1y,w35,w3,wu,w1s],0x1000000000001ab00000004d030200000000),
([w4n,w0,w1,w2,w3,wu,w1s],0x100000040000000400000000),
([w5,w30,w1,w2,w3,wu,w1s],0x10000100401e00001e00000000040),
([w5,w0,w1,wC,w3,wu,w1s],0x10000000000000400000000),
([w5,w0,w1,w2,w3,wu,w3Z,w1s],0x100000006a0004a059000004b01e00000000000),
([w5,w0,w1,w2,w3,wu,w3Z],0x10007806a00405900004b004000000040),
([w5,w0,w1,w2,w35,w3,w1A,wu],0x100019000000680000000005f0000000000),
([w4o,w0,w1,w2,w3,wu,w1s],0x10000004000000040204000000),
([w5,w43,w1,w2,w3,wu,w1s],0x10000004000000000000000),
([w5,w0,w1,w45,w3,wu,w1s],0x100000000000004004000000),
([w5,w0,w1,w2,w3,w46,w1s],0x1001900004000000040204000000),
([w4p,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w5,w4a,w1,w2,w3,wu,w1s],0x10000000000000000000019b0),
([w5,w0,w1,w4c,w3,wu,w1s],0x10000000000000000000019c0),
([w5,w0,w1,w2,w4d,w3,wu,w1s],0x101a0000000000000000000000000018b0),
([w5,w0,w1,w2,w4d,wu,w1s],0x101a000000000000000000018b0),
([w2Z,w1v,w2,wG,w3,wu,w1s],0x10000004f000000000000000),
([w2Z,w1,w2,w3e,w3,wu,w1s],0x1019800000000004f00000001b01b00),
([w2Z,w1,w2,w3e,wu,w1s],0x100000000000001b00),
([w2Z,w1,w2,w3g,w3,wu,w1s],0x1000000000000000000000),
([w2Z,w1,w2,wG,w3,w1A,w1s],0x1000000198000000000000000),
([w0,w1v,w2,w3e,w3,wu,w1s],0x100039000000000000004f00020),
([w0,w1v,w2,w3e,wu,w1s],0x1000390000000000020),
([w0,w1v,w2,w3f,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w2,w3g,w3,wu,w1s],0x10000000000000000000020),
([w0,w1v,w2,w3g,w3,wu],0x1039000000000000020),
([w0,w1v,w2,wG,w35,w3,wu,w1s],0x100000000000000000000000000020),
([w0,w1,w2,w4q,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w4r,w3,wu,w1s],0x10000000000000000005c0020),
([w0,w1,w2,w3e,wv,wu,w1s],0x10000000000000000000020),
([w0,w1,w2,w3e,w35,wu,w1s],0x10000000000000000000020),
([w0,w1,w2,w3e,wu,w1s,w36],0x10000000000000000000020),
([w0,w1,w2,w4q,w3e,wu,w1s],0x10000000000000000000020),
([w0,w1,w2,w4r,w3e,wu,w1s],0x1001900000000000000005c0020),
([w0,w1,w2,w3e,wu,w1s,w4s],0x1000001900000000000000020),
([w0,w1,w2,w3e,w1A,wu,w1s],0x10000001980000000000000020),
([w0,w1,w2,w4t,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w3f,w3,w1A,w1s],0x1000000000000000000000),
([w0,w1,w2,w4r,w3g,w3,wu,w1s],0x100000000000000000000000000020),
([w0,w1,w2,w3g,w35,w3,wu,w1s],0x100000000000000000000000000020),
([w0,w1,w2,w3g,w3,w1A,wu],0x10000000000000000000020),
([w43,w1,w2,wG,w3,wu,w1s],0x10000007f0000000000000020),
([w0,w1,w45,wG,w3,wu,w1s],0x10000007f0000000000000020),
([w0,w1,w2,w4u,w3,wu,w1s],0x10000000000000000000020),
([w0,w1,w2,wG,w3,w46,w1s],0x1001900007f0000000000000020),
([wf,w0,w1,w2,w3,wu,w3i,w1s],0x10000000000000000005805000000000),
([wf,w6,w2Z,w1,w2,w3,wu,w1s],0x10000000000000400005800000000000),
([w6,w0,w1,w2,w4v,w3,wu,w1s],0x10000002d0003c00000000000200000000),
([w3h,w0,w1,w2,w3,w3i,w1s],0x10000000000000500000000),
([w3h,w6,w0,w1,w9,w2,wu,w1s],0x100000000000000500002b0000000000),
([w4w,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w3h,w32,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w3h,w0,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([w3h,w0,w1,w2,w35,wu,w1s],0x1000000000000000000000),
([w3h,w0,w1,w2,w3,w1A,w1s],0x1000000000000000000000),
([w6,w2Z,w1,w2,w3,w3i,w1s],0x1002d00005801ba000000058000005800),
([w6,w0,w4x,w2,w3,wu,w1s],0x1002d000000000280000000000),
([w6,w0,w1v,w2,w3,wu,w3i,w1s],0x10000000000000000001ba05000000000),
([w6,w0,w1,w9,w2,wu,w3i,w1s],0x100000107b0000000000005800500000000),
([w6,w0,w1,w1x,w2,w3,w3i,w1s],0x10000007b0000000000005005800000000),
([w6,w0,w1,w2,w3,wu,w4y,w1s],0x100002d0000000000000280050002f000000),
([w6,w0,w1,w2,w3,w4z,w1s],0x10000002a0000000502a0000000),
([w3j,w0,w1,w2,w3,w4z,w1s],0x1000000000000000000000),
([w3j,w2Z,w1,w2,w3,wu,w1s],0x103000000300000000000000),
([w3j,w0,w1v,w2,w3,wu,w1s],0x10000300300000030030000000),
([w3j,w0,w1,w9,w2,wu,w1s],0x10030000030000001e00000000),
([w6,w0,w4A,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w0,w1,w4B,w3,wu,w1s],0x1000000100000005010000000),
([w6,w0,w1,w2,w3,w4C,w1s],0x1001900007e0000000507e0000000),
([w3h,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w2Z,w0,w1v,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w6,w2Z,w0,w1,w9,w2,wu,w1s],0x10000000000000000000000000000),
([w3b,w6,w2Z,w1,w2,w3,wu,w1s],0x100000000000005f0200000000000000),
([w6,w2Z,w1,w2,w3o,wu,w1s],0x1003b000003b00001b0005f0000000),
([w6,w3p,w1,w2,w3,wu,w1s],0x1007000010700000000000000),
([w6,w2Z,w1u,w1,w2,w3,w1s],0x102d00000000000000000000),
([w6,w2Z,w1v,w1,w2,w3,wu,w1s],0x100000002f000000000000000000000),
([w6,w2Z,w1v,w2,w3,wu,w1s],0x1003b0000000007003b000301ba0000),
([w6,w2Z,w1,w9,w2,w3,wu,w1s],0x1000000006c0000000000001b00000000),
([w6,w2Z,w1,w9,w2,wu,w1s],0x10000058000000100010005803c000),
([w6,w2Z,w1,w1x,w2,w3,wu,w1s],0x10000020000000000000380000000000),
([w6,w2Z,w1,w1y,w2,w3,wu,w1s],0x1000029000000000000002c0000000000),
([w6,w2Z,w1,w2,w3,wu,w1s,w34],0x1000000002900000000000189000000000),
([w6,w2Z,w1,w2,w35,wu,w1s],0x103b0000003b02d0007002d00002d0000),
([w6,w2Z,w1,w2,w3,w1A,w1s],0x1003b00000000000000300000),
([w3j,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w32,w1v,w2,w3,wu,w1s],0x10000006f00000070070000000),
([w6,w32,w1,w9,w2,wu,w1s],0x1006f002e0006f003d02a0010281051002f003c000),
([w6,w32,w1,w1x,w2,w3,wu,w1s],0x1000002000000000000050000000000),
([w6,w32,w1,w1y,w2,w3,wu,w1s],0x10000006f0002e00000000050000000000),
([w6,w32,w1,w2,w35,wu,w1s],0x10000002e00000070070000000),
([w6,w32,w1,w2,w3,w1A,wu,w1s],0x1000000000000000000000000280000),
([w0,w1,w4D,w2,w3,wu,w1s],0x10000000300000000000000),
([w0,w1,w4E,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w4E,w2,w3,wu,w1s],0x1000000001dd0000000000000),
([w6,w1v,w3E,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w0,w1v,w9,w2,wu,w1s],0x1001ac002e0000004906f0000030390000),
([w6,w0,w1v,w1x,w2,w3,wu,w1s],0x1000000000000000000000000003900),
([w6,w0,w1v,w1y,w2,w3,wu,w1s],0x10000001ac0002e000000000007003000000),
([w6,w0,w1v,w1y,w2,w3,wu],0x10001000000000001003900000),
([w6,w0,w1v,w2,w35,wu,w1s],0x10000002e0000003b004d0000000),
([w6,w0,w1v,w2,w3,w1A,wu,w1s],0x1000000000000000000705000000000),
([w6,w0,w1,w9,w1x,w3,wu,w1s],0x10000000020000000000380000000000),
([w6,w0,w1,w9,w2,wv,wu,w1s],0x100000000000000000000500000000),
([w6,w0,w1,w9,w2,w35,wu,w1s],0x1000000000000000000005c00000000),
([w6,w1,w9,w2,w1j,wu,w1s],0x1006f05a0101bb00505000000051000000),
([w6,w0,w9,w2,w1k,wu,w1s],0x10000100000002a000105100003c01d0),
([w6,w0,w1,w3I,w9,w2,wu,w1s],0x100000000000000000005000000000),
([w6,w0,w1,w9,w2,wu,w3J,w1s],0x10000007b0000000000010580000000000),
([w6,w0,w1,w3K,w2,wu,w1s],0x100000002e00002e0000000000),
([w6,w0,w1,w9,w1x,w2,wu,w1s],0x10000000000000000000000000000),
([w6,w0,w1,w9,w1x,wu,w1s],0x1000007b0000000001bb038007b0000),
([w6,w0,w1,w9,w1y,wu,w1s],0x10000290001ac000106f0010102c03002b3c01c00),
([w6,w0,w1,w9,w2,w1A,wu,w1s],0x101a00000000000000000100500000000),
([w6,w0,w1,w9,w2,wu,w1s,w37],0x10001a00000000000000000500000000),
([w3b,w6,w1,w1x,w2,w3,wu,w1s],0x1000002000000000000000000038000380),
([w6,w0,w1,w1x,w1y,w3,wu,w1s],0x100000200000000000000000000000),
([w6,w0,w1,w1x,w2,w35,wu,w1s],0x101ad0000200000000000000000000000),
([w6,w0,w1,w1x,w2,w3,w1A,w1s],0x1001ad000000000000000050000000000),
([w4F,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w3N,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w0,w1,w2,w2U,wu,w1s],0x10000020000002a06c000000000),
([w6,w0,w1,w2,w3,wu,w3O,w1s],0x100002d00000200000002a000000000000),
([w0,w1,w2,w4G,w3,wu,w1s],0x10000000002b3c0000000001bc00201bc),
([w6,w0,w1,w1y,w2,w35,wu,w1s],0x100000000000000000004d0700000000),
([w4H,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w3S,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w0,w3T,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w0,w1,w2,w3U,wu,w1s],0x1000000000000000000000),
([w6,w0,w1,w2,w3,w3V,wu,w1s],0x10000000000000000000000000000),
([w6,w0,w1,w2,w3,w3V,w1s],0x1000000000000000000000),
([w6,w1,w2,w35,w40,wu,w1s],0x10002d001b00004d000000000000),
([w6,w0,w1,w2,w35,w1A,wu,w1s],0x1000000000000000003b070000000000),
([w6,w0,w1,w2,w35,w1A,wu],0x1002d001ad00000000005f000190000),
([w0,w1,w2,w3,wu,w4I,w1s],0x100001900000000000028000500),
([w4J,w0,w1,w2,w3,wu,w1s],0x10000000000000500000000),
([w6,w4a,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w0,w4b,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w0,w1,w4c,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w6,w0,w1,w4c,w3,wu,w1s],0x10000000000006c0500000000),
([w6,w0,w1,w2,w4d,wu,w1s],0x101a000000000006c000000000),
([w0,w1v,w17,w3,wu,w1s],0x107000000000000500),
([w0,w1v,w2,w3,w3l,wu,w1s],0x1000000000000000000000),
([w0,w1v,w2,w3,w3m,wu,w1s],0x107000000000000000000500),
([w0,w1v,w2,w3,w3m,wu],0x107000000000000500),
([w0,w1,w4K,w2,w3,wu,w1s],0x10000003800000000000038000),
([w0,w1,w4L,w2,w3,wu,w1s],0x10000002c00000000000052c000),
([w0,w1,w17,w1x,w3,wu,w1s],0x105a00000000000000000538000),
([w0,w1,w17,w1y,w3,wu,w1s],0x100000000000000000052c000),
([w0,w1,w4K,w17,w3,wu,w1s],0x105a0000038000000000000538000),
([w0,w1,w4L,w17,w3,wu,w1s],0x10000002c00000000000052c000),
([w0,w1,w17,w3,w1A,wu,w1s],0x101a00000005a000700000000500),
([w0,w1,w17,w3,wu,w1s,w37],0x10001a0000000000001880000500),
([w0,w1,w1x,w2,w3,w3m,wu,w1s],0x105a0000000000000000000000005000),
([w0,w1,w2,w3,w4M,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w3,w3l,w1A,w1s],0x1000000000000000000000),
([w0,w1,w2,w3,w3m,w1A,wu],0x100000005a000000000000500),
([w4a,w1,w2,w3,wJ,wu,w1s],0x10000000005a0000000000500),
([w0,w1,w4c,w3,wJ,wu,w1s],0x10000000000000000000500),
([w0,w1,w2,w4d,wJ,wu,w1s],0x101a000000005a0000000000500),
([w0,w1,w2,w3,w4N,wu,w1s],0x101a000000000000000000500),
([w3b,w0,w1,w2,w3,w3o,wu,w1s],0x100000000006800000006005f000000000),
([w3b,w2Z,w0,w1,w9,w3,wu,w1s],0x10000000000006000000680000000000),
([w3h,w0,w1,w2,w3o,wu,w1s],0x10000000000006000000000),
([w2Z,w0,w1v,w2,w3,w3o,wu,w1s],0x1000000000000000006003b000000000),
([w2Z,w0,w1,w9,w2,w3o,wu,w1s],0x10000000000000000060000000068000),
([w2Z,w0,w1,w4O,w3,wu,w1s],0x100000000000280600001b00000),
([w2Z,w0,w1,w2,w3,w4P,wu,w1s],0x100000000000000000602803b00019001b0000),
([w2Z,w0,w1,w2,w4Q,wu,w1s],0x10000000000006000000000),
([w3p,w0,w1,w2,w4Q,wu,w1s],0x1000000000000000000000),
([w3p,w0,w1v,w2,w3,wu,w1s],0x100700000000000700000000),
([w2Z,w0,w4R,w2,w3,wu,w1s],0x1000000000000000000000),
([w2Z,w0,w1,w4S,w3,wu,w1s],0x1000000000000601b000001b000),
([w2Z,w0,w1,w2,w4T,wu,w1s],0x101a00000001b0000601b001b0001b000),
([w3p,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w2Z,w32,w1u,w1,w2,w3,w1s],0x1000000000000000601900019a00),
([w2Z,w32,w1v,w1,w2,w3,wu,w1s],0x10000000000000000000000000000),
([w2Z,w32,w1v,w2,w3,wu,w1s],0x1006b00000000000300000000),
([w2Z,w32,w1,w9,w2,w3,wu,w1s],0x10000002b0000000001bd0000000000000),
([w2Z,w32,w1,w2,w35,w3,wu,w1s],0x1000000000006b00000000000000000),
([w2Z,w32,w1,w2,w3,w1A,w1s],0x10000000000000300000000),
([w0,w1,w4U,w2,w3,wu,w1s],0x1000000000000000000000),
([w2Z,w0,w1v,w1,w2,w3,w1A,w1s],0x10000000000000000000000000000),
([w0,w1v,w4U,w2,w3,wu,w1s],0x1000000000000000000000),
([w2Z,w0,w1v,w2,w3,w3G,wu,w1s],0x10000000000000000000000000000),
([w2Z,w0,w1v,w9,w2,w3,wu,w1s],0x1000000000000000000000000002e00),
([w2Z,w0,w1v,w1y,w2,w3,wu],0x1000000000000000002c0000),
([w2Z,w0,w1v,w2,w35,w3,wu,w1s],0x10790000000000000006b0603b030007000000),
([w2Z,w0,w1v,w2,w3,w1A,w1s],0x100790000000000000000000),
([w0,w1,w2,w4V,w3,wu,w1s],0x1000000000002e00000001b000),
([w2Z,w1,w9,w2,w1j,w3,wu,w1s],0x1000000000000000000000000001aa00),
([w2Z,w0,w9,w2,w1k,w3,wu,w1s],0x10000000000000000000000000000),
([w2Z,w0,w1,w9,w2,w3,w3J,w1s],0x10000000000000000005800000007b000),
([w2Z,w0,w1,w9,w1x,w3,wu,w1s],0x1000000000000000000000000380000),
([w2Z,w0,w1,w9,w1y,w3,wu,w1s],0x100000000000000000600000002c0000),
([w2Z,w0,w1,w9,w2,w35,wu,w1s],0x10000000000000000000000000000),
([w2Z,w0,w1,w9,w2,w3,w1A,w1s],0x1000000000000000000001cc00000000),
([w4W,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w1l,w2Z,w1,w2,w3,wu,w1s],0x10000002b000000000000000),
([w0,w1,w2,w4X,w3,wu,w1s],0x1000000000000000000000),
([w4Y,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w2Z,w3S,w1,w2,w3,wu,w1s],0x100000000000000000019f000),
([w2Z,w0,w3T,w2,w3,wu,w1s],0x1000000000000000000189000),
([w2Z,w0,w1,w2,w3U,w3,wu,w1s],0x10000000000000000000000001890000),
([w2Z,w0,w1,w2,w3U,wu,w1s],0x10000000000000000001000),
([w2Z,w0,w1,w2,w3,w3V,w1s],0x10000000000000000001a8000),
([w0,w1,w2,w3,w4Z,wu,w1s],0x101a000001b0001b0001b00000601b01b00),
([w2Z,w0,w1,w2,w35,w3,w1A,w1s],0x10000000000079000000603b03000000000),
([w2Z,w0,w1,w2,w35,w3,w1A],0x10000000000000000001a2d000),
([w50,w0,w1,w2,w3,wu,w1s],0x10000000000006000000000),
([w2Z,w43,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w2Z,w0,w44,w2,w3,wu,w1s],0x1000000000000000000000),
([w2Z,w0,w1,w45,w3,wu,w1s],0x10000000000006000000000),
([w2Z,w0,w1,w2,w3,w46,w1s],0x100190000000000000000000),
([w2Z,w1,w2,w3,w1A,w47,w1s],0x1000000000000000000000),
([w0,w51,w2,w3,wu,w1s],0x10000000000006000),
([w0,w3r,w9,w2,w3,wu,w1s],0x100001000000000001d0060000),
([w0,w3r,w1y,w2,w3,wu,w1s],0x100000010000000000060000),
([w0,w3r,w2,w35,w3,wu,w1s],0x10019000000000000000605c000),
([w0,w3r,w2,w3,wu,w1s,w36],0x1000001900000000000006000),
([w0,w1v,w2,w3t,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w2,w35,w3,wu,w31,w1s],0x100000000000000000000000060000),
([w0,w1v,w2,w3,wu,w3u,w1s],0x10000000000000000006000),
([w0,w1,w52,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w9,w3s,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w9,w2,w3t,wu,w1s],0x10000100000000000000000),
([w0,w1,w9,w2,w3,wu,w3u,w1s],0x100000001000000000000001d00060000),
([w0,w1,w53,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w3s,w1y,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w1y,w2,w3,wu,w3u],0x100000010000000000060000),
([w0,w1,w2,w54,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w3t,w35,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w35,w3,wu,w3u,w1s],0x100000000000000000000000060000),
([w0,w1,w2,w35,w3,wu,w3u],0x100000000000000000605c000),
([w43,w1,w2,w3,wu,w31,w1s],0x10000000000000000006000),
([w0,w1,w45,w3,wu,w31,w1s],0x10000000000000000006000),
([w0,w1,w2,w3,w46,w31,w1s],0x1000019000000000000006000),
([w0,w1,w2,w3,wu,w55,w1s],0x1000019000000000000006000),
([w0,w51,w2,w3,wu,w3u,w1s],0x100000300000000000006000),
([w32,w0,w1,w56,w3,wu,w1s],0x100000000000028000000007d0),
([w32,w0,w1,w2,w57,wu,w1s],0x100000000000002a02000010200),
([w32,w0,w1,w2,w3,w4z,w1s],0x10000001e003e0002f03e001e0003e05000),
([w32,w0,w1,w58,w3,wu,w1s],0x10003d00000003d02f0280502a000050100),
([w32,w0,w1,w2,w4Q,wu,w1s],0x10000003d000002f003d0000603d003d0),
([w32,w0,w59,w2,w3,wu,w1s],0x1000000000000602800000000),
([w0,w1,w5a,w2,w3,wu,w1s],0x10000000000000000060000),
([w32,w1v,w3E,w2,w3,wu,w1s],0x1000000000000000000000),
([w32,w0,w1v,w9,w2,w3,wu,w1s],0x100199001ae0002e000000000006f000000307000),
([w32,w0,w1v,w1y,w2,w3,wu],0x10001ae002e0000000000002c30000),
([w32,w0,w1v,w2,w35,w3,wu],0x10000019902e000006b0006b007000700),
([w0,w1,w2,w5b,w3,wu,w1s],0x10004b000101a90001000001de00051010210),
([w32,w0,w1,w9,w1x,w3,wu,w1s],0x10000003c0000000000000000000000),
([w32,w0,w1,w9,w1y,w3,wu,w1s],0x10000002b000001ae00000006f0000003001a900),
([w32,w0,w1,w9,w2,w35,wu,w1s],0x100000000000199000000004a0000007000),
([w5c,w0,w1,w2,w3,wu,w1s],0x10000003c000000000000000),
([w1l,w32,w1,w2,w3,wu,w1s],0x10000003c000000000000000),
([w5d,w0,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w3N,w32,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w32,w0,w1,w2,w3,wu,w3O],0x1000002000000002a00000000),
([w0,w1,w2,w3,w5e,wu,w1s],0x1000001f0000000000000000),
([w5f,w0,w1,w2,w3,wu,w1s],0x10000001e01e00002f03e03d01e0003e03d000),
([w30,w32,w1,w2,w3,wu,w1s],0x10000001e01e000006050002f000003e),
([w32,w0,wB,w2,w3,wu,w1s],0x10000000000003e000000000),
([w32,w0,w1,wC,w3,wu,w1s],0x1000000000002f003d00000000),
([w32,w0,w1,w2,w3,wu,w3Z],0x10001f0004b04e000003e03d04b003e03e03d000),
([w32,w0,w1,w2,w35,w3,w1A,wu],0x10001903e03e00000000000019002f000000000),
([w0,w3y,w9,w2,w3,wu,w1s],0x10000000000000001d000000),
([w0,w3y,w1x,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w3y,w2,wv,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w5g,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w9,w3z,w3,wu,w1s],0x10000000000000001d000000),
([w0,w1,w9,w2,w3A,wu,w1s],0x10000000000000001d000000),
([w0,w1,w9,w2,w3,w3B,w1s],0x10000000000000001d000000),
([w0,w1,w5h,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w1x,w3z,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w1x,w2,w3A,wu,w1s],0x1000000000000000000000),
([w0,w1,w1x,w2,w3,w3B,w1s],0x1000000000000000000000),
([w0,w1,w5g,w3z,w3,wu,w1s],0x10000000000000001d000000),
([w0,w1,w5h,w3z,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w3z,wv,w3,wu,w1s],0x10001f000000000000000000),
([w0,w1,w3z,w3,wu,ww,w1s],0x10000001f000000000000000),
([w0,w1,w2,w5i,w3,wu,w1s],0x10001f000000000000000000),
([w0,w1,w2,wv,w3A,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,wv,w3,w3B,w1s],0x1000000000000000000000),
([w30,w1,w2,w3,wu,w1s,w33],0x1000000000000000002f0000),
([w0,w1,wC,w3,wu,w1s,w33],0x1000000000000000002f0000),
([w0,w1,w2,w3A,wu,ww,w1s],0x10000001f000000000000000),
([w0,w1,w2,w3,w3B,ww,w1s],0x10000001f000000000000000),
([w0,w1,w2,w3,wu,w3Z,w33],0x10000001f000000000002f0000),
([w0,w1,w2,w3,wu,w5j,w1s],0x10000001f00000000002f00000),
([w0,w1,w5g,w2,w3A,wu,w1s],0x10000000000000001d000000),
([w0,w1,w2,w5i,w3A,wu,w1s],0x10001f000000000000000000),
([w0,w1,w2,w3A,wu,w5k,w1s],0x10000001f000000000000000),
([w0,w1,w5h,w2,w3,w3B,w1s],0x1000000000000000000000),
([w0,w1,w2,w5i,w3,w3B,w1s],0x10001f000000000000000000),
([w0,w1,w2,w3,w3B,w5l,w1s],0x10000001f000000000000000),
([w0,w8,w1,w9,w1x,wu,w1s],0x10300000000000000000000),
([w0,w8,w1,w9,w1y,wu,w1s],0x10000290000002c0002b01c0000000),
([w0,w1,w2,w5m,w3,wu,w1s],0x100001b00000000000000000),
([w0,w1u,w1,w9,w1x,w3,w1s],0x1000000000000000000000),
([w0,w1u,w1,w1x,w1y,w3,w1s],0x10000000000000600000000),
([w0,w1,w2,w2e,w3,wu,w1s],0x10000000060000000000000),
([w0,w1,w2,w3,w5n,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w5o,w3,wu,w1s],0x100000002900000000000000),
([w0,w1v,w1,w9,w1y,w3,wu],0x102c002b000002c02c02c0001c0290000000),
([w0,w1v,w1,w1x,w1y,w3,wu],0x1000000000000000000000),
([w0,w1,w2,w3,w5p,wu,w1s],0x1000000000000000000000),
([w0,w1v,w56,w3,wu,w1s],0x10000000000000007d),
([w0,w1v,w5q,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w5r,w2,w3,wu,w1s],0x10000000700000000000000),
([w0,w1v,w5r,w2,w3,w1s],0x1000004e00000000007d),
([w0,w1v,w3E,w2,w3,w1A,wu,w1s],0x100000000000005d000000000000000),
([w1v,w22,w2,w3,wu,w1s],0x1000000000000001be0),
([w5s,w1v,w2,w3,wu,w1s],0x10303a04f000000000000),
([w0,w2,w3F,w3,w3G,wu,w1s],0x1004c000000007d02949001bf00000000),
([w0,w1v,w9,w3F,w3,wu,w1s],0x1003a03900002e00000000000000),
([w0,w1v,w1y,w3F,w3,wu,w1s],0x10303a00000002e00004900000000),
([w0,w1v,w1y,w3F,w3,wu],0x106900001000290000000),
([w0,w1v,w2,w5t,w3,wu,w1s],0x10003900000000007d00000000),
([w0,w1v,w2,w5t,wu,w1s],0x1030039000000000000),
([w0,w1v,w2,w5u,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w2,w5u,w3,w1s],0x1000000000000000),
([w5v,w0,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w5w,w2,w3,wu,w1s],0x1000000000000001bf0000000),
([w0,w1v,w1y,w2,w3,w3G,wu],0x106902c006902c02c000000002902c000000),
([w0,w1v,w2,w35,w3G,wu,w1s],0x10700700003a00000000000000),
([w0,w1v,w2,w3,w5x,wu,w1s],0x107030070006904f0000000000000),
([w1v,w5y,w2,w3,wu,w1s],0x10070000000000000),
([w0,w1v,w2a,w3,wu,w1s],0x1000000000000000),
([w0,w1v,w2,w5z,wu,w1s],0x1000000000000000),
([w5A,w0,w1v,w2,w3,wu,w1s],0x1000000000000000000000),
([w5A,w1v,w2,w3,wu,w1s],0x10000000019a0000000),
([w0,w1v,w5B,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w1y,w2,w3,wu,w3H],0x1000000000000000000000),
([w0,w1v,w2,w5C,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w2,w3,w1A,w3H,w1s],0x1000000000000000000000),
([w0,w1v,w2,w5o,w3,wu,w1s],0x10007a004f0000000000000000),
([w0,w9,w2,w5o,w3,wu,w1s],0x1000000029002b0000000004900490),
([w0,w2,w5o,w3,wu,w1s],0x100000002900000000),
([w0,w1v,w3I,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w3K,w2,w3,wu,w1s],0x1000000000000002e002e002e02e00),
([w0,w1v,w9,w1x,w3,wu,w1s],0x1000000000000004f0000000),
([w0,w1v,w9,w1y,w2,w3,wu],0x100000000000000029000000),
([w0,w1v,w9,w1y,w3,wu,w1s],0x100000000000000001ae001ac0700),
([w0,w1v,w9,w1y,w3,wu],0x10002b000002c03a029490010100),
([w0,w1v,w9,w2,wu,ww,w1s],0x1000000000000007a07a001e005900),
([w0,w1v,w9,w2,w35,wu,w1s],0x1000000000000003a0019900304a00),
([w1l,w1v,w2,w3,wu,w1s],0x10000002b000000000),
([w0,w1v,w2,w3,w2P,wu,w1s],0x1000000000000000000000),
([w0,w1v,w2,w3,w3M,wu,w1s],0x100000000002b00000000000),
([w0,w1v,w2,w3,w3M,wu],0x10000002b000000000),
([w0,w1v,w2,w2l,w3,wu,w1s],0x1030000003004f00000000003900),
([w0,w1v,w1O,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w1x,w1y,w2,w3,wu],0x1000000000000000000000),
([w0,w1v,w1x,w1y,w3,wu,w1s],0x10000000000000003000000),
([w0,w1v,w1x,w1y,w3,wu],0x1006000000690303900000),
([w0,w1v,w1x,w2,w3,w1A,w1s],0x10000000000000003000000),
([w0,w1v,w2,w2U,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w2,w3,wu,w3O,w1s],0x10000000002000000000000),
([w0,w1v,w2,w3,wu,w3O],0x10000020000000000),
([w0,w1v,w1y,w2,w35,w3,wu],0x10000000000003a03f03a0000301ab070),
([w0,w1v,w1y,w2,w3,w1A,wu],0x100000000000000305d000000),
([w3c,w0,w1v,w1y,w2,w3,wu],0x100010000000001000002c0003f0),
([w0,w1v,w1y,w2,w5D,w3,wu],0x10003a0303a00302e00002c000000000),
([w0,w1v,w3K,w1y,w2,w3,wu],0x1000002b0000000002e03f000000),
([w0,w1v,w1y,w2,w3,w3Q,wu],0x10000002b0002b0000010000000),
([w0,w1v,w1O,w1y,w2,w3,wu],0x1000060000000000303f000000),
([w0,w1v,w1y,w2,w3,wu,w3R],0x10000060006000000039000000),
([w0,w1v,w1y,w2,wv,w3,wu],0x101f0000000000004f0690000000),
([w0,w1v,w1y,w2,w3,wu,ww],0x10001f00000000002c0390010005900),
([w0,w1v,w2,w3,w5p,wu,w1s],0x100000004f00000000000000),
([w0,w1v,w2,w3X,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,w2,wv,w35,wu,w1s],0x1000000000000000000000),
([w0,w1v,w2,wv,w3,w1A,w1s],0x1000000000000000000000),
([w30,w0,w1v,w2,w3,wu,w1s],0x100001001e000001e0001e001e00000),
([w30,w1v,w2,w3,wu,w1s],0x1000000000001e0001e0),
([w0,w5E,w2,w3,wu,w1s],0x1000000000000000),
([w0,w1v,wC,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1v,wC,w3,wu,w1s],0x1000000000000000),
([w0,w1v,w2,w3,wu,w3Z,w1s],0x10000001f00000000004e01e0000),
([w0,w1v,w2,w3,wu,w3Z],0x10001f000000004e000590),
([w0,w1v,w2,w35,w3,w1A,wu],0x10000000000000705d0079070000),
([wf,w1,w2,w1j,w3,wu,w1s],0x1000000000000000000000),
([wf,w0,w2,w1k,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w3I,w2,w1j,w3,wu,w1s],0x1000000000000000000000000500200),
([w0,w1,w9,w1x,w1j,w3,wu,w1s],0x10000000003c038000000000000001bb001aa00),
([w0,w1,w9,w2,w5F,w3,wu,w1s],0x10000000000105b000100000001d0006f0000),
([w0,w1,w9,w2,w1j,w35,wu,w1s],0x1000000000005b0000000000000001b900),
([w0,w3I,w2,w1k,w3,wu,w1s],0x1000000000000000000000),
([w0,w2,w1k,w3,wu,w3J,w1s],0x1000000000000000000000),
([w0,w3K,w2,w1k,w3,wu,w1s],0x10000000000000000000001d),
([w0,w2,w1k,w3,wu,w1s,w3L],0x100004c05b000000029000000000),
([w0,w9,w1x,w1k,w3,wu,w1s],0x1000000000000000000000),
([w0,w9,w1y,w1k,w3,wu,w1s],0x100002c002c000002900000001000),
([w0,w9,w2,w5G,w3,wu,w1s],0x10000003a00003a0000002a000001d),
([w0,w9,w2,w1k,w35,wu,w1s],0x10000000002b005b004c00000004a0),
([w0,w1,w3I,w2,w3,w3J,w1s],0x1000000000000000000000),
([w0,w3I,w2,w5H,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w5I,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w3I,w1y,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w3I,w2,w35,wu,w1s],0x1000000000000000000000),
([w0,w1,w3I,w2,w3,w1A,w1s],0x1000000000000000000000),
([w0,w1,w9,w1x,w3,w3J,w1s],0x10000000000000000007b07b00),
([w1,w9,w2,w5J,w3,wu,w1s],0x10000000000000000000001d),
([w0,w1,w9,w2,w3,w5K,w1s],0x100000000000000000010100),
([w1,w3K,w2,w5J,w3,wu,w1s],0x10000000000000000000001d),
([w0,w3K,w2,w5L,w3,wu,w1s],0x10000000000000000000001d),
([w0,w1,w3K,w2,w3,w5K,w1s],0x1000000000000000000000),
([w0,w1,w3K,w1x,w3,wu,w1s],0x1000000000000000000000),
([w5M,w1,w9,w2,w3,wu,w1s],0x10000002b00000001019f0000101010),
([w0,w5N,w9,w2,w3,wu,w1s],0x100002900000000000000000),
([w0,w1,w9,w2,w3,w5O,w1s],0x1005b00002b00000004901a80000490490490),
([w0,w1,w3I,w2,w3,wu,w1s],0x1000000000000000000000),
([w3b,w0,w1,w9,w1x,w3,wu,w1s],0x100000000000000000000000038000380),
([w0,w1,w9,w1O,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w9,w1x,w35,wu,w1s],0x1000000000000000000000),
([w0,w1,w9,w1x,w3,w1A,w1s],0x100000000200000300000000),
([w0,w1,w3K,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w9,w1y,wu,ww,w1s],0x1000000000002c00000010000),
([w0,w1,w9,w1y,w35,wu,w1s],0x1000000000003a000000030700),
([w30,w0,w1,w9,w2,wu,w1s],0x1001000001e00001e00101001e0010100),
([w30,w1,w9,w2,wu,w1s],0x1000000000001e00010),
([w0,wB,w9,w2,wu,w1s],0x1000000000000000),
([w0,w1,w9,w2,wu,w3Z,w1s],0x100000000000000004b01e004a00),
([w0,w1,w9,w2,wu,w3Z],0x1000000000004b0006a0),
([w0,w1,w9,w2,w35,w40,wu,w1s],0x10000000000000000000000000000),
([w0,w1,w9,w2,w35,w1A,wu],0x1000000005b000000000006800),
([w0,w1,w2,w3,wu,w5P,w1s],0x100005b000002000000000000),
([w4a,w0,w1,w9,w2,w3,wu,w1s],0x1000000000000000000001cd00000000),
([w4a,w1,w9,w2,w3,wu,w1s],0x100000000000000019b000001b0),
([w0,w4b,w9,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w5Q,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w9,w4c,w3,wu,w1s],0x100000000000000019c000000),
([w0,w1,w9,w2,w4d,wu,w1s],0x101a0000000000000018b000001ce0),
([w4W,w1l,w1,w2,w3,wu,w1s],0x10000002b000000000000000),
([w5c,w1l,w1,w2,w3,wu,w1s],0x10000003c000000000000000),
([w1l,w1,w2,w3,w1A,wu,w1s],0x100000000002b00000000000),
([w0,w1,w2,w3,w5R,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w3,w2P,w1A,w1s],0x1000000000000000000000),
([w0,w1,w2,w3,w3M,w1A,wu],0x100000000002b00000000000),
([w0,w1,w1O,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w1x,w1y,w3,w1A,w1s],0x100000200000030000000000),
([w0,w1,w1x,w2,w35,w3,w1A],0x1000000000000000001ad0000),
([w43,w1,w1x,w2,w3,wu,w1s],0x1000002000000038000000000),
([w0,w44,w1x,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w5S,w2,w3,wu,w1s],0x1000002000000038000000000),
([w0,w1,w1x,w45,w3,wu,w1s],0x100000000000038000000000),
([w0,w1,w1x,w2,w3,w46,w1s],0x100190000000000000000000),
([w0,w1,w2,w5T,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w2U,w35,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w35,w3,wu,w3O],0x100000000200000000002d000),
([w43,w1,w2,w3,wu,w2M,w1s],0x10000000002000000000000),
([w0,w1,w45,w3,wu,w2M,w1s],0x10000000002000000000000),
([w0,w1,w2,w3,w46,w2M,w1s],0x1000019000002000000000000),
([w0,w1,w2,w3,wu,w5U,w1s],0x1000019000002000000000000),
([w3c,w1,w2,w3P,w3,wu,w1s],0x1000000100010000000001bc0001d),
([w0,w1,w1y,w2,w5V,wu,w1s],0x10000001000000000000000),
([w1,w22,w1y,w2,w3,wu,w1s],0x1000000000000000000001bf0),
([w1,w1y,w2,w5J,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w1y,w2,w3,w5K,w1s],0x1000000000000000000000),
([w5W,w1,w1y,w2,w3,wu,w1s],0x100001a9002b0002b002c0000000000),
([w0,w1,w2,w3,w5X,wu,w1s],0x1000000000000000000000),
([w30,w1,w1y,w2,w3,wu,w1s],0x1000000000002c00000000101b0),
([w0,wB,w1y,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w5Y,w2,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,wC,w1y,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w1y,w2,w3,wu,w3Z],0x10001f00000000000000006a01cf0),
([w4H,w3S,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w4Y,w3S,w1,w2,w3,wu,w1s],0x100000000000000000019f000),
([w3S,w1,w2,wv,w3,wu,w1s],0x1000000000000000000000),
([w0,w3T,w2,wv,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w5Z,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,wv,w3U,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,wv,w3,w3V,w1s],0x1000000000000000000000),
([w4H,w0,w1,w2,w3U,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w5Z,w3U,wu,w1s],0x1000000000000000000000),
([w4Y,w0,w1,w2,w3,w3V,w1s],0x10000000000000000001a8000),
([w0,w1,w2,w5Z,w3,w3V,w1s],0x1000000000000000000000),
([w3h,w1,w2,w3,w3W,wu,w1s],0x1000001f0000000000000000),
([w1,w2,wv,w3,w60,wu,w1s],0x1000001f0000000000000000),
([w1,w2,w3X,w3,w60,wu,w1s],0x1000000000000000000000),
([w61,w1,w2,wv,w3,wu,w1s],0x10001f000000000000000000),
([w0,w62,w2,wv,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w63,wv,w3,wu,w1s],0x10001f000000000000000000),
([w0,w1,w2,w3X,w3,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,wv,w35,w3,w1A],0x1000000000000000000000),
([w0,w1,w2,wv,w35,w1A,wu],0x1000000000000000000000),
([w0,w1,w2,wv,w35,w1A,w1s],0x1000000000000000000000),
([w0,w1,w2,wv,w35,w1A],0x101f001a000000000000),
([w4n,w30,w1,w2,w3,wu,w1s],0x10000100401e00001e004000000040),
([w5f,w30,w1,w2,w3,wu,w1s],0x10000001e01e00002f03e03d01e0003e03d000),
([w30,w1,w2,w3,wu,w1s,w64],0x1000000000000000002f0000),
([w4n,w0,w1,wC,w3,wu,w1s],0x100000040000000400000000),
([w0,w1,w5Y,wC,w3,wu,w1s],0x1000000000000000000000),
([w0,w5E,w2,w3,wu,w3Z,w1s],0x10000001f00000000004e04e0000),
([w5f,w0,w1,w2,w3,wu,w3Z],0x10001f780004b04e00002f03e03d04b0003e03d000),
([w0,w1,w2,w3,wu,w3Z,w65],0x10000001f000000000002f0000),
([w0,w5E,w2,w3,wu,w3Z],0x10001f000000004e000590),
([w0,w1,w5Y,w2,w3,wu,w3Z],0x10001f000000002c000000006a01cf0),
([w0,w1,w2,w35,w3,w4z,w1s],0x100190000000000000000000),
([w3j,w1,w2,w3,w40,wu,w1s],0x100002f00000000000000000),
([w0,w1,w66,w2,w35,w3,wu,w1s],0x1001900000000000000000000004d0000),
([w0,w1,w66,w35,w3,wu,w1s],0x100190001b00000000004e000005c0),
([w1,w2,w5J,w35,w3,wu,w1s],0x1001900000005c0000005c000000),
([w0,w1,w2,w35,w3,w5K,w1s],0x1001900000000000000002d000),
([w67,w1,w2,w35,w3,wu,w1s],0x1001900000003c01a900000000000),
([w1,w2,w35,w3,w60,wu,w1s],0x10000190000780000000000000),
([w68,w1,w2,w35,w3,wu,w1s],0x1001900000000000000002d01b00),
([w0,w69,w2,w35,w3,wu,w1s],0x100190000000000000000000),
([w0,w1,w6a,w35,w3,wu,w1s],0x1001900000000000000002d000),
([w0,w1,w2,w35,w3,w1A,w42],0x10000000000000000002d000),
([w0,w1,w2,w35,w1A,wu,w49],0x1000000000000000000000),
([w4o,w43,w1,w2,w3,wu,w1s],0x10000004000000040204000000),
([w43,w1,w2,w6b,w3,wu,w1s],0x10000007f0000000000000020),
([w50,w43,w1,w2,w3,wu,w1s],0x10000000000006000000000),
([w43,w1,w2,w3,wu,w6c,w1s],0x10000000000000000006000),
([w4o,w0,w1,w45,w3,wu,w1s],0x10000004000000040204000000),
([w0,w1,w45,w6d,w3,wu,w1s],0x10000007f0000000000000020),
([w0,w1,w5S,w45,w3,wu,w1s],0x1000002000000038000000000),
([w0,w1,w45,w3,wu,w6e,w1s],0x10000000002000000000000),
([w50,w0,w1,w2,w3,w46,w1s],0x1001900000000006000000000),
([w0,w1,w2,w3,w46,w6f,w1s],0x1000019000000000000006000),
([w0,w1,w5S,w2,w3,w46,w1s],0x100190002000000038000000000),
([w0,w1,w2,w3,w46,w6g,w1s],0x1000019000002000000000000),
([w0,w1,w2,w4Q,w1A,wu,w1s],0x101a00000000000000000000),
([w3p,w1,w2,w3,wu,w47,w1s],0x1001a0000000000000000000),
([w0,w6h,w2,w3,w1A,wu,w1s],0x1000000000000000000000),
([w1,w5y,w2,w3,w1A,wu,w1s],0x10000000030000000000000),
([w0,w1,w2a,w3,w1A,wu,w1s],0x1000000000000000000000),
([w0,w1,w2,w5z,w1A,wu,w1s],0x10000000030000000000000),
([w1,w2,w3,w60,w1A,wu,w1s],0x101a000000001f000000000000),
([w6i,w1,w2,w3,w1A,wu,w1s],0x101a00000000000000000000),
([w0,w6j,w2,w3,w1A,wu,w1s],0x1000000000000000000000),
([w0,w1,w6k,w3,w1A,wu,w1s],0x101a00000000000000000000),
([w4p,w4a,w1,w2,w3,wu,w1s],0x10000000000000000000019b0),
([w4J,w4a,w1,w2,w3,wu,w1s],0x10000000000000500000000),
([w4a,w1,w2,w3,w6l,wu,w1s],0x10000000005a0000000000500),
([w0,w4b,w2,w3,w6m,wu,w1s],0x1000000000000000000000),
([w4p,w0,w1,w4c,w3,wu,w1s],0x10000000000000000000019c0),
([w0,w1,w5Q,w4c,w3,wu,w1s],0x100000000000000019c000000),
([w4J,w0,w1,w2,w4d,wu,w1s],0x101a000000000006c0500000000),
([w0,w1,w2,w4d,w6n,wu,w1s],0x101a000000005a0000000000500),
([w0,w1,w5Q,w2,w4d,wu,w1s],0x101a0000000000000018b000001ce0)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D6 : List StD := ([
([w3b,w6,w3a,w2,w3,wu,w1s],0x100000000000018d000000000),
([w3b,w0,w3a,w9,w3,wu,w1s],0x1000000000000000000000),
([w5,w6,w4e,w2,w3,wu,w1s],0x1004d00100000000000000000),
([w5,w6,w3a,w9,wu,w1s],0x100000001e018d000004004),
([w5,w0,w4e,w9,w3,wu,w1s],0x1004a0000000000000000000),
([w5,w0,w4e,w1y,w3,wu],0x1000000001001e00000),
([w5,w0,w4e,w2,w35,w3,wu],0x1000004a00000004d0020000000),
([w0,w6o,w2,w3,wu,w1s],0x100002900000000000),
([wf,w0,w1v,w1y,w3,wu],0x100000000000000290),
([w3b,w5,w6,w1,w9,wu,w1s],0x10000000000000000000400),
([w3b,w6,w4i,w2,w3,wu,w1s],0x100000000000018d000000000),
([w3b,w0,w4i,w9,w3,wu,w1s],0x1000000000000000000000),
([w3b,w6,w0,w1,w9,wu,w1s],0x1000000000000000000000),
([w3b,w6,w1v,w2,w3,wu,w1s],0x1000018f0000000039000000000),
([w3b,w6,w1,w9,w2,wu,w1s],0x1000000000000000000000),
([w3b,w6,w1,w9,w3,wu,w1s],0x1000000000000000000000),
([w3b,w6,w1,w9,wu,w1s],0x10005800000580000000),
([w3b,w6,w1,w1y,w3,wu,w1s],0x1000000018f00000000000000),
([w3b,w6,w1,w2,w35,wu,w1s],0x105f000000000000000001cb000),
([w3b,w6,w1,w2,w3,w1A,w1s],0x1005f0000000000000000000),
([w3b,w32,w1,w9,w3,wu,w1s],0x1000000000000000000000),
([w0,w6p,w2,w3,wu,w1s],0x100006e000000000004b),
([w3b,w0,w1v,w9,w3,wu,w1s],0x1000000000000000000000),
([w3b,w0,w1v,w1y,w3,wu],0x10000000018f0000006e0),
([w3b,w0,w9,w1k,w3,wu,w1s],0x1000000000000000000000),
([w3b,w0,w1,w9,w35,wu,w1s],0x1068000000000000000003c000),
([w3b,w0,w1,w9,w3,w1A,w1s],0x100680000000000000000000),
([w0,w1,w2,w3,w6q,wu,w1s],0x10790000000003c0000000001cb00),
([w3b,w0,w1,w2,w35,w3,w1A],0x1000006800000005f00000079000),
([w3c,w6,w1,w9,wu,w1s],0x10000700000000000),
([w3b,w6,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w5,w6,w2Z,w1,w9,wu,w1s],0x1000000000000000000000),
([w5,w3h,w1,w2,w3,w3i,w1s],0x1000000000000000000000),
([w5,w3h,w6,w1,w9,wu,w1s],0x1000000000000000000000),
([w5,w6,w1,w9,wu,w3i,w1s],0x1000000000000000004058000),
([w5,w3j,w1,w9,wu,w1s],0x10000300000000001e0),
([w6,w4m,w2,w3,wu,w1s],0x1004d0029100100000301ca000),
([w5,w6,w1v,w9,wu,w1s],0x1002e0000490303900070000),
([w5,w6,w1v,w1y,w3,wu,w1s],0x1004d00002e00000300000000010),
([w5,w6,w1v,w1y,w3,wu],0x1000000039000018f000290),
([w5,w6,w1,w9,w1x,wu,w1s],0x100000000000000000000380),
([w5,w6,w1,w9,wv,wu,w1s],0x1000000000000000000000),
([w5,w6,w1,w9,w35,wu,w1s],0x1000000000000000000000),
([w5,w6,w9,w1k,wu,w1s],0x1000000000401d00000),
([w5,w6,w1,w3I,w9,wu,w1s],0x1000000000040000000000380),
([w5,w6,w1,w9,wu,w3J,w1s],0x1000000000000000004058001b80),
([w5,w6,w1,w3K,wu,w1s],0x100002e00000000000),
([w5,w6,w1,w9,w1A,wu,w1s],0x101a00000000000000000000),
([w5,w6,w1,w9,wu,w1s,w37],0x10001a000000000000000001880),
([w5,w1,w2,w3,wu,w4I,w1s],0x100001900000000000000000),
([w4p,w6,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w5,w4J,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w5,w6,w1,w4c,w3,wu,w1s],0x10000000000000000000018e0),
([w5,w6,w1,w2,w4d,wu,w1s],0x101a00000000000000000001880),
([w3b,w0,w1,w9,w3,wu,w1s],0x1000000000000000000000),
([w5,w3r,w9,w3,wu,w1s],0x100000000001d00000),
([w5,w3r,w1y,w3,wu,w1s],0x1000000000000000),
([w5,w1,w9,w3t,wu,w1s],0x1000000000000000),
([w5,w1,w9,w3,wu,w3u,w1s],0x1000000000000000000000),
([w5,w1,w1y,w3,wu,w3u],0x1000000000000000),
([w32,w4m,w2,w3,wu,w1s],0x1006e006e002a0000000300),
([w5,w32,w1v,w9,w3,wu,w1s],0x1004a002e0000000003020000002a0),
([w5,w32,w1v,w1y,w3,wu],0x10002e0000030000006e0),
([w0,w4m,w9,w3,wu,w1s],0x1004a04b000000002a00100),
([w0,w4m,w1y,w3,wu,w1s],0x1006e0000000006e00100),
([w0,w4m,w2,w35,w3,wu,w1s],0x100000006e004a00000006e004d03020),
([w5,w1,w9,w5F,w3,wu,w1s],0x1000000020002000001d000000),
([w5,w0,w9,w5G,w3,wu,w1s],0x1000000000002a00001d000000),
([w5,w30,w1,w9,wu,w1s],0x100001e00401e0010000040),
([w5,w0,w1,w9,wu,w3Z],0x100005900404b006a0000040),
([w4p,w0,w1,w9,w3,wu,w1s],0x1000000000000000000000),
([w5,w4a,w1,w9,w3,wu,w1s],0x1000000000000000000000),
([w5,w0,w1,w5Q,w3,wu,w1s],0x10000000000000000002b0018e0),
([w5,w0,w1,w9,w4d,wu,w1s],0x101a000000000000020000001880),
([w5,w1,w1y,w5V,wu,w1s],0x1000000000000000),
([w5,w4J,w1,w2,w4d,wu,w1s],0x101a00000000000000000001db0),
([w5,w0,w1,w5Q,w4d,wu,w1s],0x101a0000000000000200002b001dc0),
([w2Z,w1v,w2,w3e,wu,w1s],0x100039000000000000),
([w2Z,w1v,w2,w3g,w3,wu],0x1000000000000000),
([w2Z,w1,w2,w3e,w1A,w1s],0x1000198000000000000),
([w2Z,w1,w2,w3g,w3,w1A],0x1000000000000000),
([w0,w1v,w2,w4r,w3,wu,w1s],0x10000000000000000000020),
([w0,w1v,w2,w3e,w35,wu,w1s],0x10000000000000000000020),
([w0,w1v,w2,w4r,w3e,wu,w1s],0x1000003900000000000000020),
([w0,w1v,w2,w3g,w35,w3,wu],0x10000000000000000000020),
([w0,w1v,w2,w4r,w3g,w3,wu],0x1000039000000000000000020),
([w43,w1,w2,w3e,wu,w1s],0x10000000000000020),
([w0,w1,w45,w3e,wu,w1s],0x10000000000000020),
([w0,w1,w2,w3e,w46,w1s],0x10000000000000020),
([w0,w1,w2,w3e,w6r,w1s],0x1001900000000000020),
([w3h,w0,w1,w9,w2,w3i,w1s],0x10000000000000050000000),
([w3h,w0,w1,w2,w35,w1A],0x1000000000000000),
([w6,w2Z,w4x,w2,w3,w1s],0x102d00000000000000),
([w6,w2Z,w1,w2,w3,w4y,w1s],0x1002d000000000000002f00000),
([w3b,w6,w2Z,w1,w9,wu,w1s],0x1000000000000000000000),
([w6,w2Z,w1,w4O,wu,w1s],0x100003b0001b00000000),
([w2Z,w1,w4D,w2,w3,w1s],0x10000300000000000),
([w6,w2Z,w1v,w9,w2,wu,w1s],0x10019e0000000000002e0007a0000),
([w6,w2Z,w1v,w1y,w2,w3,wu],0x100019e0000000002c018f0003900000),
([w6,w2Z,w1v,w2,w3,w1A,w1s],0x1003b0000000000000000000),
([w6,w1,w2,w4V,wu,w1s],0x100000002e0000001b00),
([w6,w2Z,w9,w2,w1k,wu,w1s],0x1000000000000000000000),
([w6,w2Z,w1,w9,w1x,wu,w1s],0x1000000000000000000000),
([w6,w2Z,w1,w9,w1y,wu,w1s],0x1000000019e000000000002b000),
([w6,w2Z,w1,w9,w2,w1A,w1s],0x1000000000000000000000),
([w4H,w2Z,w1,w2,w3,wu,w1s],0x1000000000000019f00000000),
([w6,w4Y,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w2Z,w3T,w2,w3,wu,w1s],0x1000000000000018900000000),
([w6,w2Z,w1,w2,w3U,wu,w1s],0x1000000000000000000000),
([w6,w2Z,w1,w2,w3,w3V,w1s],0x100000000000001a800000000),
([w6,w1,w2,w4Z,wu,w1s],0x101a3b000001b03b01b00001b01b00),
([w6,w2Z,w1,w2,w35,w1A],0x1000000001a2d05f00190000),
([w2Z,w1,w2,w3,w4I,w1s],0x100193b0000000000000),
([w6,w32,w1v,w1y,w2,w3,wu],0x10006f002e00000005000000000),
([w6,w32,w1v,w2,w35,wu],0x10002e00007007000000),
([w6,w32,w1,w9,w1x,wu,w1s],0x1000000000000000000000),
([w6,w32,w1,w2,w35,w1A,wu],0x100000000000000000190000),
([w6,w1v,w5r,w2,w3,wu,w1s],0x1000000000000000000000),
([w6,w1v,w5r,w2,w3,w1s],0x1000004e0000000000),
([w6,w0,w1v,w9,w1x,wu,w1s],0x1000000000000000007a03c000),
([w6,w0,w1v,w9,w1y,wu],0x100000029019e010003902b000),
([w6,w0,w1v,w1x,w1y,w3,wu],0x10000000000000018f003900000),
([w6,w0,w1v,w1y,w2,w35,wu],0x100000000000004d070000000),
([w6,w0,w1v,w2,w35,w1A,wu],0x1000000000003b07000000000),
([w0,w1v,w2,w3,wu,w4I,w1s],0x10000000000000000000500),
([w6,w0,w9,w1x,w1k,wu,w1s],0x1000000000000000000000),
([w6,w0,w9,w2,w5G,wu,w1s],0x10000100000002a0000500002b01d0),
([w3b,w6,w1,w9,w1x,wu,w1s],0x100000000000000000000380),
([w6,w0,w1,w9,w1x,w1A,w1s],0x1000000000000000000000),
([w0,w1,w9,w2,wu,w4I,w1s],0x10000000000000000000050),
([w4J,w0,w1,w9,w2,wu,w1s],0x10000000000000050000000),
([w6,w4a,w1,w9,w2,wu,w1s],0x1000000000000000000000),
([w6,w0,w1,w5Q,w2,wu,w1s],0x1000000000000000000000),
([w6,w0,w1,w9,w4c,wu,w1s],0x1000000000000000000000),
([w0,w1,w1x,w2,w3,w4I,w1s],0x1001900000000000000005000),
([w6,w4Y,w1,w2,w3,w3V,w1s],0x100000000000001a800000000),
([w6,w1,w66,w35,wu,w1s],0x10001b00000004e00000),
([w0,w1,w2,w35,wu,w4I,w1s],0x1000000000000000019003b000),
([w4p,w6,w1,w4c,w3,wu,w1s],0x10000000000000000000018e0),
([w6,w0,w1,w5Q,w4c,wu,w1s],0x1000000000000000000000),
([w4a,w1,w17,w3,wu,w1s],0x10000000000000500),
([w0,w1,w6s,w3,wu,w1s],0x10000000000000500),
([w0,w1,w17,w4d,wu,w1s],0x101a000000000188000500),
([w2Z,w0,w1v,w4O,w3,wu,w1s],0x1000000000000603b00000000),
([w2Z,w0,w1v,w2,w3,w4P,wu],0x1000000000006003b00000000),
([w2Z,w1,w2,w5b,w3,wu,w1s],0x1000000000000000000000),
([w32,w1,w2,w3,w4Z,wu,w1s],0x1000000000006b0000000000),
([w2Z,w32,w1,w2,w35,w3,w1A],0x1000000000000000000000),
([w2Z,w0,w1v,w2,w3,w5x,w1s],0x1000000000000000000000),
([w2Z,w0,w2,w5o,w3,wu,w1s],0x100000002900000000000189000),
([w2Z,w0,w1v,w9,w1y,w3,wu],0x10000000000290019e000002c0000),
([w0,w1v,w2,w3,w4Z,wu,w1s],0x10790000000000000006b06003b00),
([w0,w1,w9,w2,w4Z,wu,w1s],0x101a00000000000000000000),
([w2Z,w0,w1,w9,w2,w35,w1A],0x1000000000000000001a068000),
([w4H,w2Z,w1,w2,w3U,wu,w1s],0x10000000000000100000000),
([w0,w1,w6t,w3,wu,w1s],0x100000000000001b00),
([w0,w1,w2,w3,w4Z,w1A,w1s],0x100000000000790000006003b00),
([w2Z,w6h,w2,w3,w1A,w1s],0x1000000000000000),
([w0,w51,w2,w35,w3,wu,w1s],0x10000000000000000060000),
([w43,w3r,w2,w3,wu,w1s],0x10000000000006000),
([w0,w3r,w45,w3,wu,w1s],0x10000000000006000),
([w0,w3r,w2,w3,w46,w1s],0x1001900000000006000),
([w0,w1v,w2,w35,w3,wu,w3u],0x10000000000000000060000),
([w0,w51,w2,w35,w3,wu,w3u],0x10000000000000000060000),
([w32,w1v,w5r,w2,w3,wu,w1s],0x1000000000000000000000),
([w32,w1v,w5r,w2,w3,w1s],0x1000000000000000),
([w0,w1v,w2,w5b,w3,wu,w1s],0x100199000001a90000000000050020),
([w0,w1,w2,w5b,w35,wu,w1s],0x10000000000019900000000020),
([w30,w1,w3z,w3,wu,w1s],0x1000000000000000),
([w0,w1,w6u,w3,wu,w1s],0x1000000000000000),
([w0,w1,w3z,w3,wu,w3Z],0x10001f000000000000),
([w30,w1,w2,w3A,wu,w1s],0x1000000000000000),
([w30,w1,w2,w3,w3B,w1s],0x1000000000000000),
([w0,w1,wC,w3A,wu,w1s],0x1000000000000000),
([w0,w1,wC,w3,w3B,w1s],0x1000000000000000),
([w0,w1,w2,w3A,wu,w3Z],0x10001f000000000000),
([w0,w1,w2,w3,w3B,w3Z],0x10001f000000000000),
([w0,w1,w6v,w3A,wu,w1s],0x1000000000000000),
([w0,w1,w6w,w3,w3B,w1s],0x1000000000000000),
([w0,w1,w1x,w5m,w3,w1s],0x1001b0000000000000),
([w0,w1v,w5r,w2,w3,w1A,w1s],0x1000000000000000000000),
([w0,w1v,w6x,w5r,w2,w3,w1s],0x1000000004e00000000000007d),
([w5s,w1v,w9,w3,wu,w1s],0x1003a03902e00000000000),
([w5s,w1v,w1y,w3,wu,w1s],0x10303a00002e000000000),
([w5s,w1v,w1y,w3,wu],0x10690010000000),
([w0,w2,w5o,w3,wu,w1s],0x100000002900000000),
([w0,w1v,w9,w5u,w3,w1s],0x1000000000000000),
([w0,w1v,w1y,w5t,wu,w1s],0x10300000000000000),
([w0,w1v,w1y,w5u,w3,w1s],0x1000000000000000),
([w0,w1v,w1y,w5t,w3,wu],0x10390000010029029000000),
([w0,w1v,w1y,w5t,wu],0x1039001002900000),
([w0,w1v,w1y,w5u,w3,wu],0x1000000000000000),
([w0,w1v,w1y,w5u,w3],0x10000000000),
([w0,w2,w5t,w5o,wu,w1s],0x100000002900000000),
([w0,w1v,w5w,w1y,w3,wu],0x100000000002900000),
([w5A,w1v,w1y,w2,w3,wu],0x1000000000000000),
([w5A,w1v,w2,w3,w1A,w1s],0x1000000000000000),
([w0,w1v,w5B,w1y,w3,wu],0x1000000000000000),
([w0,w1v,w1y,w5o,w3,wu],0x101af06900004900004900000),
([w0,w1y,w5o,w3,wu,w1s],0x1005b0000000000000),
([w0,w2,w5o,wu,ww,w1s],0x100000002900000000),
([w0,w2,w5o,w35,wu,w1s],0x100000005b00000000),
([w0,w2,w6y,w3,wu,w1s],0x100000005b00000000),
([w0,w1v,w3I,w1y,w3,wu],0x100000000005b00000),
([w0,w1v,w9,w1y,w35,wu],0x100000000005b0030700),
([w0,w1v,w9,w1y,wu,ww],0x10000000000291af010000),
([w30,w1v,w9,w2,wu,w1s],0x10000000007a00001e00),
([w0,w1v,w9,w2,wu,w3Z],0x10000000007a07a0005900),
([w6z,w1v,w2,w3,wu,w1s],0x1030003004f0000000004b),
([w0,w1v,w1y,w2l,w3,wu],0x10000003900000003900),
([w0,w1v,w1x,w1y,w3,w1A],0x10000000000300000),
([w0,w1v,w1y,w2,w3,w5K],0x100000000003900000),
([w5W,w1v,w1y,w2,w3,wu],0x10002b002b00001000000),
([w30,w1v,w1y,w2,w3,wu],0x1000000000390000100),
([w0,w1v,w5Y,w2,w3,wu],0x1000000000000000),
([w0,w1v,wC,w1y,w3,wu],0x1000000000000000),
([w0,w1v,w2,wv,w35,w1A],0x1000000000000000),
([w0,w1v,w5Y,wC,w3,wu],0x1000000000000000),
([w0,w1x,w1k,w3,w3J,w1s],0x1000000000000000),
([w0,w2,w1k,w3,w5K,w1s],0x1000000000000000),
([w5M,w2,w1k,w3,wu,w1s],0x1000000000000000),
([w0,w2,w5G,w3,wu,w3L],0x1000000000000000),
([w0,w2,w1k,w3,w5O,w1s],0x1005b0000000000000),
([w0,w9,w1y,w5G,w3,wu],0x10003a000000290001000),
([w0,w1,w3I,w2,w35,w1A],0x1000000000000000),
([w1,w2,w5J,w3,w5K,w1s],0x1000000000000000),
([w0,w2,w5L,w3,w5K,w1s],0x1000000000000000),
([w0,w1,w9,w1x,w35,w1A],0x1000020000000006800),
([w30,w1,w9,w1y,wu,w1s],0x100000002c00000000),
([w0,wB,w9,w1y,wu,w1s],0x1000000000000000),
([w0,w1,w9,w1y,wu,w3Z],0x1000000000000000),
([w4n,w30,w1,w9,wu,w1s],0x100001e00401e0010000040),
([w0,w5E,w9,w2,wu,w3Z],0x10000000007a07a0005900),
([w0,w1,w9,w5Y,wu,w3Z],0x100000002c00000000),
([w0,w1,w9,w66,w35,wu,w1s],0x1000000000000000000000),
([w4p,w4a,w1,w9,w3,wu,w1s],0x1000000000000000000000),
([w4J,w4a,w1,w9,w2,wu,w1s],0x10000000000000050000000),
([w0,w2,w6A,w3,wu,w1s],0x1000000000000000),
([w3c,w1,w2,w5V,wu,w1s],0x1000000100000001001d),
([w4H,w4Y,w1,w2,w3,wu,w1s],0x1000000000000019f00000000),
([w30,w1,w6B,w3,wu,w1s],0x1000000000000000),
([w0,w1,w6C,w3,wu,w3Z],0x10001f000000000000),
([w0,w5E,w5Y,w2,w3,wu],0x101f00000002c03900005900),
([w1,w2,w3,w40,w4z,w1s],0x1000000000000000),
([w3j,w1,w66,w3,wu,w1s],0x10000001e00002800000),
([w0,w1,w5g,w66,w35,wu,w1s],0x1000000000000004e00001e000),
([w68,w1,w2,w35,w3,w1A],0x1000000000000000),
([w0,w1,w6a,w35,w3,w1A],0x10000000000002d000),
([w6i,w1,w2,w35,w1A,wu],0x1000000000000000),
([w0,w1,w6k,w35,w1A,wu],0x1000000000000000),
([w43,w6D,w2,w3,wu,w1s],0x10000000000006000),
([w0,w6E,w2,w3,w46,w1s],0x1001900000000006000),
([w1,w2,w4Q,wu,w47,w1s],0x1000000000000000),
([w4p,w4J,w1,w2,w3,wu,w1s],0x1000000000000000000000),
([w4a,w1,w6F,w3,wu,w1s],0x10000000000000500),
([w4p,w0,w1,w5Q,w3,wu,w1s],0x10000000000000000002b0018e0),
([w4J,w0,w1,w5Q,w2,wu,w1s],0x101a000000000000050000000),
([w0,w1,w6G,w4d,wu,w1s],0x101a0000000007000500)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D5 : List StD := ([
([w3b,w6,w3a,w9,wu,w1s],0x10000000018d0000000),
([w5,w6,w4e,w9,wu,w1s],0x1000000000000000),
([w3b,w6,w4i,w9,wu,w1s],0x10000000018d0000000),
([w6,w6p,w2,w3,wu,w1s],0x100006e000000001ca000),
([w3b,w6,w1v,w9,wu,w1s],0x100000000390000000),
([w3b,w6,w9,w1k,wu,w1s],0x1000000000000000),
([w3b,w6,w1,w9,w1A,w1s],0x1000000000000000),
([w3b,w1,w2,w3,w4I,w1s],0x100190000000000000),
([w0,w6p,w9,w3,wu,w1s],0x1000000000000000),
([w3b,w6,w1,w9,wu,w1s],0x1000000000000000),
([w5,w3h,w1,w9,w3i,w1s],0x1000000000000000),
([w6,w4m,w9,wu,w1s],0x10000000301c900),
([w5,w6,w9,w5G,wu,w1s],0x100000000001d00000),
([w5,w1,w9,wu,w4I,w1s],0x1000000000000000),
([w4p,w6,w1,w9,wu,w1s],0x1000000000000000),
([w5,w4J,w1,w9,wu,w1s],0x1000000000000000),
([w5,w6,w1,w5Q,wu,w1s],0x10000000000000018e0),
([w5,w4J,w1,w5Q,wu,w1s],0x101a00000000000001da0),
([w2Z,w1v,w2,w3,w4I,w1s],0x1003b0000000000000),
([w2Z,w1,w9,w2,w4I,w1s],0x1000000000000000),
([w6,w1,w6t,wu,w1s],0x105f0003b00001b00),
([w0,w1v,w2,w35,wu,w4I],0x10000000000003b000),
([w0,w1,w9,w1x,w4I,w1s],0x1000000000000000),
([w4p,w6,w1,w5Q,wu,w1s],0x10000000000000018e0),
([w32,w1,w6t,w3,wu,w1s],0x100000006b00000000),
([w32,w1,w2,w3,w4Z,w1A],0x1000000000000000),
([w0,w1v,w6t,w3,wu,w1s],0x107900000000006b003b00),
([w0,w1,w6t,w3,w1A,w1s],0x10000000790000005f00),
([w0,w2,w5o,wu,w3Z],0x10000000000),
([w30,w1v,w9,w1y,wu],0x10000000000),
([w6z,w1v,w1y,w3,wu],0x100000000006e),
([w5M,w2,w5G,w3,wu],0x10000000000),
([w0,w2,w5G,w3,w5O],0x10000000000),
([w0,w2,w6H,wu,w3Z],0x1000029000000),
([w0,w5E,w9,w5Y,wu],0x1000000291af0000),
([w4p,w4J,w1,w9,wu,w1s],0x1000000000000000),
([w1,w66,w3,w4z,w1s],0x10000001e0000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
noncomputable def b16_D4 : List StD := ([
([w6,w6p,w9,wu,w1s],0x1000000001c900),
([w3b,w1,w9,w4I,w1s],0x10000000000),
([w32,w1,w6t,w3,w1A],0x10000000000)] : List (List Nat × Nat)).map fun p => (p.1, rdS b16_P b16_d 900 p.2 b16_d)
def b16_D3 : List StD := []
theorem b16_I3 : LevelN false b16_T 3 b16_D3 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b16_C4x0 : levelOK false b16_T b16_t 3 (b16_D3.map Prod.fst) ((b16_D4.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I4 : LevelN false b16_T 4 b16_D4 := levelStep b16_B b16_W b16_I3 (chunks 16 b16_D4 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C4x0
  ))
set_option maxRecDepth 100000 in
theorem b16_C5x0 : levelOK false b16_T b16_t 4 (b16_D4.map Prod.fst) ((b16_D5.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C5x1 : levelOK false b16_T b16_t 4 (b16_D4.map Prod.fst) ((b16_D5.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C5x2 : levelOK false b16_T b16_t 4 (b16_D4.map Prod.fst) ((b16_D5.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I5 : LevelN false b16_T 5 b16_D5 := levelStep b16_B b16_W b16_I4 (chunks 16 b16_D5 3 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C5x0
  · exact b16_C5x1
  · exact b16_C5x2
  ))
set_option maxRecDepth 100000 in
theorem b16_C6x0 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x1 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x2 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x3 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x4 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x5 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x6 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x7 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x8 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x9 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x10 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (10*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x11 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (11*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x12 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (12*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x13 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (13*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x14 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (14*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x15 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (15*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C6x16 : levelOK false b16_T b16_t 5 (b16_D5.map Prod.fst) ((b16_D6.drop (16*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I6 : LevelN false b16_T 6 b16_D6 := levelStep b16_B b16_W b16_I5 (chunks 16 b16_D6 17 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C6x0
  · exact b16_C6x1
  · exact b16_C6x2
  · exact b16_C6x3
  · exact b16_C6x4
  · exact b16_C6x5
  · exact b16_C6x6
  · exact b16_C6x7
  · exact b16_C6x8
  · exact b16_C6x9
  · exact b16_C6x10
  · exact b16_C6x11
  · exact b16_C6x12
  · exact b16_C6x13
  · exact b16_C6x14
  · exact b16_C6x15
  · exact b16_C6x16
  ))
set_option maxRecDepth 100000 in
theorem b16_C7x0 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x1 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x2 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x3 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x4 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x5 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x6 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x7 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x8 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x9 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x10 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (10*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x11 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (11*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x12 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (12*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x13 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (13*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x14 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (14*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x15 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (15*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x16 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (16*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x17 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (17*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x18 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (18*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x19 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (19*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x20 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (20*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x21 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (21*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x22 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (22*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x23 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (23*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x24 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (24*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x25 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (25*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x26 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (26*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x27 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (27*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x28 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (28*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x29 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (29*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x30 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (30*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x31 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (31*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x32 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (32*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x33 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (33*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x34 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (34*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x35 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (35*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x36 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (36*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x37 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (37*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x38 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (38*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C7x39 : levelOK false b16_T b16_t 6 (b16_D6.map Prod.fst) ((b16_D7.drop (39*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I7 : LevelN false b16_T 7 b16_D7 := levelStep b16_B b16_W b16_I6 (chunks 16 b16_D7 40 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C7x0
  · exact b16_C7x1
  · exact b16_C7x2
  · exact b16_C7x3
  · exact b16_C7x4
  · exact b16_C7x5
  · exact b16_C7x6
  · exact b16_C7x7
  · exact b16_C7x8
  · exact b16_C7x9
  · exact b16_C7x10
  · exact b16_C7x11
  · exact b16_C7x12
  · exact b16_C7x13
  · exact b16_C7x14
  · exact b16_C7x15
  · exact b16_C7x16
  · exact b16_C7x17
  · exact b16_C7x18
  · exact b16_C7x19
  · exact b16_C7x20
  · exact b16_C7x21
  · exact b16_C7x22
  · exact b16_C7x23
  · exact b16_C7x24
  · exact b16_C7x25
  · exact b16_C7x26
  · exact b16_C7x27
  · exact b16_C7x28
  · exact b16_C7x29
  · exact b16_C7x30
  · exact b16_C7x31
  · exact b16_C7x32
  · exact b16_C7x33
  · exact b16_C7x34
  · exact b16_C7x35
  · exact b16_C7x36
  · exact b16_C7x37
  · exact b16_C7x38
  · exact b16_C7x39
  ))
set_option maxRecDepth 100000 in
theorem b16_C8x0 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x1 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x2 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (2*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x3 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (3*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x4 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (4*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x5 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (5*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x6 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (6*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x7 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (7*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x8 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (8*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x9 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (9*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x10 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (10*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x11 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (11*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x12 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (12*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x13 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (13*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x14 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (14*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x15 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (15*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x16 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (16*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x17 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (17*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x18 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (18*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x19 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (19*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C8x20 : levelOK false b16_T b16_t 7 (b16_D7.map Prod.fst) ((b16_D8.drop (20*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I8 : LevelN false b16_T 8 b16_D8 := levelStep b16_B b16_W b16_I7 (chunks 16 b16_D8 21 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C8x0
  · exact b16_C8x1
  · exact b16_C8x2
  · exact b16_C8x3
  · exact b16_C8x4
  · exact b16_C8x5
  · exact b16_C8x6
  · exact b16_C8x7
  · exact b16_C8x8
  · exact b16_C8x9
  · exact b16_C8x10
  · exact b16_C8x11
  · exact b16_C8x12
  · exact b16_C8x13
  · exact b16_C8x14
  · exact b16_C8x15
  · exact b16_C8x16
  · exact b16_C8x17
  · exact b16_C8x18
  · exact b16_C8x19
  · exact b16_C8x20
  ))
set_option maxRecDepth 100000 in
theorem b16_C9x0 : levelOK false b16_T b16_t 8 (b16_D8.map Prod.fst) ((b16_D9.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_C9x1 : levelOK false b16_T b16_t 8 (b16_D8.map Prod.fst) ((b16_D9.drop (1*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I9 : LevelN false b16_T 9 b16_D9 := levelStep b16_B b16_W b16_I8 (chunks 16 b16_D9 2 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C9x0
  · exact b16_C9x1
  ))
set_option maxRecDepth 100000 in
theorem b16_C10x0 : levelOK false b16_T b16_t 9 (b16_D9.map Prod.fst) ((b16_D10.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b16_I10 : LevelN false b16_T 10 b16_D10 := levelStep b16_B b16_W b16_I9 (chunks 16 b16_D10 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b16_C10x0
  ))
theorem b16_L : LowN false b16_R b16_T 11 := lowSearch b16_B b16_I10 (by decide +kernel)
def b17_T : Nat := 0xffffc8c0f8008800f000000000000000
def b17_R : List Nat := [0, 1, 2, 3, 4, 5, 6]
def b17_E : List (Nat × Nat × Nat) := [(0,74,75),(1,73,75),(2,56,60),(3,52,60),(4,44,60),(5,28,60),(6,11,75)]
theorem b17_B : baseOK b17_T b17_R b17_E = true := by decide +kernel
theorem b17_S0 : SliceN false b17_R b17_T (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,11,[2, 1, 4, 5, 3, 6]) := mkSlice (w:=1) b17_B b16_B b16_L (by decide +kernel)
def b17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,11,[2, 1, 4, 5, 3, 6])]
theorem b17_Y : ∀ s ∈ b17_Z, SliceN false b17_R b17_T s := by
  unfold b17_Z
  simp only [List.forall_mem_cons]
  exact ⟨b17_S0,by simp⟩
def b17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def b17_t : Tabs := (b17_C.map (mkCut false b17_Z),[],[],[(1,0x800080088000000000000000000),(2,0xc8c0080088000000000000000000),(4,0x40c070000000f000000000000000),(8,0x800f8008800f000000000000000),(16,0x373f000070000000f000000000000000),(32,0x7ff40c000000000f000000000000000),(64,0xfffc8c0f80088000000000000000000)])
theorem b17_W : TabsP false b17_R b17_T b17_t := ⟨cutsGood b17_Y (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩
def b17_d : List Nat := []
def b17_P : List Nat := [0]
noncomputable def b17_D11 : List StD := ([
([w0,w1,w2,w3,wu,w1s,w2L],0x1010101010101010101010101010101010101010101)] : List (List Nat × Nat)).map fun p => (p.1, rdS b17_P b17_d 900 p.2 b17_d)
def b17_D10 : List StD := []
theorem b17_I10 : LevelN false b17_T 10 b17_D10 := by intro s h; cases h
set_option maxRecDepth 100000 in
theorem b17_C11x0 : levelOK false b17_T b17_t 10 (b17_D10.map Prod.fst) ((b17_D11.drop (0*16)).take 16) = true := levelF_ok (by decide +kernel)
set_option maxRecDepth 100000 in
theorem b17_I11 : LevelN false b17_T 11 b17_D11 := levelStep b17_B b17_W b17_I10 (chunks 16 b17_D11 1 (by omega) (by decide +kernel) (by
  intro i hi
  interval_cases i
  · exact b17_C11x0
  ))
theorem b17_L : LowN false b17_R b17_T 12 := lowSearch b17_B b17_I11 (by decide +kernel)

open PEqualNP.MetaComplexity
def gfun (x : Fin 7 → Bool) : Bool := Nat.testBit b17_T (tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5,6]
def graph : Sig := W b17_T
theorem graph_proper : proper graph := (baseOK_ok b17_B).prop
def sample (r : Row) (i : Fin 7) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 7 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList,List.map_ofFn]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = gfun (sample r) := by unfold gfun; decide +kernel
theorem theEval (C : Circuit) (h : FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]
  rfl
theorem fromOut (u : Bool) (C : Circuit) (legal : FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (out : Repr u ((execute C.gates theInputs).map (nrm u)) graph) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok b17_B
  unfold Repr at out
  have pg : bit 0 graph = false := by
    change bit 0 (W b17_T) = false
    have := b.plain
    unfold plainWord at this
    simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem physical (u : Bool) (C : Circuit) (legal : FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=gfun x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  exact fromOut u C legal mono out
theorem physicalN (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x)=!(gfun x)) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have goalEq : (execute C.gates theInputs).getD C.output zero = neg graph := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Row := ⟨j,hj⟩
    refine (theEval C legal C.output r).trans ((computes (sample r)).trans ?_)
    rw [←theTable r]
    exact (bit_neg r graph).symm
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [goalEq] at out
  refine fromOut true C legal (by simp) ?_
  unfold Repr at out ⊢
  rwa [nrm_neg] at out
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5,6] b17_T L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
def ffun (x : Fin 7 → Bool) : Bool := (340281246394560786403412754230732128256 : ℕ).testBit (tableIndex x)
def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.and, [2, 3]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [12, 5]⟩, ⟨GateOp.or, [14, 6]⟩, ⟨GateOp.and, [10, 5]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.and, [17, 15]⟩]
theorem wfits : FanInTwo ⟨wg, 18⟩ := by
  intro g hg
  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
set_option maxRecDepth 100000 in
theorem weval : ∀ x : Fin 7 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = ffun x := by
  decide +kernel
theorem notmem (g : Gate) (h : isNot g = true) : g.op = GateOp.not := by
  obtain ⟨op, l⟩ := g
  cases op <;> simp_all [isNot]
theorem isNotOf (g : Gate) (h : g.op = GateOp.not) : isNot g = true := by
  simp [isNot, h]
theorem bc_lt (gs : List Gate) (h : ∃ g ∈ gs, g.op = GateOp.not) : gs.countP (fun q => !isNot q) < gs.length := by
  obtain ⟨g, mem, op⟩ := h
  rcases Nat.lt_or_ge (gs.countP (fun q => !isNot q)) gs.length with h | h
  · exact h
  · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g mem
    simp [isNotOf g op] at eq
theorem no_nots (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩) (h : ¬ ∃ g ∈ gs, g.op = GateOp.not) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g m
  have k := (hg g m).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at k
  rcases k with k | k | k
  · exact Or.inl k
  · exact Or.inr k
  · exact absurd ⟨g, m, k⟩ h
theorem mono_low (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩) (h : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = gfun x) : 12 ≤ gs.length := by
  obtain ⟨k,hk,run⟩ := physical false ⟨gs, o⟩ hg (fun _ g m => by
    rcases h g m with e | e <;> simp [isNot, e]) he
  have le := List.countP_le_length (p := fun g => !isNot g) (l := gs)
  by_contra! small
  exact excludes b17_L k (lt_of_le_of_lt (hk.trans le) small) run

theorem sameFn : ∀ x : Fin 7 → Bool, ffun x = gfun x := by decide +kernel
theorem lower (gs : List Gate) (o : ℕ) (hg : FanInTwo ⟨gs, o⟩)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = ffun x) : 12 ≤ gs.length := by
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · have hb : 11 ≤ gs.countP (fun q => !isNot q) := by
      obtain ⟨k,hk,run⟩ := physical true ⟨gs, o⟩ hg (by simp) (fun x => (he x).trans (sameFn x))
      by_contra! small
      exact excludes b8_L k (lt_of_le_of_lt hk small) run
    have := bc_lt gs hn
    omega
  · exact mono_low gs o hg (no_nots gs o hg hn) (fun x => (he x).trans (sameFn x))

end PEqualNP.Outside.V_meta_101275__k12

theorem PEqualNP.Outside.V_meta_101275__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281246394560786403412754230732128256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281246394560786403412754230732128256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨⟨PEqualNP.Outside.V_meta_101275__k12.wg, 18⟩, PEqualNP.Outside.V_meta_101275__k12.wfits, by decide, fun x => PEqualNP.Outside.V_meta_101275__k12.weval x⟩
  · rintro t ⟨C, hfan, hsize, heval⟩
    have hb := PEqualNP.Outside.V_meta_101275__k12.lower C.gates C.output hfan heval
    have hsz : C.size = C.gates.length := rfl
    omega
