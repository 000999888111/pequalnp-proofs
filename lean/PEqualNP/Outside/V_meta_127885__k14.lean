import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127885__k14

theorem engine_credit_bchase_V_meta_127349_k13_Apache2 : True := trivial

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
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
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
      simp [eqv]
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
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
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
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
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
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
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
def sliceChkN (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == !(G.testBit r))) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem available_of_inv {S : Type} {bank : List (Wire S)} {a : Wire S} (h : Available true bank (inv a)) :
    Available true bank a := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨rfl,h⟩)
  · exact Or.inr (Or.inl (inv_inv' a ▸ inv_constant h))
  · rw [inv_inv'] at h
    exact Or.inl h
theorem mkSliceN {R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN true R' G L) (h : sliceChkN R T R' G d vs w = true) : SliceN true R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChkN,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
    funext r
    change bit (f r) (W T) = !(bit r (W G))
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
    intro hc
    exact observe_proper b'.prop (inv_inv' (observe (W G)) ▸ inv_constant hc)
  · rw [obs]
    intro p bank hp ha
    exact hL p bank hp (available_of_inv ha)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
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
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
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
        rw [Bool.cond_true] at hv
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
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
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
  · rw [kept,ite_eq_left rfl,mass_cons]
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
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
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
  dsimp at *; omega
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
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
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
  · rw [hc,Bool.cond_false] at h3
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
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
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
    · simp only [Bool.cond_false,List.mem_cons,ih]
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
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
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
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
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
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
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
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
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
        · simp only [kept,ite_true,List.mem_cons,not_or]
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
    rcases hk with hk | hk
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
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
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
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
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
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xcccccccccccccccccccccccccccccccc
def w1:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w2:=0xcececececececececececececececece
def w3:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w4:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w5:=0x22222222222222222222222222222222
def w6:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w7:=0xfafafafafafafafafafafafafafafafa
def w8:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w9:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w10:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w11:=0x30303030303030303030303030303030
def w12:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w13:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w14:=0x44444444444444444444444444444444
def w15:=0x50f050f050f050f050f050f050f050f0
def w16:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w17:=0xecececececececececececececececec
def w18:=0xeecceecceecceecceecceecceecceecc
def w19:=0x2a0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a
def w20:=0xf000f000f000f000f000f000f000f000
def w21:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w22:=0xf200f200f200f200f200f200f200f200
def w23:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w24:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w25:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w26:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w27:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w28:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w29:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w30:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w31:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w32:=0xf000f000f000f000f000f000f000f00
def w33:=0xa000a000a000a000a000a000a000a000
def w34:=0xa000a000a000a000a000a000a000a00
def w35:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w36:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w37:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w38:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w39:=0x5f005f005f005f005f005f005f005f00
def w40:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w41:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w42:=0x33003300330033003300330033003300
def w43:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w44:=0xf500f500f500f500f500f500f500f500
def w45:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w46:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w47:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w48:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w49:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w50:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w51:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w52:=0xee00ee00ee00ee00ee00ee00ee00ee
def w53:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w54:=0xcae0cae0cae0cae0cae0cae0cae0cae
def w55:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w56:=0xccfeccfeccfeccfeccfeccfeccfeccfe
def w57:=0xafaeafaeafaeafaeafaeafaeafaeafae
def w58:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w59:=0xffccffccffccffccffccffccffccffcc
def w60:=0x33303330333033303330333033303330
def w61:=0xfefefefefefefefefefefefefefefefe
def w62:=0x54545454545454545454545454545454
def w63:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w64:=0x32323232323232323232323232323232
def w65:=0x33223322332233223322332233223322
def w66:=0x55445544554455445544554455445544
def w67:=0xfffafffafffafffafffafffafffafffa
def w68:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w69:=0x55505550555055505550555055505550
def w70:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w71:=0xbabababababababababababababababa
def w72:=0x50505050505050505050505050505050
def w73:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w74:=0xf0a3f2a0f0a3f2a0f0a3f2a0f0a3f2a
def w75:=0x50504040505040405050404050504040
def w76:=0xff000000ff000000ff000000ff000000
def w77:=0xffff0000ffff0000ffff0000ffff0000
def w78:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w79:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w80:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w81:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w82:=0xdc50cc40dc50cc40dc50cc40dc50cc40
def w83:=0x55505540555055405550554055505540
def w84:=0xff50ff40ff50ff40ff50ff40ff50ff40
def w85:=0xfffaffeafffaffeafffaffeafffaffea
def w86:=0xf003f000f003f000f003f000f003f00
def w87:=0xafaabfaaafaabfaaafaabfaaafaabfaa
def w88:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w89:=0xff50cc40ff50cc40ff50cc40ff50cc40
def w90:=0xfafaeaeafafaeaeafafaeaeafafaeaea
def w91:=0xfff0ffc0fff0ffc0fff0ffc0fff0ffc0
def w92:=0x2a3f2a2a2a3f2a2a2a3f2a2a2a3f2a2a
def w93:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w94:=0xaafaaaeaaafaaaeaaafaaaeaaafaaaea
def w95:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w96:=0xfaaaeaaafaaaeaaafaaaeaaafaaaeaaa
def w97:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w98:=0xfa00ea00fa00ea00fa00ea00fa00ea
def w99:=0xffffccccffffccccffffccccffffcccc
def w100:=0x55005500550055005500550055005500
def w101:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w102:=0xf005f000f005f000f005f000f005f00
def w103:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w104:=0xf5f0d5c0f5f0d5c0f5f0d5c0f5f0d5c0
def w105:=0xff000000ff000000ff000000ff0000
def w106:=0x3f2a3f2a3f2a3f2a3f2a3f2a3f2a3f2a
def w107:=0xaafa88c8aafa88c8aafa88c8aafa88c8
def w108:=0xf0fc00ccf0fc00ccf0fc00ccf0fc00cc
def w109:=0xfaaac888faaac888faaac888faaac888
def w110:=0xc0ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0
def w111:=0xfff00000fff00000fff00000fff00000
def w112:=0xf4f44444f4f44444f4f44444f4f44444
def w113:=0xffaa0000ffaa0000ffaa0000ffaa
def w114:=0xcc00cccccc00cccccc00cccccc00cccc
def w115:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w116:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w117:=0xcccc0000cccc0000cccc0000cccc
def w118:=0xf0f00000f0f00000f0f00000f0f00000
def w119:=0xccccccc0ccccccc0ccccccc0ccccccc
def w120:=0x8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc
def w121:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w122:=0xcc00ccc0cc00ccc0cc00ccc0cc00ccc0
def w123:=0xeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa
def w124:=0x30f0f0f030f0f0f030f0f0f030f0f0f0
def w125:=0xf000f030f000f030f000f030f000f030
def w126:=0xbfaabfaabfaabfaabfaabfaabfaabfaa
def w127:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w128:=0xcccc0000cccc0000cccc0000cccc0000
def w129:=0xf000c000f000c000f000c000f000c000
def w130:=0xf010f010f010f010f010f010f010f010
def w131:=0xffaa0f0affaa0f0affaa0f0affaa0f0a
def w132:=0xf00ff000f00ff000f00ff000f00ff00
def w133:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w134:=0x3f003f003f003f003f003f003f003f00
def w135:=0xf000f050f000f050f000f050f000f050
def w136:=0xff000000ff000000ff000000ff00
def w137:=0x33330000333300003333000033330000
def w138:=0x50f0f00050f0f00050f0f00050f0f0
def w139:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w140:=0xc0d0c0d0c0d0c0d0c0d0c0d0c0d0c0d0
def w141:=0xff330000ff330000ff330000ff330000
def w142:=0xccffccccccffccccccffccccccffcccc
def w143:=0x500050005000500050005000500050
def w144:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w145:=0xffaa3322ffaa3322ffaa3322ffaa3322
def w146:=0x8c8ccccc8c8ccccc8c8ccccc8c8ccccc
def w147:=0xcc0ccccccc0ccccccc0ccccccc0ccccc
def w148:=0xb0f0b0f0b0f0b0f0b0f0b0f0b0f0b0f0
def w149:=0xffbb0000ffbb0000ffbb0000ffbb0000
def w150:=0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaa
def w151:=0xff000f00ff000f00ff000f00ff000f00
def w152:=0xff003300ff003300ff003300ff003300
def w153:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w154:=0xffaaafaaffaaafaaffaaafaaffaaafaa
def w155:=0xffaabbaaffaabbaaffaabbaaffaabbaa
def w156:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w157:=0x3322ffaa3322ffaa3322ffaa3322ffaa
def w158:=0xff55ff00ff55ff00ff55ff00ff55ff00
def w159:=0xcc88cccccc88cccccc88cccccc88cccc
def w160:=0xf0f00000f0f00000f0f00000f0f0
def w161:=0xffff00ccffff00ccffff00ccffff00cc
def w162:=0xff300000ff300000ff300000ff300000
def w163:=0xff3f0000ff3f0000ff3f0000ff3f0000
def w164:=0xffff0000ffff0000ffff0000ffff00
def w165:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa
def w166:=0xaaff88ccaaff88ccaaff88ccaaff88cc
def w167:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w168:=0xffaacc88ffaacc88ffaacc88ffaacc88
def w169:=0xf0f00050f0f00050f0f00050f0f00050
def w170:=0xf0f03030f0f03030f0f03030f0f03030
def w171:=0xf000f000f000f000f000f000f000f0
def w172:=0xa0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0
def w173:=0xb0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0
def w174:=0xb0b0a0a0b0b0a0a0b0b0a0a0b0b0a0a0
def w175:=0x33ff000033ff000033ff000033ff0000
def w176:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w177:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w178:=0xf000c000f000c000f000c000f000c0
def w179:=0x30703070307030703070307030703070
def w180:=0xcc88ffaacc88ffaacc88ffaacc88ffaa
def w181:=0x3030f0f03030f0f03030f0f03030f0f0
def w182:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w183:=0xcf8acf8acf8acf8acf8acf8acf8acf8a
def w184:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc
def w185:=0xa0b0a0b0a0b0a0b0a0b0a0b0a0b0a0b0
def w186:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w187:=0xf0affaa0f0affaa0f0affaa0f0affaa
def w188:=0xf0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0
def w189:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w190:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w191:=0x440044004400440044004400440044
def w192:=0xcccccc00cccccc00cccccc00cccccc
def w193:=0x44004400440044004400440044004400
def w194:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w195:=0xcc000000cc000000cc000000cc000000
def w196:=0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w197:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w198:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w199:=0x50005000500050005000500050005000
def w200:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w201:=0xc000c000c000c000c000c000c000c000
def w202:=0xcccc00cccccc00cccccc00cccccc00cc
def w203:=0xf0000000f0000000f0000000f0000000
def w204:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w205:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w206:=0x3300ff003300ff003300ff003300ff00
def w207:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w208:=0x55554444555544445555444455554444
def w209:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w210:=0x55000000550000005500000055000000
def w211:=0xaf00af00af00af00af00af00af00af00
def w212:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w213:=0x55550000555500005555000055550000
def w214:=0xff00ffccff00ffccff00ffccff00ffcc
def w215:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w216:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w217:=0xffccff00ffccff00ffccff00ffccff00
def w218:=0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w219:=0xcccc8888cccc8888cccc8888cccc8888
def w220:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w221:=0xc000c000c000c000c000c000c000c0
def w222:=0xcc000000cc000000cc000000cc0000
def w223:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w224:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w225:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w226:=0xffffff00ffffff00ffffff00ffffff00
def w227:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w228:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w229:=0xff00aa00ff00aa00ff00aa00ff00aa
def w230:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w231:=0x550000005500000055000000550000
def w232:=0x50500000505000005050000050500000
def w233:=0xc0c00000c0c00000c0c00000c0c00000
def w234:=0x40404040404040404040404040404040
def w235:=0x44440000444400004444000044440000
def w236:=0x8888cccc8888cccc8888cccc8888cccc
def w237:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w238:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w239:=0xcccccc00cccccc00cccccc00cccccc00
def w240:=0x55555500555555005555550055555500
def w241:=0xf0000000f0000000f0000000f00000
def w242:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w243:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w244:=0xccff0000ccff0000ccff0000ccff0000
def w245:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w246:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w247:=0xfff00000fff00000fff00000fff0000
def w248:=0x30f030f030f030f030f030f030f030f0
def w249:=0xafaf0000afaf0000afaf0000afaf0000
def w250:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w251:=0xeeee0000eeee0000eeee0000eeee0000
def w252:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w253:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w254:=0xff00cc00ff00cc00ff00cc00ff00cc
def w255:=0xf030f030f030f030f030f030f030f030
def w256:=0x3f3f00003f3f00003f3f00003f3f0000
def w257:=0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def w258:=0xaaff0000aaff0000aaff0000aaff0000
def w259:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w260:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w261:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w262:=0xa888a888a888a888a888a888a888a888
def w263:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w264:=0xeeeceeeceeeceeeceeeceeeceeeceeec
def w265:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w266:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w267:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w268:=0xcceecceecceecceecceecceecceeccee
def w269:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w270:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w271:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w272:=0x88888888888888888888888888888888
def w273:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w274:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w275:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w276:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w277:=0x5f5f00005f5f00005f5f00005f5f0000
def w278:=0x5f0000005f0000005f0000005f000000
def w279:=0xa000ff00a000ff00a000ff00a000ff00
def w280:=0xa0ff0000a0ff0000a0ff0000a0ff0000
def w281:=0xeecccccceecccccceecccccceecccccc
def w282:=0xff0f0f00ff0f0f00ff0f0f00ff0f0f0
def w283:=0x8acf88cc8acf88cc8acf88cc8acf88cc
def w284:=0xaacc88ccaacc88ccaacc88ccaacc88cc
def w285:=0xaaccccccaaccccccaaccccccaacccccc
def w286:=0xececec00ececec00ececec00ececec
def w287:=0xfcccccc0fcccccc0fcccccc0fcccccc
def w288:=0x33cccccc33cccccc33cccccc33cccccc
def w289:=0x55444444554444445544444455444444
def w290:=0x55aaaaaa55aaaaaa55aaaaaa55aaaaaa
def w291:=0x33303030333030303330303033303030
def w292:=0x77770000777700007777000077770000
def w293:=0xff0c0c0cff0c0c0cff0c0c0cff0c0c0c
def w294:=0xf0fcfcfcf0fcfcfcf0fcfcfcf0fcfcfc
def w295:=0xaa000000aa000000aa000000aa000000
def w296:=0xffccccccffccccccffccccccffcccccc
def w297:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w298:=0xa0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0
def w299:=0x8a88cfcc8a88cfcc8a88cfcc8a88cfcc
def w300:=0xa8a8fcfca8a8fcfca8a8fcfca8a8fcfc
def w301:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w302:=0x33f0f0f033f0f0f033f0f0f033f0f0f0
def w303:=0xaa88ccccaa88ccccaa88ccccaa88cccc
def w304:=0xa8fca8fca8fca8fca8fca8fca8fca8fc
def w305:=0x77007700770077007700770077007700
def w306:=0xa00ff000a00ff000a00ff000a00ff00
def w307:=0x2200ff002200ff002200ff002200ff00
def w308:=0xbbff0000bbff0000bbff0000bbff0000
def w309:=0xfcccccccfcccccccfcccccccfccccccc
def w310:=0xeeeeee00eeeeee00eeeeee00eeeeee
def w311:=0xce00ce00ce00ce00ce00ce00ce00ce00
def w312:=0xee000000ee000000ee000000ee000000
def w313:=0xee00cc00ee00cc00ee00cc00ee00cc00
def w314:=0xf0f00000f0f00000f0f00000f0f0000
def w315:=0xec00ec00ec00ec00ec00ec00ec00ec00
def w316:=0x3000ff003000ff003000ff003000ff00
def w317:=0xf000ff00f000ff00f000ff00f000ff00
def w318:=0x54445444544454445444544454445444
def w319:=0x54544444545444445454444454544444
def w320:=0x66666666666666666666666666666666
def w321:=0x5f0f55005f0f55005f0f55005f0f5500
def w322:=0x77000000770000007700000077000000
def w323:=0xcf000000cf000000cf000000cf000000
def w324:=0xcf00cc00cf00cc00cf00cc00cf00cc00
def w325:=0xcf0fcc00cf0fcc00cf0fcc00cf0fcc00
def w326:=0xf0000000f0000000f0000000f000000
def w327:=0x300ff000300ff000300ff000300ff00
def w328:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w329:=0x4f444f444f444f444f444f444f444f44
def w330:=0x4f4f44444f4f44444f4f44444f4f4444
def w331:=0xff505050ff505050ff505050ff505050
def w332:=0xbb000000bb000000bb000000bb000000
def w333:=0x33000000330000003300000033000000
def w334:=0xaf000000af000000af000000af000000
def w335:=0xfccc0000fccc0000fccc0000fccc0000
def w336:=0xfcccf000fcccf000fcccf000fcccf000
def w337:=0xf0303030f0303030f0303030f0303030
def w338:=0xecec0000ecec0000ecec0000ecec0000
def w339:=0xddccccccddccccccddccccccddcccccc
def w340:=0xf5f50000f5f50000f5f50000f5f50000
def w341:=0xf5f0f0f0f5f0f0f0f5f0f0f0f5f0f0f0
def w342:=0xcece0000cece0000cece0000cece0000
def w343:=0xcfcccccccfcccccccfcccccccfcccccc
def w344:=0xeecc0000eecc0000eecc0000eecc0000
def w345:=0xfc000000fc000000fc000000fc000000
def w346:=0xfc00cc00fc00cc00fc00cc00fc00cc00
def w347:=0xaa888888aa888888aa888888aa888888
def w348:=0xbb00ff00bb00ff00bb00ff00bb00ff00
def w349:=0xcceeeeeecceeeeeecceeeeeecceeeeee
def w350:=0xf5000000f5000000f5000000f5000000
def w351:=0x44cccccc44cccccc44cccccc44cccccc
def w352:=0xcfcc0000cfcc0000cfcc0000cfcc0000
def w353:=0xcfcc0f00cfcc0f00cfcc0f00cfcc0f00
def w354:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w355:=0xff888888ff888888ff888888ff888888
def w356:=0xf3000000f3000000f3000000f3000000
def w357:=0xff444444ff444444ff444444ff444444
def w358:=0x5f550f005f550f005f550f005f550f00
def w359:=0xcece0a0acece0a0acece0a0acece0a0a
def w360:=0xff0a0a0aff0a0a0aff0a0a0aff0a0a0a
def w361:=0xffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0
def w362:=0x30ff000030ff000030ff000030ff0000
def w363:=0xaff00000aff00000aff00000aff0000
def w364:=0x22ff000022ff000022ff000022ff0000
def w365:=0xff303030ff303030ff303030ff303030
def w366:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w367:=0xdddd0000dddd0000dddd0000dddd0000
def w368:=0x3ff000003ff000003ff000003ff0000
def w369:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w370:=0xececa0a0ececa0a0ececa0a0ececa0a0
def w371:=0xfcf0cc00fcf0cc00fcf0cc00fcf0cc00
def w372:=0xccfcfcfcccfcfcfcccfcfcfcccfcfcfc
def w373:=0xce0ace0ace0ace0ace0ace0ace0ace0a
def w374:=0xeca0eca0eca0eca0eca0eca0eca0eca0
def w375:=0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def w376:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w377:=0x11001100110011001100110011001100
def w378:=0x11110000111100001111000011110000
def w379:=0xddccddccddccddccddccddccddccddcc
def w380:=0xddddccccddddccccddddccccddddcccc
def w381:=0x5500ff005500ff005500ff005500ff00
def w382:=0x4444cccc4444cccc4444cccc4444cccc
def w383:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w384:=0xf300f300f300f300f300f300f300f300
def w385:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w386:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w387:=0xf3f30000f3f30000f3f30000f3f30000
def w388:=0x55ff000055ff000055ff000055ff0000
def w389:=0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
def w390:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w391:=0xeeeecccceeeecccceeeecccceeeecccc
def w392:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w393:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w394:=0xa000a000a000a000a000a000a000a
def w395:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w396:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w397:=0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
def w398:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w399:=0x3000300030003000300030003000300
def w400:=0xa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aa
def w401:=0x2020202020202020202020202020202
def w402:=0xcccccccc00000000cccccccc
def w403:=0xe0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c0
def w404:=0xffffffff00000000ffffffff00000000
def w405:=0xff00ff0011001100ff00ff0011001100
def w406:=0xff00ff00cc00cc00ff00ff00cc00cc00
def w407:=0xe0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0
def w408:=0xaa00aa00ee00ee00aa00aa00ee00ee00
def w409:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w410:=0xaaaaaaaaeeaaeeaaaaaaaaaaeeaaeeaa
def w411:=0x22aa22aa22ee22ee22aa22aa22ee22ee
def w412:=0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
def w413:=0xff00ff0033003300ff00ff0033003300
def w414:=0xeecceecc00000000eecceecc
def w415:=0x55005500ddccddcc55005500ddccddcc
def w416:=0xffffffff33003300ffffffff33003300
def w417:=0x22ee22ee22ee22ee22ee22ee22ee22ee
def w418:=0x99009900990099009900990099009900
def w419:=0x99aa99aa99aa99aa99aa99aa99aa99aa
def w420:=0x66226622662266226622662266226622
def w421:=0x66aa66aa66aa66aa66aa66aa66aa66aa
def w422:=0xf0f0f0f0e000e000f0f0f0f0e000e000
def w423:=0xeeeeeeee00000000eeeeeeee
def w424:=0xff00ff0000000000ff00ff00
def w425:=0xffccffccddccddccffccffccddccddcc
def w426:=0xffffffffcc00cc00ffffffffcc00cc00
def w427:=0xffffffffccccccccffffffffcccccccc
def w428:=0xaaffaaff88cc88ccaaffaaff88cc88cc
def w429:=0xcc00cc00ee00ee00cc00cc00ee00ee00
def w430:=0xcc00cc00eeaaeeaacc00cc00eeaaeeaa
def w431:=0xee00ee0000000000ee00ee00
def w432:=0x33003300110011003300330011001100
def w433:=0xcccccccceeeeeeeecccccccceeeeeeee
def w434:=0xcc00cc0044004400cc00cc0044004400
def w435:=0xff00ff0055005500ff00ff0055005500
def w436:=0xffaaffaaeeaaeeaaffaaffaaeeaaeeaa
def w437:=0xaa00aa22aa22aa00aa00aa22aa22aa
def w438:=0xffccffcceecceeccffccffcceecceecc
def w439:=0x55005500110011005500550011001100
def w440:=0x33003300770077003300330077007700
def w441:=0xffffffffee00ee00ffffffffee00ee00
def w442:=0xcc00cc0000000000cc00cc00
def w443:=0xaa00aa00eecceeccaa00aa00eecceecc
def w444:=0xffffffff44004400ffffffff44004400
def w445:=0xffffffffe0e0e0e0ffffffffe0e0e0e0
def w446:=0xcc00cc44cc44cc00cc00cc44cc44cc
def w447:=0x22002200220022002200220022002200
def w448:=0xcccccccc44444444cccccccc44444444
def w449:=0x33003300bb00bb0033003300bb00bb00
def w450:=0x33003300bbaabbaa33003300bbaabbaa
def w451:=0xcc00cc88cc88cc00cc00cc88cc88cc
def w452:=0xaaaaaaaa22222222aaaaaaaa22222222
def w453:=0xcccccccc44004400cccccccc44004400
def w454:=0xaaaaaaaa22aa22aaaaaaaaaa22aa22aa
def w455:=0x55555555444444445555555544444444
def w456:=0xaa00aa0022002200aa00aa0022002200
def w457:=0x55ff55ff44cc44cc55ff55ff44cc44cc
def w458:=0x1f001f001f001f001f001f001f001f00
def w459:=0x88008800880088008800880088008800
def w460:=0xcc00cc00dd00dd00cc00cc00dd00dd00
def w461:=0x44ee44ee44ee44ee44ee44ee44ee44ee
def w462:=0xaa00aa00bb00bb00aa00aa00bb00bb00
def w463:=0xaaaaaaaa00000000aaaaaaaa
def w464:=0xffffffff44444444ffffffff44444444
def w465:=0xffffffff55005500ffffffff55005500
def w466:=0x330033000000000033003300
def w467:=0xcccccccc88888888cccccccc88888888
def w468:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w469:=0xff00ff00aa00aa00ff00ff00aa00aa00
def w470:=0x33333333222222223333333322222222
def s1_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,6,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (5,7))) (RN (RN (RL (2,0)) (RL (4,0))) (RL (2,6)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0 : List StP :=[([w0,w1],[1,4]),([w2,w3],[1,3])]
noncomputable def s1_D1 : BTree StP :=(BL s1_G1x0)
set_option maxHeartbeats 0 in theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := by decide +kernel
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0 : List StP :=[([w4,w0,w3],[0,2,3,1,5]),([w5,w0,w3],[0,4,6,1,3]),([w0,w6,w3],[4,6,2]),([w0,w3,w7],[2,3,4])]
noncomputable def s1_D2 : BTree StP :=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := by decide +kernel
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0 : List StP :=[([w8,w0,w3],[0,1,2,3,4,5,6])]
noncomputable def s1_D3 : BTree StP :=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := by decide +kernel
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (3,7)) (RL (3,2)))) (RN (RN (RL (6,7)) (RL (6,4))) (RN (RL (5,7)) (RL (5,4))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0 : List StP :=[([w8,w9],[1,2])]
noncomputable def s2_D1 : BTree StP :=(BL s2_G1x0)
set_option maxHeartbeats 0 in theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := by decide +kernel
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0 : List StP :=[([w10,w8,w0],[0,1,7]),([w11,w8,w3],[0,1,8]),([w8,w9],[1,2,3,5]),([w8,w9,w0],[1,2,4]),([w8,w9,w3],[1,2,3])]
noncomputable def s2_D2 : BTree StP :=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := by decide +kernel
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0 : List StP :=[([w8,w0,w3],[0,1,2,3,4,5,6])]
noncomputable def s2_D3 : BTree StP :=(BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := by decide +kernel
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,7,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RN (RL (4,6)) (RL (4,5)))) (RN (RN (RL (1,5)) (RL (4,0))) (RL (3,2)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0 : List StP :=[([w8,w12],[1,7]),([w13,w3],[1,7])]
noncomputable def s3_D1 : BTree StP :=(BL s3_G1x0)
set_option maxHeartbeats 0 in theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := by decide +kernel
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0 : List StP :=[([w11,w8,w3],[1,7,2]),([w14,w8,w3],[0,2,6,4,3]),([w8,w9,w3],[0,1,7,5,3]),([w8,w6,w3],[2,6,1])]
noncomputable def s3_D2 : BTree StP :=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := by decide +kernel
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0 : List StP :=[([w8,w0,w3],[0,1,2,3,4,5,6,7])]
noncomputable def s3_D3 : BTree StP :=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := by decide +kernel
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,4,s4_C.map (mkCut true s4_Z),(RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (2,0)) (RL (5,4)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0 : List StP :=[([w8,w0,w3],[1,2,3,4])]
noncomputable def s4_D2 : BTree StP :=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := by decide +kernel
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearchT s4_B s4_I2 63 (rfl)
def s5_T : Nat := 0x1af81af81af81af81af81af81af81af8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[2,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s5_B s1_B s1_L rfl,mkSlice (w:=0) s5_B s2_B s2_L rfl,mkSlice (w:=8) s5_B s3_B s3_L rfl,mkSlice (w:=2) s5_B s4_B s4_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (2,[(1,0,1)]))) (RL (1,[(0,1,2)]))) (RN (RL (2,[])) (RL (0,[(1,0,1)])))) (RN (RN (RL (1,[])) (RL (2,[(3,1,2)]))) (RN (RL (3,[])) (RL (0,[(1,0,2)])))))
def s5_t : Tabs := (9,29,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RN (RL (3,1)) (RL (3,0))) (RN (RL (9,1)) (RL (9,10)))) (RN (RN (RL (4,0)) (RL (4,1))) (RN (RL (9,8)) (RL (7,1))))) (RN (RN (RN (RL (3,2)) (RL (7,15))) (RN (RL (12,8)) (RL (11,13)))) (RN (RN (RL (5,13)) (RL (4,8))) (RL (3,15))))) (RN (RN (RN (RN (RL (12,14)) (RL (6,0))) (RN (RL (6,2)) (RL (7,14)))) (RN (RN (RL (11,15)) (RL (3,10))) (RL (5,1)))) (RN (RN (RN (RL (12,13)) (RL (4,14))) (RN (RL (5,0)) (RL (7,13)))) (RN (RN (RL (6,14)) (RL (4,2))) (RL (11,10)))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0 : List StP :=[([w4,w15,w0,w16],[1,2,8,9,21]),([w4,w17,w3,w16],[1,4,7,9,21]),([w4,w18,w3,w16],[1,4,8,3,22,5,21,11]),([w19,w0,w3,w16],[1,2,3,4,5,11]),([w8,w0,w20,w21],[1,2,3,4,15]),([w8,w0,w3,w22],[1,2,3,4,15,5,7]),([w8,w23,w20,w3],[1,2,3,4,15]),([w8,w18,w20,w3],[1,2,3,15,5,21,8,28])]
noncomputable def s5_D3 : BTree StP :=(BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := by decide +kernel
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
noncomputable def s5_G4x0 : List StP :=[([w4,w5,w0,w3,w16],[7,3,5,8,10,9,4,17,1,12,14,2,31]),([w4,w24,w0,w3,w16],[0,1,2,4,8,3,5,22,21,7,11,32]),([w25,w8,w0,w3,w16],[1,2,5,6,7,8,19,3]),([w26,w8,w0,w3,w16],[5,6,7,8,2,1,3,13,25,33]),([w8,w27,w0,w3,w16],[0,1,3,8,9,4,5,11,2,27,30,32]),([w8,w17,w3,w16],[0,1,2,3,5,27,7,13,9,8,36])]
noncomputable def s5_G4x1 : List StP :=[([w28,w29,w8,w3,w16],[7,8,1,2,5,3,21,14,9,4,33]),([w15,w8,w0,w3,w16],[0,1,2,3,8,9,5,6,4,32]),([w8,w0,w3,w30,w16],[1,2,3,4,7,5,23,9,11,31]),([w8,w0,w3,w21,w16],[0,1,2,3,4,7,5,9,6,30])]
noncomputable def s5_G4x2 : List StP :=[([w29,w8,w17,w3,w16],[0,7,9,1,2,3,5,21,8,6,31]),([w8,w0,w3,w1,w16],[0,3,4,7,2,14,1,5,20,9,29,30,32])]
noncomputable def s5_G4x3 : List StP :=[([w31,w8,w0,w3,w16],[1,2,5,8,9,14,3]),([w32,w8,w23,w3,w16],[0,3,4,1,2,13,15,5,7,6,31]),([w33,w8,w0,w3,w16],[1,2,3,5,8,9,21,7,6,4,31,33]),([w24,w8,w18,w3,w16],[5,6,1,2,3,22,8,19,25,31])]
noncomputable def s5_G4x4 : List StP :=[([w34,w8,w0,w3,w16],[1,2,3,4,15,23,9,13,6,31,33]),([w35,w24,w8,w3,w16],[5,6,1,2,3,22,7,8,13,33]),([w36,w8,w0,w3,w16],[1,2,5,6,8,19,3]),([w37,w8,w0,w3,w16],[1,2,5,7,14,8,3,15]),([w8,w18,w3,w16],[0,1,2,3,5,27,8,28,25,33,37,38])]
noncomputable def s5_G4x5 : List StP :=[([w32,w8,w38,w3,w16],[3,13,1,2,5,15,21,7,9,11,33]),([w39,w8,w0,w3,w16],[1,2,3,5,13,11,21,8]),([w8,w0,w40,w3,w16],[1,3,5,6,13,7,8,2,28,33]),([w8,w0,w41,w3,w16],[1,2,3,5,6,16,8]),([w8,w23,w3,w16],[0,1,2,3,4,5,6,7,8,35])]
noncomputable def s5_G4x6 : List StP :=[([w4,w29,w0,w3,w16],[0,1,7,9,2,21,12,4,30]),([w32,w8,w0,w20,w3],[0,1,3,4,2,9,15,23,13,30]),([w42,w8,w0,w20,w3],[3,4,1,9,5,8,15,24,23,20,2,31]),([w24,w8,w0,w20,w3],[0,1,2,9,3,5,8,21,13,6,26,30]),([w8,w0,w43,w3,w16],[1,2,3,7,8,14,5,12,9,4,31]),([w8,w0,w3,w44,w16],[1,2,3,4,5,11,7]),([w8,w0,w3,w45,w16],[1,2,3,4,5,6,7])]
noncomputable def s5_D4 : BTree StP :=(BN (BN (BL s5_G4x0) (BL s5_G4x1)) (BN (BN (BL s5_G4x2) (BN (BN (BL s5_G4x3) (BL s5_G4x4)) (BL s5_G4x5))) (BL s5_G4x6)))
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s5_C4x1 : K true s5_T s5_t 3 s5_D3 s5_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s5_C4x2 : K true s5_T s5_t 3 s5_D3 s5_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s5_C4x3 : K true s5_T s5_t 3 s5_D3 s5_G4x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s5_C4x4 : K true s5_T s5_t 3 s5_D3 s5_G4x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s5_C4x5 : K true s5_T s5_t 3 s5_D3 s5_G4x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s5_C4x6 : K true s5_T s5_t 3 s5_D3 s5_G4x6 = true := by decide +kernel
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LN (LN (LL s5_B s5_W s5_I3 s5_C4x0) (LL s5_B s5_W s5_I3 s5_C4x1)) (LN (LN (LL s5_B s5_W s5_I3 s5_C4x2) (LN (LN (LL s5_B s5_W s5_I3 s5_C4x3) (LL s5_B s5_W s5_I3 s5_C4x4)) (LL s5_B s5_W s5_I3 s5_C4x5))) (LL s5_B s5_W s5_I3 s5_C4x6)))
noncomputable def s5_G5x0 : List StP :=[([w4,w8,w0,w3,w16],[0,1,2,7,9,4,5,8,10,11,3,6,12,30,31,32,33]),([w11,w8,w0,w3,w16],[0,3,4,7,8,10,1,6,9,5,2,18,33,31,30,32]),([w29,w8,w0,w3,w16],[0,1,7,8,2,5,3,13,9,10,11,14,4,21,30,31,32,33]),([w8,w0,w3,w46,w16],[0,3,7,13,10,9,2,8,6,4,1,5,24,33,31,30,32])]
noncomputable def s5_G5x1 : List StP :=[([w32,w8,w0,w3,w16],[0,1,3,4,2,5,7,8,13,10,14,9,6,15,32,31,30,33]),([w5,w8,w0,w3,w16],[0,5,7,8,6,3,2,14,9,16,1,13,17,33,31,30,32]),([w42,w8,w0,w3,w16],[0,3,4,5,6,1,8,11,19,7,2,20,33,31,30,32]),([w24,w8,w0,w3,w16],[0,1,5,6,2,3,8,7,13,22,30,34,32,33,31]),([w8,w0,w20,w3,w16],[0,1,2,3,4,5,9,14,10,7,6,23,32,30,31,33])]
noncomputable def s5_D5 : BTree StP :=(BN (BL s5_G5x0) (BL s5_G5x1))
set_option maxHeartbeats 0 in theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s5_C5x1 : K true s5_T s5_t 4 s5_D4 s5_G5x1 = true := by decide +kernel
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LN (LL s5_B s5_W s5_I4 s5_C5x0) (LL s5_B s5_W s5_I4 s5_C5x1))
noncomputable def s5_G6x0 : List StP :=[([w8,w0,w3,w16],[0,1,2,3,4,5,6,7,8,9,30,31,32])]
noncomputable def s5_D6 : BTree StP :=(BL s5_G6x0)
set_option maxHeartbeats 0 in theorem s5_C6x0 : K true s5_T s5_t 5 s5_D5 s5_G6x0 = true := by decide +kernel
theorem s5_I6 : LevelNT true s5_T 6 s5_D6 := (LL s5_B s5_W s5_I5 s5_C6x0)
theorem s5_L : LowN true s5_R s5_T 7 := lowSearchT s5_B s5_I6 5 (rfl)
def s6_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,7,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (2,6)) (RL (4,0)))) (RN (RN (RL (1,5)) (RL (4,6))) (RL (2,0)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0 : List StP :=[([w6,w3],[1,5])]
noncomputable def s6_D1 : BTree StP :=(BL s6_G1x0)
set_option maxHeartbeats 0 in theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := by decide +kernel
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0 : List StP :=[([w5,w0,w3],[0,2,3]),([w14,w8,w3],[0,2,3]),([w8,w6,w3],[2,7,1]),([w0,w6,w3],[2,3,7,4]),([w6,w3],[1,5,2,7])]
noncomputable def s6_D2 : BTree StP :=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := by decide +kernel
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0 : List StP :=[([w8,w0,w3],[0,1,2,3,4,5,6])]
noncomputable def s6_D3 : BTree StP :=(BL s6_G3x0)
set_option maxHeartbeats 0 in theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := by decide +kernel
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x35e035e035e035e035e035e035e035e
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s6_B s6_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,mkSlice (w:=0) s7_B s1_B s1_L rfl,mkSlice (w:=0) s7_B s1_B s1_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (2,[(1,0,1)]))) (RN (RL (1,[(2,0,1)])) (RL (1,[(1,0,1)])))) (RN (RN (RL (2,[])) (RL (0,[(1,0,1)]))) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (3,[(1,0,1)]))) (RN (RL (2,[(2,0,2)])) (RL (2,[(1,0,2)])))) (RN (RN (RL (3,[])) (RL (3,[(1,0,2)]))) (RL (3,[(2,0,2)])))))
def s7_t : Tabs := (14,31,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (3,7)) (RL (8,13)))) (RN (RN (RL (4,12)) (RL (6,12))) (RN (RL (9,13)) (RL (8,14))))) (RN (RN (RN (RL (2,0)) (RL (6,14))) (RN (RL (6,5)) (RL (3,0)))) (RN (RN (RL (8,12)) (RL (4,14))) (RN (RL (8,0)) (RL (9,10)))))) (RN (RN (RN (RN (RL (1,5)) (RL (3,10))) (RN (RL (3,11)) (RL (2,7)))) (RN (RN (RL (6,7)) (RL (6,10))) (RN (RL (9,12)) (RL (9,5))))) (RN (RN (RN (RL (2,10)) (RL (8,10))) (RN (RL (4,5)) (RL (4,13)))) (RN (RN (RL (9,11)) (RL (1,11))) (RL (3,5)))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0 : List StP :=[([w47,w0,w3,w48],[1,6,24,9,7,3,18]),([w49,w8,w46,w16],[4,16,17,8,10,1,26,5]),([w50,w8,w46,w16],[3,8,26,16,10,5,1]),([w50,w0,w48,w51],[3,20,18,17,1]),([w50,w46,w16,w48],[3,20,16,1,18,5,42]),([w8,w46,w48,w51],[3,30,16,1,4,18,42]),([w0,w46,w48,w51],[1,6,9,2,3,16,44]),([w46,w48,w51],[1,12,3,20,16,42,44])]
noncomputable def s7_G3x1 : List StP :=[([w52,w0,w3,w48],[2,18,5,6,9,17,24,3]),([w53,w0,w3,w48],[2,3,4,12,18,16,17,44]),([w47,w8,w46,w51],[1,12,16,15,3]),([w47,w3,w46,w48],[1,12,16,3,18,7,44]),([w54,w3,w16],[1,2,7,24,5,12,20]),([w55,w8,w46,w16],[1,2,20,4,16,18,5,42]),([w8,w56,w3,w16],[2,7,24,15,1,31]),([w57,w0,w3,w16],[1,2,4,5,6,26])]
noncomputable def s7_D3 : BTree StP :=(BN (BL s7_G3x0) (BL s7_G3x1))
set_option maxHeartbeats 0 in theorem s7_C3x0 : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C3x1 : K true s7_T s7_t 2 s7_D2 s7_G3x1 = true := by decide +kernel
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LN (LL s7_B s7_W s7_I2 s7_C3x0) (LL s7_B s7_W s7_I2 s7_C3x1))
noncomputable def s7_G4x0 : List StP :=[([w50,w8,w0,w3,w16],[0,3,10,5,12,8,17,1,2,26,35]),([w8,w0,w3,w48,w51],[0,3,8,7,10,5,13,1,2,18,22,32]),([w0,w3,w48,w51],[0,1,6,3,20,7,18,2,45,44,32,35])]
noncomputable def s7_G4x1 : List StP :=[([w58,w0,w3,w46,w16],[1,4,6,5,15,2,3,16,9,18,36]),([w58,w3,w46,w16],[1,4,12,3,16,5,15,20,2,18,42,43,36]),([w8,w3,w46,w16,w59],[0,1,6,4,9,20,2,3,16,18,5,22,35])]
noncomputable def s7_G4x2 : List StP :=[([w60,w8,w0,w3,w16],[1,4,9,7,5,12,6,18,20]),([w8,w6,w3,w46,w16],[0,4,16,8,5,11,1,2,3,18,15,31,40]),([w8,w3,w46,w61,w16],[0,4,12,15,16,1,2,3,18,5,31,8,40]),([w8,w3,w46,w16,w48],[0,3,16,8,10,1,2,4,18,42,34]),([w0,w3,w46,w16,w48],[0,1,18,6,9,2,3,4,16,44,35]),([w3,w46,w16,w48],[0,1,18,12,3,16,20,2,4,43,45,42,44])]
noncomputable def s7_G4x3 : List StP :=[([w47,w8,w0,w3,w16],[0,1,9,7,20,6,15,3,4,24,34]),([w62,w8,w3,w46,w16],[4,16,10,1,15,2,3,27,12,5,8,42])]
noncomputable def s7_G4x4 : List StP :=[([w49,w8,w0,w3,w16],[0,4,12,5,8,17,1,2,3,18,6,25,33]),([w50,w0,w3,w16,w48],[0,3,20,18,17,1,2,26,12,5,32,35]),([w8,w0,w3,w16,w63],[1,6,4,5,16,29,2,3,18,15]),([w8,w0,w46,w16,w51],[0,1,6,5,9,22,7,3,4,16,30,33]),([w8,w46,w16,w51],[0,1,3,8,12,5,16,4,43,42,33,34])]
noncomputable def s7_G4x5 : List StP :=[([w47,w8,w3,w46,w16],[0,1,12,16,15,24,3,4,20,7,33,34]),([w10,w8,w3,w16,w48],[2,3,8,17,10,1,4,16,18,7,38])]
noncomputable def s7_G4x6 : List StP :=[([w52,w8,w0,w3,w16],[0,2,6,20,7,5,1,3,4,16,8,23,32]),([w10,w3,w16,w48],[1,18,2,3,20,17,7,12,4,16,44,45,38])]
noncomputable def s7_G4x7 : List StP :=[([w64,w8,w0,w3,w16],[2,4,12,5,9,6,18,8,14]),([w65,w8,w0,w3,w16],[2,4,6,9,3,7,1,18,5,23,20,27,44]),([w62,w8,w0,w3,w16],[2,4,8,10,1,5,3,27,16,17,12,25,42]),([w66,w8,w0,w3,w16],[2,4,20,7,10,8,16,6,21]),([w8,w0,w3,w16,w67],[3,8,2,7,18,28,1,4,16,17]),([w8,w3,w46,w16,w63],[0,1,12,4,5,3,18,15,20,7,43]),([w0,w3,w16,w48,w68],[0,2,17,20,18,1,3,4,16,11,6,7,41])]
noncomputable def s7_G4x8 : List StP :=[([w53,w8,w0,w3,w16],[0,2,3,12,7,8,1,4,16,10,36]),([w69,w8,w0,w3,w16],[2,3,10,5,7,20,8,16,12])]
noncomputable def s7_G4x9 : List StP :=[([w58,w10,w3,w16],[0,1,4,5,2,3,7,12,20,16,18,36,38,37,39]),([w55,w8,w0,w3,w16],[0,1,4,5,20,6,2,3,9,18,38]),([w65,w0,w3,w16,w48],[2,18,9,3,17,1,4,27,6,20,7,44]),([w8,w0,w3,w61,w16],[4,2,12,15,9,6,1,3,18,17,5,14]),([w8,w0,w3,w16,w68],[2,4,17,20,10,8,1,3,16,5,22,21]),([w0,w6,w3,w16,w48],[0,2,18,6,17,31,1,3,4,16,11,7,41]),([w0,w3,w7,w16,w48],[0,3,8,2,10,12,1,4,16,18,17,30,34]),([w0,w3,w16,w48,w67],[0,3,20,2,7,1,16,17,12,5,45])]
noncomputable def s7_D4 : BTree StP :=(BN (BN (BN (BL s7_G4x0) (BN (BN (BL s7_G4x1) (BL s7_G4x2)) (BL s7_G4x3))) (BL s7_G4x4)) (BN (BN (BL s7_G4x5) (BN (BL s7_G4x6) (BL s7_G4x7))) (BN (BL s7_G4x8) (BL s7_G4x9))))
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x1 : K true s7_T s7_t 3 s7_D3 s7_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x2 : K true s7_T s7_t 3 s7_D3 s7_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x3 : K true s7_T s7_t 3 s7_D3 s7_G4x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x4 : K true s7_T s7_t 3 s7_D3 s7_G4x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x5 : K true s7_T s7_t 3 s7_D3 s7_G4x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x6 : K true s7_T s7_t 3 s7_D3 s7_G4x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x7 : K true s7_T s7_t 3 s7_D3 s7_G4x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x8 : K true s7_T s7_t 3 s7_D3 s7_G4x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C4x9 : K true s7_T s7_t 3 s7_D3 s7_G4x9 = true := by decide +kernel
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LN (LN (LN (LL s7_B s7_W s7_I3 s7_C4x0) (LN (LN (LL s7_B s7_W s7_I3 s7_C4x1) (LL s7_B s7_W s7_I3 s7_C4x2)) (LL s7_B s7_W s7_I3 s7_C4x3))) (LL s7_B s7_W s7_I3 s7_C4x4)) (LN (LN (LL s7_B s7_W s7_I3 s7_C4x5) (LN (LL s7_B s7_W s7_I3 s7_C4x6) (LL s7_B s7_W s7_I3 s7_C4x7))) (LN (LL s7_B s7_W s7_I3 s7_C4x8) (LL s7_B s7_W s7_I3 s7_C4x9))))
noncomputable def s7_G5x0 : List StP :=[([w8,w0,w3,w46,w16],[0,1,4,6,5,9,15,10,2,3,16,33,42,34,43]),([w8,w0,w3,w16,w51],[0,1,3,6,8,5,7,19,13,2,4,22,34,35,32,33]),([w8,w3,w46,w16],[0,1,4,12,3,16,8,10,5,15,2,34,42,43,33])]
noncomputable def s7_G5x1 : List StP :=[([w58,w0,w3,w16],[0,2,3,7,1,4,5,6,9,8,10,32,35,36,37]),([w10,w8,w3,w16],[0,1,4,5,2,3,7,8,10,6,9,33,34,38,39]),([w8,w0,w6,w3,w16],[0,2,4,5,7,6,8,9,10,1,3,11,32,33,40,41]),([w8,w0,w3,w7,w16],[0,3,4,5,8,2,6,9,10,12,13,1,7,14,34,32,33,35]),([w8,w0,w3,w16,w48],[0,2,3,8,7,10,17,9,1,4,18,32,44,35,45]),([w8,w0,w3,w16,w59],[0,1,2,6,7,4,8,9,10,19,20,3,5,21,35,33,32,34]),([w0,w3,w16,w48],[0,2,3,20,1,18,6,9,7,17,4,35,44,45,32])]
noncomputable def s7_D5 : BTree StP :=(BN (BL s7_G5x0) (BL s7_G5x1))
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s7_C5x1 : K true s7_T s7_t 4 s7_D4 s7_G5x1 = true := by decide +kernel
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LN (LL s7_B s7_W s7_I4 s7_C5x0) (LL s7_B s7_W s7_I4 s7_C5x1))
noncomputable def s7_G6x0 : List StP :=[([w8,w0,w3,w16],[0,1,2,3,4,5,6,7,8,9,10,32,33,34,35])]
noncomputable def s7_D6 : BTree StP :=(BL s7_G6x0)
set_option maxHeartbeats 0 in theorem s7_C6x0 : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := by decide +kernel
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LL s7_B s7_W s7_I5 s7_C6x0)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearchT s7_B s7_I6 5 (rfl)
def s8_T : Nat := 0x6060606060606060606060606060606
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,6,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (2,0))) (RL (1,5))) (RN (RN (RL (1,3)) (RL (2,3))) (RL (2,6)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0 : List StP :=[([w4,w10],[1,6]),([w7,w46],[1,6])]
noncomputable def s8_D1 : BTree StP :=(BL s8_G1x0)
set_option maxHeartbeats 0 in theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := by decide +kernel
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0 : List StP :=[([w4,w0,w3],[0,2,5,3,4]),([w10,w8,w3],[0,1,6,3,4]),([w8,w3,w46],[0,1,6,3,4]),([w0,w3,w7],[0,2,5,3,4])]
noncomputable def s8_D2 : BTree StP :=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := by decide +kernel
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0 : List StP :=[([w8,w0,w3],[0,1,2,3,4,5,6])]
noncomputable def s8_D3 : BTree StP :=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := by decide +kernel
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0x6760676067606760676067606760676
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[2,0,1]),(0x55555555555555555555555555555555,3,[1,2,3]),(0x33333333333333333333333333333333,3,[0,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s9_B s8_B s8_L rfl,mkSlice (w:=0) s9_B s1_B s1_L rfl,mkSlice (w:=0) s9_B s4_B s4_L rfl,mkSlice (w:=0) s9_B s4_B s4_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(2,0,1),(1,2,3)]))) (RL (1,[(2,0,2)]))) (RN (RL (3,[])) (RL (1,[(1,0,1)])))) (RN (RN (RN (RL (2,[])) (RL (1,[(2,0,2),(1,1,3)]))) (RL (1,[(2,0,1)]))) (RN (RL (1,[])) (RL (1,[(1,0,2)])))))
def s9_t : Tabs := (10,16,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (6,7)) (RL (1,7)))) (RN (RN (RL (4,0)) (RL (9,8))) (RN (RL (10,8)) (RL (6,3))))) (RN (RN (RN (RL (1,3)) (RL (6,14))) (RN (RL (10,14)) (RL (2,7)))) (RN (RN (RL (4,12)) (RL (9,13))) (RN (RL (5,13)) (RL (5,3)))))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0 : List StP :=[([w8,w70,w3,w16],[1,2,4,5,9,8,12,25]),([w71,w0,w3,w16],[1,2,4,5,9,10,12,26])]
noncomputable def s9_D3 : BTree StP :=(BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := by decide +kernel
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
noncomputable def s9_G4x0 : List StP :=[([w11,w8,w0,w3,w16],[0,1,4,5,10,6,2,3,9,8,13,18,21]),([w72,w8,w0,w3,w16],[0,2,4,8,12,7,1,3,9,5,14,19,22]),([w8,w0,w6,w3,w16],[3,4,12,8,2,1,9,5,10,7,18]),([w8,w0,w3,w7,w16],[2,4,7,12,8,1,3,9,5,15,23,17]),([w8,w0,w3,w46,w16],[1,4,5,9,6,2,3,8,10,16,24,17])]
noncomputable def s9_D4 : BTree StP :=(BL s9_G4x0)
set_option maxHeartbeats 0 in theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := by decide +kernel
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
noncomputable def s9_G5x0 : List StP :=[([w8,w0,w3,w16],[0,1,2,3,4,5,6,7,8,9,10,11,12,17,18,19,20])]
noncomputable def s9_D5 : BTree StP :=(BL s9_G5x0)
set_option maxHeartbeats 0 in theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := by decide +kernel
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 5 (rfl)
def s10_T : Nat := 0x35a035a035a035a035a035a035a035a
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,1,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s3_B s3_L rfl,mkSlice (w:=2) s10_B s8_B s8_L rfl,mkSlice (w:=0) s10_B s6_B s6_L rfl,mkSlice (w:=0) s10_B s4_B s4_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (1,[(1,1,2)]))) (RN (RL (2,[])) (RL (1,[(1,0,2)])))) (RN (RN (RL (0,[])) (RL (2,[(1,0,1)]))) (RN (RL (3,[])) (RL (1,[(1,0,2),(1,1,2)])))))
def s10_t : Tabs := (8,13,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (1,0)) (RL (9,11))) (RN (RL (8,10)) (RL (8,0)))) (RN (RN (RL (3,11)) (RL (4,14))) (RL (6,7)))) (RN (RN (RN (RL (1,5)) (RL (1,13))) (RL (6,2))) (RN (RN (RL (4,12)) (RL (6,10))) (RL (8,12))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0 : List StP :=[([w32,w0,w3,w48],[5,1,7,2,3,6,8,13,19]),([w73,w0,w3,w16],[1,2,3,4,6,7]),([w0,w3,w48,w51],[1,7,5,2,3,8,19,21])]
noncomputable def s10_D3 : BTree StP :=(BL s10_G3x0)
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := by decide +kernel
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
noncomputable def s10_G4x0 : List StP :=[([w32,w8,w0,w3,w16],[0,1,5,2,4,6,3,7,8,10,11,14,15,16]),([w8,w0,w3,w16,w51],[0,1,5,7,4,8,2,3,11,12,18,16]),([w0,w3,w16,w48],[0,2,5,6,3,1,7,8,4,19,20,15])]
noncomputable def s10_D4 : BTree StP :=(BL s10_G4x0)
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := by decide +kernel
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
noncomputable def s10_G5x0 : List StP :=[([w8,w0,w3,w16],[0,1,2,3,4,5,6,7,8,9,14,15,16,17])]
noncomputable def s10_D5 : BTree StP :=(BL s10_G5x0)
set_option maxHeartbeats 0 in theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := by decide +kernel
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 5 (rfl)
def s11_T : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,6,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (3,1)) (RL (5,1))) (RL (3,2))) (RN (RN (RL (6,4)) (RL (6,2))) (RL (5,4)))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0 : List StP :=[([w8,w0,w3],[1,2,3,4,5,6])]
noncomputable def s11_D3 : BTree StP :=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := by decide +kernel
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 63 (rfl)
def s12_T : Nat := 0x35a7f6a035a7f6a035a7f6a035a7f6a
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,4,20)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x55555555555555555555555555555555,7,[2,1,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[1,3,0,4]),(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,4]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0x11111111111111111111111111111111,4,[3,2,4]),(0x50505050505050505050505050505050,4,[1,3,4]),(0x30303030303030303030303030303030,4,[0,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4]),(0x330033003300330033003300330033,4,[0,2,4]),(0xf000f000f000f000f000f000f000f0,4,[1,4,0]),(0x55550000555500005555000055550000,4,[2,1,3]),(0xcccc0000cccc0000cccc0000cccc0000,4,[0,2,3]),(0x33330000333300003333000033330000,4,[0,3,2]),(0xcccc0000cccc0000cccc0000cccc,4,[3,0,2]),(0xf0f00000f0f00000f0f00000f0f0,4,[3,0,1]),(0xff000000ff000000ff000000ff,4,[0,1,2]),(0x44444444444444444444444444444444,3,[2,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,3,[0,3,4]),(0xf0f00000f0f00000f0f00000f0f0000,3,[0,3,1])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s5_B s5_L rfl,mkSlice (w:=4) s12_B s7_B s7_L rfl,mkSlice (w:=2) s12_B s9_B s9_L rfl,mkSlice (w:=16) s12_B s10_B s10_L rfl,mkSlice (w:=0) s12_B s2_B s2_L rfl,mkSlice (w:=4) s12_B s1_B s1_L rfl,mkSlice (w:=4) s12_B s6_B s6_L rfl,mkSliceN (w:=9) s12_B s11_B s11_L rfl,mkSlice (w:=0) s12_B s2_B s2_L rfl,mkSlice (w:=4) s12_B s6_B s6_L rfl,mkSlice (w:=16) s12_B s3_B s3_L rfl,mkSlice (w:=18) s12_B s8_B s8_L rfl,mkSlice (w:=16) s12_B s6_B s6_L rfl,mkSlice (w:=2) s12_B s1_B s1_L rfl,mkSlice (w:=4) s12_B s1_B s1_L rfl,mkSlice (w:=0) s12_B s2_B s2_L rfl,mkSlice (w:=2) s12_B s4_B s4_L rfl,mkSlice (w:=2) s12_B s4_B s4_L rfl,mkSlice (w:=16) s12_B s4_B s4_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,0,3),(1,1,2)]))) (RL (1,[(1,0,3)]))) (RN (RN (RL (0,[(3,2,3)])) (RL (1,[(1,0,3),(1,2,4)]))) (RL (2,[(2,1,2)])))) (RN (RN (RN (RL (11,[])) (RL (5,[(2,0,2)]))) (RL (12,[(1,0,1)]))) (RN (RL (1,[(1,0,2)])) (RL (6,[(1,0,1)]))))) (RN (RN (RN (RN (RL (1,[(2,0,3)])) (RL (1,[(1,0,3),(1,1,2)]))) (RL (1,[(2,0,3),(1,1,2)]))) (RN (RN (RL (0,[(3,1,3)])) (RL (10,[(1,0,1)]))) (RL (1,[(1,1,2),(3,1,3)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(0,0,2),(0,3,4)]))) (RL (17,[]))) (RN (RL (1,[(1,1,2)])) (RL (4,[(0,1,2)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (14,[(1,0,1)]))) (RL (18,[]))) (RN (RN (RL (0,[(2,0,1)])) (RL (2,[(1,0,1)]))) (RL (0,[(0,0,1),(3,2,3)])))) (RN (RN (RN (RL (9,[])) (RL (8,[(0,1,2)]))) (RL (2,[(3,0,1)]))) (RN (RL (0,[(0,0,3)])) (RL (1,[(1,0,3),(2,1,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,3),(1,1,4)]))) (RL (12,[(3,0,1)]))) (RN (RL (1,[(2,1,2)])) (RL (1,[(1,1,2),(3,0,4)])))) (RN (RN (RN (RL (13,[])) (RL (5,[(1,0,2)]))) (RL (1,[(2,0,1),(1,1,2)]))) (RN (RL (1,[(1,0,1)])) (RL (1,[(0,0,1),(1,0,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(3,2,3),(2,0,4)]))) (RL (1,[(1,1,3)]))) (RN (RN (RL (15,[])) (RL (1,[(1,0,3),(1,1,4)]))) (RL (13,[(2,0,1)])))) (RN (RN (RN (RL (12,[])) (RL (9,[(1,0,1)]))) (RL (2,[(1,0,2)]))) (RN (RL (0,[(0,0,2)])) (RL (3,[(1,0,3)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(3,2,3),(1,1,4)]))) (RL (8,[(2,1,2)]))) (RN (RN (RL (5,[])) (RL (2,[(3,1,2),(1,0,4)]))) (RL (11,[(1,0,2)])))) (RN (RN (RN (RL (0,[(2,0,2)])) (RL (16,[]))) (RL (0,[(0,0,3),(2,1,2)]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(3,1,3),(2,0,4)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (1,[(1,1,2),(0,3,4)]))) (RL (0,[(2,0,2),(2,1,3)]))) (RN (RN (RL (0,[(3,1,2)])) (RL (13,[(1,0,2)]))) (RL (13,[(1,0,1)])))) (RN (RN (RN (RL (7,[])) (RL (2,[(1,1,2)]))) (RL (1,[(1,1,2),(3,3,4)]))) (RN (RL (0,[(0,2,3)])) (RL (15,[(0,1,2)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (1,[(1,1,2),(1,2,3)]))) (RL (2,[(3,0,2)]))) (RN (RL (1,[(3,2,3)])) (RL (1,[(3,0,3),(1,1,2)])))) (RN (RN (RN (RL (14,[])) (RL (10,[(0,1,2)]))) (RL (0,[(2,0,2),(3,1,3)]))) (RN (RL (1,[(1,2,3)])) (RL (1,[(1,1,2),(0,0,4)]))))))))
def s12_t : Tabs := (86,78,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (13,7))) (RL (6,4))) (RN (RL (22,30)) (RL (6,18)))) (RN (RN (RN (RL (14,15)) (RL (10,15))) (RL (17,21))) (RN (RL (3,27)) (RL (6,30))))) (RN (RN (RN (RN (RL (24,26)) (RL (14,26))) (RL (19,18))) (RN (RL (20,28)) (RL (6,7)))) (RN (RN (RN (RL (12,28)) (RL (14,21))) (RL (1,2))) (RN (RL (13,29)) (RL (24,16)))))) (RN (RN (RN (RN (RN (RL (24,28)) (RL (11,7))) (RL (3,0))) (RN (RL (11,27)) (RL (14,7)))) (RN (RN (RN (RL (12,4)) (RL (25,28))) (RL (8,2))) (RN (RL (5,15)) (RL (10,0))))) (RN (RN (RN (RN (RL (10,26)) (RL (14,4))) (RL (6,15))) (RN (RL (13,15)) (RL (8,26)))) (RN (RN (RL (25,27)) (RL (8,4))) (RN (RL (22,18)) (RL (5,4))))))) (RN (RN (RN (RN (RN (RN (RL (3,7)) (RL (22,28))) (RL (14,30))) (RN (RL (19,23)) (RL (8,16)))) (RN (RN (RN (RL (19,27)) (RL (1,4))) (RL (19,21))) (RN (RL (22,23)) (RL (19,26))))) (RN (RN (RN (RN (RL (5,21)) (RL (10,18))) (RL (5,0))) (RN (RL (11,15)) (RL (3,2)))) (RN (RN (RN (RL (10,2)) (RL (22,26))) (RL (20,16))) (RN (RL (20,21)) (RL (20,29)))))) (RN (RN (RN (RN (RN (RL (5,7)) (RL (13,21))) (RL (25,29))) (RN (RL (1,21)) (RL (1,16)))) (RN (RN (RN (RL (17,16)) (RL (14,23))) (RL (14,28))) (RN (RL (3,15)) (RL (17,27))))) (RN (RN (RN (RN (RL (8,0)) (RL (24,18))) (RL (6,23))) (RN (RL (20,4)) (RL (5,29)))) (RN (RN (RL (5,23)) (RL (6,2))) (RN (RL (1,7)) (RL (12,0)))))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0 : List StP :=[([w74,w75,w0,w76],[25,21,5,1,35,48,33,3])]
noncomputable def s12_D3 : BTree StP :=(BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := by decide +kernel
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0 : List StP :=[([w74,w75,w0,w16,w77],[0,7,58,21,5,34,1,35,48,33,44,3]),([w74,w72,w0,w16,w77],[1,48,33,5,7,24,73,9,74]),([w74,w8,w0,w78,w76],[0,25,21,53,5,48,8,20,33,59,30,138]),([w75,w79,w78,w48,w77],[7,1,60,21,34,32,48,59,73,51,9,44]),([w72,w79,w78,w48,w77],[32,7,9,1,60,21,34,48,59,73,51,44]),([w8,w80,w78,w16,w81],[1,2,3,8,10,7,9,55,19,44]),([w8,w82,w78,w16,w77],[1,32,8,7,9,21,22,52,55,69,93])]
noncomputable def s12_G4x1 : List StP :=[([w75,w0,w78,w76,w48],[0,5,1,25,34,20,51,35,2,48,57,77,44,138]),([w72,w0,w78,w76,w48],[20,51,5,1,25,34,24,35,2,57,64,77,44]),([w83,w8,w0,w78,w76],[20,25,21,5,3,15,2,53]),([w8,w0,w78,w76,w84],[1,20,5,3,39,57,2,25,8,59,19,44]),([w8,w0,w78,w76,w85],[5,20,25,21,53,1,2,48,8,59,30,61,3])]
noncomputable def s12_D4 : BTree StP :=(BN (BL s12_G4x0) (BL s12_G4x1))
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C4x1 : K true s12_T s12_t 3 s12_D3 s12_G4x1 = true := by decide +kernel
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LL s12_B s12_W s12_I3 s12_C4x0) (LL s12_B s12_W s12_I3 s12_C4x1))
noncomputable def s12_G5x0 : List StP :=[([w86,w8,w0,w78,w48,w77],[7,5,2,46,51,10,21,1,8,67,19,44,34,17,15,138,86]),([w72,w0,w78,w16,w48,w77],[0,2,7,9,5,1,58,36,37,48,8,51,44,34,153]),([w8,w87,w0,w78,w16,w77],[2,7,10,46,21,5,19,34,15,1,44,153,87]),([w8,w0,w78,w16,w88,w77],[1,2,3,7,9,5,47,17,52,8,44,87,88,93]),([w8,w0,w3,w16,w89,w77],[1,2,3,4,5,6,7,9,8,21]),([w87,w0,w78,w16,w77],[1,2,7,58,5,9,36,21,34,48,12,44,153,138,164])]
noncomputable def s12_G5x1 : List StP :=[([w75,w0,w78,w16,w48,w77],[0,7,5,1,58,2,9,36,37,48,8,51,44,34,153]),([w8,w79,w78,w90,w16,w77],[7,8,5,21,53,34,15,32,1,48,59,22,19,9,44,75]),([w8,w79,w78,w48,w77],[0,32,7,46,60,9,8,21,22,19,5,34,1,59,44,138,158,156,147]),([w8,w0,w78,w76,w91],[0,1,5,53,57,67,3,8,19,14,21,15,20,25,153,162,113]),([w8,w0,w78,w16,w84,w77],[0,1,2,3,7,9,5,21,52,8,44,17,87,88,93]),([w8,w0,w78,w16,w85,w77],[0,7,5,2,3,53,10,30,21,1,48,8,44,87,91])]
noncomputable def s12_G5x2 : List StP :=[([w92,w8,w0,w3,w16,w77],[6,7,48,36,33,15,53,8,10,12]),([w8,w3,w93,w76,w48],[2,4,5,25,48,51,44,8,33,14,11,1,57,130,152,163])]
noncomputable def s12_G5x3 : List StP :=[([w8,w94,w0,w78,w16,w77],[2,3,8,10,7,5,19,15,1,44]),([w8,w95,w0,w78,w16,w77],[2,3,8,10,7,5,19,15,1,44]),([w8,w80,w78,w16,w48,w77],[0,2,7,46,10,9,5,1,8,67,19,51,44,15,119,87,153]),([w8,w0,w78,w3,w76,w48],[0,5,25,6,51,8,34,11,24,1,20,57,59,44,15,145,86]),([w8,w0,w78,w96,w16,w77],[2,8,7,10,46,5,19,15,1,67,44]),([w8,w0,w78,w97,w16,w77],[2,8,7,10,46,5,19,15,1,67,44])]
noncomputable def s12_G5x4 : List StP :=[([w98,w8,w0,w78,w16,w77],[2,3,53,7,5,9,8,30,59,44,10,61,87,152]),([w75,w8,w79,w78,w16,w77],[0,7,8,5,21,1,34,32,52,48,53,59,73,22,44,15,88]),([w72,w8,w79,w78,w16,w77],[0,32,7,1,8,5,21,33,34,74,52,59,22,44,15,157]),([w72,w0,w3,w76,w48,w99],[0,1,2,51,5,54,25,6,11,34,4,56,48,57,44,41,24,77]),([w83,w8,w0,w78,w16,w77],[0,2,3,7,10,21,5,19,15,53,44]),([w8,w0,w78,w16,w81,w48],[0,2,5,3,7,9,10,48,1,8,19,51,44,15,86,93,138])]
noncomputable def s12_G5x5 : List StP :=[([w75,w8,w0,w78,w76,w16],[0,5,8,7,1,20,34,22,45,25,48,53,59,73,19,44,138,88]),([w72,w8,w0,w78,w76,w16],[0,20,5,1,8,7,34,24,22,11,45,74,25,59,19,44,87,88]),([w100,w8,w0,w78,w91,w77],[7,5,1,26,67,3,19,10,15,2,8,51,44,138]),([w8,w101,w78,w16,w91,w77],[1,7,9,5,22,21,3,52,8,67,44,41,17,153,87])]
noncomputable def s12_G5x6 : List StP :=[([w102,w0,w103,w3,w48,w77],[4,6,7,1,26,5,48,2,8,51,58,90]),([w8,w79,w78,w3,w48,w77],[0,7,4,9,60,8,21,34,1,32,33,59,19,51,44,145,139]),([w8,w0,w78,w3,w76,w91],[1,5,53,57,19,8,11,25,6,59,67,65,44,152]),([w8,w0,w78,w104,w16,w77],[1,7,9,10,21,5,19,34,15,2,44,3,138,153]),([w8,w0,w3,w104,w16,w77],[1,7,9,10,21,5,3,19,13,15,2,152,86]),([w87,w0,w78,w3,w16,w77],[1,7,9,58,21,34,5,2,4,44,152])]
noncomputable def s12_G5x7 : List StP :=[([w105,w106,w8,w0,w3,w77],[48,41,33,53,8,26,15,10,25,6,57,17,84]),([w8,w107,w0,w3,w16,w77],[1,2,3,8,10,26,7,5,19,15,13]),([w8,w0,w3,w108,w48,w77],[2,27,7,10,31,5,8,17,19,1,4,6,67,51,9]),([w8,w0,w3,w109,w16,w77],[1,2,33,15,8,7,9,19,10,46,47])]
noncomputable def s12_G5x8 : List StP :=[([w74,w8,w0,w3,w16,w77],[0,48,33,15,53,7,10,24,21,1,2,19,84,86]),([w72,w79,w3,w48,w77,w99],[0,1,21,2,9,7,60,4,34,27,6,48,33,14,73,51,44]),([w8,w110,w0,w3,w48,w77],[25,41,10,5,31,13,8,17,51,1,2,4,6,15,82]),([w8,w0,w78,w16,w111,w91],[1,5,9,7,22,21,3,2,8,67,19,44,17,153,93]),([w8,w0,w78,w48,w91,w77],[7,5,67,10,51,21,3,1,2,19,44,58,17,15,78,139,130,162]),([w0,w3,w112,w16,w48,w77],[2,4,7,9,1,10,26,15,31,6,33,8,67,51,76])]
noncomputable def s12_G5x9 : List StP :=[([w113,w8,w3,w93,w16,w48],[2,4,5,48,7,10,33,19,40,57,67,51,9,96]),([w74,w8,w0,w78,w16,w77],[0,53,7,10,21,5,34,48,30,1,2,33,44,153,87]),([w8,w80,w3,w16,w81,w99],[0,1,2,8,10,3,9,7,4,6,33,19,44,5]),([w8,w0,w78,w90,w76,w16],[0,5,8,7,20,53,19,15,22,1,25,48,59,51,44,34,75,138]),([w8,w0,w78,w76,w48],[0,20,5,48,25,51,34,8,14,15,3,1,57,44,153,86,130])]
noncomputable def s12_D5 : BTree StP :=(BN (BN (BN (BN (BL s12_G5x0) (BL s12_G5x1)) (BL s12_G5x2)) (BN (BL s12_G5x3) (BL s12_G5x4))) (BN (BN (BL s12_G5x5) (BL s12_G5x6)) (BN (BL s12_G5x7) (BN (BL s12_G5x8) (BL s12_G5x9)))))
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C5x1 : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C5x2 : K true s12_T s12_t 4 s12_D4 s12_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C5x3 : K true s12_T s12_t 4 s12_D4 s12_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C5x4 : K true s12_T s12_t 4 s12_D4 s12_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C5x5 : K true s12_T s12_t 4 s12_D4 s12_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C5x6 : K true s12_T s12_t 4 s12_D4 s12_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C5x7 : K true s12_T s12_t 4 s12_D4 s12_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C5x8 : K true s12_T s12_t 4 s12_D4 s12_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C5x9 : K true s12_T s12_t 4 s12_D4 s12_G5x9 = true := by decide +kernel
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x0) (LL s12_B s12_W s12_I4 s12_C5x1)) (LL s12_B s12_W s12_I4 s12_C5x2)) (LN (LL s12_B s12_W s12_I4 s12_C5x3) (LL s12_B s12_W s12_I4 s12_C5x4))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x5) (LL s12_B s12_W s12_I4 s12_C5x6)) (LN (LL s12_B s12_W s12_I4 s12_C5x7) (LN (LL s12_B s12_W s12_I4 s12_C5x8) (LL s12_B s12_W s12_I4 s12_C5x9)))))
noncomputable def s12_G6x0 : List StP :=[([w86,w8,w0,w78,w16,w77],[0,1,7,5,2,21,9,46,34,19,17,12,15,28,8,22,44,138,153,86,113,154]),([w100,w8,w114,w3,w77],[2,3,25,13,4,5,1,8,53,21,14,12,51,90,82,96]),([w8,w115,w0,w3,w48,w77],[2,4,6,7,46,10,9,21,33,22,23,24,61,1,8,51,119,89,156]),([w8,w0,w116,w3,w16,w81,w77],[1,4,5,8,48,10,24,9,52,2,6,47,11,12,46,86,89,93,113])]
noncomputable def s12_G6x1 : List StP :=[([w117,w8,w0,w118,w3,w16,w48],[2,55,6,7,9,10,48,24,1,20,4,49,8,67,19,13,51,34,15,139,130,120]),([w119,w8,w3,w16,w77],[1,2,3,4,5,6,7,8,9,10,11,12,82,89]),([w100,w8,w0,w78,w16,w77],[0,2,3,7,5,1,10,26,19,15,34,39,8,9,44,138,153,86,113]),([w120,w8,w3,w16,w77],[1,2,3,4,5,6,7,8,10,26,11,84,82,88]),([w8,w121,w9,w0,w3,w16,w77],[0,6,8,7,12,26,10,41,5,3,34,15,1,2,4,42,90,82,96]),([w8,w122,w3,w16,w77],[1,4,5,6,7,8,22,46,9,21,12,82,94]),([w0,w123,w3,w16,w77],[1,2,3,4,6,8,58,26,19,15,33,11,13,9,82,89])]
noncomputable def s12_G6x2 : List StP :=[([w117,w65,w8,w3,w16,w48,w77],[2,3,6,33,24,10,9,48,5,54,4,56,14,7,51,15,84,90]),([w124,w8,w0,w16,w77],[1,2,3,4,5,6,7,8,9,10,11,12,82,89]),([w65,w8,w9,w3,w16,w48,w77],[6,41,34,33,46,10,9,24,5,35,2,4,59,7,51,3,15,84,90]),([w8,w0,w125,w3,w16,w77],[1,8,7,23,29,9,5,2,10,11,46,12,22,90,113,123]),([w8,w0,w78,w90,w16,w77],[0,8,7,5,10,2,53,36,19,15,30,9,34,21,1,48,44,75,86,161,113,138,159]),([w126,w0,w3,w16,w77],[1,2,4,6,58,7,9,5,3,17,34,48,33,12,84,90,89]),([w0,w3,w76,w127,w48,w77],[2,4,46,6,5,33,24,8,51,58,3,14,11,1,25,96,84,86,89])]
noncomputable def s12_G6x3 : List StP :=[([w72,w0,w3,w76,w48,w77],[0,4,1,2,51,6,5,36,58,33,11,24,37,25,48,21,145,90,82,84,100]),([w8,w95,w128,w0,w3,w16,w77],[2,8,10,3,63,26,4,6,13,18,1,7,44,5,82,87]),([w8,w0,w129,w78,w16,w77],[0,1,7,5,9,2,8,10,46,34,19,12,15,67,22,44,21,113,153,86,87,88]),([w8,w0,w20,w78,w16,w77],[0,1,2,7,5,9,8,10,46,34,19,12,15,67,22,64,44,113,153,86,87,88]),([w8,w0,w130,w3,w16,w77],[1,4,6,8,9,7,5,21,2,13,23,41,10,48,12,22,113,90,82]),([w8,w0,w3,w16,w131,w48,w77],[4,48,36,7,24,5,9,10,33,63,19,11,51,86,84])]
noncomputable def s12_G6x4 : List StP :=[([w132,w8,w0,w3,w48,w77],[2,4,6,7,46,10,5,9,21,33,22,24,17,1,8,51,89,96,84,155]),([w133,w8,w3,w16,w77],[1,2,4,5,27,72,6,7,46,26,22,13,9,84,89,90]),([w134,w8,w0,w3,w48,w77],[2,4,6,7,46,10,5,51,17,33,24,3,1,8,82,89,96]),([w8,w79,w78,w16,w77],[0,1,32,7,9,3,5,8,21,22,19,34,12,15,59,44,138,139,111]),([w8,w0,w40,w3,w48,w77],[2,4,6,7,46,10,5,9,11,33,22,24,21,1,8,51,135,96,156]),([w8,w0,w135,w3,w16,w77],[1,4,6,8,9,7,5,2,11,10,46,33,13,12,48,113,90,123]),([w8,w0,w78,w3,w16,w91,w77],[0,1,7,9,5,21,34,52,8,22,23,44,17,113,160,138])]
noncomputable def s12_G6x5 : List StP :=[([w117,w42,w72,w8,w3,w16,w77],[6,14,1,2,13,36,4,33,17,5,38,63,48,8,7,23,60,15,151]),([w136,w137,w72,w8,w0,w3,w16],[25,21,4,7,6,1,2,33,34,24,41,38,63,48,8,19,13,23,5]),([w138,w8,w0,w3,w16,w48,w77],[4,7,24,5,9,41,10,33,3,1,2,8,19,51,145,113,82,89]),([w106,w8,w0,w3,w16,w77],[0,6,48,36,33,15,53,10,34,17,7,9,26,1,84,87,94,133]),([w8,w9,w0,w118,w16,w48,w77],[2,5,7,41,9,10,48,46,1,32,20,49,8,67,19,51,42,3,15,119,130,86,138]),([w8,w139,w0,w3,w16,w48,w77],[4,7,5,41,9,10,34,46,33,1,2,8,19,51,3,145,119]),([w8,w140,w0,w3,w16,w48,w77],[6,33,15,41,34,9,10,24,3,1,2,8,7,51,82,90,113,133]),([w8,w0,w3,w141,w48],[2,46,25,24,4,33,8,51,60,21,14,1,82,90,145])]
noncomputable def s12_G6x6 : List StP :=[([w117,w8,w95,w0,w3,w16,w77],[2,3,8,10,63,6,53,13,5,14,15,1,4,16,7,82,93]),([w136,w8,w142,w3,w16],[1,9,2,4,5,7,29,3,25,56,57,22,23,8,152,87]),([w136,w8,w3,w93,w16],[1,9,2,4,5,7,25,22,57,23,48,19,44,61,8,152,87]),([w143,w8,w128,w0,w3,w16,w77],[1,2,8,10,37,3,4,6,33,18,24,63,48,7,11,44,5,82,87]),([w137,w8,w0,w3,w76,w48],[2,46,25,4,6,51,8,33,34,24,14,11,3,1,57,55,5,96,84,145,82,86]),([w100,w8,w0,w3,w141],[2,3,25,13,4,5,1,8,53,21,14,12,51,90,82,96]),([w8,w0,w3,w76,w48,w99],[0,2,51,5,6,46,25,8,14,34,24,15,11,3,1,4,56,57,44,130,84,86])]
noncomputable def s12_G6x7 : List StP :=[([w144,w8,w3,w16,w48,w77],[2,4,6,7,46,5,10,9,33,24,22,1,8,51,82,96,115]),([w8,w0,w3,w16,w145,w48,w77],[2,6,33,15,3,24,10,9,48,54,56,14,51,82,84]),([w8,w142,w3,w76,w16],[1,2,3,4,5,9,7,29,8,14,11,25,152,90]),([w8,w3,w93,w76,w16],[0,1,2,4,5,9,7,8,22,19,44,48,14,11,25,152,93])]
noncomputable def s12_G6x8 : List StP :=[([w117,w8,w0,w3,w16,w88,w77],[1,2,3,9,6,11,13,5,4,16,8,7,17,82,93,89,90]),([w146,w8,w3,w16,w77],[1,2,3,4,5,6,7,8,9,10,11,12,82,94]),([w8,w114,w3,w16,w77],[1,2,3,4,5,6,7,8,9,21,14,12,82,94]),([w8,w147,w3,w16,w77],[1,2,3,4,5,6,7,8,9,10,11,12,82,94])]
noncomputable def s12_G6x9 : List StP :=[([w117,w72,w0,w3,w16,w48,w77],[1,58,2,9,36,54,6,5,13,38,4,16,48,8,7,51,12,135,89,90]),([w72,w8,w0,w3,w76,w16,w99],[0,8,5,1,2,6,7,11,34,24,14,54,25,38,63,4,48,19,13,44,41,84,87]),([w72,w128,w0,w3,w16,w48,w77],[1,58,2,9,37,36,4,6,13,18,38,27,48,33,8,7,51,44,5,135,132]),([w8,w148,w0,w16,w77],[1,2,3,4,5,6,7,8,10,26,11,84,82,88]),([w8,w114,w3,w48,w77],[2,46,25,24,4,33,8,51,60,21,14,1,82,90,145]),([w8,w0,w78,w16,w48,w77],[0,2,7,5,46,10,9,22,19,15,34,1,8,51,44,86,120,138,113,88,93,153,147]),([w8,w0,w3,w16,w149],[1,2,3,4,5,6,7,8,9,10,11,12,82,94]),([w0,w3,w150,w16,w77],[1,2,4,5,6,7,8,9,75,10,48,11,12,84,94])]
noncomputable def s12_G6x10 : List StP :=[([w8,w0,w118,w3,w76,w48],[0,4,2,6,25,51,8,5,48,24,33,7,14,11,1,20,69,21,130,89,86,90]),([w8,w0,w78,w3,w76,w16],[0,1,5,9,7,8,6,34,11,14,19,24,15,20,25,68,44,152,93,86]),([w8,w0,w3,w151,w48,w77],[2,4,6,7,46,10,5,51,11,33,24,3,1,8,86,84,89]),([w8,w0,w3,w152,w48,w77],[2,4,6,46,10,5,51,14,13,33,24,3,1,8,82,89,86]),([w8,w0,w3,w153,w48,w77],[2,4,6,7,46,10,5,9,8,33,22,24,11,1,14,51,84,86,89]),([w0,w3,w16,w127,w77],[1,2,4,6,8,19,9,5,3,58,12,48,33,11,24,84,94]),([w0,w3,w16,w154,w77],[1,2,4,6,11,58,46,26,7,5,33,73,9,24,84,94]),([w0,w3,w16,w155,w77],[1,2,4,6,14,19,9,5,3,58,12,48,33,24,84,89,90])]
noncomputable def s12_G6x11 : List StP :=[([w144,w8,w3,w156,w16,w77],[2,4,5,6,7,8,10,30,48,36,11,1,93,94,96]),([w157,w8,w0,w3,w16,w48,w77],[2,4,6,46,33,10,24,9,27,56,67,51,44,37,17,82,84]),([w106,w8,w0,w3,w16,w48,w77],[6,48,36,33,15,34,9,10,24,53,51,17,82,84]),([w8,w9,w0,w3,w16,w158,w77],[1,6,9,7,21,41,17,5,3,34,2,4,8,42,138,86]),([w8,w159,w3,w16,w77],[1,2,3,4,5,6,7,8,9,10,11,12,82,94])]
noncomputable def s12_G6x12 : List StP :=[([w160,w8,w0,w3,w16,w81,w48],[4,5,41,9,10,46,24,33,7,1,2,6,8,19,51,3,90,86]),([w72,w8,w0,w78,w16,w77],[0,2,8,7,5,17,1,36,34,37,10,19,15,63,48,73,44,113,121,86,88,138]),([w8,w79,w3,w16,w161],[1,2,4,7,9,22,8,23,5,21,54,48,25,152,82]),([w8,w0,w3,w16,w162],[1,2,3,4,5,6,7,8,9,21,14,30,90,91]),([w8,w0,w3,w16,w141],[1,2,3,4,5,6,7,8,9,21,14,12,82,94]),([w8,w0,w3,w16,w163],[1,2,3,4,5,6,7,8,9,10,11,12,82,94])]
noncomputable def s12_G6x13 : List StP :=[([w164,w8,w0,w3,w16],[1,9,2,25,4,6,7,68,46,5,57,22,23,84,89,90]),([w165,w8,w0,w3,w16,w77],[2,4,6,8,9,12,34,10,5,46,48,33,11,19,113,90,82,87]),([w42,w8,w3,w16,w161],[1,2,4,13,3,25,23,5,71,53,7,22,9,8,152,87]),([w75,w8,w0,w78,w16,w77],[0,8,7,5,17,1,2,36,34,37,10,19,15,48,53,44,73,113,123,86,87,88,138]),([w72,w79,w0,w3,w48,w77],[0,6,1,2,9,4,7,21,58,33,41,24,73,54,27,48,14,51,135,90,119,145]),([w8,w128,w0,w3,w16,w88,w77],[1,2,3,11,37,17,4,6,9,33,13,18,8,7,44,5,82,87])]
noncomputable def s12_G6x14 : List StP :=[([w8,w166,w0,w3,w16,w77],[1,2,3,8,7,5,10,26,19,15,13,11,84,86,152,113]),([w8,w0,w118,w3,w16,w167,w77],[1,4,5,14,30,17,2,7,9,48,6,49,8,41,153,156]),([w8,w0,w3,w16,w88,w77,w99],[0,1,2,9,3,7,11,17,5,4,6,8,19,44,87,100,82,93]),([w8,w0,w3,w16,w168,w48,w77],[2,33,15,7,24,48,9,10,1,8,67,19,51,86,84]),([w12,w0,w3,w16,w48,w77],[4,6,7,1,5,58,30,48,9,54,24,31,2,8,90,84,86]),([w0,w103,w3,w16,w48,w77],[0,4,6,7,1,26,5,58,48,9,33,2,8,90,119,145,84])]
noncomputable def s12_G6x15 : List StP :=[([w11,w8,w128,w3,w16,w48,w77],[32,6,4,31,10,9,5,33,24,1,27,56,8,55,67,51,44,41,15,82,87,115]),([w137,w8,w9,w3,w16,w48,w77],[55,41,4,5,9,10,33,46,34,1,32,6,8,19,65,51,42,3,15,119,145,147]),([w14,w0,w118,w3,w16,w48,w77],[0,1,10,4,9,30,15,2,7,35,6,48,33,49,8,67,19,51,41,153,87,90,120]),([w72,w0,w3,w16,w48,w77,w99],[0,1,58,2,9,37,36,7,5,38,4,6,48,8,51,44,34,84,89,90,100]),([w8,w128,w0,w116,w3,w16,w77],[1,8,48,10,37,4,6,9,31,33,24,2,47,7,11,44,46,5,82,87]),([w8,w0,w78,w3,w16,w48,w77],[0,7,5,9,10,34,1,2,4,8,19,51,44,15,113,147,90,86,93,84,88])]
noncomputable def s12_G6x16 : List StP :=[([w160,w8,w128,w0,w3,w16,w48],[20,4,6,7,31,10,33,24,19,1,2,27,56,8,55,51,9,44,34,3,119,87]),([w105,w8,w9,w0,w3,w48,w77],[0,25,10,8,51,13,41,5,34,46,1,2,4,6,57,59,42,58,3,15,119,90]),([w8,w9,w128,w118,w16],[1,32,20,8,55,26,17,13,9,48,22,19,10,49,44,42,138,88]),([w8,w79,w3,w48,w77,w99],[0,2,7,9,4,46,60,8,21,33,22,19,5,34,1,27,6,14,44,119,96,82,156,145]),([w8,w80,w0,w3,w16,w81,w77],[0,1,2,3,8,10,33,24,9,52,4,6,12,84,120,86,93]),([w8,w0,w169,w3,w16,w48,w77],[4,7,24,2,33,9,10,5,1,48,8,67,19,51,89,96,86,90,113,122]),([w8,w0,w170,w3,w16,w48,w77],[6,5,7,2,9,10,48,24,1,32,4,8,67,51,41,15,135,93,82])]
noncomputable def s12_G6x17 : List StP :=[([w113,w137,w8,w0,w3,w16,w48],[2,46,4,10,33,9,24,7,27,6,40,57,67,19,51,5,90,96]),([w171,w8,w0,w78,w16,w77],[0,1,7,22,5,26,8,10,3,19,9,34,15,2,28,47,44,113,127,152,86,88,91,93]),([w86,w8,w0,w78,w3,w16,w77],[0,1,7,5,9,34,21,52,2,4,8,44,17,123,152,91,86,90]),([w102,w8,w0,w103,w3,w16,w77],[0,1,4,5,6,7,48,30,21,2,8,90,84,86]),([w100,w8,w0,w78,w3,w16,w77],[0,7,5,1,10,26,34,19,15,2,4,39,8,9,44,138,137,113,90,152]),([w172,w8,w0,w3,w16,w77],[1,4,5,6,7,8,26,48,10,3,11,2,21,90,113,82,87]),([w8,w173,w0,w3,w16,w77],[1,4,5,6,7,8,48,10,37,46,17,2,63,11,74,90,113,123]),([w8,w174,w0,w3,w16,w77],[1,4,5,6,7,8,48,30,21,10,54,31,2,156,90,88])]
noncomputable def s12_G6x18 : List StP :=[([w137,w72,w0,w3,w16,w48,w77],[1,58,2,9,36,4,7,12,33,38,27,6,16,48,8,51,34,5,90,145,89,100]),([w175,w8,w0,w3,w48,w77],[2,46,4,25,10,8,51,21,33,34,14,1,6,55,58,82,145,119,84]),([w8,w176,w0,w118,w3,w16,w77],[4,8,5,54,21,26,2,7,10,19,1,6,49,41,139,90,118]),([w8,w79,w78,w3,w16,w77],[0,1,7,9,4,8,5,21,34,19,33,12,15,32,59,44,138,141,158])]
noncomputable def s12_G6x19 : List StP :=[([w177,w8,w0,w118,w3,w48,w77],[0,27,10,8,9,21,5,2,7,1,4,6,48,49,59,67,19,51,41,82,130,90,120]),([w178,w8,w0,w78,w16,w77],[0,1,7,5,26,8,22,10,3,19,9,34,15,2,28,44,21,113,123,86,93,138,88,153,154]),([w179,w8,w0,w3,w16,w48,w77],[6,33,15,7,2,9,10,24,1,48,8,67,51,135,113,82]),([w137,w8,w0,w3,w16,w88,w77],[1,2,3,11,4,7,9,23,12,21,6,16,8,5,87,88,93]),([w8,w180,w0,w3,w16,w48,w77],[2,4,7,24,46,33,10,9,27,67,19,51,12,21,96,82]),([w8,w0,w3,w16,w168,w77],[1,2,33,15,8,7,9,24,10,46,22,19,11,86,91,123])]
noncomputable def s12_G6x20 : List StP :=[([w171,w181,w8,w0,w16,w77],[1,4,5,6,7,22,8,18,53,10,3,9,12,31,28,11,84,94]),([w11,w182,w8,w0,w16,w77],[1,2,6,7,8,5,3,10,30,31,54,22,15,32,4,64,123,84,90,96]),([w72,w8,w79,w3,w16,w77,w99],[0,8,7,1,2,21,5,4,33,34,38,63,6,48,14,22,19,23,44,15,157]),([w8,w0,w183,w3,w16,w48,w77],[2,6,33,15,7,48,10,9,24,63,67,11,51,135,87]),([w8,w0,w3,w16,w81,w48,w99],[0,2,5,9,10,24,3,7,48,1,4,6,8,19,51,44,15,90,86,93,96]),([w8,w0,w3,w141,w48,w77],[2,46,4,5,8,51,10,21,33,14,1,25,76,119,96,145])]
noncomputable def s12_G6x21 : List StP :=[([w11,w8,w79,w3,w48,w77],[6,7,32,9,8,21,60,4,31,33,22,5,24,1,27,59,41,135,119,84,156,130])]
noncomputable def s12_G6x22 : List StP :=[([w184,w8,w0,w3,w16,w77],[1,2,8,7,23,29,10,26,5,46,11,9,22,84,113,86,90]),([w11,w8,w80,w3,w16,w48,w77],[6,7,2,48,33,10,9,24,5,1,4,8,67,51,41,15,90,120]),([w181,w8,w0,w3,w16,w48,w77],[4,6,7,5,18,9,10,31,33,24,1,2,8,51,135,132]),([w137,w8,w95,w0,w3,w16,w77],[2,3,8,10,63,4,7,19,30,61,1,6,16,33,5,87,88]),([w8,w0,w78,w3,w90,w16,w77],[8,7,5,17,53,34,15,1,2,4,19,51,44,86,113,159]),([w8,w0,w3,w108,w16,w77],[0,1,2,8,7,23,26,17,5,22,31,9,19,4,6,91,96,82,90]),([w8,w3,w156,w93,w16,w77],[2,4,5,8,7,10,30,48,19,22,42,11,1,93,94,96]),([w8,w3,w93,w16,w48,w77],[0,2,4,7,5,31,10,9,33,22,19,44,1,8,51,96,120,147,156,87])]
noncomputable def s12_G6x23 : List StP :=[([w185,w8,w0,w3,w16,w77],[1,4,5,6,7,8,48,30,10,3,54,17,2,11,156,84,113]),([w8,w79,w0,w116,w3,w48,w77],[6,7,4,9,48,33,10,8,1,2,27,47,14,11,51,24,46,89,100,90]),([w8,w80,w3,w16,w48,w77,w99],[0,2,7,33,46,10,9,5,1,4,6,8,67,19,51,44,15,90,119,84,87]),([w173,w186,w0,w3,w16,w77],[4,6,7,14,15,1,48,37,10,46,17,33,74,2,63,123,89,87,90,93])]
noncomputable def s12_G6x24 : List StP :=[([w113,w8,w0,w118,w3,w16,w48],[0,4,2,9,10,48,33,24,7,5,6,67,19,51,12,41,21,90,96]),([w187,w8,w0,w3,w16,w77],[2,4,7,9,10,24,30,46,21,5,33,22,19,96,87,91,122]),([w8,w95,w0,w3,w16,w77,w99],[0,2,8,10,3,63,26,7,5,19,15,1,4,6,44,89,86]),([w8,w110,w0,w3,w16,w77],[0,1,8,7,41,5,9,17,29,3,34,18,12,15,4,94,84,82,90]),([w8,w80,w0,w116,w3,w16,w77],[1,6,7,9,8,48,33,10,2,4,47,11,46,82,120,89,113]),([w8,w0,w188,w3,w16,w77],[1,4,5,6,7,8,48,10,37,46,11,74,2,63,21,90,113,123]),([w8,w0,w78,w16,w91,w77],[0,1,7,5,9,22,21,3,19,17,34,12,15,2,8,67,44,138,153,113,156,162,111,154,160])]
noncomputable def s12_G6x25 : List StP :=[([w160,w8,w0,w3,w76,w48],[4,5,20,51,8,25,6,31,24,11,33,7,3,14,1,2,56,21,145,86,116,119]),([w187,w8,w0,w3,w16,w48,w77],[2,4,7,24,46,33,10,9,27,67,19,51,30,21,96,82]),([w8,w0,w116,w3,w76,w48,w77],[4,5,6,51,48,24,10,33,1,2,25,8,47,11,46,61,100,89,90]),([w8,w0,w78,w76,w16],[0,1,20,5,3,9,7,8,2,14,19,34,15,25,44,153,86,93]),([w8,w0,w3,w112,w16,w77],[0,1,2,4,8,7,26,17,31,15,19,10,22,34,33,156,88,93,84,90]),([w8,w0,w3,w97,w16,w77,w99],[0,2,8,10,46,9,7,5,19,15,1,4,6,47,44,90,100,86]),([w0,w188,w3,w16,w127,w77],[4,6,8,19,5,1,48,58,37,46,11,33,24,74,2,63,89,90,93,119])]
noncomputable def s12_D6 : BTree StP :=(BN (BN (BN (BN (BN (BL s12_G6x0) (BL s12_G6x1)) (BN (BL s12_G6x2) (BN (BL s12_G6x3) (BL s12_G6x4)))) (BN (BL s12_G6x5) (BN (BL s12_G6x6) (BL s12_G6x7)))) (BN (BN (BN (BL s12_G6x8) (BL s12_G6x9)) (BL s12_G6x10)) (BN (BN (BL s12_G6x11) (BL s12_G6x12)) (BL s12_G6x13)))) (BN (BN (BN (BN (BL s12_G6x14) (BL s12_G6x15)) (BL s12_G6x16)) (BN (BL s12_G6x17) (BN (BL s12_G6x18) (BL s12_G6x19)))) (BN (BN (BL s12_G6x20) (BN (BL s12_G6x21) (BL s12_G6x22))) (BN (BN (BL s12_G6x23) (BL s12_G6x24)) (BL s12_G6x25)))))
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x1 : K true s12_T s12_t 5 s12_D5 s12_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x2 : K true s12_T s12_t 5 s12_D5 s12_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x3 : K true s12_T s12_t 5 s12_D5 s12_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x4 : K true s12_T s12_t 5 s12_D5 s12_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x5 : K true s12_T s12_t 5 s12_D5 s12_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x6 : K true s12_T s12_t 5 s12_D5 s12_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x7 : K true s12_T s12_t 5 s12_D5 s12_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x8 : K true s12_T s12_t 5 s12_D5 s12_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x9 : K true s12_T s12_t 5 s12_D5 s12_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x10 : K true s12_T s12_t 5 s12_D5 s12_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x11 : K true s12_T s12_t 5 s12_D5 s12_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x12 : K true s12_T s12_t 5 s12_D5 s12_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x13 : K true s12_T s12_t 5 s12_D5 s12_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x14 : K true s12_T s12_t 5 s12_D5 s12_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x15 : K true s12_T s12_t 5 s12_D5 s12_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x16 : K true s12_T s12_t 5 s12_D5 s12_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x17 : K true s12_T s12_t 5 s12_D5 s12_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x18 : K true s12_T s12_t 5 s12_D5 s12_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x19 : K true s12_T s12_t 5 s12_D5 s12_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x20 : K true s12_T s12_t 5 s12_D5 s12_G6x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x21 : K true s12_T s12_t 5 s12_D5 s12_G6x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x22 : K true s12_T s12_t 5 s12_D5 s12_G6x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x23 : K true s12_T s12_t 5 s12_D5 s12_G6x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x24 : K true s12_T s12_t 5 s12_D5 s12_G6x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C6x25 : K true s12_T s12_t 5 s12_D5 s12_G6x25 = true := by decide +kernel
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x0) (LL s12_B s12_W s12_I5 s12_C6x1)) (LN (LL s12_B s12_W s12_I5 s12_C6x2) (LN (LL s12_B s12_W s12_I5 s12_C6x3) (LL s12_B s12_W s12_I5 s12_C6x4)))) (LN (LL s12_B s12_W s12_I5 s12_C6x5) (LN (LL s12_B s12_W s12_I5 s12_C6x6) (LL s12_B s12_W s12_I5 s12_C6x7)))) (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x8) (LL s12_B s12_W s12_I5 s12_C6x9)) (LL s12_B s12_W s12_I5 s12_C6x10)) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x11) (LL s12_B s12_W s12_I5 s12_C6x12)) (LL s12_B s12_W s12_I5 s12_C6x13)))) (LN (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x14) (LL s12_B s12_W s12_I5 s12_C6x15)) (LL s12_B s12_W s12_I5 s12_C6x16)) (LN (LL s12_B s12_W s12_I5 s12_C6x17) (LN (LL s12_B s12_W s12_I5 s12_C6x18) (LL s12_B s12_W s12_I5 s12_C6x19)))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x20) (LN (LL s12_B s12_W s12_I5 s12_C6x21) (LL s12_B s12_W s12_I5 s12_C6x22))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x23) (LL s12_B s12_W s12_I5 s12_C6x24)) (LL s12_B s12_W s12_I5 s12_C6x25)))))
noncomputable def s12_G7x0 : List StP :=[([w177,w8,w0,w3,w48,w77],[0,2,46,6,27,10,8,9,7,5,21,24,1,4,59,51,82,90,125,79,119]),([w52,w8,w0,w3,w16,w77],[0,54,2,3,4,5,6,7,9,8,21,37,14,82,90,87,93,89]),([w189,w8,w0,w3,w16,w77],[1,2,4,6,19,9,15,36,21,12,48,33,24,17,61,8,86,84,89]),([w8,w79,w0,w3,w48,w77],[0,2,6,7,46,4,9,8,10,33,21,22,24,1,27,14,51,82,89,119,96,90,100,98]),([w8,w0,w190,w3,w16,w77],[1,2,4,6,7,9,15,36,8,21,48,33,12,14,82,89,90]),([w8,w0,w3,w16,w158,w77],[0,1,2,3,4,5,6,7,9,21,17,61,8,86,96,93,94])]
noncomputable def s12_G7x1 : List StP :=[([w191,w8,w0,w3,w16,w77],[0,2,6,7,3,1,4,5,8,9,10,48,11,12,54,33,14,88,90,91,81]),([w177,w8,w0,w3,w16,w77],[0,1,2,3,6,7,26,8,23,5,21,9,4,27,14,82,84,88,91,81]),([w192,w8,w0,w3,w16,w77],[0,1,2,3,6,8,9,5,14,13,21,12,15,4,55,7,91,93,82]),([w193,w8,w0,w3,w16,w77],[0,2,6,7,3,1,4,8,10,26,15,33,11,14,9,5,89,88,82,80]),([w194,w8,w0,w3,w16,w77],[1,2,3,6,8,10,26,19,5,7,11,4,84,82,88,91]),([w8,w176,w0,w3,w16,w77],[0,2,3,4,5,6,7,8,10,54,26,11,1,82,90,88,91]),([w8,w195,w0,w3,w16,w77],[0,1,2,3,4,6,8,9,13,21,14,33,23,12,7,44,10,5,91,96,82,79,80]),([w8,w79,w0,w3,w16,w77],[1,2,6,7,9,3,4,8,22,21,33,12,43,14,23,82,89,88]),([w8,w115,w0,w3,w16,w77],[0,1,2,4,6,7,9,3,21,23,22,33,12,61,8,88,89,82,90]),([w8,w80,w0,w3,w16,w77],[1,2,3,6,7,8,9,10,33,11,12,4,82,84,88,91]),([w8,w196,w0,w3,w16,w77],[1,6,7,8,41,10,26,31,4,11,33,23,9,3,5,94,82,84]),([w8,w0,w197,w3,w16,w77],[2,3,4,6,8,10,7,9,33,15,13,11,1,82,90,88,96])]
noncomputable def s12_G7x2 : List StP :=[([w117,w8,w0,w3,w16,w48,w77],[0,2,46,10,9,6,5,24,22,13,15,1,4,16,8,7,51,84,86,115,90,93,113,82]),([w160,w100,w8,w0,w3,w16,w77],[4,5,1,10,7,41,3,53,19,12,18,20,2,6,39,8,9,89,86,116,117,87,90,94,118]),([w177,w8,w79,w3,w16,w77],[0,1,2,6,7,3,9,4,23,5,8,37,21,33,22,27,43,84,82,88,89,79]),([w198,w8,w0,w3,w16,w77],[1,2,3,6,7,8,10,26,23,11,9,4,82,84,88,91]),([w199,w8,w0,w3,w16,w77],[0,4,6,7,5,1,2,8,10,46,26,13,22,11,9,3,84,89,96,90,85]),([w8,w200,w0,w3,w16,w77],[2,3,4,5,6,10,21,9,19,24,1,86,90,84,87]),([w8,w201,w0,w3,w16,w77],[1,6,9,7,2,3,4,5,8,10,34,11,12,22,23,17,82,96,89]),([w8,w202,w0,w3,w16,w77],[1,2,3,6,8,10,26,23,13,11,9,4,7,44,91,87,82,81]),([w8,w0,w6,w20,w3,w16,w77],[6,54,4,2,8,13,46,10,9,15,7,23,37,1,45,33,47,22,11,123,90,82,86,93,94,113]),([w8,w0,w203,w3,w16,w77],[0,1,4,5,2,6,7,8,9,10,46,22,11,12,13,21,3,84,94,79,90,85]),([w8,w0,w3,w156,w16,w77],[2,4,5,6,7,8,10,30,48,36,11,26,1,90,93,110,82]),([w8,w118,w3,w93,w16,w77],[0,1,8,30,21,4,5,2,7,9,48,22,19,10,49,44,42,93,96,94,83,149])]
noncomputable def s12_G7x3 : List StP :=[([w132,w8,w0,w3,w16,w77],[0,1,2,4,5,6,7,9,21,22,46,12,17,8,89,93,84,96,82,90]),([w134,w8,w0,w3,w16,w77],[0,1,2,3,4,5,6,7,17,9,12,8,84,89,96,79,90]),([w8,w204,w0,w3,w16,w77],[2,3,4,5,6,7,8,10,63,9,11,1,94,90,86]),([w8,w0,w40,w3,w16,w77],[0,1,2,4,5,6,7,9,11,22,46,12,21,8,91,96,82,90]),([w8,w0,w205,w3,w16,w77],[1,4,5,8,7,29,9,41,11,10,31,12,2,94,90,89,82,93,144])]
noncomputable def s12_G7x4 : List StP :=[([w117,w72,w8,w0,w3,w16,w77],[0,8,1,2,6,5,17,36,13,54,14,10,12,15,38,4,16,48,53,7,113,82,93,84,89,90]),([w117,w8,w0,w118,w3,w16],[0,1,8,9,2,55,17,6,7,13,14,48,22,19,10,30,15,20,4,49,34,91,93,86,96,85,83]),([w206,w8,w0,w3,w16,w77],[1,2,3,4,6,9,13,10,23,17,33,12,8,44,87,89,82,90]),([w8,w71,w0,w3,w16,w77],[2,4,5,6,7,8,10,31,63,36,11,30,1,91,90,86,93]),([w8,w186,w0,w3,w16,w77],[0,2,4,6,7,14,46,10,33,15,22,17,1,90,87,85,93,89,98]),([w8,w207,w0,w3,w16,w77],[0,2,4,6,7,8,10,3,12,33,15,48,11,30,1,88,90,89]),([w8,w0,w3,w16,w88,w77],[0,1,2,3,4,5,6,7,9,11,17,12,8,100,90,87,82,93]),([w186,w0,w3,w16,w77],[0,1,2,4,6,7,14,9,3,15,10,48,33,12,17,84,87,90,93,85,89])]
noncomputable def s12_G7x5 : List StP :=[([w72,w0,w3,w16,w48,w77],[0,4,6,1,58,2,9,7,5,36,33,24,37,38,48,8,51,90,107,84,136]),([w66,w8,w0,w3,w16,w77],[0,2,3,4,5,6,7,14,10,1,30,17,54,84,90,87,93,89]),([w208,w8,w0,w3,w16,w77],[2,3,4,5,6,7,8,17,1,10,63,54,86,90,85]),([w8,w209,w0,w3,w16,w77],[1,2,3,4,6,19,15,14,26,17,33,7,8,51,9,84,90,89,85]),([w8,w0,w78,w16,w77],[0,1,2,3,8,7,5,10,26,19,9,34,21,15,44,85,86,81,111]),([w8,w0,w3,w76,w16,w127,w77],[0,2,4,5,3,6,8,24,48,33,14,11,1,50,19,10,84,94,106]),([w8,w0,w3,w76,w16,w48,w77],[2,4,5,3,6,9,24,48,33,1,8,7,68,51,10,84,90,89,96,86,79]),([w0,w3,w76,w16,w127,w77],[0,2,4,5,1,3,9,6,8,12,48,33,14,11,24,50,19,58,84,94,106])]
noncomputable def s12_G7x6 : List StP :=[([w177,w42,w8,w3,w16,w77],[0,1,2,3,6,13,4,27,23,26,5,59,33,7,9,60,8,14,84,89,96]),([w210,w8,w0,w3,w16,w77],[0,2,3,4,5,1,6,8,10,26,19,11,9,24,7,21,84,94,90]),([w100,w8,w0,w3,w76,w77],[2,3,4,5,1,8,6,10,26,14,11,24,25,50,51,62,96,84,89,106]),([w8,w211,w0,w3,w16,w77],[1,2,4,5,6,7,36,11,26,17,48,8,51,9,100,84,90,80])]
noncomputable def s12_G7x7 : List StP :=[([w72,w8,w0,w3,w76,w16,w77],[0,4,5,1,2,6,8,36,24,11,33,37,14,38,48,53,50,7,10,89,90,94,100,82,84,87,123]),([w0,w3,w16,w48,w77,w212],[0,2,4,6,9,12,58,19,46,5,33,26,48,22,52,8,7,51,90,136,119,132,84,150])]
noncomputable def s12_G7x8 : List StP :=[([w136,w137,w8,w0,w3,w16],[0,1,2,9,3,25,21,4,7,6,23,22,12,33,19,34,24,8,13,5,87,84,86,88,94]),([w72,w8,w128,w0,w3,w16,w77],[0,8,17,1,2,4,6,37,13,36,33,18,10,23,38,48,53,7,44,5,91,86,90,96,100,82,89,94]),([w213,w8,w9,w0,w3,w16,w77],[0,8,17,1,6,9,41,5,19,3,15,10,2,4,40,7,12,42,88,94,86,90,138,84]),([w8,w9,w128,w3,w16,w77],[0,1,8,26,17,4,41,6,5,13,3,9,33,23,10,15,32,55,44,42,88,91,84,80]),([w8,w0,w3,w16,w214,w77],[0,1,2,6,7,23,9,46,14,5,22,12,4,8,43,84,90,93]),([w8,w0,w3,w16,w215,w77],[1,6,7,22,46,23,9,17,5,12,4,8,65,84,90,109]),([w8,w0,w3,w16,w216,w77],[1,2,3,4,5,8,10,26,6,11,9,24,7,84,94,87]),([w8,w0,w3,w16,w217,w77],[1,2,3,4,5,6,7,9,10,17,12,8,87,90,84])]
noncomputable def s12_G7x9 : List StP :=[([w171,w137,w8,w0,w3,w16,w77],[0,1,4,7,8,22,30,3,10,23,9,61,33,19,34,2,28,6,16,11,5,123,96,88,126,90]),([w137,w8,w0,w3,w76,w16],[0,1,2,3,4,6,8,7,9,14,19,12,33,11,23,34,24,25,50,55,5,93,84,94]),([w8,w9,w0,w3,w16,w48,w77],[0,6,9,10,41,5,34,46,24,7,3,15,1,2,4,8,51,42,84,107,82,90,119,93,86,96,85]),([w8,w128,w0,w118,w3,w16],[0,1,8,26,17,2,6,4,7,13,9,48,33,22,19,23,10,20,49,55,44,91,96,80]),([w8,w128,w0,w3,w16,w48,w77],[0,2,4,6,9,10,31,33,24,3,13,23,1,8,7,51,44,5,82,96,90,143,87,79]),([w8,w0,w3,w76,w16,w99],[0,1,2,9,3,8,5,6,7,14,19,11,34,24,15,25,4,13,44,93,84,86,94])]
noncomputable def s12_G7x10 : List StP :=[([w105,w8,w0,w3,w76,w16],[0,1,2,4,5,3,6,9,7,29,8,12,41,14,11,24,25,50,96,84,89,90,79]),([w42,w8,w0,w3,w16,w48,w77],[2,6,3,4,9,7,10,33,48,13,24,1,27,14,23,51,89,90,96,82,98]),([w8,w121,w0,w3,w16,w77],[0,2,3,4,5,6,7,8,10,12,26,11,1,90,93,94,82]),([w8,w114,w3,w16,w77],[0,1,2,3,4,5,6,7,8,9,21,14,12,82,94,90,84,93])]
noncomputable def s12_G7x11 : List StP :=[([w160,w8,w0,w3,w16,w48,w77],[0,4,5,7,41,9,10,31,33,19,3,1,20,2,6,8,51,86,89,90,107,119,87,94,82,79,120]),([w100,w0,w3,w16,w48,w77],[2,4,6,7,5,3,1,26,9,10,48,33,24,39,51,84,90,89,96,79]),([w8,w218,w0,w3,w16,w77],[2,3,4,5,6,8,10,13,54,19,9,11,1,93,90,82]),([w8,w219,w0,w3,w16,w77],[1,2,3,6,8,10,26,19,33,11,13,4,84,87,82]),([w8,w0,w220,w3,w16,w77],[1,6,8,23,9,17,5,7,41,13,12,10,46,2,84,93,113,86,89,90])]
noncomputable def s12_G7x12 : List StP :=[([w117,w8,w79,w3,w16,w77],[0,1,2,9,6,4,3,5,8,13,21,22,33,12,15,43,14,7,55,91,96,82]),([w221,w8,w0,w3,w16,w77],[0,1,6,7,26,8,22,46,23,10,5,11,9,2,4,17,90,88,91,81]),([w222,w8,w0,w3,w16,w77],[0,1,2,26,8,3,4,5,6,7,18,21,9,14,10,82,94,84]),([w144,w8,w0,w3,w16,w77],[1,2,3,6,7,8,9,10,11,12,4,82,93,84]),([w65,w8,w0,w3,w16,w48,w77],[0,2,6,7,3,33,9,10,48,24,54,4,14,51,90,120,98,82,133,130,86,87,96,123]),([w8,w0,w20,w3,w97,w16,w77],[4,6,7,5,2,8,9,10,46,13,23,1,47,22,84,90,96,89,100]),([w8,w0,w3,w97,w16,w77],[0,2,4,5,6,7,8,10,46,9,22,1,90,107,84,87,96,104]),([w8,w0,w3,w16,w223,w77],[0,1,4,7,22,46,9,5,11,29,12,6,56,8,90,94,87,82,80,85])]
noncomputable def s12_G7x13 : List StP :=[([w136,w8,w0,w3,w16,w48,w77],[2,4,6,9,46,5,10,22,24,33,23,1,25,7,21,58,84,86,89,106]),([w224,w0,w3,w76,w16,w77],[0,2,3,4,5,1,6,8,9,12,14,11,24,50,7,21,84,94,106]),([w177,w100,w8,w0,w3,w77],[0,2,3,6,7,1,26,27,5,10,8,21,4,14,9,82,84,89,96,117]),([w14,w0,w3,w16,w48,w77],[0,2,6,7,1,10,4,9,46,15,30,48,22,24,35,33,8,51,84,90,119,85,135,136]),([w8,w0,w20,w3,w16,w48,w77],[4,6,2,9,34,46,5,10,33,23,24,7,1,8,22,58,67,84,90,96,89,100]),([w8,w0,w3,w76,w48,w77],[0,2,4,46,5,6,51,8,10,24,33,3,14,11,1,25,21,86,84,90,145,106,82,100,130,136]),([w8,w0,w3,w16,w127,w77],[0,2,4,6,8,10,46,5,24,19,33,22,11,1,90,93,94,84,106]),([w0,w3,w16,w127,w77],[0,1,2,4,6,8,19,9,5,3,58,12,48,33,11,24,84,94,90,93,106])]
noncomputable def s12_G7x14 : List StP :=[([w72,w8,w79,w0,w3,w16,w77],[0,6,7,1,2,4,8,21,33,36,22,13,37,38,48,53,43,14,23,82,90,89,100,86,87,93,94]),([w8,w79,w0,w3,w16,w48,w77],[2,6,7,4,9,46,22,33,24,1,8,65,23,10,89,90,96,82,98]),([w8,w80,w0,w3,w16,w48,w77],[0,2,6,7,46,10,9,33,24,22,1,4,8,51,90,82,84,142,86,87,88,96]),([w8,w0,w118,w3,w76,w16],[0,1,4,5,6,2,8,7,9,22,19,24,48,14,11,30,20,25,68,69,93,89,80])]
noncomputable def s12_G7x15 : List StP :=[([w117,w42,w8,w3,w16,w77],[0,1,2,3,6,14,13,9,10,5,4,15,33,12,17,8,7,23,87,96,91,82,93]),([w105,w8,w142,w3,w16,w77],[0,1,2,30,3,4,5,8,7,29,41,9,14,11,25,60,90,94,93]),([w42,w8,w9,w3,w16,w77],[1,6,59,41,13,9,17,5,4,3,7,34,15,33,12,60,32,8,23,84,89,87,93,94]),([w100,w8,w79,w0,w3,w77],[2,6,7,3,10,4,1,8,26,21,22,33,27,39,43,9,84,82,89,96,79]),([w8,w95,w0,w3,w16,w77],[0,2,3,4,5,6,7,8,10,63,26,1,89,90,87,82,93]),([w8,w79,w3,w16,w59,w77],[0,1,2,6,7,9,22,46,4,43,23,5,65,33,12,66,8,14,84,90,89]),([w8,w0,w225,w3,w16,w77],[1,2,4,5,8,10,26,31,6,13,22,11,9,7,91,96,87]),([w8,w0,w3,w76,w16,w77],[0,1,2,3,4,5,6,8,9,12,14,11,24,50,7,10,84,94,106]),([w8,w0,w3,w76,w16,w226],[0,1,2,3,4,5,9,7,29,6,50,68,24,70,8,10,96,90,84]),([w8,w0,w3,w151,w16,w77],[0,1,2,3,4,5,6,7,11,9,12,8,84,94,79,90]),([w8,w0,w3,w152,w16,w77],[0,1,2,3,4,5,6,13,14,9,12,8,93,89,79,90]),([w8,w0,w3,w227,w16,w77],[0,1,2,3,4,5,6,19,8,26,14,11,24,51,9,10,90,84,89]),([w8,w0,w3,w153,w16,w77],[0,1,2,3,4,5,6,7,9,8,11,12,14,84,86,89,90]),([w8,w0,w3,w16,w228,w77],[1,2,3,4,5,8,10,37,6,9,11,24,7,89,93,82,90])]
noncomputable def s12_G7x16 : List StP :=[([w171,w8,w0,w20,w16,w77],[1,4,6,34,5,9,2,22,46,3,8,10,30,23,28,47,89,84,90,79]),([w8,w0,w20,w3,w16,w77,w212],[0,4,2,8,6,12,10,5,46,19,48,33,23,29,26,1,52,47,7,22,11,113,90,84,82,86,87,123]),([w8,w0,w3,w16,w167,w77],[0,1,2,3,4,5,6,7,9,14,17,12,8,84,90,88,91])]
noncomputable def s12_G7x17 : List StP :=[([w136,w8,w0,w118,w3,w16],[0,1,4,9,2,25,21,6,7,5,22,23,24,48,19,30,20,8,13,96,89,87,88,91]),([w229,w8,w0,w3,w16,w77],[0,2,3,4,5,6,7,9,12,8,14,11,10,90,87,88,96,89]),([w8,w0,w13,w3,w16,w77],[2,3,4,5,6,7,8,10,53,11,9,26,1,82,90,103]),([w8,w0,w230,w3,w16,w77],[2,3,4,6,8,10,13,37,33,15,19,11,26,1,87,90,82])]
noncomputable def s12_G7x18 : List StP :=[([w231,w8,w0,w3,w16,w77],[0,2,4,46,8,5,1,6,7,9,10,22,11,12,24,21,93,90,94,85]),([w177,w8,w0,w3,w16,w141],[1,2,3,6,7,53,8,23,5,21,9,12,4,27,14,82,84,91,88,81]),([w144,w8,w3,w16,w77],[0,1,2,3,4,5,6,7,8,9,10,11,12,82,94,84,88,83]),([w232,w8,w0,w3,w16,w77],[0,4,8,17,1,5,2,6,7,9,36,48,12,10,13,46,30,90,93,86,85]),([w8,w233,w0,w3,w16,w77],[1,8,26,17,2,3,4,5,6,7,9,10,34,18,82,96,87,83]),([w8,w9,w79,w3,w16,w77],[1,6,9,7,4,41,8,5,21,3,34,33,12,15,32,59,65,88,89,80,82]),([w8,w114,w0,w3,w16,w77],[1,2,3,6,7,8,9,14,21,12,4,82,93,84]),([w8,w0,w3,w16,w161],[0,1,2,25,11,6,7,23,53,5,3,22,9,82,87,90,84,81])]
noncomputable def s12_G7x19 : List StP :=[([w177,w8,w0,w3,w16,w161],[0,1,2,53,3,6,7,8,23,5,21,9,22,25,27,82,84,91,88]),([w42,w72,w8,w0,w3,w16,w77],[0,6,1,2,4,14,13,36,17,33,7,37,10,38,27,48,53,8,23,123,90,100,86,87,93,94]),([w234,w8,w0,w3,w16,w77],[6,8,7,17,1,2,3,4,5,34,37,10,30,48,33,53,84,88,82,91]),([w235,w8,w0,w3,w16,w77],[2,8,17,1,3,4,6,9,19,15,31,13,33,12,10,7,37,5,84,94,82]),([w236,w8,w0,w3,w16,w77],[1,2,3,6,8,10,19,9,5,13,11,12,4,82,93,84]),([w237,w8,w0,w3,w16,w77],[1,2,3,6,7,8,10,37,33,63,11,4,84,100,88]),([w8,w238,w0,w3,w16,w77],[1,6,7,8,22,46,9,10,4,33,11,12,23,89,88,82]),([w8,w128,w0,w3,w16,w77],[1,2,8,10,26,3,4,6,13,18,33,11,23,9,7,44,5,91,96,82]),([w8,w239,w0,w3,w16,w77],[1,2,6,7,8,9,17,3,4,22,33,12,10,23,96,91,82]),([w8,w0,w3,w16,w141],[0,1,2,3,4,5,6,7,8,9,21,14,12,82,94,90,84,93])]
noncomputable def s12_G7x20 : List StP :=[([w136,w105,w8,w0,w3,w16],[0,1,2,4,9,6,5,7,29,3,25,56,12,41,22,23,24,57,8,10,96,84,89]),([w136,w72,w8,w0,w3,w16,w77],[0,4,1,2,6,10,21,5,24,36,33,22,23,37,25,38,48,53,8,7,113,90,100,82,84,87,121]),([w143,w8,w0,w3,w16,w77],[0,4,6,7,5,1,2,3,8,9,10,33,24,12,48,53,11,90,113,100,87,82,93,123,104]),([w171,w8,w0,w3,w16,w77,w99],[0,1,26,8,22,10,7,5,3,19,9,34,15,2,28,4,6,11,44,113,127,84,90,86,89,88,91,93,96,100]),([w240,w8,w0,w3,w16,w77],[2,3,4,5,6,7,10,21,1,53,9,96,86,87,88]),([w8,w9,w0,w118,w16,w77],[0,1,8,26,17,2,5,7,41,3,9,48,22,19,10,15,32,20,49,42,88,93,138,81,139]),([w8,w139,w0,w3,w16,w77],[0,1,4,5,8,7,9,17,41,34,3,19,12,10,2,88,94,96,140])]
noncomputable def s12_G7x21 : List StP :=[([w171,w8,w128,w0,w3,w16,w77],[0,1,26,8,22,10,4,6,13,3,23,33,9,2,28,7,11,44,5,91,96,89,90,82,100]),([w105,w8,w9,w0,w3,w16,w77],[0,1,26,8,7,41,5,3,29,34,14,9,11,15,2,25,4,6,42,10,88,94,84,90,129,96,85]),([w11,w100,w8,w0,w3,w16,w77],[0,6,7,1,10,2,5,30,15,31,22,54,32,4,39,8,9,41,84,118,89,97,91,128,86,87,90,96]),([w100,w8,w0,w3,w16,w77,w99],[0,2,3,1,10,7,5,26,19,15,34,4,6,39,8,9,44,84,86,137,89,90,96,113]),([w8,w79,w3,w16,w77,w99],[0,1,2,9,7,8,21,5,4,3,22,19,33,34,12,15,6,14,23,44,88,96,82,141]),([w8,w0,w20,w3,w16,w77,w99],[0,1,9,7,5,2,8,10,46,34,19,12,15,4,6,47,22,11,44,113,84,86,87,88,89,90,100]),([w8,w0,w118,w3,w16,w48,w77],[0,4,2,7,9,10,5,48,33,22,19,1,6,49,8,51,41,96,107,90,105,87,88,82,81,120]),([w8,w0,w3,w16,w81,w77],[0,1,2,3,4,5,8,10,24,9,11,52,6,12,93,90,94,86])]
noncomputable def s12_G7x22 : List StP :=[([w241,w8,w0,w3,w16,w77],[0,1,4,26,8,5,2,3,7,10,29,11,9,6,41,21,90,93,94,85]),([w105,w8,w0,w3,w16,w77],[0,1,2,4,46,26,5,8,7,29,22,9,14,11,25,6,10,90,93,94,85]),([w105,w8,w0,w3,w48,w77],[0,2,46,4,25,10,8,51,13,5,33,14,11,1,6,57,58,90,130,86,95,131,82,106]),([w8,w0,w242,w3,w16,w77],[1,4,5,6,7,8,26,17,22,9,10,2,89,86,88,87,90,93]),([w8,w0,w170,w3,w16,w77],[0,1,6,7,8,5,26,17,2,9,48,22,10,15,32,4,41,93,91,82,84,83]),([w8,w0,w3,w16,w243,w77],[0,1,2,3,6,23,9,7,11,5,12,21,4,27,8,90,91,81,93,80]),([w8,w0,w3,w16,w81,w48,w77],[0,2,4,5,3,9,10,24,48,33,1,6,8,51,90,96,106,146,82,86,93,120])]
noncomputable def s12_G7x23 : List StP :=[([w177,w8,w0,w118,w3,w16,w77],[0,1,26,8,23,2,7,21,5,22,9,48,19,4,27,6,49,14,41,88,96,91,124,90,81,85]),([w11,w8,w128,w3,w16,w77],[0,1,8,32,6,10,30,31,4,5,11,13,37,33,22,23,9,15,55,44,41,91,87,82,84,83]),([w137,w8,w9,w3,w16,w77],[0,1,8,55,41,9,21,4,5,34,12,3,23,33,19,10,17,15,32,6,42,88,94,82,84,111]),([w14,w8,w0,w118,w3,w16,w77],[0,8,17,1,4,2,7,30,15,48,19,10,22,35,54,6,33,49,41,88,93,105,89,84,90,91,85]),([w8,w0,w244,w3,w16,w77],[1,2,4,8,10,46,26,13,22,33,11,23,29,9,6,44,5,94,87,96,85]),([w8,w0,w78,w3,w16,w77],[0,1,8,7,5,9,17,34,19,12,10,15,2,4,44,111,86,85,81,90,113,84]),([w8,w0,w245,w3,w16,w77],[1,4,8,7,29,9,17,5,2,23,48,12,10,22,96,88,123,86,90,87])]
noncomputable def s12_G7x24 : List StP :=[([w246,w8,w0,w3,w16,w77],[1,4,5,6,7,8,9,3,11,10,12,36,2,89,93,84,94,82,90]),([w247,w8,w0,w3,w16,w77],[1,2,4,5,8,10,46,26,13,22,11,29,9,34,6,94,84,93,96,82,90]),([w248,w8,w0,w3,w16,w77],[1,4,5,6,7,8,26,21,22,10,9,2,89,82,88,93,90,96]),([w182,w8,w0,w3,w16,w77],[0,1,4,5,6,7,8,26,3,10,2,11,64,89,92,96,84,87,113]),([w8,w249,w0,w3,w16,w77],[1,2,4,5,8,10,36,37,13,9,48,11,34,24,6,100,93,96]),([w8,w0,w250,w3,w16,w77],[1,4,5,6,7,8,9,17,46,12,10,3,2,82,93,113,90,84,86,91]),([w8,w0,w251,w3,w16,w77],[1,2,4,8,10,26,36,15,13,48,33,11,9,24,6,82,94,87]),([w8,w0,w3,w16,w141,w77],[0,1,2,3,4,5,8,30,21,9,14,6,96,88,94]),([w8,w0,w3,w16,w252,w77],[0,1,2,3,4,5,7,9,21,29,12,61,6,8,50,88,90,96])]
noncomputable def s12_G7x25 : List StP :=[([w175,w8,w0,w3,w16,w77],[0,1,2,3,4,8,26,7,21,14,9,33,19,23,34,6,55,5,88,94,96]),([w8,w12,w0,w3,w16,w77],[0,1,4,5,6,7,8,48,30,21,10,54,31,2,91,90,82,84,86,93,97]),([w8,w253,w0,w3,w16,w77],[1,2,3,4,8,10,15,30,7,9,33,11,34,6,88,94,90]),([w8,w0,w103,w3,w16,w77],[0,1,4,5,6,7,8,26,17,48,10,2,88,90,94,123,84,87,105])]
noncomputable def s12_G7x26 : List StP :=[([w105,w8,w114,w3,w16,w77],[1,2,46,4,5,8,30,7,29,9,22,14,11,25,6,21,90,94,93,85]),([w254,w8,w0,w3,w16,w77],[0,1,2,3,7,23,26,8,29,5,9,11,4,27,6,56,14,90,87,84,81,89,85]),([w137,w72,w8,w0,w3,w16,w77],[0,8,1,2,4,7,21,36,33,12,34,10,54,19,23,38,6,16,48,53,5,123,94,90,100,84,89,99]),([w72,w8,w0,w3,w16,w77,w99],[0,8,17,1,2,7,5,37,36,34,10,19,15,38,4,6,48,53,44,113,86,123,90,100,84,87,88,89]),([w8,w0,w255,w3,w16,w77],[1,6,7,8,23,9,5,21,2,10,31,12,22,91,90,89,82,86,93])]
noncomputable def s12_G7x27 : List StP :=[([w160,w8,w128,w0,w3,w16],[0,1,8,9,20,4,17,31,6,7,13,19,33,11,23,37,10,3,2,55,44,34,94,87,86,96]),([w144,w8,w118,w3,w16,w77],[0,1,8,4,5,30,21,2,7,9,10,48,22,19,6,49,41,93,96,94,82,85])]
noncomputable def s12_G7x28 : List StP :=[([w11,w8,w79,w3,w16,w77],[0,1,6,7,32,8,9,21,4,5,22,30,31,33,15,59,23,41,89,91,88,93]),([w11,w8,w0,w3,w16,w48,w77],[0,6,7,2,5,9,10,31,24,22,15,1,32,4,8,51,41,120,100,84,90,113,130,97,91,86,89,96,132,107]),([w181,w8,w0,w3,w16,w77],[0,1,4,5,6,7,8,9,21,18,10,12,31,2,87,91,82,84]),([w137,w8,w0,w3,w16,w48,w77],[0,2,46,10,9,4,7,33,22,19,23,34,1,6,16,8,51,5,96,120,90,99,134,88,123]),([w256,w8,w0,w3,w16,w77],[1,2,3,4,5,8,10,37,34,9,11,6,88,94,96]),([w8,w0,w118,w3,w156,w16,w77],[0,4,8,17,5,30,2,7,48,19,10,22,26,1,6,49,41,93,96,94,86]),([w8,w142,w3,w16,w77],[0,1,2,3,4,5,8,7,60,29,9,11,12,87,90,94,85,96,148]),([w8,w3,w93,w16,w77],[0,1,2,4,5,8,7,9,21,31,19,22,44,12,10,85,94,96,111,87,149])]
noncomputable def s12_G7x29 : List StP :=[([w117,w171,w8,w0,w3,w16,w77],[0,1,6,5,8,22,53,3,13,10,14,9,12,15,2,28,4,16,7,11,113,84,93,114,90]),([w113,w8,w0,w3,w16,w48,w77],[0,2,4,46,5,10,9,24,33,22,6,51,12,21,90,86,106,122,119,82,87,113,120]),([w257,w8,w0,w3,w16,w77],[1,4,5,6,7,8,9,46,11,10,12,31,3,2,86,94,90,96]),([w8,w258,w0,w3,w16,w77],[1,2,4,8,10,46,26,15,7,13,22,33,11,9,6,96,93,94,95]),([w8,w0,w116,w3,w16,w77],[0,1,4,5,6,7,8,9,48,10,46,12,2,47,11,90,100,113,87,89,123,82,93,104]),([w8,w0,w3,w16,w48,w77,w99],[0,2,7,5,9,10,46,22,19,15,34,1,4,6,8,51,44,86,120,90,84,147,113,88,93,96,79,107])]
noncomputable def s12_G7x30 : List StP :=[([w160,w8,w0,w3,w76,w16],[0,1,4,5,9,20,8,3,6,7,11,19,14,18,24,2,25,13,89,94,88,93]),([w105,w100,w8,w0,w3,w77],[0,2,4,46,5,1,26,25,13,8,10,11,14,3,6,51,21,90,96,84,89,128]),([w8,w27,w0,w3,w16,w77],[1,4,5,6,7,8,9,17,3,12,10,36,2,89,93,84,87,82,90]),([w8,w0,w116,w3,w16,w48,w77],[0,4,6,7,5,48,9,10,33,24,46,1,2,8,51,90,107,82,86,96,104,120,113,123]),([w8,w0,w3,w16,w259,w77],[1,2,3,4,5,7,9,21,29,12,17,6,8,68,90,96,112])]
noncomputable def s12_D7 : BTree StP :=(BN (BN (BN (BN (BN (BL s12_G7x0) (BN (BL s12_G7x1) (BL s12_G7x2))) (BN (BN (BL s12_G7x3) (BL s12_G7x4)) (BN (BL s12_G7x5) (BL s12_G7x6)))) (BN (BL s12_G7x7) (BN (BL s12_G7x8) (BL s12_G7x9)))) (BN (BN (BN (BN (BL s12_G7x10) (BL s12_G7x11)) (BL s12_G7x12)) (BN (BN (BL s12_G7x13) (BL s12_G7x14)) (BN (BL s12_G7x15) (BL s12_G7x16)))) (BN (BN (BL s12_G7x17) (BN (BL s12_G7x18) (BL s12_G7x19))) (BL s12_G7x20)))) (BN (BN (BL s12_G7x21) (BN (BL s12_G7x22) (BN (BL s12_G7x23) (BN (BL s12_G7x24) (BL s12_G7x25))))) (BN (BN (BL s12_G7x26) (BN (BL s12_G7x27) (BL s12_G7x28))) (BN (BL s12_G7x29) (BL s12_G7x30)))))
set_option maxHeartbeats 0 in theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x1 : K true s12_T s12_t 6 s12_D6 s12_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x2 : K true s12_T s12_t 6 s12_D6 s12_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x3 : K true s12_T s12_t 6 s12_D6 s12_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x4 : K true s12_T s12_t 6 s12_D6 s12_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x5 : K true s12_T s12_t 6 s12_D6 s12_G7x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x6 : K true s12_T s12_t 6 s12_D6 s12_G7x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x7 : K true s12_T s12_t 6 s12_D6 s12_G7x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x8 : K true s12_T s12_t 6 s12_D6 s12_G7x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x9 : K true s12_T s12_t 6 s12_D6 s12_G7x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x10 : K true s12_T s12_t 6 s12_D6 s12_G7x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x11 : K true s12_T s12_t 6 s12_D6 s12_G7x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x12 : K true s12_T s12_t 6 s12_D6 s12_G7x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x13 : K true s12_T s12_t 6 s12_D6 s12_G7x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x14 : K true s12_T s12_t 6 s12_D6 s12_G7x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x15 : K true s12_T s12_t 6 s12_D6 s12_G7x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x16 : K true s12_T s12_t 6 s12_D6 s12_G7x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x17 : K true s12_T s12_t 6 s12_D6 s12_G7x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x18 : K true s12_T s12_t 6 s12_D6 s12_G7x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x19 : K true s12_T s12_t 6 s12_D6 s12_G7x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x20 : K true s12_T s12_t 6 s12_D6 s12_G7x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x21 : K true s12_T s12_t 6 s12_D6 s12_G7x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x22 : K true s12_T s12_t 6 s12_D6 s12_G7x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x23 : K true s12_T s12_t 6 s12_D6 s12_G7x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x24 : K true s12_T s12_t 6 s12_D6 s12_G7x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x25 : K true s12_T s12_t 6 s12_D6 s12_G7x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x26 : K true s12_T s12_t 6 s12_D6 s12_G7x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x27 : K true s12_T s12_t 6 s12_D6 s12_G7x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x28 : K true s12_T s12_t 6 s12_D6 s12_G7x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x29 : K true s12_T s12_t 6 s12_D6 s12_G7x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C7x30 : K true s12_T s12_t 6 s12_D6 s12_G7x30 = true := by decide +kernel
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I6 s12_C7x0) (LN (LL s12_B s12_W s12_I6 s12_C7x1) (LL s12_B s12_W s12_I6 s12_C7x2))) (LN (LN (LL s12_B s12_W s12_I6 s12_C7x3) (LL s12_B s12_W s12_I6 s12_C7x4)) (LN (LL s12_B s12_W s12_I6 s12_C7x5) (LL s12_B s12_W s12_I6 s12_C7x6)))) (LN (LL s12_B s12_W s12_I6 s12_C7x7) (LN (LL s12_B s12_W s12_I6 s12_C7x8) (LL s12_B s12_W s12_I6 s12_C7x9)))) (LN (LN (LN (LN (LL s12_B s12_W s12_I6 s12_C7x10) (LL s12_B s12_W s12_I6 s12_C7x11)) (LL s12_B s12_W s12_I6 s12_C7x12)) (LN (LN (LL s12_B s12_W s12_I6 s12_C7x13) (LL s12_B s12_W s12_I6 s12_C7x14)) (LN (LL s12_B s12_W s12_I6 s12_C7x15) (LL s12_B s12_W s12_I6 s12_C7x16)))) (LN (LN (LL s12_B s12_W s12_I6 s12_C7x17) (LN (LL s12_B s12_W s12_I6 s12_C7x18) (LL s12_B s12_W s12_I6 s12_C7x19))) (LL s12_B s12_W s12_I6 s12_C7x20)))) (LN (LN (LL s12_B s12_W s12_I6 s12_C7x21) (LN (LL s12_B s12_W s12_I6 s12_C7x22) (LN (LL s12_B s12_W s12_I6 s12_C7x23) (LN (LL s12_B s12_W s12_I6 s12_C7x24) (LL s12_B s12_W s12_I6 s12_C7x25))))) (LN (LN (LL s12_B s12_W s12_I6 s12_C7x26) (LN (LL s12_B s12_W s12_I6 s12_C7x27) (LL s12_B s12_W s12_I6 s12_C7x28))) (LN (LL s12_B s12_W s12_I6 s12_C7x29) (LL s12_B s12_W s12_I6 s12_C7x30)))))
noncomputable def s12_G8x0 : List StP :=[([w136,w8,w0,w3,w16,w77],[0,1,2,4,9,5,3,6,10,21,22,23,12,24,8,7,25,81,84,89,86,87,79,80,85]),([w177,w8,w0,w3,w16,w77],[0,1,2,3,6,7,26,8,23,5,21,9,4,14,27,82,90,85,88,91,84,79,80,81]),([w14,w8,w0,w3,w16,w77],[0,2,6,7,8,17,3,1,4,15,30,31,10,33,9,35,84,79,88,91,90,80,81,85]),([w8,w79,w0,w3,w16,w77],[0,1,2,6,7,9,3,4,8,22,21,33,12,14,23,43,82,89,88,85,96,79,80,81]),([w8,w0,w6,w3,w16,w77],[0,2,3,6,8,10,7,4,9,37,15,13,11,1,33,45,85,90,79,87,93,103,81]),([w8,w0,w20,w3,w16,w77],[0,1,4,6,9,7,5,2,8,10,46,13,23,12,22,11,47,84,80,96,104,81,85])]
noncomputable def s12_G8x1 : List StP :=[([w160,w8,w0,w3,w16,w77],[0,1,4,5,8,9,7,3,17,18,11,12,10,19,2,6,20,81,80,86,87,88,79,85]),([w42,w8,w0,w3,w16,w77],[0,1,2,3,6,7,9,4,14,13,10,12,17,33,27,8,23,85,89,96,87,98,79,80,81]),([w100,w8,w0,w3,w16,w77],[0,2,3,4,5,6,7,1,10,26,8,9,39,84,79,89,96,101,81,85])]
noncomputable def s12_G8x2 : List StP :=[([w117,w8,w0,w3,w16,w77],[0,1,2,3,8,9,6,10,5,13,14,11,12,15,4,7,16,81,82,83,84,85,79]),([w8,w0,w3,w76,w16,w77],[0,1,2,3,4,5,6,8,9,12,14,11,24,7,10,50,84,94,81,106,93,80,85,89,79]),([w8,w0,w3,w16,w48,w77],[0,2,4,6,7,46,5,10,9,33,24,22,1,8,51,90,79,107,81,85]),([w8,w0,w3,w16,w59,w77],[0,1,2,6,7,9,46,14,23,5,17,22,12,10,4,8,43,85,90,84,108,109,87,93,81]),([w8,w0,w3,w16,w77,w212],[0,2,4,8,10,3,5,6,12,19,48,33,26,11,1,7,52,81,79,87,88,110,90,85])]
noncomputable def s12_G8x3 : List StP :=[([w72,w8,w0,w3,w16,w77],[0,4,6,8,7,17,5,1,2,36,33,13,37,10,9,31,38,90,80,100,79,81,85]),([w213,w8,w0,w3,w16,w77],[0,2,3,4,5,8,17,1,6,9,19,10,7,12,40,90,86,96,79,102,81,85,93]),([w8,w9,w0,w3,w16,w77],[0,1,6,8,9,17,7,5,3,34,41,12,10,15,2,4,42,82,80,84,88,79,81,85]),([w8,w128,w0,w3,w16,w77],[0,1,2,8,10,26,3,4,6,13,18,33,11,23,9,7,5,44,82,87,94,81,85,84,79,80])]
noncomputable def s12_G8x4 : List StP :=[([w171,w8,w0,w3,w16,w77],[0,1,4,5,6,7,26,8,22,10,3,9,2,11,28,90,80,89,92,81,85]),([w105,w8,w0,w3,w16,w77],[0,1,2,4,26,5,3,8,7,29,18,9,14,11,25,6,10,90,93,94,81,95,96,80,85]),([w11,w8,w0,w3,w16,w77],[0,1,6,7,8,9,21,5,2,30,10,31,22,15,4,3,32,85,80,87,93,97,81]),([w137,w8,w0,w3,w16,w77],[0,1,2,3,8,10,30,4,7,21,9,33,19,23,34,6,16,5,85,94,96,99,81,80]),([w8,w0,w118,w3,w16,w77],[0,1,4,8,26,17,5,2,7,9,22,19,10,48,6,41,49,93,80,96,105,81,85]),([w8,w0,w3,w16,w77,w99],[0,1,2,8,10,26,3,7,5,19,11,9,34,15,4,6,44,85,81,111,86,79,80]),([w8,w0,w3,w16,w77,w226],[0,1,2,3,4,5,9,7,10,29,21,12,6,8,50,81,90,86,96,112,87,88,79,85])]
noncomputable def s12_D8 : BTree StP :=(BN (BN (BN (BN (BL s12_G8x0) (BL s12_G8x1)) (BL ([] : List StP))) (BN (BL s12_G8x2) (BL s12_G8x3))) (BL s12_G8x4))
set_option maxHeartbeats 0 in theorem s12_C8x0 : K true s12_T s12_t 7 s12_D7 s12_G8x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C8x1 : K true s12_T s12_t 7 s12_D7 s12_G8x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C8x2 : K true s12_T s12_t 7 s12_D7 s12_G8x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C8x3 : K true s12_T s12_t 7 s12_D7 s12_G8x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s12_C8x4 : K true s12_T s12_t 7 s12_D7 s12_G8x4 = true := by decide +kernel
theorem s12_I8 : LevelNT true s12_T 8 s12_D8 := (LN (LN (LN (LN (LL s12_B s12_W s12_I7 s12_C8x0) (LL s12_B s12_W s12_I7 s12_C8x1)) levelEmpty) (LN (LL s12_B s12_W s12_I7 s12_C8x2) (LL s12_B s12_W s12_I7 s12_C8x3))) (LL s12_B s12_W s12_I7 s12_C8x4))
noncomputable def s12_G9x0 : List StP :=[([w8,w0,w3,w16,w77],[0,1,2,3,4,5,6,7,8,9,10,11,12,79,80])]
noncomputable def s12_D9 : BTree StP :=(BL s12_G9x0)
set_option maxHeartbeats 0 in theorem s12_C9x0 : K true s12_T s12_t 8 s12_D8 s12_G9x0 = true := by decide +kernel
theorem s12_I9 : LevelNT true s12_T 9 s12_D9 := (LL s12_B s12_W s12_I8 s12_C9x0)
theorem s12_L : LowN true s12_R s12_T 10 := lowSearchT s12_B s12_I9 48 (rfl)
def s13_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  intro s hs; cases hs
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,5,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D0 : BTree StP := BL []
theorem s13_I0 : LevelNT true s13_T 0 s13_D0 := levelEmpty
noncomputable def s13_G1x0 : List StP :=[([w260,w0],[1,5]),([w8,w261],[1,2])]
noncomputable def s13_D1 : BTree StP :=(BL s13_G1x0)
set_option maxHeartbeats 0 in theorem s13_C1x0 : K true s13_T s13_t 0 s13_D0 s13_G1x0 = true := by decide +kernel
theorem s13_I1 : LevelNT true s13_T 1 s13_D1 := (LL s13_B s13_W s13_I0 s13_C1x0)
noncomputable def s13_G2x0 : List StP :=[([w4,w8,w0],[0,3,4,1,5]),([w10,w8,w0],[0,1,2,3,5]),([w29,w8,w0],[3,4,2]),([w8,w9,w0],[1,2,4])]
noncomputable def s13_D2 : BTree StP :=(BL s13_G2x0)
set_option maxHeartbeats 0 in theorem s13_C2x0 : K true s13_T s13_t 1 s13_D1 s13_G2x0 = true := by decide +kernel
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := (LL s13_B s13_W s13_I1 s13_C2x0)
noncomputable def s13_G3x0 : List StP :=[([w8,w0,w3],[0,1,2,3,4,5])]
noncomputable def s13_D3 : BTree StP :=(BL s13_G3x0)
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := by decide +kernel
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 63 (rfl)
def s14_T : Nat := 0xacacacacacacacacacacacacacacacac
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  intro s hs; cases hs
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,4,s14_C.map (mkCut true s14_Z),(RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (2,6)) (RL (3,1)))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D1 : BTree StP := BL []
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := levelEmpty
noncomputable def s14_G2x0 : List StP :=[([w8,w0,w3],[1,2,3,4])]
noncomputable def s14_D2 : BTree StP :=(BL s14_G2x0)
set_option maxHeartbeats 0 in theorem s14_C2x0 : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := by decide +kernel
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LL s14_B s14_W s14_I1 s14_C2x0)
theorem s14_L : LowN true s14_R s14_T 3 := lowSearchT s14_B s14_I2 63 (rfl)
def s15_T : Nat := 0x1bb81bb81bb81bb81bb81bb81bb81bb8
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[2,3,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[3,1,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,3,[2,1,0]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,2,1])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s15_B s1_B s1_L rfl,mkSlice (w:=0) s15_B s13_B s13_L rfl,mkSliceN (w:=4) s15_B s14_B s14_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,mkSliceN (w:=8) s15_B s14_B s14_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,0,1)]))) (RL (3,[]))) (RN (RL (4,[])) (RL (1,[(0,0,2)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,2)]))) (RL (5,[]))) (RN (RL (2,[])) (RL (1,[(0,1,2)])))))
def s15_t : Tabs := (10,28,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RL (3,1)) (RL (3,15))) (RN (RL (7,15)) (RL (4,2)))) (RN (RN (RL (4,0)) (RL (7,1))) (RL (4,6)))) (RN (RN (RN (RL (3,2)) (RL (8,10))) (RN (RL (11,10)) (RL (9,10)))) (RN (RN (RL (5,13)) (RL (3,6))) (RL (9,1))))) (RN (RN (RN (RN (RL (12,14)) (RL (5,0))) (RN (RL (5,1)) (RL (7,13)))) (RN (RN (RL (11,15)) (RL (4,14))) (RL (7,6)))) (RN (RN (RN (RL (12,13)) (RL (3,0))) (RN (RL (4,13)) (RL (5,6)))) (RN (RN (RL (8,0)) (RL (3,10))) (RL (9,13)))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0 : List StP :=[([w31,w8,w0,w51],[1,13,5,10,3]),([w60,w8,w0,w20],[3,4,17,7,25]),([w262,w0,w3,w16],[3,4,5,6,13,19]),([w26,w17,w3,w16],[5,6,7,8,20]),([w263,w18,w3,w16],[5,16,26,8,20]),([w8,w264,w3,w16],[1,2,3,5,16,27])]
noncomputable def s15_D3 : BTree StP :=(BL s15_G3x0)
set_option maxHeartbeats 0 in theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := by decide +kernel
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
noncomputable def s15_G4x0 : List StP :=[([w171,w4,w8,w0,w16],[1,13,8,15,5,3,18,10,7,14,19]),([w171,w42,w8,w0,w3],[3,4,1,13,17,14,16,5,7,19]),([w265,w8,w0,w3,w16],[1,2,5,16,8,15,3]),([w266,w8,w0,w3,w16],[0,1,5,6,7,8,19,14,30])]
noncomputable def s15_G4x1 : List StP :=[([w60,w8,w0,w3,w16],[0,3,4,7,16,9,6,13]),([w25,w8,w0,w3,w16],[1,2,5,6,7,9,8,3]),([w26,w8,w0,w3,w16],[5,6,13,7,8,1,3,26,27,37]),([w8,w0,w267,w3,w16],[3,4,9,8,16,6,1]),([w8,w0,w2,w3,w16],[3,4,5,6,7,9,13]),([w8,w0,w17,w3,w16],[3,5,6,7,8,9,1,28,4,35]),([w8,w17,w3,w16],[0,1,2,3,5,6,7,8,28,11,35])]
noncomputable def s15_G4x2 : List StP :=[([w4,w11,w8,w0,w16],[7,1,19,8,5,15,3,25,18,10,4]),([w29,w8,w0,w46,w16],[7,8,25,3,1,5,10,14,26,6,35,29]),([w29,w8,w0,w16,w51],[1,19,3,11,16,10,7,14,8,6,33]),([w26,w0,w3,w16],[0,3,4,5,6,13,7,19,8,9,35]),([w24,w8,w0,w3,w51],[1,13,3,14,7,5,12,26,15,16,33])]
noncomputable def s15_G4x3 : List StP :=[([w31,w8,w0,w3,w16],[0,1,2,5,8,10,15,3]),([w8,w0,w20,w3,w59],[3,4,5,19,2,8,1,17,7,15,31])]
noncomputable def s15_G4x4 : List StP :=[([w36,w8,w0,w3,w16],[1,2,5,6,9,8,3]),([w37,w8,w0,w3,w16],[1,2,5,7,8,10,3]),([w24,w8,w0,w3,w59],[5,6,3,19,1,7,26,8,11,36,29]),([w263,w8,w0,w3,w16],[5,6,13,9,8,1,3,28,38]),([w263,w0,w3,w16],[0,3,4,5,6,13,9,8,19,36]),([w8,w0,w268,w3,w16],[3,4,5,6,9,8,13]),([w8,w0,w18,w3,w16],[3,5,6,9,8,1,27,4,36]),([w8,w18,w3,w16],[0,1,2,3,5,16,26,8,14,27,36])]
noncomputable def s15_G4x5 : List StP :=[([w8,w0,w23,w3,w16],[3,4,5,6,7,9,1])]
noncomputable def s15_G4x6 : List StP :=[([w58,w32,w8,w0,w3],[1,13,5,10,8,3,12,19,15,16,11]),([w58,w42,w8,w0,w3],[5,1,13,10,8,3,12,7,19,16,4]),([w32,w11,w8,w0,w16],[3,4,1,19,17,7,11,25,8,16]),([w8,w0,w20,w46,w16],[3,4,25,2,5,1,17,18,8,16,31]),([w8,w0,w20,w51],[0,1,2,3,4,5,7,10,9,17,31,33]),([w8,w0,w3,w269,w16],[0,3,5,6,9,8,4,1,29])]
noncomputable def s15_D4 : BTree StP :=(BN (BN (BN (BL s15_G4x0) (BL s15_G4x1)) (BL s15_G4x2)) (BN (BN (BL ([] : List StP)) (BN (BN (BL s15_G4x3) (BL s15_G4x4)) (BL s15_G4x5))) (BL s15_G4x6)))
set_option maxHeartbeats 0 in theorem s15_C4x0 : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x1 : K true s15_T s15_t 3 s15_D3 s15_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x2 : K true s15_T s15_t 3 s15_D3 s15_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x3 : K true s15_T s15_t 3 s15_D3 s15_G4x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x4 : K true s15_T s15_t 3 s15_D3 s15_G4x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x5 : K true s15_T s15_t 3 s15_D3 s15_G4x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C4x6 : K true s15_T s15_t 3 s15_D3 s15_G4x6 = true := by decide +kernel
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LN (LN (LN (LL s15_B s15_W s15_I3 s15_C4x0) (LL s15_B s15_W s15_I3 s15_C4x1)) (LL s15_B s15_W s15_I3 s15_C4x2)) (LN (LN levelEmpty (LN (LN (LL s15_B s15_W s15_I3 s15_C4x3) (LL s15_B s15_W s15_I3 s15_C4x4)) (LL s15_B s15_W s15_I3 s15_C4x5))) (LL s15_B s15_W s15_I3 s15_C4x6)))
noncomputable def s15_G5x0 : List StP :=[([w171,w8,w0,w3,w16],[0,1,3,4,2,8,6,13,14,15,16,5,7,17,31,33,29,30]),([w4,w8,w0,w3,w16],[0,1,2,7,8,5,14,15,4,9,3,10,18,32,29,30,31,34]),([w11,w8,w0,w3,w16],[0,3,4,7,8,1,6,19,9,5,13,21,33,30,29,31,34]),([w29,w8,w0,w3,w16],[0,1,7,8,2,3,5,9,11,10,14,23,33,29,30,31,34,35]),([w8,w0,w3,w46,w16],[0,3,7,8,4,13,6,9,2,1,5,25,32,30,29,31,34,37]),([w8,w0,w3,w16,w51],[0,1,2,3,4,7,16,9,6,5,8,31,32,29,30])]
noncomputable def s15_G5x1 : List StP :=[([w58,w8,w0,w3,w16],[0,1,2,5,6,8,4,10,11,3,7,12,31,29,30,32,33]),([w32,w8,w0,w3,w16],[0,1,3,4,2,5,7,11,19,10,9,17,8,16,32,34,29,30]),([w5,w8,w0,w3,w16],[5,7,8,16,13,3,19,14,9,11,6,1,4,20,29,30,31,32,33,34]),([w42,w8,w0,w3,w16],[0,3,4,5,16,1,9,13,6,7,19,22,34,30,29,32,33]),([w24,w8,w0,w3,w16],[0,1,5,6,2,3,8,14,7,11,24,34,29,30,32,33,36]),([w8,w0,w20,w3,w16],[0,1,2,3,4,5,8,10,15,7,16,33,34,29,30]),([w8,w0,w3,w16,w59],[0,3,5,6,4,9,19,2,1,7,26,31,30,29,32,33,38])]
noncomputable def s15_D5 : BTree StP :=(BN (BL s15_G5x0) (BL s15_G5x1))
set_option maxHeartbeats 0 in theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s15_C5x1 : K true s15_T s15_t 4 s15_D4 s15_G5x1 = true := by decide +kernel
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LN (LL s15_B s15_W s15_I4 s15_C5x0) (LL s15_B s15_W s15_I4 s15_C5x1))
noncomputable def s15_G6x0 : List StP :=[([w8,w0,w3,w16],[0,1,2,3,4,5,6,7,8,9,29,30])]
noncomputable def s15_D6 : BTree StP :=(BL s15_G6x0)
set_option maxHeartbeats 0 in theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := by decide +kernel
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LL s15_B s15_W s15_I5 s15_C6x0)
theorem s15_L : LowN true s15_R s15_T 7 := lowSearchT s15_B s15_I6 5 (rfl)
def s16_T : Nat := 0x8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := []
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  intro s hs; cases hs
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s16_t : Tabs := (0,6,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RL (1,0)) (RL (2,0))) (RL (1,5))) (RN (RN (RL (7,6)) (RL (7,5))) (RL (2,6)))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D2 : BTree StP := BL []
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := levelEmpty
noncomputable def s16_G3x0 : List StP :=[([w8,w0,w3],[1,2,3,4,5,6])]
noncomputable def s16_D3 : BTree StP :=(BL s16_G3x0)
set_option maxHeartbeats 0 in theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := by decide +kernel
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
theorem s16_L : LowN true s16_R s16_T 4 := lowSearchT s16_B s16_I3 63 (rfl)
def s17_T : Nat := 0x88e088e088e088e088e088e088e088e0
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s17_B s16_B s16_L rfl,mkSlice (w:=1) s17_B s14_B s14_L rfl,mkSlice (w:=2) s17_B s14_B s14_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s17_t : Tabs := (3,14,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RL (5,1)) (RL (6,14))) (RN (RL (6,4)) (RL (5,12)))) (RN (RN (RL (11,10)) (RL (11,1))) (RL (11,3)))) (RN (RN (RN (RL (5,4)) (RL (11,2))) (RN (RL (11,9)) (RL (6,12)))) (RN (RN (RL (5,13)) (RL (7,3))) (RL (6,2))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D1 : BTree StP := BL []
theorem s17_I1 : LevelNT true s17_T 1 s17_D1 := levelEmpty
noncomputable def s17_G2x0 : List StP :=[([w171,w270,w0],[1,8,2,10]),([w171,w8,w271],[1,8,2,10])]
noncomputable def s17_D2 : BTree StP :=(BL s17_G2x0)
set_option maxHeartbeats 0 in theorem s17_C2x0 : K true s17_T s17_t 1 s17_D1 s17_G2x0 = true := by decide +kernel
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := (LL s17_B s17_W s17_I1 s17_C2x0)
noncomputable def s17_G3x0 : List StP :=[([w58,w171,w8,w0],[0,1,8,5,6,2,11]),([w177,w171,w8,w0],[0,1,8,2,3,5,10]),([w171,w24,w8,w0],[5,6,1,8,4,10]),([w171,w8,w79,w0],[2,3,1,8,9,11]),([w248,w8,w0,w16],[1,2,3,4,7,8]),([w15,w8,w0,w16],[1,2,3,5,6,4,7]),([w270,w0,w3,w16],[0,1,2,3,4,8,9]),([w8,w271,w3,w16],[0,1,2,3,4,8,9])]
noncomputable def s17_D3 : BTree StP :=(BL s17_G3x0)
set_option maxHeartbeats 0 in theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := by decide +kernel
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LL s17_B s17_W s17_I2 s17_C3x0)
noncomputable def s17_G4x0 : List StP :=[([w58,w8,w0,w3,w16],[0,1,5,8,6,9,2,4,3,10,17]),([w177,w8,w0,w3,w16],[0,1,2,8,3,4,5,9,6,11,16]),([w171,w8,w0,w16],[0,2,3,5,6,1,8,7,4,15]),([w272,w8,w0,w3,w16],[1,4,7,8,2,12,5,9,6,3,16]),([w24,w8,w0,w3,w16],[0,1,5,6,2,9,4,8,3,13,15]),([w8,w79,w0,w3,w16],[0,1,2,3,4,8,5,9,6,14,15])]
noncomputable def s17_D4 : BTree StP :=(BL s17_G4x0)
set_option maxHeartbeats 0 in theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := by decide +kernel
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
noncomputable def s17_G5x0 : List StP :=[([w8,w0,w3,w16],[0,1,2,3,4,5,6,7,8,9,15,16,17])]
noncomputable def s17_D5 : BTree StP :=(BL s17_G5x0)
set_option maxHeartbeats 0 in theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := by decide +kernel
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 5 (rfl)
def s18_T : Nat := 0x18181818181818181818181818181818
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := []
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  intro s hs; cases hs
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s18_t : Tabs := (0,9,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RL (3,1)) (RL (3,5))) (RL (3,7))) (RN (RL (3,2)) (RL (3,0)))) (RN (RN (RL (4,6)) (RL (4,0))) (RN (RL (4,5)) (RL (3,6))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D1 : BTree StP := BL []
theorem s18_I1 : LevelNT true s18_T 1 s18_D1 := levelEmpty
noncomputable def s18_G2x0 : List StP :=[([w26,w0,w3],[3,4,9,5,6]),([w8,w0,w43],[1,2,3,8,6]),([w8,w0,w1],[3,4,1,5,6]),([w8,w17,w3],[1,2,3,9,6])]
noncomputable def s18_G2x1 : List StP :=[([w10,w11,w8],[3,4,9]),([w8,w273,w3],[1,2,8,5,6]),([w8,w0,w274],[1,2,3,5,6]),([w0,w13,w3],[1,3,4,9,6])]
noncomputable def s18_G2x2 : List StP :=[([w4,w72,w0],[1,2,8]),([w275,w0,w3],[1,2,3,4]),([w64,w8,w3],[7,4,1,2]),([w28,w8,w3],[1,2,3,4]),([w62,w0,w3],[7,2,3,4]),([w272,w6,w3],[5,6,7]),([w8,w12,w0],[1,3,4,9,6])]
noncomputable def s18_D2 : BTree StP :=(BN (BL s18_G2x0) (BN (BL s18_G2x1) (BL s18_G2x2)))
set_option maxHeartbeats 0 in theorem s18_C2x0 : K true s18_T s18_t 1 s18_D1 s18_G2x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C2x1 : K true s18_T s18_t 1 s18_D1 s18_G2x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C2x2 : K true s18_T s18_t 1 s18_D1 s18_G2x2 = true := by decide +kernel
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := (LN (LL s18_B s18_W s18_I1 s18_C2x0) (LN (LL s18_B s18_W s18_I1 s18_C2x1) (LL s18_B s18_W s18_I1 s18_C2x2)))
noncomputable def s18_G3x0 : List StP :=[([w4,w8,w0,w3],[0,1,2,3,5,6,4]),([w11,w8,w0,w3],[0,3,4,1,5,6,2]),([w29,w8,w0,w3],[0,1,2,3,5,6,4,8]),([w8,w0,w3,w46],[0,3,4,1,9,5,6,2])]
noncomputable def s18_G3x1 : List StP :=[([w10,w8,w0,w3],[0,3,4,1,5,6,2]),([w5,w8,w0,w3],[0,5,6,1,3,4,2,7]),([w14,w8,w0,w3],[0,5,6,7,1,3,4,2]),([w72,w8,w0,w3],[0,1,2,3,5,6,4]),([w272,w8,w0,w3],[0,5,6,1,3,4,2]),([w8,w9,w0,w3],[0,3,4,1,5,6,2,9]),([w8,w0,w6,w3],[0,5,6,1,3,4,2]),([w8,w0,w3,w7],[0,1,2,3,8,5,6,4])]
noncomputable def s18_D3 : BTree StP :=(BN (BL s18_G3x0) (BL s18_G3x1))
set_option maxHeartbeats 0 in theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s18_C3x1 : K true s18_T s18_t 2 s18_D2 s18_G3x1 = true := by decide +kernel
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LN (LL s18_B s18_W s18_I2 s18_C3x0) (LL s18_B s18_W s18_I2 s18_C3x1))
noncomputable def s18_G4x0 : List StP :=[([w8,w0,w3],[0,1,2,3,4,5,6])]
noncomputable def s18_D4 : BTree StP :=(BL s18_G4x0)
set_option maxHeartbeats 0 in theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := by decide +kernel
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
theorem s18_L : LowN true s18_R s18_T 5 := lowSearchT s18_B s18_I4 63 (rfl)
def s19_T : Nat := 0x1bb8b8fc1bb8b8fc1bb8b8fc1bb8b8fc
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,1,2,4]),(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[3,4,1,0]),(0x5050505050505050505050505050505,5,[3,4,1]),(0x22222222222222222222222222222222,4,[2,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[3,4,0]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4]),(0x33003300330033003300330033003300,4,[2,4,0]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0x33330000333300003333000033330000,4,[2,3,0]),(0x550055005500550055005500550055,3,[2,1,4]),(0xf000f000f000f000f000f000f000f000,3,[4,1,0]),(0xf000f000f000f000f000f000f000f00,3,[0,4,1]),(0x5555000055550000555500005555,3,[2,1,3]),(0xf0f00000f0f00000f0f00000f0f00000,3,[3,1,0]),(0xf0f00000f0f00000f0f00000f0f0000,3,[0,3,1]),(0xff000000ff000000ff000000ff000000,3,[2,1,0]),(0xff000000ff000000ff000000ff0000,3,[0,2,1]),(0xff000000ff000000ff000000ff00,3,[0,2,1])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s19_B s15_B s15_L rfl,mkSlice (w:=16) s19_B s15_B s15_L rfl,mkSliceN (w:=4) s19_B s17_B s17_L rfl,mkSlice (w:=0) s19_B s18_B s18_L rfl,mkSlice (w:=1) s19_B s2_B s2_L rfl,mkSliceN (w:=6) s19_B s16_B s16_L rfl,mkSlice (w:=9) s19_B s1_B s1_L rfl,mkSlice (w:=8) s19_B s13_B s13_L rfl,mkSlice (w:=17) s19_B s1_B s1_L rfl,mkSlice (w:=16) s19_B s13_B s13_L rfl,mkSlice (w:=0) s19_B s4_B s4_L rfl,mkSliceN (w:=12) s19_B s14_B s14_L rfl,mkSlice (w:=8) s19_B s14_B s14_L rfl,mkSlice (w:=0) s19_B s4_B s4_L rfl,mkSliceN (w:=20) s19_B s14_B s14_L rfl,mkSlice (w:=16) s19_B s14_B s14_L rfl,mkSliceN (w:=24) s19_B s14_B s14_L rfl,mkSlice (w:=16) s19_B s14_B s14_L rfl,mkSlice (w:=8) s19_B s14_B s14_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(0,0,2),(1,1,2)]))) (RN (RL (10,[])) (RL (3,[(0,0,2),(2,1,3)])))) (RN (RN (RL (7,[])) (RL (0,[(1,0,1)]))) (RN (RL (1,[(3,0,2),(3,1,3)])) (RL (0,[(0,2,3),(1,1,4)]))))) (RN (RN (RN (RL (0,[(2,1,2)])) (RL (3,[(1,0,2)]))) (RN (RL (1,[(3,0,1),(3,2,3)])) (RL (3,[(3,1,2)])))) (RN (RN (RL (1,[(0,0,2)])) (RL (7,[(0,1,2)]))) (RL (7,[(0,0,2)]))))) (RN (RN (RN (RN (RL (0,[(2,0,2)])) (RL (3,[(2,0,1)]))) (RN (RL (4,[(0,1,2)])) (RL (8,[(1,0,2)])))) (RN (RN (RL (8,[])) (RL (0,[(1,2,3)]))) (RL (0,[(3,0,2),(3,1,3)])))) (RN (RN (RN (RL (0,[(2,0,1)])) (RL (0,[(0,0,2),(1,1,4)]))) (RN (RL (0,[(3,0,1),(3,2,3)])) (RL (0,[(2,2,3),(1,1,4)])))) (RN (RN (RL (0,[(0,2,3)])) (RL (2,[(2,1,3),(2,0,4)]))) (RL (12,[])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,1,2),(0,0,4)]))) (RN (RL (0,[(2,0,3)])) (RL (2,[(2,1,3),(2,2,3)])))) (RN (RN (RL (9,[])) (RL (14,[]))) (RL (7,[(2,1,2)])))) (RN (RN (RN (RL (1,[(3,2,3)])) (RL (3,[(1,1,2)]))) (RN (RL (2,[(2,1,3)])) (RL (0,[(1,1,3),(0,0,4)])))) (RN (RN (RL (0,[(0,0,3)])) (RL (1,[(3,1,3),(2,2,3)]))) (RL (1,[(3,0,3),(1,1,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,2),(1,1,4)]))) (RN (RL (0,[(2,2,3)])) (RL (0,[(0,0,3),(1,1,3)])))) (RN (RN (RL (6,[])) (RL (6,[(1,0,1)]))) (RL (9,[(2,1,2)])))) (RN (RN (RN (RL (0,[(3,1,2)])) (RL (1,[(0,0,3),(1,1,4)]))) (RN (RL (3,[(0,0,2)])) (RL (0,[(1,1,2),(0,2,3)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (3,[(0,1,2),(2,0,3)]))) (RL (1,[(0,0,2),(0,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(0,0,2),(1,1,2)]))) (RN (RL (3,[(0,0,1)])) (RL (2,[(2,0,3),(2,2,3)])))) (RN (RN (RL (1,[(3,1,3)])) (RL (11,[]))) (RN (RL (3,[(2,0,2)])) (RL (0,[(0,2,3),(1,2,3),(3,1,5)]))))) (RN (RN (RN (RL (1,[(2,1,2)])) (RL (1,[(3,2,3),(1,1,4)]))) (RN (RL (2,[(2,2,3)])) (RL (3,[(3,0,2)])))) (RN (RN (RL (1,[(0,0,3)])) (RL (0,[(3,1,3),(2,2,3)]))) (RL (9,[(0,0,2)]))))) (RN (RN (RN (RN (RL (1,[(2,0,2)])) (RL (3,[(3,0,1)]))) (RN (RL (2,[(0,0,1)])) (RL (1,[(0,0,3),(1,1,3)])))) (RN (RN (RL (0,[(3,0,2)])) (RL (0,[(1,1,3)]))) (RL (3,[(2,1,2)])))) (RN (RN (RN (RL (1,[(2,0,1)])) (RL (1,[(0,0,2),(1,1,4)]))) (RN (RL (2,[(2,0,3)])) (RL (0,[(1,1,3),(0,2,3)])))) (RN (RN (RL (0,[(1,1,2)])) (RL (2,[(2,0,3),(2,1,4)]))) (RL (15,[])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (1,[(1,1,2),(0,0,4)]))) (RN (RL (13,[])) (RL (6,[(1,0,2)])))) (RN (RN (RL (0,[(3,1,3)])) (RL (1,[(1,1,3)]))) (RL (1,[(0,0,2),(3,1,3)])))) (RN (RN (RN (RL (0,[(3,2,3)])) (RL (0,[(3,2,3),(1,1,4)]))) (RN (RL (17,[])) (RL (0,[(2,0,3),(1,1,4)])))) (RN (RN (RL (1,[(0,2,3)])) (RL (0,[(3,1,2),(3,2,3)]))) (RL (0,[(3,0,3),(1,1,2)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(2,0,2),(1,1,4)]))) (RN (RL (18,[])) (RL (3,[(1,0,1)])))) (RN (RN (RL (0,[(0,0,2)])) (RL (8,[(1,0,1)]))) (RL (0,[(0,0,2),(3,1,3)])))) (RN (RN (RN (RL (1,[(3,1,2)])) (RL (0,[(0,0,3),(1,1,4)]))) (RN (RL (3,[(0,1,2)])) (RL (0,[(0,2,3),(1,2,3)])))) (RN (RN (RL (16,[])) (RL (0,[(1,2,3),(3,1,4)]))) (RL (0,[(0,0,2),(0,1,3)]))))))))
def s19_t : Tabs := (114,73,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (11,31))) (RL (23,31))) (RN (RL (12,8)) (RL (4,16)))) (RN (RN (RN (RL (28,29)) (RL (25,26))) (RL (2,1))) (RN (RL (6,14)) (RL (27,29))))) (RN (RN (RN (RN (RL (13,29)) (RL (24,18))) (RL (24,8))) (RN (RL (25,29)) (RL (28,31)))) (RN (RN (RL (11,9)) (RL (12,10))) (RN (RL (19,17)) (RL (23,29)))))) (RN (RN (RN (RN (RN (RL (21,29)) (RL (28,8))) (RL (15,31))) (RN (RL (23,22)) (RL (24,26)))) (RN (RN (RL (3,1)) (RL (3,10))) (RN (RL (2,14)) (RL (21,22))))) (RN (RN (RN (RN (RL (27,31)) (RL (24,17))) (RL (24,16))) (RN (RL (20,22)) (RL (27,18)))) (RN (RN (RL (25,9)) (RL (2,16))) (RN (RL (2,22)) (RL (21,31))))))) (RN (RN (RN (RN (RN (RN (RL (2,10)) (RL (19,31))) (RL (4,14))) (RN (RL (20,16)) (RL (27,26)))) (RN (RN (RL (28,30)) (RL (4,1))) (RN (RL (21,17)) (RL (13,14))))) (RN (RN (RN (RN (RL (4,0)) (RL (24,10))) (RL (20,29))) (RN (RL (12,14)) (RL (15,10)))) (RN (RN (RL (15,14)) (RL (2,8))) (RN (RL (13,9)) (RL (15,29)))))) (RN (RN (RN (RN (RN (RL (2,18)) (RL (28,16))) (RL (4,22))) (RN (RL (5,0)) (RL (25,31)))) (RN (RN (RL (19,18)) (RL (3,18))) (RN (RL (6,22)) (RL (20,18))))) (RN (RN (RN (RN (RL (11,10)) (RL (24,9))) (RL (12,29))) (RN (RL (6,0)) (RL (27,10)))) (RN (RN (RL (25,17)) (RL (4,8))) (RN (RL (3,0)) (RL (13,31)))))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0 : List StP :=[([w276,w14,w39,w77],[2,39,4,37,1,32,8]),([w276,w14,w277,w16],[2,39,4,37,1,32,8])]
noncomputable def s19_D3 : BTree StP :=(BL s19_G3x0)
set_option maxHeartbeats 0 in theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := by decide +kernel
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
noncomputable def s19_G4x0 : List StP :=[([w276,w14,w29,w16,w77],[0,2,4,32,37,39,21,1,8,58,81]),([w276,w39,w8,w0,w77],[0,2,16,4,15,6,66,8,45]),([w276,w277,w8,w0,w16],[0,2,16,4,15,6,65,8,45]),([w14,w278,w46,w16,w77],[2,4,32,8,50,66,1,13,29,37,39,21,81]),([w14,w39,w46,w76,w77],[0,2,57,32,8,50,29,1,13,5,66]),([w14,w277,w46,w76,w16],[0,4,57,32,8,2,65,1,13,29,12,3,50]),([w14,w279,w46,w16,w77],[4,65,32,13,8,12,1,2,29]),([w14,w280,w46,w16,w77],[2,66,32,8,29,12,1,4,13])]
noncomputable def s19_D4 : BTree StP :=(BL s19_G4x0)
set_option maxHeartbeats 0 in theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := by decide +kernel
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_C4x0)
noncomputable def s19_G5x0 : List StP :=[([w192,w8,w281,w3,w16,w77],[2,4,6,8,37,21,39,73,1,12,51,9,76,77]),([w282,w8,w0,w16,w77],[1,2,4,6,7,8,19,51,65,66,11,25,28,67,68,9]),([w14,w279,w0,w3,w16,w77],[0,4,40,6,32,8,19,13,17,1,2]),([w283,w8,w0,w3,w16,w77],[4,5,6,7,22,29,12,9,2,3,33]),([w8,w284,w0,w3,w76,w77],[2,6,7,34,12,51,4,33,39,1,43,35,110,174]),([w8,w285,w0,w3,w16,w77],[2,4,6,7,8,37,39,51,12,1,50,76,162])]
noncomputable def s19_G5x1 : List StP :=[([w286,w8,w17,w3,w16,w77],[2,4,6,8,15,16,57,50,1,51,9,76,77]),([w287,w8,w0,w3,w16,w77],[2,3,4,5,6,8,9,51,10,21,76]),([w288,w8,w3,w16,w77],[1,2,63,4,64,6,21,8,19,10,11,50]),([w14,w278,w0,w3,w16,w77],[0,6,2,38,4,40,9,32,8,1,54,37,39,50,53,76]),([w14,w39,w0,w3,w76,w77],[0,2,9,6,4,38,32,8,19,1,49,5,29,66,61,50]),([w14,w277,w46,w16,w77],[0,2,39,32,8,12,29,65,57,13,1,4,131,76,172]),([w289,w0,w203,w3,w16,w77],[32,10,8,19,2,4,6,9,48,49,40,38,15,21]),([w290,w0,w3,w16,w77],[1,10,2,4,6,8,19,40,38,7,30,72,71,9])]
noncomputable def s19_G5x2 : List StP :=[([w291,w8,w0,w203,w16,w77],[8,9,2,1,6,4,21,7,48,49,13,65,45,29,12,66,187]),([w100,w292,w0,w3,w76],[1,10,2,9,4,6,35,16,21,28,17,7,94,90]),([w8,w6,w3,w16,w293,w77],[2,4,11,6,21,8,22,59,23,1,25,28,9,90]),([w8,w6,w294,w76,w16,w77],[11,8,45,21,51,73,2,4,65,12,66,60,9,90])]
noncomputable def s19_G5x3 : List StP :=[([w14,w295,w3,w16,w296,w77],[6,21,2,4,8,19,32,1,13,62,29,61,73,81,162]),([w14,w281,w3,w76,w16,w77],[6,21,8,32,9,19,73,1,2,4,62,61,162]),([w100,w213,w0,w3,w76,w297],[1,10,2,4,25,28,5,6,40,38,15,21,105,106]),([w298,w8,w0,w16,w296,w77],[2,4,6,7,8,51,35,1,5,62,12,3,61,110,76,173]),([w189,w8,w0,w23,w3,w77],[2,3,4,5,6,7,8,1,13,39,69,81])]
noncomputable def s19_G5x4 : List StP :=[([w14,w39,w46,w16,w77],[0,4,37,32,8,12,13,66,57,29,1,2,130,76,171]),([w278,w8,w0,w46,w16,w77],[0,8,2,4,6,45,5,7,30,3,1,18,37,39,50,57,81]),([w39,w8,w0,w46,w76,w77],[0,2,8,4,66,6,45,7,60,26,50,1,17,5,3]),([w299,w8,w0,w3,w16,w77],[2,3,6,7,13,23,8,9,4,5,35]),([w279,w8,w0,w46,w16,w77],[0,4,8,5,6,45,30,12,60,1,2,18]),([w300,w8,w0,w3,w76,w16],[4,8,22,18,7,2,5,23,37,44,62,3,160,110]),([w295,w8,w0,w294,w16,w77],[6,7,45,2,4,8,12,60,65,66,37,50,162,77]),([w8,w258,w0,w301,w3,w16],[2,3,4,5,6,7,8,1,29,37,70,81])]
noncomputable def s19_G5x5 : List StP :=[([w276,w29,w8,w0,w16,w77],[0,2,4,6,45,15,16,21,8,1,54,50,57,81]),([w302,w8,w0,w3,w16,w77],[1,2,3,4,5,8,9,22,6,21,7]),([w14,w277,w0,w3,w76,w16],[0,4,9,6,2,40,32,8,1,48,13,65,54,62,12,3,50]),([w14,w29,w46,w76,w16,w77],[0,2,4,32,8,57,50,1,20,13,58,5,29,12,3,76,77,130]),([w14,w300,w3,w16,w77],[2,32,8,23,40,18,9,3,37,57,39,131,160]),([w303,w8,w0,w3,w76,w16],[4,6,7,36,8,51,2,35,37,1,44,33,110,162])]
noncomputable def s19_G5x6 : List StP :=[([w276,w14,w8,w3,w16,w77],[0,2,4,11,21,15,16,22,51,9,27,31,32,8,77]),([w276,w8,w6,w3,w16,w77],[2,4,11,21,8,22,59,37,39,51,41,27,31,9,77]),([w14,w304,w3,w16,w77],[4,32,17,22,12,38,9,5,39,57,37,130,161]),([w14,w17,w3,w76,w16,w77],[6,57,8,32,9,59,50,1,2,4,5,3,130]),([w213,w305,w0,w3,w76],[1,10,2,4,9,6,40,21,35,25,18,15,7,96,92]),([w280,w8,w0,w46,w16,w77],[0,2,8,3,6,45,26,12,60,1,4,17]),([w304,w8,w0,w3,w76,w77],[2,17,7,22,12,51,4,3,39,1,43,5,161,110])]
noncomputable def s19_G5x7 : List StP :=[([w14,w280,w0,w3,w16,w77],[0,2,38,6,32,8,19,29,18,1,4]),([w277,w8,w0,w46,w76,w16],[0,4,8,2,65,6,45,7,30,60,1,40,5,12,18,3])]
noncomputable def s19_D5 : BTree StP :=(BN (BN (BN (BN (BL s19_G5x0) (BL s19_G5x1)) (BL s19_G5x2)) (BN (BL s19_G5x3) (BL s19_G5x4))) (BN (BL s19_G5x5) (BN (BL s19_G5x6) (BL s19_G5x7))))
set_option maxHeartbeats 0 in theorem s19_C5x0 : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C5x1 : K true s19_T s19_t 4 s19_D4 s19_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C5x2 : K true s19_T s19_t 4 s19_D4 s19_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C5x3 : K true s19_T s19_t 4 s19_D4 s19_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C5x4 : K true s19_T s19_t 4 s19_D4 s19_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C5x5 : K true s19_T s19_t 4 s19_D4 s19_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C5x6 : K true s19_T s19_t 4 s19_D4 s19_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C5x7 : K true s19_T s19_t 4 s19_D4 s19_G5x7 = true := by decide +kernel
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LN (LN (LN (LN (LL s19_B s19_W s19_I4 s19_C5x0) (LL s19_B s19_W s19_I4 s19_C5x1)) (LL s19_B s19_W s19_I4 s19_C5x2)) (LN (LL s19_B s19_W s19_I4 s19_C5x3) (LL s19_B s19_W s19_I4 s19_C5x4))) (LN (LL s19_B s19_W s19_I4 s19_C5x5) (LN (LL s19_B s19_W s19_I4 s19_C5x6) (LL s19_B s19_W s19_I4 s19_C5x7))))
noncomputable def s19_G6x0 : List StP :=[([w306,w8,w0,w3,w16,w77],[1,4,6,8,19,15,13,30,3,23,39,28,18,33,9,2,156,113,142]),([w10,w8,w6,w3,w76,w16,w77],[0,6,21,11,8,22,59,23,2,4,50,10,1,25,28,5,3,57,9,90]),([w307,w8,w0,w3,w16,w77],[1,4,5,6,8,19,21,13,33,39,23,7,2,106,113,81]),([w8,w308,w0,w3,w16],[1,2,3,4,5,6,7,8,9,13,23,12,81,90,92]),([w8,w0,w3,w309,w76,w16,w77],[6,7,8,10,2,4,9,1,35,12,33,106,90,109,94,186])]
noncomputable def s19_G6x1 : List StP :=[([w192,w295,w8,w0,w3,w16,w77],[0,6,7,2,4,8,37,39,51,12,1,5,3,50,162,76]),([w310,w8,w0,w3,w16,w77],[2,4,11,10,6,8,9,7,37,39,30,12,25,28,94,76,77,81]),([w272,w189,w0,w3,w16,w77],[4,6,7,40,8,19,1,22,39,9,35,23,2,32,106,96]),([w8,w0,w311,w3,w16,w77],[1,4,6,7,8,15,19,13,3,23,39,28,9,2,117,77,106]),([w8,w0,w312,w3,w16,w77],[1,6,7,8,2,4,19,13,37,23,39,50,25,28,5,3,51,106,76,94,77,81]),([w8,w0,w313,w3,w16,w77],[1,4,6,7,8,35,19,39,29,23,37,46,2,13,106,77,94]),([w8,w0,w190,w3,w76,w77],[1,2,6,7,8,4,39,19,13,23,50,25,28,5,69,106,94,77,90]),([w8,w0,w274,w76,w16,w77],[11,10,6,7,54,9,2,4,19,5,3,94,90,111])]
noncomputable def s19_G6x2 : List StP :=[([w192,w8,w0,w203,w3,w16,w77],[8,9,2,4,6,16,37,51,10,1,48,49,5,3,21,76,77,111]),([w314,w8,w209,w0,w3,w16,w77],[1,12,9,2,28,6,5,13,17,29,4,31,18,23,3,90,106]),([w100,w8,w0,w301,w3,w16,w77],[0,4,6,5,7,29,51,12,3,17,33,1,2,8,38,81,135,76]),([w8,w0,w315,w3,w16,w77],[1,4,5,6,7,8,19,39,29,23,16,46,2,13,106,77,117])]
noncomputable def s19_G6x3 : List StP :=[([w314,w8,w258,w0,w3,w16],[0,1,2,28,8,3,37,6,29,12,5,22,30,16,14,31,18,109,94,106,143,167]),([w316,w8,w0,w3,w16,w77],[1,4,5,6,8,19,13,7,33,39,17,23,9,2,135,113]),([w14,w8,w0,w317,w3,w16,w77],[4,5,6,39,11,30,9,13,1,2,32,8,16,155,106,142,81,115]),([w318,w0,w3,w16,w77],[2,38,4,5,32,10,6,8,19,7,9,81,76,94]),([w319,w0,w3,w16,w77],[2,3,4,40,32,10,6,8,19,7,9,81,76,94]),([w320,w0,w3,w16,w77],[41,53,2,4,6,8,35,19,3,21,5,33,7,9,77,81,90]),([w279,w8,w0,w3,w16,w77],[0,1,4,5,6,8,19,13,30,39,23,18,16,2,135,113,106])]
noncomputable def s19_G6x4 : List StP :=[([w14,w8,w3,w76,w16,w296,w77],[0,6,21,9,51,2,4,11,1,13,8,62,29,61,10,173,106,81,174]),([w278,w8,w0,w3,w16,w77],[0,1,6,8,10,2,3,4,5,19,30,50,11,18,37,39,21,106,107,77,81,109]),([w39,w8,w0,w3,w76,w77],[0,1,2,6,8,10,4,3,19,26,11,25,50,28,17,33,5,66,106,92,109,107,117]),([w321,w8,w0,w3,w16,w77],[1,6,28,12,3,37,10,39,19,17,11,5,30,33,50,135,119,77,81,94,177]),([w322,w8,w0,w3,w16,w77],[1,6,8,21,10,9,2,4,33,35,11,12,7,5,3,106,90,107]),([w305,w8,w0,w3,w76,w77],[0,1,2,6,12,21,10,9,4,33,11,25,28,7,5,92,106,76]),([w8,w0,w323,w3,w16,w77],[1,6,7,8,2,3,4,5,51,9,50,11,22,12,35,33,106,77,81,109]),([w8,w0,w324,w3,w16,w77],[1,4,6,7,8,35,19,51,3,11,5,23,9,2,106,77,117]),([w8,w0,w40,w3,w76,w77],[1,2,6,7,8,9,51,4,3,11,25,28,23,5,106,90,92,76,77]),([w8,w0,w325,w3,w16,w77],[1,6,7,28,8,3,19,29,35,39,51,5,23,9,135,77,76,81]),([w8,w6,w3,w76,w16,w296,w77],[6,21,11,8,51,2,4,73,41,13,62,29,12,61,9,106,81,109,173])]
noncomputable def s19_G6x5 : List StP :=[([w192,w326,w8,w0,w3,w16,w77],[0,8,2,3,9,4,5,6,51,10,50,1,37,39,21,77,107]),([w327,w8,w0,w3,w16,w77],[1,4,6,8,19,15,7,13,3,17,23,28,33,9,2,156,113,106]),([w328,w8,w0,w16,w77],[2,16,4,15,6,7,24,57,8,19,9,77,76,90]),([w329,w8,w0,w3,w16,w77],[2,3,4,5,11,6,8,9,51,26,17,134,77,92,109,115]),([w330,w8,w0,w3,w16,w77],[2,3,4,5,11,6,12,9,51,30,18,135,77,90,106,115]),([w289,w0,w3,w16,w77],[2,38,4,40,32,10,6,8,19,7,9,81,77,94]),([w8,w0,w3,w16,w331,w77],[1,2,4,8,30,9,10,7,25,28,12,11,26,94,105,110,77,76])]
noncomputable def s19_G6x6 : List StP :=[([w224,w210,w0,w3,w16,w77],[0,1,6,10,8,2,4,19,40,38,7,50,9,11,30,37,39,106,81,94]),([w224,w100,w0,w3,w76,w77],[1,6,10,2,9,4,12,7,38,55,11,30,28,17,19,43,3,37,105,94,110,74]),([w62,w29,w0,w16,w77],[2,3,4,5,32,10,20,7,6,50,54,81,76,94]),([w8,w332,w0,w3,w16,w77],[1,6,7,8,9,2,4,13,23,12,25,28,5,3,51,106,90,76,77])]
noncomputable def s19_G6x7 : List StP :=[([w192,w333,w8,w3,w16,w77],[0,6,8,21,1,9,2,63,4,64,22,29,51,12,10,5,3,90,106]),([w14,w39,w0,w3,w16,w77],[0,4,6,37,32,8,19,38,9,13,17,28,29,18,33,1,2,130,76]),([w100,w272,w0,w3,w76,w77],[0,6,7,2,9,1,10,4,38,12,33,28,17,19,16,32,43,5,106,128]),([w277,w8,w0,w46,w16,w77],[0,2,16,8,6,45,65,7,12,60,18,30,5,1,4,76,81,116,131,139]),([w8,w334,w0,w3,w16,w77],[1,6,7,8,2,4,51,19,50,11,25,28,22,5,3,106,94,110,77,76]),([w8,w0,w41,w3,w76,w77],[1,2,6,7,8,10,4,3,19,11,50,25,28,16,5,106,90,92,77])]
noncomputable def s19_G6x8 : List StP :=[([w8,w128,w0,w3,w76,w16,w297],[8,1,4,2,9,22,25,28,5,12,6,36,62,3,37,21,105,109]),([w8,w0,w3,w335,w16,w77],[1,2,6,7,8,19,10,33,37,11,39,15,9,4,113,77,109]),([w8,w0,w3,w336,w16,w77],[1,2,6,7,8,5,19,10,33,37,11,35,39,9,155,121])]
noncomputable def s19_G6x9 : List StP :=[([w11,w8,w0,w317,w16,w77],[4,5,8,1,6,13,30,12,39,7,9,29,18,16,2,45,77,135,76]),([w213,w8,w0,w3,w76,w16,w297],[0,1,10,8,4,2,25,28,14,5,32,44,6,40,3,15,21,105,106]),([w8,w0,w3,w16,w293,w77],[0,2,4,6,7,8,22,19,51,25,28,23,9,90,105,110,76,77])]
noncomputable def s19_G6x10 : List StP :=[([w326,w11,w8,w0,w76,w16,w77],[8,1,51,6,50,2,26,4,32,48,65,45,12,66,21,105,134,135,165]),([w213,w8,w0,w3,w45,w16,w77],[1,6,7,10,8,5,39,16,18,15,2,4,32,40,12,117,155,106]),([w8,w128,w0,w3,w44,w16,w77],[6,14,12,1,5,22,17,15,16,2,47,4,32,29,155,106,76,109]),([w8,w0,w203,w46,w76,w16,w77],[8,45,6,9,10,2,26,1,4,17,12,60,37,39,21,105,155,156,184]),([w8,w0,w337,w76,w16,w77],[1,6,7,8,10,9,2,4,12,11,5,3,105,107,90]),([w8,w0,w294,w76,w16,w77],[0,6,7,8,45,9,2,51,4,12,60,50,65,66,105,90,111,110]),([w8,w338,w17,w3,w16,w77],[2,6,57,8,59,3,1,37,13,22,39,15,47,4,29,109,77,106,134,151])]
noncomputable def s19_G6x11 : List StP :=[([w246,w326,w8,w0,w16,w77],[0,1,8,2,4,6,51,19,30,21,65,66,11,28,22,50,25,18,7,9,67,68,37,39,106,105,77]),([w210,w8,w0,w3,w16,w296,w77],[0,6,7,2,4,8,51,35,1,5,62,12,3,61,50,173,106,77,175,176]),([w100,w8,w0,w3,w76,w296,w77],[0,6,7,2,12,4,51,33,1,43,48,35,3,61,55,110,92,106,174]),([w8,w0,w70,w3,w76,w16,w77],[8,30,22,7,2,4,19,10,50,1,27,5,23,3,9,53,110,77,94]),([w8,w0,w339,w3,w76,w16,w77],[6,7,8,51,2,4,50,1,5,12,3,9,53,110,77,94])]
noncomputable def s19_G6x12 : List StP :=[([w28,w8,w46,w16,w77],[2,16,4,15,8,6,45,21,57,12,60,9,1,81,90,115]),([w8,w12,w0,w76,w16,w77],[1,6,7,8,9,51,2,4,12,11,5,3,90,107,92]),([w8,w0,w3,w340,w76,w16],[1,4,6,8,10,9,2,15,30,28,19,11,25,18,3,106,77,90,113,107,111]),([w8,w0,w341,w76,w16,w77],[1,6,7,8,51,9,2,4,12,11,25,28,5,3,106,94,110,77,107])]
noncomputable def s19_G6x13 : List StP :=[([w62,w0,w3,w76,w16,w77],[32,10,20,8,7,9,2,4,12,25,28,5,3,94,110,77,76,96]),([w289,w0,w3,w76,w16,w77],[0,32,10,6,8,7,9,2,4,12,25,28,40,38,94,105,110,77]),([w213,w8,w0,w23,w3,w16,w77],[0,2,6,3,7,13,51,8,5,35,18,1,4,40,12,81,134,76]),([w298,w8,w0,w76,w16,w77],[0,1,6,7,8,51,19,2,4,50,11,25,28,22,5,3,106,94,110,107]),([w8,w0,w342,w3,w16,w77],[1,2,6,7,8,16,19,29,5,22,37,25,9,4,113,77,109]),([w8,w0,w343,w3,w76,w16,w77],[6,7,8,9,2,4,51,1,5,12,3,113,90,106,147]),([w8,w0,w344,w3,w16,w77],[1,2,6,7,8,19,33,37,13,22,39,47,4,29,109,77,96]),([w8,w0,w203,w16,w297,w77],[0,1,8,10,9,2,4,6,30,21,28,12,11,25,18,7,5,3,106,105,109,185]),([w8,w0,w3,w345,w16,w77],[1,6,7,8,10,9,2,4,16,15,11,25,28,12,5,3,106,76,81,109]),([w8,w0,w3,w346,w16,w77],[1,4,6,7,8,35,10,19,39,11,37,16,9,2,117,77,106]),([w8,w0,w3,w45,w76,w77],[1,2,6,7,8,9,10,4,39,12,11,25,28,16,5,117,77,90,94,106])]
noncomputable def s19_G6x14 : List StP :=[([w206,w8,w0,w20,w3,w77],[1,2,4,5,8,9,22,6,33,16,29,26,12,48,17,90,106,109]),([w14,w277,w0,w3,w16,w77],[0,2,6,39,32,8,40,9,12,29,18,25,14,13,17,35,1,4,131,76]),([w14,w295,w0,w3,w76,w16,w77],[0,6,7,32,8,19,2,4,1,13,29,37,39,50,9,94,96,105,162]),([w295,w8,w0,w3,w16,w296,w77],[0,6,7,2,4,8,51,12,1,35,33,37,70,39,69,50,94,109,77,81,90,175]),([w347,w0,w3,w76,w16,w77],[1,6,7,8,10,9,2,4,12,25,28,35,33,106,105,109,180]),([w8,w348,w0,w3,w77],[1,2,3,4,5,6,7,8,9,13,23,12,81,90,92])]
noncomputable def s19_G6x15 : List StP :=[([w72,w8,w115,w0,w3,w16,w77],[1,4,22,35,8,30,12,26,28,29,3,2,6,20,14,106,113]),([w213,w8,w0,w3,w46,w76,w16],[0,2,5,4,8,22,7,15,23,1,27,44,6,28,45,40,54,62,3,160,90,106,110]),([w8,w0,w349,w3,w76,w16,w77],[6,7,8,9,2,4,11,1,13,35,29,12,33,105,90,92,181]),([w8,w0,w281,w3,w76,w16,w77],[0,6,7,8,2,4,50,1,35,12,33,9,73,113,105,117,77,152]),([w8,w0,w3,w350,w16,w77],[1,6,8,10,9,2,4,16,15,30,28,11,25,12,18,5,3,21,106,77,107,81,109,111]),([w8,w0,w3,w44,w76,w77],[1,2,6,14,10,4,16,12,9,26,25,11,28,17,5,106,77,92,109,117,107,111]),([w8,w281,w3,w76,w16,w77],[0,1,6,21,8,10,19,2,4,73,11,25,28,62,61,106,113,77,152,76])]
noncomputable def s19_G6x16 : List StP :=[([w42,w189,w8,w0,w3,w77],[2,4,5,6,8,21,1,39,19,33,29,23,7,34,13,71,106,81,109,166]),([w206,w24,w8,w0,w3,w77],[1,2,4,5,6,21,13,12,33,23,39,25,19,7,43,8,106,81,109,168]),([w351,w8,w3,w76,w16,w77],[1,6,8,21,10,9,2,4,12,11,25,28,5,3,106,90,107]),([w277,w8,w79,w0,w3,w16,w77],[6,8,5,12,1,3,29,18,39,35,46,2,4,42,13,60,106,135,109,116]),([w295,w0,w3,w16,w127,w77],[0,1,6,7,10,2,4,8,19,72,71,50,9,25,28,5,3,106,94]),([w8,w195,w3,w16,w296,w77],[0,6,7,8,1,2,4,62,19,13,61,23,51,50,10,35,33,105,106]),([w8,w79,w3,w76,w296,w77],[6,7,8,9,2,4,10,1,29,61,69,28,23,34,35,3,105,106]),([w8,w0,w352,w3,w16,w77],[1,2,6,7,8,19,33,51,5,11,22,3,9,4,109,77,113]),([w8,w0,w353,w3,w16,w77],[1,6,7,25,8,5,9,33,51,37,11,22,12,3,134,77,76,81]),([w8,w0,w251,w3,w76,w16],[1,4,6,7,8,2,37,19,13,29,50,25,28,22,3,70,109,94,77,92]),([w8,w0,w3,w354,w76,w16],[1,4,6,7,8,10,9,2,37,12,11,25,28,15,3,113,77,90,109,92]),([w8,w0,w3,w16,w355,w77],[1,2,4,6,7,50,35,10,33,9,8,105,106,76,90])]
noncomputable def s19_G6x17 : List StP :=[([w192,w8,w6,w3,w76,w16,w77],[0,6,21,8,2,4,50,51,11,1,13,5,29,12,3,9,106,77,90,109]),([w32,w189,w8,w0,w3,w77],[0,1,4,25,8,19,5,39,6,13,3,23,26,15,27,17,106,96,109,142,166]),([w14,w8,w3,w16,w296,w77],[2,4,6,62,11,61,21,9,51,13,29,10,1,8,77,173,92,76]),([w8,w0,w203,w3,w16,w296,w77],[0,8,2,4,6,51,9,10,1,48,49,35,12,33,37,70,39,69,21,76,183,105,106]),([w8,w0,w3,w356,w16,w77],[1,6,8,21,10,9,2,4,12,11,25,28,5,3,106,90,111]),([w8,w0,w3,w16,w357,w77],[2,4,11,10,6,7,50,9,25,28,8,5,3,56,55,105,94,90,76,77])]
noncomputable def s19_G6x18 : List StP :=[([w246,w8,w128,w0,w3,w76,w16],[8,1,4,2,19,22,25,28,37,9,6,36,5,39,21,67,70,105]),([w42,w277,w8,w0,w3,w16,w77],[6,8,5,1,2,30,29,12,18,35,4,34,13,60,3,33,90,106,76,94]),([w28,w8,w3,w76,w16,w77],[1,6,8,21,10,9,2,4,12,11,25,28,5,3,106,90,107]),([w213,w305,w0,w3,w16,w77],[0,1,10,6,8,33,40,12,9,21,35,14,18,15,7,2,4,117,96]),([w292,w8,w0,w3,w76,w16],[0,1,4,6,8,21,10,9,2,35,11,25,28,7,3,90,106,76]),([w8,w258,w0,w3,w46,w16,w77],[2,8,3,37,22,19,7,23,16,1,4,6,45,161,109,167,76])]
noncomputable def s19_G6x19 : List StP :=[([w132,w8,w0,w46,w16,w77],[4,15,8,6,45,30,12,60,66,7,9,18,3,1,2,156,76,81]),([w39,w8,w128,w0,w3,w16,w77],[6,8,19,1,5,13,17,3,37,33,2,47,4,45,29,109,134,106,119]),([w39,w8,w0,w46,w16,w77],[0,4,15,8,6,45,66,7,12,60,17,26,3,1,2,76,81,119,130,138]),([w358,w8,w0,w3,w16,w77],[1,6,25,8,5,39,10,37,14,18,11,3,35,26,50,134,116,77,81,96,177])]
noncomputable def s19_G6x20 : List StP :=[([w14,w29,w46,w16,w77],[0,2,4,5,3,32,8,12,57,13,29,37,39,1,20,58,76,130,115,131,77]),([w300,w8,w0,w3,w16,w77],[0,2,8,22,5,18,16,7,37,23,25,14,35,51,12,81,178,105,106,141]),([w8,w128,w17,w3,w16,w77],[2,6,7,8,19,1,33,5,37,13,22,39,4,29,109,77,106,134,151]),([w8,w0,w359,w3,w16,w77],[1,2,6,7,5,14,16,12,29,15,22,25,37,9,109,77,90,106,145])]
noncomputable def s19_G6x21 : List StP :=[([w137,w39,w8,w0,w3,w16,w77],[6,8,3,1,4,19,13,17,18,33,2,36,45,5,35,29,92,109,76,96]),([w137,w8,w211,w0,w3,w16,w77],[6,8,21,1,4,25,13,35,12,2,36,22,5,29,96,106]),([w14,w29,w0,w3,w76,w16,w77],[0,32,6,2,4,8,9,50,1,48,49,20,13,5,14,29,12,3,76,77,130,111]),([w213,w272,w0,w3,w76,w16],[0,6,7,4,9,1,10,2,40,8,35,25,14,18,15,32,44,3,106,96]),([w277,w8,w0,w3,w76,w16],[0,1,4,6,8,10,2,5,30,12,11,28,50,25,14,35,18,65,3,106,90,113,107]),([w8,w0,w3,w16,w360,w77],[1,2,4,6,7,14,15,16,10,9,11,25,28,19,50,105,106]),([w8,w0,w3,w16,w361,w77],[1,2,3,4,5,6,7,8,9,10,11,12,105,106])]
noncomputable def s19_G6x22 : List StP :=[([w362,w8,w0,w3,w16,w77],[1,2,3,6,8,9,23,26,35,37,13,7,12,4,134,117]),([w280,w8,w0,w3,w16,w77],[0,1,2,3,6,8,19,29,26,37,22,17,15,4,134,117,109]),([w26,w128,w0,w3,w16,w77],[2,6,7,8,3,19,1,5,22,33,37,9,47,4,23,109,130,77])]
noncomputable def s19_G6x23 : List StP :=[([w363,w8,w0,w3,w16,w77],[1,2,6,8,19,16,29,26,5,22,37,25,17,35,9,4,155,117,143]),([w32,w8,w253,w0,w3,w16,w77],[1,8,9,4,25,6,3,29,18,13,2,27,17,22,5,92,109]),([w364,w8,w0,w3,w16,w77],[1,2,3,6,8,19,21,29,35,37,22,7,4,109,117,81]),([w42,w8,w249,w0,w3,w16,w77],[6,8,21,1,2,28,29,12,33,4,34,13,23,3,94,109]),([w100,w8,w0,w3,w354,w16,w77],[1,6,7,10,12,3,37,15,17,16,2,4,32,8,38,113,156,109]),([w29,w8,w0,w46,w76,w16,w77],[0,8,45,2,4,6,7,50,10,1,17,30,5,54,12,18,60,3,76,77,90,94,138]),([w8,w79,w0,w3,w340,w16,w77],[6,8,19,1,3,23,18,15,16,46,2,4,32,13,156,109,76,106]),([w8,w0,w3,w16,w365,w77],[1,2,3,4,5,8,21,9,10,11,12,7,6,105,107,77,81])]
noncomputable def s19_G6x24 : List StP :=[([w224,w213,w0,w3,w76,w16],[1,6,10,2,4,9,8,7,40,56,11,30,25,14,18,44,5,39,105,96,110,75]),([w175,w366,w8,w0,w3,w16],[1,2,3,4,6,21,29,8,35,22,37,28,14,7,44,12,106,81,170]),([w26,w0,w3,w76,w16,w77],[1,6,7,8,10,9,2,4,12,25,28,5,3,106,130,77,140,76]),([w24,w253,w0,w3,w16,w77],[1,6,7,2,8,9,39,4,12,29,13,25,28,22,19,5,38,96,81]),([w8,w0,w367,w3,w76,w16],[1,4,6,7,8,10,2,5,19,11,50,25,28,15,3,106,110,90]),([w8,w0,w338,w3,w16,w77],[1,2,3,6,7,8,19,37,13,22,15,47,4,29,109,77,113])]
noncomputable def s19_G6x25 : List StP :=[([w368,w8,w0,w3,w16,w77],[1,2,6,8,19,16,7,29,5,22,18,25,35,9,4,155,117,106]),([w14,w213,w3,w46,w16,w77],[0,2,39,57,8,23,40,9,32,15,25,13,29,1,4,6,81,76,160,172]),([w14,w8,w0,w3,w369,w16,w77],[2,3,6,37,11,26,9,29,1,4,32,8,15,156,109,143,81,115]),([w8,w0,w225,w3,w76,w16],[1,4,6,7,8,2,5,51,19,9,11,25,28,22,3,109,90,92,76,77]),([w8,w0,w370,w3,w16,w77],[1,2,3,6,7,8,5,19,37,13,35,22,29,109,81,150,106,151]),([w8,w0,w3,w371,w16,w77],[1,4,6,7,8,3,35,10,12,39,9,11,33,37,156,120])]
noncomputable def s19_G6x26 : List StP :=[([w11,w8,w0,w369,w16,w77],[2,3,8,9,1,6,29,26,37,7,13,17,12,15,4,45,77,134,76]),([w14,w29,w0,w46,w16,w77],[2,4,5,3,7,6,8,12,9,17,18,37,39,32,20,45,54,76,130,77,131]),([w72,w8,w0,w244,w3,w16,w77],[1,2,5,23,33,8,30,12,26,25,13,4,6,20,14,109,117]),([w100,w292,w0,w3,w16,w77],[0,1,10,6,8,38,9,21,35,12,33,17,19,16,7,2,4,113,94]),([w8,w0,w372,w3,w76,w16,w77],[8,21,9,2,4,22,7,23,1,27,31,35,12,33,105,90,76,77,92,182])]
noncomputable def s19_G6x27 : List StP :=[([w291,w8,w0,w3,w76,w16,w77],[0,8,21,9,1,2,4,7,27,31,13,22,5,29,12,3,105,90,77,92,169]),([w137,w8,w258,w0,w3,w16],[2,3,4,6,8,21,1,37,35,19,13,22,7,36,29,72,109,81,106,167]),([w175,w8,w0,w118,w3,w16],[1,2,3,4,8,9,23,6,35,15,13,30,12,49,65,92,109,106]),([w14,w8,w3,w46,w76,w16,w77],[0,57,9,2,4,11,22,10,1,27,31,6,13,8,5,29,23,3,107,160,77,161]),([w213,w8,w0,w3,w76,w16,w296],[0,6,7,4,8,2,51,35,1,44,49,5,62,33,56,110,90,106,173]),([w26,w79,w0,w3,w16,w77],[4,6,7,8,5,19,1,3,35,23,39,9,46,2,22,106,131,77]),([w189,w8,w0,w3,w46,w16,w77],[4,8,5,39,22,19,7,23,15,1,2,6,45,160,106,166,76]),([w8,w6,w3,w46,w76,w16,w77],[0,11,57,8,22,2,4,59,10,50,41,27,31,6,13,45,5,29,23,3,9,77,107,160])]
noncomputable def s19_G6x28 : List StP :=[([w14,w100,w3,w46,w16,w77],[0,4,37,57,22,12,38,9,32,16,28,13,29,1,2,6,81,76,161,171]),([w14,w17,w3,w16,w77],[0,2,4,6,37,39,57,8,59,32,9,25,28,1,77,130,131,76]),([w100,w8,w0,w3,w46,w76,w77],[0,2,12,4,3,22,7,16,23,1,31,43,6,25,45,5,38,19,61,161,92,109,110]),([w8,w79,w17,w3,w16,w77],[4,6,7,8,35,1,59,3,39,29,23,37,2,13,106,77,109,135,150]),([w8,w315,w17,w3,w16,w77],[4,6,57,8,5,59,1,39,29,23,37,16,46,2,13,106,77,109,135,150])]
noncomputable def s19_G6x29 : List StP :=[([w276,w8,w0,w3,w16,w77],[0,2,4,8,22,21,15,16,9,51,25,28,12,23,7,6,105,81,76,111]),([w247,w8,w0,w46,w16,w77],[2,16,8,6,45,65,7,26,12,60,9,17,5,1,4,155,76,81]),([w304,w8,w0,w3,w16,w77],[0,4,17,22,12,3,15,7,39,23,28,19,33,51,8,81,179,105,109,140]),([w8,w0,w2,w3,w76,w16,w77],[6,7,8,9,2,4,11,1,13,5,29,12,3,105,106,77,81,109,144]),([w8,w0,w17,w3,w76,w16,w77],[0,6,7,8,2,4,50,1,58,5,12,3,9,106,105,109,150,77,81,151]),([w8,w17,w3,w76,w16,w77],[0,1,6,57,8,10,59,2,4,50,11,25,28,5,3,106,109,77,150,76,151])]
noncomputable def s19_G6x30 : List StP :=[([w246,w8,w195,w0,w3,w16,w77],[8,1,2,4,19,22,25,28,29,21,50,7,6,37,51,77,163,164]),([w246,w8,w79,w0,w3,w76,w77],[8,9,1,2,4,23,25,28,39,14,6,34,3,37,21,68,69,105]),([w272,w258,w0,w3,w16,w77],[2,6,7,38,8,19,1,23,37,9,22,33,4,32,109,94]),([w29,w186,w0,w3,w16,w77],[1,2,3,4,5,6,8,9,13,17,23,12,18,30,14,77,106,94]),([w29,w207,w0,w3,w16,w77],[1,2,3,4,5,6,8,9,13,18,12,22,17,29,30,14,77,109,96]),([w8,w195,w0,w3,w16,w297,w77],[0,8,1,2,3,9,23,4,28,21,50,7,6,35,33,51]),([w8,w79,w0,w3,w76,w297,w77],[8,9,1,2,4,23,25,28,3,6,34,5,61,39,21,105,106])]
noncomputable def s19_G6x31 : List StP :=[([w14,w29,w0,w274,w16,w77],[2,4,5,3,32,6,9,17,18,13,29,37,39,20,8,45,54,76,94,130,77]),([w366,w209,w0,w3,w16,w77],[1,6,7,2,8,4,12,9,37,13,29,25,28,14,23,40,3,94,81]),([w8,w128,w3,w76,w16,w296],[6,7,8,2,4,10,1,19,62,13,70,25,22,50,36,5,33,105,109]),([w8,w0,w373,w3,w16,w77],[1,4,6,7,8,3,15,19,13,16,23,28,39,9,106,77,92,109,144]),([w8,w0,w374,w3,w16,w77],[1,4,5,6,7,8,3,12,39,29,33,14,23,13,106,81,150,92,109])]
noncomputable def s19_G6x32 : List StP :=[([w246,w333,w8,w0,w3,w16,w77],[0,8,1,2,4,19,22,25,28,9,21,7,6,36,37,39,51,163]),([w210,w8,w0,w3,w16,w297,w77],[1,10,8,19,2,3,4,28,21,32,6,50,107,166,167]),([w100,w213,w0,w3,w76],[0,1,10,2,4,6,5,7,25,28,17,35,18,15,40,38,110,106,74,75,107]),([w100,w8,w0,w3,w76,w297,w77],[0,1,10,12,2,4,25,28,19,3,32,43,6,5,38,16,21,105,106])]
noncomputable def s19_D6 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s19_G6x0) (BL s19_G6x1)) (BN (BL s19_G6x2) (BL s19_G6x3))) (BN (BN (BL s19_G6x4) (BL s19_G6x5)) (BN (BL s19_G6x6) (BL s19_G6x7)))) (BN (BL s19_G6x8) (BN (BL s19_G6x9) (BL s19_G6x10)))) (BN (BN (BN (BL s19_G6x11) (BN (BL s19_G6x12) (BL s19_G6x13))) (BN (BN (BL s19_G6x14) (BL s19_G6x15)) (BN (BL s19_G6x16) (BL s19_G6x17)))) (BN (BL s19_G6x18) (BL s19_G6x19)))) (BN (BN (BN (BL s19_G6x20) (BL s19_G6x21)) (BN (BN (BL s19_G6x22) (BL s19_G6x23)) (BN (BL s19_G6x24) (BL s19_G6x25)))) (BN (BN (BN (BL s19_G6x26) (BL s19_G6x27)) (BN (BL s19_G6x28) (BL s19_G6x29))) (BN (BN (BL s19_G6x30) (BL s19_G6x31)) (BL s19_G6x32)))))
set_option maxHeartbeats 0 in theorem s19_C6x0 : K true s19_T s19_t 5 s19_D5 s19_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x1 : K true s19_T s19_t 5 s19_D5 s19_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x2 : K true s19_T s19_t 5 s19_D5 s19_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x3 : K true s19_T s19_t 5 s19_D5 s19_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x4 : K true s19_T s19_t 5 s19_D5 s19_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x5 : K true s19_T s19_t 5 s19_D5 s19_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x6 : K true s19_T s19_t 5 s19_D5 s19_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x7 : K true s19_T s19_t 5 s19_D5 s19_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x8 : K true s19_T s19_t 5 s19_D5 s19_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x9 : K true s19_T s19_t 5 s19_D5 s19_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x10 : K true s19_T s19_t 5 s19_D5 s19_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x11 : K true s19_T s19_t 5 s19_D5 s19_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x12 : K true s19_T s19_t 5 s19_D5 s19_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x13 : K true s19_T s19_t 5 s19_D5 s19_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x14 : K true s19_T s19_t 5 s19_D5 s19_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x15 : K true s19_T s19_t 5 s19_D5 s19_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x16 : K true s19_T s19_t 5 s19_D5 s19_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x17 : K true s19_T s19_t 5 s19_D5 s19_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x18 : K true s19_T s19_t 5 s19_D5 s19_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x19 : K true s19_T s19_t 5 s19_D5 s19_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x20 : K true s19_T s19_t 5 s19_D5 s19_G6x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x21 : K true s19_T s19_t 5 s19_D5 s19_G6x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x22 : K true s19_T s19_t 5 s19_D5 s19_G6x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x23 : K true s19_T s19_t 5 s19_D5 s19_G6x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x24 : K true s19_T s19_t 5 s19_D5 s19_G6x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x25 : K true s19_T s19_t 5 s19_D5 s19_G6x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x26 : K true s19_T s19_t 5 s19_D5 s19_G6x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x27 : K true s19_T s19_t 5 s19_D5 s19_G6x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x28 : K true s19_T s19_t 5 s19_D5 s19_G6x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x29 : K true s19_T s19_t 5 s19_D5 s19_G6x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x30 : K true s19_T s19_t 5 s19_D5 s19_G6x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x31 : K true s19_T s19_t 5 s19_D5 s19_G6x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C6x32 : K true s19_T s19_t 5 s19_D5 s19_G6x32 = true := by decide +kernel
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := (LN (LN (LN (LN (LN (LN (LL s19_B s19_W s19_I5 s19_C6x0) (LL s19_B s19_W s19_I5 s19_C6x1)) (LN (LL s19_B s19_W s19_I5 s19_C6x2) (LL s19_B s19_W s19_I5 s19_C6x3))) (LN (LN (LL s19_B s19_W s19_I5 s19_C6x4) (LL s19_B s19_W s19_I5 s19_C6x5)) (LN (LL s19_B s19_W s19_I5 s19_C6x6) (LL s19_B s19_W s19_I5 s19_C6x7)))) (LN (LL s19_B s19_W s19_I5 s19_C6x8) (LN (LL s19_B s19_W s19_I5 s19_C6x9) (LL s19_B s19_W s19_I5 s19_C6x10)))) (LN (LN (LN (LL s19_B s19_W s19_I5 s19_C6x11) (LN (LL s19_B s19_W s19_I5 s19_C6x12) (LL s19_B s19_W s19_I5 s19_C6x13))) (LN (LN (LL s19_B s19_W s19_I5 s19_C6x14) (LL s19_B s19_W s19_I5 s19_C6x15)) (LN (LL s19_B s19_W s19_I5 s19_C6x16) (LL s19_B s19_W s19_I5 s19_C6x17)))) (LN (LL s19_B s19_W s19_I5 s19_C6x18) (LL s19_B s19_W s19_I5 s19_C6x19)))) (LN (LN (LN (LL s19_B s19_W s19_I5 s19_C6x20) (LL s19_B s19_W s19_I5 s19_C6x21)) (LN (LN (LL s19_B s19_W s19_I5 s19_C6x22) (LL s19_B s19_W s19_I5 s19_C6x23)) (LN (LL s19_B s19_W s19_I5 s19_C6x24) (LL s19_B s19_W s19_I5 s19_C6x25)))) (LN (LN (LN (LL s19_B s19_W s19_I5 s19_C6x26) (LL s19_B s19_W s19_I5 s19_C6x27)) (LN (LL s19_B s19_W s19_I5 s19_C6x28) (LL s19_B s19_W s19_I5 s19_C6x29))) (LN (LN (LL s19_B s19_W s19_I5 s19_C6x30) (LL s19_B s19_W s19_I5 s19_C6x31)) (LL s19_B s19_W s19_I5 s19_C6x32)))))
noncomputable def s19_G7x0 : List StP :=[([w10,w8,w0,w3,w76,w16,w77],[0,8,9,2,4,6,22,21,10,25,28,12,23,1,24,5,3,7,90,107,92,110,111,94,105,106]),([w14,w24,w0,w3,w16,w77],[0,4,5,6,7,2,32,39,12,9,13,19,25,29,1,8,38,96,76,90]),([w189,w8,w0,w3,w16,w77],[0,1,4,5,6,7,8,19,13,39,23,2,96,99,81,77,142]),([w8,w9,w0,w46,w16,w77],[0,2,4,8,15,16,7,6,45,19,21,57,25,28,9,60,1,22,77,76,90]),([w8,w0,w190,w3,w16,w77],[0,1,4,5,6,7,8,19,13,39,23,2,96,77,90,120,92]),([w8,w0,w18,w3,w16,w77],[0,2,4,6,7,8,5,13,39,19,33,37,1,58,9,77,96,152,76])]
noncomputable def s19_G7x1 : List StP :=[([w192,w8,w0,w3,w16,w77],[2,3,4,5,6,8,9,7,51,12,10,1,81,90,92,76,80]),([w193,w8,w0,w3,w16,w77],[0,4,6,5,7,1,12,3,9,13,23,39,33,2,8,22,92,96,76,80,75]),([w194,w8,w0,w3,w16,w77],[4,5,6,7,12,3,9,22,33,39,51,1,92,81,90,76,77]),([w8,w375,w0,w3,w16,w77],[2,3,6,28,15,8,9,29,21,51,12,1,60,7,77,81,90,75]),([w8,w38,w0,w3,w16,w77],[4,5,6,25,16,8,19,13,21,51,9,1,45,7,77,81,90,74]),([w8,w195,w0,w3,w16,w77],[6,7,8,1,2,3,4,5,9,13,23,50,12,35,33,51,81,90,92,76,77]),([w8,w79,w0,w3,w76,w77],[0,6,7,8,9,1,2,4,3,29,39,25,28,23,34,5,61,92,106,75,110,90,94]),([w8,w115,w0,w3,w16,w77],[0,1,4,6,7,8,35,19,13,3,23,39,9,2,92,106,77,76,81,90]),([w8,w0,w197,w3,w16,w77],[1,4,5,6,7,3,13,39,8,23,14,33,50,12,94,81,96,76,77])]
noncomputable def s19_G7x2 : List StP :=[([w198,w8,w0,w3,w16,w77],[2,3,4,5,6,8,9,22,21,12,10,1,52,7,81,76,90,92]),([w314,w100,w8,w0,w3,w16,w77],[0,1,6,28,12,3,51,5,17,19,16,11,22,30,33,2,4,31,8,18,38,94,119,76,90,77,92,106,75]),([w5,w14,w0,w3,w16,w77],[0,2,3,4,5,6,21,32,8,19,53,9,7,1,11,81,76,90]),([w14,w8,w0,w3,w16,w77],[2,3,4,5,6,7,11,9,13,29,1,32,8,81,76,90,92,80]),([w14,w0,w6,w3,w16,w77],[2,4,6,37,39,7,8,19,11,9,25,28,13,29,41,32,81,77,90,76,92]),([w35,w8,w0,w3,w16,w77],[2,3,4,5,6,12,9,7,13,1,92,76,90,80]),([w272,w0,w6,w3,w16,w77],[0,2,4,6,7,37,39,8,19,41,9,35,33,58,59,1,11,81,76,90,92]),([w8,w0,w6,w3,w16,w77],[2,4,6,7,5,3,11,8,19,37,39,13,29,1,41,9,77,94,96]),([w8,w0,w317,w3,w16,w77],[0,1,4,5,6,8,19,10,30,39,11,18,16,9,2,77,106,101,142,81,113,80])]
noncomputable def s19_G7x3 : List StP :=[([w132,w8,w0,w3,w16,w77],[0,1,4,6,8,19,15,13,30,3,23,28,18,33,9,2,76,113,117,84,77,81]),([w134,w8,w0,w3,w16,w77],[1,4,5,6,8,19,21,13,25,23,33,9,2,77,90,76]),([w14,w100,w0,w3,w16,w77],[0,4,6,37,32,12,38,9,7,13,17,19,28,29,33,16,1,2,53,55,94,90,76,74]),([w14,w8,w12,w0,w16,w77],[2,3,4,5,6,7,11,9,13,29,1,32,8,81,76,90,92,80]),([w39,w8,w0,w3,w16,w77],[0,1,4,6,8,19,10,15,3,17,26,11,28,33,2,76,117,92,134,77,97]),([w305,w8,w0,w3,w16,w77],[0,1,4,5,6,12,9,10,21,33,11,7,2,90,76,92]),([w8,w73,w0,w3,w16,w77],[1,4,5,6,7,25,16,13,8,23,50,14,81,76,94]),([w8,w376,w0,w3,w16,w77],[1,2,3,6,7,28,15,13,12,23,50,8,81,76,96]),([w8,w12,w0,w16,w77],[0,1,2,3,4,5,6,7,8,9,13,29,12,76,90,92]),([w8,w0,w40,w3,w16,w77],[0,1,4,6,7,8,15,19,13,3,23,28,9,2,76,117,77,90,92,88]),([w8,w0,w3,w76,w16,w296,w77],[0,6,7,8,2,4,51,9,12,25,28,10,1,35,33,105,90,77,93,107,157,92,94,111])]
noncomputable def s19_G7x4 : List StP :=[([w333,w8,w0,w3,w16,w77],[6,8,21,1,9,2,4,33,22,35,29,12,7,5,3,51,77,106,91,76,81,92]),([w206,w8,w0,w3,w16,w77],[0,1,4,5,6,8,19,21,13,33,23,7,9,2,90,91,81,76,106,77]),([w62,w0,w3,w16,w77],[0,2,3,4,5,32,10,20,8,19,7,9,77,94,76,96,81,80]),([w8,w186,w0,w3,w16,w77],[0,1,2,3,4,5,6,7,13,9,23,8,81,90,94,76,77]),([w8,w207,w0,w3,w16,w77],[0,1,2,3,4,5,6,7,13,9,22,29,8,81,92,96,76,77]),([w8,w0,w23,w3,w16,w77],[0,2,3,4,5,6,7,8,9,13,51,12,1,77,88,146,94,147]),([w8,w0,w301,w3,w16,w77],[0,2,3,4,5,6,7,8,9,29,51,12,1,77,89,148,96,149])]
noncomputable def s19_G7x5 : List StP :=[([w314,w8,w79,w0,w3,w16,w77],[0,8,1,3,6,28,12,29,35,39,30,9,23,5,46,2,4,31,13,18,92,77,76,96,106,94]),([w377,w8,w0,w3,w16,w77],[4,6,5,7,1,2,3,8,19,13,17,23,37,22,39,9,77,94,96]),([w378,w8,w0,w3,w16,w77],[2,6,3,7,1,4,5,8,19,13,18,39,22,29,23,37,9,77,96,94]),([w62,w8,w0,w3,w16,w77],[0,2,3,4,5,11,10,30,26,7,6,20,8,81,76,94,96,80]),([w8,w209,w0,w3,w16,w77],[0,1,4,5,6,7,12,9,13,2,23,25,3,96,92,90,123,77]),([w8,w0,w70,w3,w16,w77],[0,2,3,4,5,8,30,22,7,19,23,26,1,9,53,81,77,94,96,80]),([w8,w0,w379,w3,w16,w77],[2,3,4,5,6,7,8,22,19,51,1,9,53,81,77,86]),([w8,w0,w380,w3,w16,w77],[2,3,4,5,6,7,8,23,19,51,1,9,53,81,77,87]),([w8,w0,w3,w76,w16,w127,w77],[0,1,6,7,10,50,2,4,9,11,25,28,8,5,3,105,106,94,96,76,109])]
noncomputable def s19_G7x6 : List StP :=[([w32,w14,w8,w0,w3,w16,w77],[0,4,5,11,9,6,25,3,13,26,37,29,1,2,27,32,8,17,77,96,76,114,115]),([w314,w14,w8,w0,w3,w16,w77],[0,2,3,11,9,6,28,5,29,30,39,13,1,4,31,32,8,18,77,94,76,118,115]),([w137,w8,w128,w0,w3,w16],[2,6,8,3,7,9,4,35,5,1,37,13,12,22,18,33,47,36,92,77,81,76]),([w210,w8,w0,w3,w16,w77],[1,6,7,10,8,2,3,4,5,19,11,37,39,50,81,94,96,76,80]),([w100,w272,w0,w3,w16,w77],[0,4,6,7,1,10,38,35,9,12,33,37,17,19,16,2,32,8,81,90,76]),([w100,w8,w0,w3,w76,w77],[0,1,6,7,2,12,10,4,3,11,25,28,17,19,33,16,43,5,38,94,110,106,75,107,92,96]),([w381,w8,w0,w3,w16,w77],[1,4,6,8,19,10,7,37,3,17,11,28,33,16,2,94,76,100,77,81]),([w8,w211,w0,w3,w16,w77],[0,1,4,5,6,7,8,19,13,25,23,2,96,76,81,94,77]),([w8,w0,w41,w3,w16,w77],[0,1,4,6,7,8,35,10,19,3,11,5,16,2,81,76,117,92,86])]
noncomputable def s19_G7x7 : List StP :=[([w10,w11,w8,w0,w16,w77],[0,2,3,4,5,8,9,6,24,21,7,52,12,1,22,77,76,90,92]),([w382,w8,w0,w3,w16,w77],[2,3,4,5,6,8,9,7,29,1,90,76,92,80]),([w28,w8,w0,w3,w16,w77],[0,2,3,4,5,6,8,9,21,12,1,52,7,81,76,90,92]),([w28,w8,w3,w16,w77],[0,1,2,3,4,5,6,8,9,10,21,11,12,76,90,92]),([w72,w8,w0,w3,w76,w16,w77],[0,1,10,8,30,2,4,7,25,50,28,11,12,26,6,20,5,14,3,94,107,96,110,77,90,105,106]),([w8,w9,w0,w3,w76,w16,w77],[8,1,6,2,4,19,21,51,9,25,28,11,45,22,5,3,7,90,107,92,77,105,106]),([w8,w261,w0,w3,w16,w77],[2,3,4,5,6,14,11,9,21,13,29,19,1,57,7,77,81,90,80])]
noncomputable def s19_G7x8 : List StP :=[([w210,w8,w0,w3,w76,w16,w77],[0,1,6,7,10,8,19,2,4,11,25,28,5,3,50,106,94,107,110,90,99,100,111]),([w8,w383,w0,w3,w16,w77],[2,4,11,10,6,7,5,3,8,25,28,12,14,81,76,94,96])]
noncomputable def s19_G7x9 : List StP :=[([w10,w14,w8,w3,w16,w77],[2,3,4,5,11,6,22,9,21,23,13,29,32,24,8,7,81,76,90]),([w10,w8,w6,w3,w16,w77],[0,2,4,5,3,6,21,8,19,22,11,23,13,29,37,39,1,7,9,77,76,90,92]),([w326,w8,w0,w3,w76,w16,w77],[0,1,8,6,51,9,2,4,30,50,28,22,12,11,25,18,5,3,21,106,113,111,84,101,77,90,102]),([w8,w128,w0,w20,w3,w16,w77],[0,8,1,5,2,6,19,22,37,16,9,26,11,47,4,48,25,17,29,90,121,101,74,80]),([w8,w0,w3,w7,w76,w16,w77],[1,10,14,30,2,4,9,7,25,28,19,11,26,6,42,8,5,3,94,107,110,77,96]),([w8,w0,w3,w269,w16,w77],[0,2,4,6,7,8,15,16,22,9,25,28,12,10,1,77,76,103,92])]
noncomputable def s19_G7x10 : List StP :=[([w144,w8,w0,w3,w16,w77],[2,3,4,5,6,8,9,23,21,12,10,1,52,7,81,76,92,90]),([w333,w8,w0,w3,w76,w16,w77],[0,6,8,21,9,1,2,4,22,29,12,25,28,7,35,33,51,106,90,77,92,105,107,91,111]),([w14,w8,w0,w274,w16,w77],[0,2,16,4,15,6,7,11,9,13,29,32,45,54,81,90,92,76,115]),([w100,w213,w0,w3,w16,w77],[0,1,10,6,8,3,5,12,7,17,18,14,35,19,33,15,16,2,4,40,38,94,96,81,74]),([w8,w0,w3,w45,w16,w77],[0,1,4,5,6,7,8,19,10,39,11,16,9,2,77,106,90,120,94,117,103]),([w8,w0,w274,w16,w77],[0,2,16,4,15,11,10,6,7,54,19,9,77,94,90,80,76])]
noncomputable def s19_G7x11 : List StP :=[([w224,w8,w0,w3,w76,w16,w77],[0,1,6,7,2,4,9,10,11,30,50,25,28,8,37,39,105,106,107,108,96,90,109,75]),([w42,w8,w79,w0,w3,w77],[4,6,8,9,5,7,2,3,33,1,39,29,17,35,23,46,34,90,77,81,76]),([w137,w29,w8,w0,w3,w16,w77],[0,2,3,1,4,6,8,35,18,13,12,22,17,42,36,30,5,14,29,109,77,92,129,76,106]),([w295,w8,w0,w3,w76,w16,w77],[0,1,6,7,8,10,19,2,4,11,25,28,37,39,50,106,113,107,94,99,90,96]),([w8,w0,w367,w3,w16,w77],[0,1,2,6,7,8,19,10,33,5,11,3,15,4,81,76,113,90,87]),([w8,w0,w3,w44,w16,w77],[0,1,4,5,6,14,12,10,16,17,26,11,9,2,76,117,77,92,155,80,78]),([w8,w0,w3,w16,w127,w77],[1,2,3,4,5,6,7,13,50,23,9,8,94,96,81,76,77])]
noncomputable def s19_G7x12 : List StP :=[([w5,w8,w0,w3,w76,w16,w77],[0,6,21,1,8,10,2,4,19,50,25,28,7,32,11,5,3,9,106,87,107,81,90,86,77,94]),([w14,w72,w0,w3,w16,w77],[2,4,5,3,9,20,32,8,7,12,25,28,13,29,1,6,53,54,81,76,94,96,80]),([w14,w213,w0,w3,w16,w77],[0,2,6,39,32,8,40,9,7,14,35,18,25,13,29,15,1,4,53,56,96,92,76,75]),([w14,w8,w0,w3,w76,w16,w77],[0,6,7,2,4,11,9,13,29,25,28,1,32,8,5,3,94,90,76,77,96,105,106,107,111]),([w272,w8,w0,w3,w76,w16,w77],[0,6,7,1,9,2,4,10,25,28,41,11,8,5,3,106,92,107,81,74,75]),([w8,w0,w225,w3,w16,w77],[0,1,2,6,7,8,16,19,29,5,22,25,9,4,76,113,77,92,90,89]),([w8,w0,w6,w3,w76,w16,w77],[0,6,7,2,4,11,8,19,50,13,29,25,28,1,41,5,3,9,94,90,77,107,154,81,92,105,106,75,111]),([w8,w0,w203,w3,w76,w16,w77],[0,1,8,10,9,6,2,4,30,28,12,11,25,18,37,39,21,106,113,107,84,101,90,85])]
noncomputable def s19_G7x13 : List StP :=[([w192,w8,w0,w3,w76,w16,w77],[0,6,8,7,9,2,4,10,12,25,28,51,1,5,3,105,90,92,110,107,77,94,111]),([w8,w195,w0,w3,w76,w16,w77],[0,6,7,8,1,9,2,4,13,23,50,12,25,28,5,3,51,106,92,91,107,93,111]),([w8,w0,w3,w384,w16,w77],[0,1,4,5,6,8,21,10,9,2,12,11,25,90,80,81,92,123]),([w8,w0,w3,w16,w296,w77],[0,2,4,6,7,8,51,35,19,33,9,10,1,5,62,3,61,77,157,159,76,81])]
noncomputable def s19_G7x14 : List StP :=[([w32,w11,w8,w0,w16,w77],[0,4,8,5,9,27,3,1,13,7,6,26,37,29,12,2,17,22,77,76,88]),([w314,w11,w8,w0,w16,w77],[0,2,8,3,1,31,5,29,12,6,7,30,9,39,13,4,45,18,77,76,89]),([w24,w8,w128,w0,w3,w16,w77],[0,6,7,1,5,2,12,13,37,39,25,22,19,47,4,43,8,29,3,109,90,121,96]),([w8,w0,w230,w3,w16,w77],[1,2,3,6,7,5,29,37,12,22,35,19,50,8,94,81,96,76,77]),([w8,w0,w20,w46,w16,w77],[0,4,8,5,2,16,22,9,6,60,26,7,12,37,1,27,17,76,90,80,77,103])]
noncomputable def s19_G7x15 : List StP :=[([w32,w213,w8,w0,w3,w16,w77],[0,1,6,25,8,5,51,3,14,18,15,11,22,35,26,2,27,4,17,40,12,96,116,76,92,77,90,109,74]),([w42,w72,w8,w0,w3,w16,w77],[0,4,5,1,2,8,30,23,26,33,25,28,12,11,7,6,34,20,13,14,3,77,96,122,76,90]),([w42,w213,w8,w0,w3,w16,w77],[0,6,1,2,8,5,21,23,33,35,18,11,14,15,7,4,34,13,40,12,3,96,92,77,123,90,109,116,76,124]),([w235,w8,w0,w3,w16,w77],[0,2,6,3,7,1,8,5,9,29,22,37,35,4,12,23,90,94,76,80,74]),([w236,w8,w0,w3,w16,w77],[2,3,6,7,8,5,9,23,35,37,51,1,90,81,92,76,77]),([w237,w8,w0,w3,w16,w77],[2,3,4,5,6,7,8,9,22,23,12,1,81,76,90,92])]
noncomputable def s19_G7x16 : List StP :=[([w32,w8,w128,w0,w3,w16,w77],[0,8,19,1,5,6,25,13,33,37,26,22,3,9,2,27,47,4,17,29,90,77,76,94,109,96]),([w213,w272,w0,w3,w16,w77],[0,2,6,7,1,10,40,33,9,8,35,39,18,14,15,4,32,12,81,92,76]),([w213,w24,w0,w3,w16,w77],[1,6,7,10,2,5,39,8,12,13,18,25,14,35,19,15,4,40,3,50,96,76,99,90]),([w277,w8,w0,w3,w16,w77],[0,1,2,6,8,16,10,5,12,18,30,11,25,14,35,4,76,113,90,135,77,98])]
noncomputable def s19_G7x17 : List StP :=[([w246,w8,w0,w3,w76,w16,w77],[0,1,8,2,4,19,10,21,25,28,9,22,11,7,6,37,39,105,107,77,90,112]),([w11,w8,w79,w0,w3,w16,w77],[4,8,5,9,3,7,39,1,35,29,12,46,2,6,24,13,23,92,120,90,103]),([w137,w24,w8,w0,w3,w16,w77],[6,21,1,4,2,12,35,13,39,22,25,19,7,43,36,8,5,29,3,109,127,90,96,94,77,106]),([w137,w8,w0,w20,w3,w16,w77],[8,9,2,6,16,1,4,35,22,26,11,12,48,36,25,17,5,29,77,127,101,93,92]),([w292,w8,w0,w3,w16,w77],[0,1,2,3,6,8,9,10,21,35,11,7,4,92,76,90]),([w26,w0,w3,w16,w77],[0,1,2,3,4,5,6,7,8,9,10,12,76,77,140,141]),([w8,w128,w0,w3,w76,w16],[0,6,7,8,1,4,2,5,19,13,37,9,25,28,22,36,62,3,90,109,74,110,92,96])]
noncomputable def s19_G7x18 : List StP :=[([w137,w100,w8,w0,w3,w16,w77],[0,6,1,4,12,3,21,22,35,33,17,11,19,16,7,2,36,8,5,29,38,94,90,77,127,92,106,119,76,128]),([w213,w8,w0,w3,w76,w16],[0,1,6,7,4,8,10,2,5,11,28,25,14,35,18,15,44,40,3,96,110,106,74,107,90,94]),([w29,w8,w0,w46,w16,w77],[0,2,4,5,3,8,45,6,7,12,23,17,18,37,39,1,30,54,76,80,81,77,138,139]),([w8,w0,w3,w76,w16,w297,w77],[0,1,8,10,9,2,4,21,25,28,12,11,7,6,5,3,105,106,77,107,90,94,158])]
noncomputable def s19_G7x19 : List StP :=[([w42,w8,w0,w118,w3,w16,w77],[8,9,2,1,33,4,6,15,23,30,11,12,34,49,28,13,18,3,77,123,102,91,90]),([w14,w29,w0,w3,w16,w77],[0,2,3,4,5,32,6,8,9,12,13,17,29,18,1,20,14,76,130,131,77,80]),([w14,w366,w0,w3,w16,w77],[0,2,3,6,7,4,32,37,8,9,29,14,28,13,1,40,12,94,76,92]),([w100,w8,w0,w3,w385,w16,w77],[1,4,5,10,12,3,17,19,16,37,11,33,6,25,14,38,94,76,81,96]),([w8,w79,w0,w3,w386,w16,w77],[4,8,5,1,3,12,7,23,39,9,35,11,46,6,25,22,92,77,81,90,76]),([w8,w128,w0,w3,w46,w16,w77],[0,2,8,5,7,16,19,22,37,33,9,1,4,6,45,23,62,81,77,90,92,89]),([w8,w0,w3,w387,w16,w77],[0,1,2,3,6,8,9,10,21,4,11,12,28,92,80,81,90,127]),([w8,w0,w3,w340,w16,w77],[0,1,2,3,6,8,9,10,15,18,30,11,19,4,76,113,77,90,156,80,79])]
noncomputable def s19_G7x20 : List StP :=[([w100,w366,w0,w3,w16,w77],[1,6,7,10,4,3,37,12,8,17,29,28,14,19,33,16,2,5,38,50,94,76,100,92]),([w213,w8,w0,w3,w46,w16,w77],[0,2,8,5,22,7,39,23,15,3,14,35,1,4,6,45,40,12,81,76,116,104,133]),([w388,w8,w0,w3,w16,w77],[1,2,6,8,19,10,7,39,5,18,11,25,35,15,4,96,76,99,77,81]),([w8,w79,w0,w118,w3,w16,w77],[0,8,19,1,3,4,6,23,39,15,30,11,9,46,2,49,28,13,18,92,120,102,75,80]),([w8,w0,w244,w3,w16,w77],[0,1,2,6,7,8,19,33,29,5,22,37,9,4,90,109,77,76,81,92])]
noncomputable def s19_G7x21 : List StP :=[([w247,w8,w0,w3,w16,w77],[0,1,2,6,8,19,16,29,26,5,22,25,17,35,9,4,76,113,117,85,77,81]),([w8,w249,w0,w3,w16,w77],[0,1,2,3,6,7,8,29,12,28,22,14,4,94,76,81,96,77]),([w8,w0,w251,w3,w16,w77],[0,1,2,3,6,7,8,19,29,37,22,4,94,77,92,121,90]),([w8,w0,w3,w354,w16,w77],[0,1,2,3,6,7,8,9,10,37,11,12,15,4,77,109,92,121,96,113,104])]
noncomputable def s19_G7x22 : List StP :=[([w4,w8,w79,w0,w3,w16,w77],[0,4,1,3,6,14,35,29,19,16,15,23,17,18,39,9,46,2,20,13,8,30,106,77,92,76,94,109,78]),([w175,w8,w0,w3,w16,w77],[0,1,2,3,6,8,9,21,23,35,13,12,7,4,92,93,81,76,109,77]),([w29,w8,w79,w0,w3,w16,w77],[0,4,5,1,3,6,8,39,12,29,35,23,17,18,46,2,42,13,30,14,106,81,120,136,109,80,97]),([w366,w8,w79,w0,w3,w16,w77],[0,6,7,1,3,4,8,29,39,37,28,14,23,46,2,44,13,5,12,106,92,120,94]),([w8,w253,w0,w3,w16,w77],[0,1,2,3,6,7,8,9,29,4,22,28,5,94,90,92,127,77]),([w8,w0,w3,w369,w16,w77],[0,1,2,3,6,8,9,10,26,37,11,17,12,15,4,77,109,102,143,81,117,80])]
noncomputable def s19_G7x23 : List StP :=[([w137,w72,w8,w0,w3,w16,w77],[0,2,3,1,4,8,30,22,26,35,25,28,12,11,7,6,36,20,5,14,29,77,94,126,76,92]),([w14,w8,w0,w3,w46,w16,w77],[0,2,4,5,3,7,9,37,39,11,6,8,22,53,57,77,90,76,92,81]),([w14,w8,w3,w46,w16,w77],[0,2,4,5,3,57,9,11,22,23,13,29,37,39,1,6,8,76,90,115,92,77]),([w213,w8,w0,w3,w389,w16,w77],[1,2,3,10,8,5,18,14,15,39,11,35,6,28,40,19,96,76,81,94]),([w8,w79,w0,w3,w46,w16,w77],[0,4,8,3,7,15,9,39,23,35,12,1,2,6,22,60,61,81,77,92,90,88]),([w8,w128,w0,w3,w390,w16,w77],[2,8,3,19,1,5,7,22,37,33,11,9,47,6,28,23,90,77,81,92,76]),([w8,w0,w3,w46,w76,w16,w77],[0,8,2,4,22,7,9,10,25,28,12,23,1,6,45,5,3,111,90,104,103,107,77,81,76,92,94,105,106]),([w8,w6,w3,w46,w16,w77],[0,2,4,11,57,8,22,5,59,39,37,3,23,13,29,41,6,45,9,77,76,160,161])]
noncomputable def s19_G7x24 : List StP :=[([w11,w8,w0,w3,w76,w16,w77],[0,8,9,2,4,1,7,51,25,28,12,11,6,24,22,5,3,107,90,92,77,88,89,105,106,103])]
noncomputable def s19_G7x25 : List StP :=[([w4,w8,w128,w0,w3,w16,w77],[0,2,1,5,6,14,33,13,19,15,16,22,17,18,37,9,47,4,20,8,30,29,109,77,90,76,96,106,79]),([w100,w8,w0,w3,w46,w16,w77],[0,4,22,7,12,3,37,23,16,5,19,33,1,2,6,8,45,38,81,76,119,103,132]),([w29,w8,w128,w0,w3,w16,w77],[0,2,3,1,5,6,8,37,12,13,33,22,17,18,47,4,42,30,14,29,109,81,121,137,106,80,98]),([w8,w0,w2,w3,w16,w77],[0,2,3,4,5,6,7,8,9,11,13,29,12,1,77,76,144,145]),([w8,w0,w17,w3,w16,w77],[0,2,4,6,7,8,15,16,19,25,28,1,58,9,77,76,150,151]),([w8,w0,w391,w3,w16,w77],[0,2,4,6,7,8,3,29,37,19,35,39,1,59,9,77,94,153,76]),([w8,w0,w118,w46,w16,w77],[0,2,8,3,4,15,45,9,6,23,30,7,12,39,1,31,18,76,92,80,77,104]),([w8,w17,w3,w16,w77],[0,1,2,4,6,57,8,15,16,59,10,11,25,28,76,77,150,151])]
noncomputable def s19_G7x26 : List StP :=[([w256,w8,w0,w3,w16,w77],[1,2,3,6,8,9,21,29,28,22,35,12,4,77,92,76]),([w8,w0,w3,w93,w16,w77],[0,2,4,6,7,8,15,16,23,9,25,28,12,10,1,77,76,104,90])]
noncomputable def s19_G7x27 : List StP :=[([w248,w8,w79,w0,w3,w16,w77],[4,8,5,19,1,3,7,23,39,35,11,9,46,2,6,13,92,120,90,77]),([w42,w29,w8,w0,w3,w16,w77],[0,4,5,1,2,6,8,33,17,29,12,23,18,42,34,13,30,14,3,106,77,90,125,76,109]),([w42,w366,w8,w0,w3,w16,w77],[6,21,1,2,4,8,33,29,37,23,28,14,7,44,34,13,5,12,3,106,123,92,94,96,77,109]),([w8,w258,w0,w3,w16,w77],[0,1,2,3,6,7,8,19,29,37,22,4,94,100,81,77,143])]
noncomputable def s19_G7x28 : List StP :=[([w4,w8,w0,w3,w76,w16,w77],[0,1,2,4,6,14,10,9,11,25,28,19,17,18,20,8,30,5,3,106,107,79,77,78,81,90,109,111]),([w11,w8,w128,w0,w3,w16,w77],[2,8,3,9,5,7,37,1,12,13,33,47,4,6,24,22,29,90,121,92,104]),([w181,w8,w128,w0,w3,w16,w77],[2,8,3,9,1,5,7,22,37,12,33,11,47,4,6,29,90,121,92,77]),([w14,w8,w0,w3,w274,w16,w77],[0,2,4,5,3,11,9,37,39,13,29,32,6,22,14,81,76,77,90,92,115]),([w29,w8,w0,w3,w76,w16,w77],[0,1,2,4,6,8,10,50,11,25,28,12,17,18,42,30,5,14,3,106,107,98,97,77,81,90,109,80])]
noncomputable def s19_D7 : BTree StP :=(BN (BN (BN (BN (BN (BL s19_G7x0) (BN (BL s19_G7x1) (BL s19_G7x2))) (BN (BN (BL s19_G7x3) (BL s19_G7x4)) (BN (BL s19_G7x5) (BL s19_G7x6)))) (BL s19_G7x7)) (BN (BN (BN (BL s19_G7x8) (BN (BL s19_G7x9) (BL s19_G7x10))) (BN (BL s19_G7x11) (BN (BL s19_G7x12) (BL s19_G7x13)))) (BN (BN (BL s19_G7x14) (BL s19_G7x15)) (BL s19_G7x16)))) (BN (BN (BN (BL s19_G7x17) (BL s19_G7x18)) (BN (BL s19_G7x19) (BN (BL s19_G7x20) (BN (BL s19_G7x21) (BL s19_G7x22))))) (BN (BN (BL s19_G7x23) (BN (BN (BL s19_G7x24) (BL s19_G7x25)) (BL s19_G7x26))) (BN (BN (BL s19_G7x27) (BL s19_G7x28)) (BL ([] : List StP))))))
set_option maxHeartbeats 0 in theorem s19_C7x0 : K true s19_T s19_t 6 s19_D6 s19_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x1 : K true s19_T s19_t 6 s19_D6 s19_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x2 : K true s19_T s19_t 6 s19_D6 s19_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x3 : K true s19_T s19_t 6 s19_D6 s19_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x4 : K true s19_T s19_t 6 s19_D6 s19_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x5 : K true s19_T s19_t 6 s19_D6 s19_G7x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x6 : K true s19_T s19_t 6 s19_D6 s19_G7x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x7 : K true s19_T s19_t 6 s19_D6 s19_G7x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x8 : K true s19_T s19_t 6 s19_D6 s19_G7x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x9 : K true s19_T s19_t 6 s19_D6 s19_G7x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x10 : K true s19_T s19_t 6 s19_D6 s19_G7x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x11 : K true s19_T s19_t 6 s19_D6 s19_G7x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x12 : K true s19_T s19_t 6 s19_D6 s19_G7x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x13 : K true s19_T s19_t 6 s19_D6 s19_G7x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x14 : K true s19_T s19_t 6 s19_D6 s19_G7x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x15 : K true s19_T s19_t 6 s19_D6 s19_G7x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x16 : K true s19_T s19_t 6 s19_D6 s19_G7x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x17 : K true s19_T s19_t 6 s19_D6 s19_G7x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x18 : K true s19_T s19_t 6 s19_D6 s19_G7x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x19 : K true s19_T s19_t 6 s19_D6 s19_G7x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x20 : K true s19_T s19_t 6 s19_D6 s19_G7x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x21 : K true s19_T s19_t 6 s19_D6 s19_G7x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x22 : K true s19_T s19_t 6 s19_D6 s19_G7x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x23 : K true s19_T s19_t 6 s19_D6 s19_G7x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x24 : K true s19_T s19_t 6 s19_D6 s19_G7x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x25 : K true s19_T s19_t 6 s19_D6 s19_G7x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x26 : K true s19_T s19_t 6 s19_D6 s19_G7x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x27 : K true s19_T s19_t 6 s19_D6 s19_G7x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C7x28 : K true s19_T s19_t 6 s19_D6 s19_G7x28 = true := by decide +kernel
theorem s19_I7 : LevelNT true s19_T 7 s19_D7 := (LN (LN (LN (LN (LN (LL s19_B s19_W s19_I6 s19_C7x0) (LN (LL s19_B s19_W s19_I6 s19_C7x1) (LL s19_B s19_W s19_I6 s19_C7x2))) (LN (LN (LL s19_B s19_W s19_I6 s19_C7x3) (LL s19_B s19_W s19_I6 s19_C7x4)) (LN (LL s19_B s19_W s19_I6 s19_C7x5) (LL s19_B s19_W s19_I6 s19_C7x6)))) (LL s19_B s19_W s19_I6 s19_C7x7)) (LN (LN (LN (LL s19_B s19_W s19_I6 s19_C7x8) (LN (LL s19_B s19_W s19_I6 s19_C7x9) (LL s19_B s19_W s19_I6 s19_C7x10))) (LN (LL s19_B s19_W s19_I6 s19_C7x11) (LN (LL s19_B s19_W s19_I6 s19_C7x12) (LL s19_B s19_W s19_I6 s19_C7x13)))) (LN (LN (LL s19_B s19_W s19_I6 s19_C7x14) (LL s19_B s19_W s19_I6 s19_C7x15)) (LL s19_B s19_W s19_I6 s19_C7x16)))) (LN (LN (LN (LL s19_B s19_W s19_I6 s19_C7x17) (LL s19_B s19_W s19_I6 s19_C7x18)) (LN (LL s19_B s19_W s19_I6 s19_C7x19) (LN (LL s19_B s19_W s19_I6 s19_C7x20) (LN (LL s19_B s19_W s19_I6 s19_C7x21) (LL s19_B s19_W s19_I6 s19_C7x22))))) (LN (LN (LL s19_B s19_W s19_I6 s19_C7x23) (LN (LN (LL s19_B s19_W s19_I6 s19_C7x24) (LL s19_B s19_W s19_I6 s19_C7x25)) (LL s19_B s19_W s19_I6 s19_C7x26))) (LN (LN (LL s19_B s19_W s19_I6 s19_C7x27) (LL s19_B s19_W s19_I6 s19_C7x28)) levelEmpty))))
noncomputable def s19_G8x0 : List StP :=[([w5,w8,w0,w3,w16,w77],[0,2,3,4,5,6,21,1,8,10,19,7,11,9,32,76,77,81,86,87]),([w14,w8,w0,w3,w16,w77],[0,2,3,4,5,6,7,11,9,13,29,1,32,8,76,90,94,74,75,80,92]),([w272,w8,w0,w3,w16,w77],[0,2,4,6,7,5,3,1,9,10,35,33,11,8,41,76,90,92,74,75]),([w24,w8,w0,w3,w16,w77],[0,1,4,5,6,7,13,2,12,23,39,25,19,8,3,43,76,74,99]),([w8,w79,w0,w3,w16,w77],[0,4,6,7,8,5,19,1,3,29,35,39,23,9,2,13,46,81,74,92,76,75,80]),([w8,w0,w6,w3,w16,w77],[0,2,4,6,7,5,3,11,8,19,37,39,13,29,1,41,9,76,94,77,96,81,74,75,80]),([w8,w0,w20,w3,w16,w77],[0,1,4,5,8,10,9,2,6,16,26,11,12,25,17,48,76,74,101])]
noncomputable def s19_G8x1 : List StP :=[([w32,w8,w0,w3,w16,w77],[0,1,4,8,19,5,13,6,3,25,23,15,26,9,2,17,27,80,74,76,77,84]),([w314,w8,w0,w3,w16,w77],[0,1,2,8,3,9,10,6,5,12,28,29,16,30,4,18,31,80,75,76,77,85]),([w42,w8,w0,w3,w16,w77],[0,4,5,6,8,21,9,1,2,33,23,11,12,7,13,3,34,77,74,90,76,91,80]),([w100,w8,w0,w3,w16,w77],[0,1,4,6,5,7,10,12,3,17,37,11,19,33,16,2,8,38,76,81,74,94,75,80]),([w8,w0,w3,w7,w16,w77],[0,1,2,3,4,5,10,14,30,9,26,11,19,7,6,42,8,76,80,77,81,94,96])]
noncomputable def s19_G8x2 : List StP :=[([w10,w8,w0,w3,w16,w77],[0,2,3,4,5,8,9,6,10,21,12,22,23,1,7,24,80,81,76,77,82,83]),([w72,w8,w0,w3,w16,w77],[0,1,2,4,5,3,10,8,30,25,28,12,26,11,7,6,20,14,76,81,94,95,75]),([w213,w8,w0,w3,w16,w77],[0,1,2,6,3,7,10,8,5,18,39,11,14,35,15,4,12,40,76,81,75,96,74,80]),([w8,w9,w0,w3,w16,w77],[0,2,4,8,5,3,19,1,6,21,13,25,28,29,9,22,7,45,76,90,92,74,75,80]),([w8,w128,w0,w3,w16,w77],[0,2,6,7,8,3,19,1,5,13,33,37,22,9,4,29,47,81,75,90,76,74,80]),([w8,w0,w3,w76,w16,w77],[0,1,6,7,8,10,9,2,4,12,11,25,28,5,3,74,75,76,80])]
noncomputable def s19_G8x3 : List StP :=[([w4,w8,w0,w3,w16,w77],[0,1,2,4,5,3,13,6,9,10,14,15,16,17,18,19,8,7,20,76,77,78,79,80]),([w11,w8,w0,w3,w16,w77],[0,2,3,4,5,8,9,1,7,13,29,12,6,24,22,76,77,88,89,80]),([w137,w8,w0,w3,w16,w77],[0,2,3,6,8,9,21,1,4,35,22,11,12,7,5,29,36,77,75,92,76,93,80]),([w29,w8,w0,w3,w16,w77],[0,1,2,3,4,5,6,8,10,12,11,17,18,30,14,42,76,97,98]),([w366,w8,w0,w3,w16,w77],[0,1,2,3,6,7,29,4,8,22,37,28,14,5,12,44,76,75,100]),([w8,w0,w118,w3,w16,w77],[0,1,2,3,8,9,10,4,6,15,30,11,12,28,18,49,76,75,102]),([w8,w0,w3,w46,w16,w77],[0,2,4,8,5,3,9,22,7,23,37,39,12,1,6,45,80,76,77,103,104])]
noncomputable def s19_D8 : BTree StP :=(BN (BN (BN (BN (BL s19_G8x0) (BL s19_G8x1)) (BL ([] : List StP))) (BL s19_G8x2)) (BL s19_G8x3))
set_option maxHeartbeats 0 in theorem s19_C8x0 : K true s19_T s19_t 7 s19_D7 s19_G8x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C8x1 : K true s19_T s19_t 7 s19_D7 s19_G8x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C8x2 : K true s19_T s19_t 7 s19_D7 s19_G8x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s19_C8x3 : K true s19_T s19_t 7 s19_D7 s19_G8x3 = true := by decide +kernel
theorem s19_I8 : LevelNT true s19_T 8 s19_D8 := (LN (LN (LN (LN (LL s19_B s19_W s19_I7 s19_C8x0) (LL s19_B s19_W s19_I7 s19_C8x1)) levelEmpty) (LL s19_B s19_W s19_I7 s19_C8x2)) (LL s19_B s19_W s19_I7 s19_C8x3))
noncomputable def s19_G9x0 : List StP :=[([w8,w0,w3,w16,w77],[0,1,2,3,4,5,6,7,8,9,10,11,12,74,75])]
noncomputable def s19_D9 : BTree StP :=(BL s19_G9x0)
set_option maxHeartbeats 0 in theorem s19_C9x0 : K true s19_T s19_t 8 s19_D8 s19_G9x0 = true := by decide +kernel
theorem s19_I9 : LevelNT true s19_T 9 s19_D9 := (LL s19_B s19_W s19_I8 s19_C9x0)
theorem s19_L : LowN true s19_R s19_T 10 := lowSearchT s19_B s19_I9 48 (rfl)
def s20_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := []
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  intro s hs; cases hs
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s20_t : Tabs := (0,5,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RL (2,0)) (RL (5,4))) (RL (2,6))) (RN (RL (5,7)) (RL (5,1)))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D0 : BTree StP := BL []
theorem s20_I0 : LevelNT true s20_T 0 s20_D0 := levelEmpty
noncomputable def s20_G1x0 : List StP :=[([w0,w250],[1,2]),([w70,w3],[1,5])]
noncomputable def s20_D1 : BTree StP :=(BL s20_G1x0)
set_option maxHeartbeats 0 in theorem s20_C1x0 : K true s20_T s20_t 0 s20_D0 s20_G1x0 = true := by decide +kernel
theorem s20_I1 : LevelNT true s20_T 1 s20_D1 := (LL s20_B s20_W s20_I0 s20_C1x0)
noncomputable def s20_G2x0 : List StP :=[([w5,w0,w3],[3,4,2]),([w72,w0,w3],[0,1,2,3,5]),([w29,w0,w3],[1,2,4]),([w0,w6,w3],[0,3,4,1,5])]
noncomputable def s20_D2 : BTree StP :=(BL s20_G2x0)
set_option maxHeartbeats 0 in theorem s20_C2x0 : K true s20_T s20_t 1 s20_D1 s20_G2x0 = true := by decide +kernel
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := (LL s20_B s20_W s20_I1 s20_C2x0)
noncomputable def s20_G3x0 : List StP :=[([w8,w0,w3],[0,1,2,3,4,5])]
noncomputable def s20_D3 : BTree StP :=(BL s20_G3x0)
set_option maxHeartbeats 0 in theorem s20_C3x0 : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := by decide +kernel
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_C3x0)
theorem s20_L : LowN true s20_R s20_T 4 := lowSearchT s20_B s20_I3 63 (rfl)
def s21_T : Nat := 0x7ac07ac07ac07ac07ac07ac07ac07ac
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[1,3,0]),(0xcccccccccccccccccccccccccccccccc,3,[3,2,0]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,1,2])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s21_B s6_B s6_L rfl,mkSlice (w:=0) s21_B s20_B s20_L rfl,mkSlice (w:=0) s21_B s13_B s13_L rfl,mkSliceN (w:=2) s21_B s14_B s14_L rfl,mkSlice (w:=0) s21_B s14_B s14_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,0,1)]))) (RL (4,[]))) (RN (RL (2,[])) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(0,0,2)]))) (RL (3,[]))) (RN (RL (1,[(2,0,1)])) (RL (2,[(0,1,2)])))))
def s21_t : Tabs := (10,28,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (2,14))) (RN (RL (8,0)) (RL (9,0)))) (RN (RN (RL (5,4)) (RL (10,14))) (RL (8,12)))) (RN (RN (RN (RL (9,13)) (RL (5,15))) (RN (RL (5,1)) (RL (2,1)))) (RN (RN (RL (5,13)) (RL (7,13))) (RL (5,0))))) (RN (RN (RN (RN (RL (2,6)) (RL (3,0))) (RN (RL (3,1)) (RL (10,0)))) (RN (RN (RL (10,11)) (RL (2,4))) (RL (7,6)))) (RN (RN (RN (RL (3,11)) (RL (5,12))) (RN (RL (2,11)) (RL (9,12)))) (RN (RN (RL (9,11)) (RL (7,11))) (RL (7,15)))))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0 : List StP :=[([w47,w26,w3,w16],[22,5,8,13,4]),([w26,w392,w46,w16],[4,9,13,6,37]),([w8,w393,w46,w16],[1,22,5,7,9,10,6]),([w8,w21,w46,w16],[1,8,22,5,7,9,6])]
noncomputable def s21_D3 : BTree StP :=(BL s21_G3x0)
set_option maxHeartbeats 0 in theorem s21_C3x0 : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := by decide +kernel
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_C3x0)
noncomputable def s21_G4x0 : List StP :=[([w394,w8,w0,w3,w16],[1,2,3,10,7,9,4,11,23,36]),([w58,w8,w3,w46,w16],[0,1,22,10,9,6,12,4,11,5,8,21,31,37]),([w47,w8,w0,w3,w16],[2,3,5,6,8,1,4,9,26,31]),([w62,w3,w46,w16],[4,22,5,6,9,7,18,8,21,1,15,37,34,35]),([w26,w8,w0,w3,w16],[1,2,4,9,13,10,11,5,27,28,37]),([w24,w8,w3,w46,w16],[0,1,22,8,5,9,4,11,20,6,21,36]),([w266,w8,w0,w3,w16],[1,2,3,8,7,9,5])]
noncomputable def s21_G4x1 : List StP :=[([w58,w8,w0,w3,w51],[1,7,6,9,13,10,2,12,5,24,8,3,21,29]),([w69,w0,w3,w16,w51],[1,5,6,8,13,12,15,7,24,21,36]),([w26,w0,w3,w16],[1,2,4,5,6,7,13,9,38,34,37]),([w24,w8,w0,w3,w51],[1,8,13,3,5,2,4,9,6,21,29]),([w8,w0,w3,w16,w395],[1,2,3,8,5,6,7]),([w8,w3,w45,w46,w16],[5,6,22,21,1,18,4,11,9,8,34])]
noncomputable def s21_G4x2 : List StP :=[([w58,w4,w0,w3,w16],[1,2,6,10,9,5,13,12,4,15,11,8,31]),([w266,w0,w3,w16],[1,2,3,5,6,7,8,9,16,36]),([w8,w0,w3,w30,w16],[1,4,5,6,7,2,13,8,30,34]),([w8,w0,w3,w21,w16],[0,1,5,7,9,8,3,2,28,6,36])]
noncomputable def s21_G4x3 : List StP :=[([w47,w8,w3,w46,w16],[0,5,6,22,21,8,1,4,9,13,26]),([w26,w8,w3,w46,w16],[4,9,22,1,27,10,5,7,13,37]),([w8,w0,w3,w1,w16],[1,4,5,6,7,2,10,11,30,34])]
noncomputable def s21_G4x4 : List StP :=[([w58,w8,w0,w3,w59],[2,11,12,4,9,8,1,5,23,25,32]),([w36,w8,w0,w3,w16],[1,2,4,11,9,10,5,24]),([w36,w0,w3,w16],[1,2,4,5,6,13,9,10,11,16,33,34,32]),([w37,w8,w0,w3,w16],[1,2,7,11,9,10,5,23]),([w24,w8,w0,w3,w59],[2,11,5,14,4,1,12,7,24,23,8]),([w263,w8,w0,w3,w16],[1,2,3,8,4,9,14]),([w266,w0,w3,w16,w51],[1,8,5,6,13,2,7,24,9,21,29]),([w8,w0,w3,w393,w16],[0,1,5,6,7,9,10,2,11,23])]
noncomputable def s21_G4x5 : List StP :=[([w58,w10,w8,w3,w16],[1,11,13,10,9,22,12,4,5,8,6]),([w58,w32,w8,w0,w3],[1,2,11,10,9,12,4,5,13,8,6]),([w58,w42,w8,w0,w3],[2,11,1,10,9,12,5,7,13,8,29]),([w10,w24,w8,w3,w16],[1,11,8,13,3,22,4,5,20,9,6]),([w55,w8,w0,w3,w16],[4,5,6,7,8,1,2,11,30,34]),([w26,w3,w46,w16],[0,4,9,22,5,6,7,1,21,18,13,34,37,38]),([w8,w0,w3,w16,w396],[1,2,3,8,14,6,4])]
noncomputable def s21_D4 : BTree StP :=(BN (BN (BL s21_G4x0) (BN (BL s21_G4x1) (BL s21_G4x2))) (BN (BN (BL s21_G4x3) (BL s21_G4x4)) (BL s21_G4x5)))
set_option maxHeartbeats 0 in theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s21_C4x1 : K true s21_T s21_t 3 s21_D3 s21_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s21_C4x2 : K true s21_T s21_t 3 s21_D3 s21_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s21_C4x3 : K true s21_T s21_t 3 s21_D3 s21_G4x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s21_C4x4 : K true s21_T s21_t 3 s21_D3 s21_G4x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s21_C4x5 : K true s21_T s21_t 3 s21_D3 s21_G4x5 = true := by decide +kernel
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LN (LN (LL s21_B s21_W s21_I3 s21_C4x0) (LN (LL s21_B s21_W s21_I3 s21_C4x1) (LL s21_B s21_W s21_I3 s21_C4x2))) (LN (LN (LL s21_B s21_W s21_I3 s21_C4x3) (LL s21_B s21_W s21_I3 s21_C4x4)) (LL s21_B s21_W s21_I3 s21_C4x5)))
noncomputable def s21_G5x0 : List StP :=[([w4,w8,w0,w3,w16],[0,1,4,7,8,2,5,13,9,14,11,6,15,31,29,30,33,34]),([w8,w0,w3,w46,w16],[0,4,5,9,6,2,7,21,1,11,22,34,30,37,29,33]),([w8,w0,w3,w16,w51],[0,1,5,8,6,13,7,21,16,3,2,4,24,31,29,30,33,34]),([w8,w3,w46,w16],[0,4,5,9,22,1,8,6,7,21,11,31,37,34,30])]
noncomputable def s21_G5x1 : List StP :=[([w58,w8,w0,w3,w16],[0,1,2,3,8,9,6,10,11,4,5,12,29,32,31,33,34]),([w10,w8,w3,w16],[0,4,5,6,7,1,11,13,8,9,2,30,31,35]),([w32,w8,w0,w3,w16],[0,1,5,6,8,2,7,11,16,4,13,17,33,31,29,30,34]),([w5,w8,w0,w3,w16],[0,2,3,4,7,14,1,6,9,10,5,18,34,30,31,33]),([w42,w8,w0,w3,w16],[0,2,3,5,6,1,4,10,16,7,8,19,33,30,29,31,34]),([w24,w8,w0,w3,w16],[0,1,2,3,8,5,9,14,4,6,20,33,29,36,30,34]),([w8,w0,w3,w16,w59],[0,2,5,6,11,4,8,16,13,1,7,23,34,30,29,31])]
noncomputable def s21_D5 : BTree StP :=(BN (BL s21_G5x0) (BL s21_G5x1))
set_option maxHeartbeats 0 in theorem s21_C5x0 : K true s21_T s21_t 4 s21_D4 s21_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s21_C5x1 : K true s21_T s21_t 4 s21_D4 s21_G5x1 = true := by decide +kernel
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := (LN (LL s21_B s21_W s21_I4 s21_C5x0) (LL s21_B s21_W s21_I4 s21_C5x1))
noncomputable def s21_G6x0 : List StP :=[([w8,w0,w3,w16],[0,1,2,3,4,5,6,7,8,9,29,30,31])]
noncomputable def s21_D6 : BTree StP :=(BL s21_G6x0)
set_option maxHeartbeats 0 in theorem s21_C6x0 : K true s21_T s21_t 5 s21_D5 s21_G6x0 = true := by decide +kernel
theorem s21_I6 : LevelNT true s21_T 6 s21_D6 := (LL s21_B s21_W s21_I5 s21_C6x0)
theorem s21_L : LowN true s21_R s21_T 7 := lowSearchT s21_B s21_I6 5 (rfl)
def s22_T : Nat := 0x2a5f7c002a5f7c002a5f7c002a5f7c
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,4,2,3]),(0x33333333333333333333333333333333,7,[0,2,4,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0,4,1,2]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,3,4]),(0x3030303030303030303030303030303,4,[0,3,4]),(0xaaaa0000aaaa0000aaaa0000aaaa,4,[1,3,2]),(0x3333000033330000333300003333,4,[2,3,0]),(0xff000000ff000000ff000000ff,4,[1,2,0]),(0x30303030303030303030303030303030,3,[3,4,0]),(0xf000f000f000f000f000f000f000f0,3,[1,4,0])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s22_B s7_B s7_L rfl,mkSlice (w:=0) s22_B s21_B s21_L rfl,mkSlice (w:=0) s22_B s15_B s15_L rfl,mkSlice (w:=1) s22_B s1_B s1_L rfl,mkSlice (w:=0) s22_B s20_B s20_L rfl,mkSlice (w:=1) s22_B s6_B s6_L rfl,mkSlice (w:=0) s22_B s13_B s13_L rfl,mkSlice (w:=0) s22_B s13_B s13_L rfl,mkSliceN (w:=4) s22_B s14_B s14_L rfl,mkSliceN (w:=4) s22_B s14_B s14_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (6,[]))) (RN (RL (3,[])) (RL (8,[])))) (RN (RN (RL (1,[])) (RL (2,[(1,1,3)]))) (RN (RL (2,[(3,1,3)])) (RL (1,[(1,1,2),(0,0,4)]))))) (RN (RN (RN (RL (0,[])) (RL (5,[]))) (RN (RL (7,[])) (RL (2,[(1,1,3),(0,0,4)])))) (RN (RN (RL (4,[])) (RL (1,[(1,1,2)]))) (RN (RL (0,[(1,1,2)])) (RL (9,[]))))))
def s22_t : Tabs := (16,23,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (2,22))) (RL (21,23))) (RN (RN (RL (6,7)) (RL (4,16))) (RL (9,13)))) (RN (RN (RN (RL (3,7)) (RL (21,20))) (RL (4,20))) (RN (RN (RL (17,16)) (RL (11,25))) (RL (19,23))))) (RN (RN (RN (RN (RL (2,18)) (RL (14,30))) (RL (4,0))) (RN (RN (RL (9,25)) (RL (12,28))) (RL (12,13)))) (RN (RN (RN (RL (5,13)) (RL (21,29))) (RL (8,0))) (RN (RL (19,27)) (RL (5,7)))))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D5 : BTree StP := BL []
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := levelEmpty
noncomputable def s22_G6x0 : List StP :=[([w397,w0,w3,w16,w77],[1,2,10,4,5,7,8,15,9,22,12,14,36,37,28,38,31]),([w397,w0,w3,w16,w77,w398],[1,4,9,5,12,11,7,15,8,18,14,2,10,21,39,28,36,31,33]),([w8,w301,w3,w16,w77],[1,2,3,4,5,22,8,9,7,14,10,12,13,15,23,29,32,33])]
noncomputable def s22_D6 : BTree StP :=(BL s22_G6x0)
set_option maxHeartbeats 0 in theorem s22_C6x0 : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := by decide +kernel
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LL s22_B s22_W s22_I5 s22_C6x0)
noncomputable def s22_G7x0 : List StP :=[([w160,w8,w0,w3,w16,w77],[1,4,5,7,8,9,2,15,6,16,12,14,3,11,17,27,28,29,30,31]),([w314,w8,w0,w3,w16,w77],[0,1,4,5,7,8,9,3,11,10,18,12,13,14,2,17,15,29,28,32,33,26,31]),([w8,w0,w118,w3,w16,w77],[1,4,5,9,8,7,2,3,6,10,19,20,12,13,14,11,15,21,29,27,28]),([w8,w0,w3,w16,w77,w398],[0,1,4,5,9,12,11,7,15,8,18,14,2,3,21,28,32,34,31,35])]
noncomputable def s22_D7 : BTree StP :=(BL s22_G7x0)
set_option maxHeartbeats 0 in theorem s22_C7x0 : K true s22_T s22_t 6 s22_D6 s22_G7x0 = true := by decide +kernel
theorem s22_I7 : LevelNT true s22_T 7 s22_D7 := (LL s22_B s22_W s22_I6 s22_C7x0)
noncomputable def s22_G8x0 : List StP :=[([w8,w0,w3,w16,w77],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,24,25,26])]
noncomputable def s22_D8 : BTree StP :=(BL s22_G8x0)
set_option maxHeartbeats 0 in theorem s22_C8x0 : K true s22_T s22_t 7 s22_D7 s22_G8x0 = true := by decide +kernel
theorem s22_I8 : LevelNT true s22_T 8 s22_D8 := (LL s22_B s22_W s22_I7 s22_C8x0)
theorem s22_L : LowN true s22_R s22_T 9 := lowSearchT s22_B s22_I8 48 (rfl)
def s23_T : Nat := 0x2cf02cf02cf02cf02cf02cf02cf02cf0
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,1,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s23_B s2_B s2_L rfl,mkSlice (w:=0) s23_B s20_B s20_L rfl,mkSlice (w:=8) s23_B s20_B s20_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (1,[(1,0,1)]))) (RL (1,[]))) (RN (RN (RL (0,[])) (RL (1,[(1,0,1),(0,2,3)]))) (RL (1,[(2,0,1)]))))
def s23_t : Tabs := (6,13,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RL (4,0)) (RL (6,0))) (RN (RL (10,8)) (RL (4,2)))) (RN (RN (RL (4,12)) (RL (10,9))) (RL (13,15)))) (RN (RN (RN (RL (11,15)) (RL (6,2))) (RL (13,12))) (RN (RN (RL (11,3)) (RL (6,14))) (RL (5,0))))),RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D2 : BTree StP := BL []
theorem s23_I2 : LevelNT true s23_T 2 s23_D2 := levelEmpty
noncomputable def s23_G3x0 : List StP :=[([w8,w0,w3,w45],[1,2,3,4,6,7,19])]
noncomputable def s23_D3 : BTree StP :=(BL s23_G3x0)
set_option maxHeartbeats 0 in theorem s23_C3x0 : K true s23_T s23_t 2 s23_D2 s23_G3x0 = true := by decide +kernel
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := (LL s23_B s23_W s23_I2 s23_C3x0)
noncomputable def s23_G4x0 : List StP :=[([w10,w8,w0,w3,w16],[3,4,6,1,7,5,2,8,9,17,15]),([w11,w8,w0,w3,w16],[3,4,6,5,2,1,9,7,10,11,15,16]),([w8,w9,w0,w3,w16],[3,6,4,1,5,12,8,10,11,7,13,15,16]),([w8,w0,w3,w46,w16],[0,3,6,4,10,7,1,13,5,2,18,14,15])]
noncomputable def s23_D4 : BTree StP :=(BL s23_G4x0)
set_option maxHeartbeats 0 in theorem s23_C4x0 : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := by decide +kernel
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_C4x0)
noncomputable def s23_G5x0 : List StP :=[([w8,w0,w3,w16],[0,1,2,3,4,5,6,7,14,15,16])]
noncomputable def s23_D5 : BTree StP :=(BL s23_G5x0)
set_option maxHeartbeats 0 in theorem s23_C5x0 : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := by decide +kernel
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_C5x0)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchT s23_B s23_I5 5 (rfl)
def s24_T : Nat := 0x7fa07fa07fa07fa07fa07fa07fa07fa
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,3,1])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s24_B s6_B s6_L rfl,mkSlice (w:=0) s24_B s1_B s1_L rfl,mkSlice (w:=0) s24_B s13_B s13_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (1,[(1,0,2)]))) (RL (1,[]))) (RN (RN (RL (0,[])) (RL (1,[(2,0,2),(1,1,3)]))) (RL (1,[(2,0,2)]))))
def s24_t : Tabs := (6,15,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RL (1,0)) (RL (4,13))) (RN (RL (9,11)) (RL (5,13)))) (RN (RN (RL (4,12)) (RL (10,14))) (RN (RL (10,11)) (RL (3,15))))) (RN (RN (RN (RL (3,11)) (RL (4,14))) (RN (RL (9,13)) (RL (5,12)))) (RN (RN (RL (4,0)) (RL (3,0))) (RL (6,2))))),RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D2 : BTree StP := BL []
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := levelEmpty
noncomputable def s24_G3x0 : List StP :=[([w8,w0,w393,w16],[4,3,5,6,15,8,7,21])]
noncomputable def s24_D3 : BTree StP :=(BL s24_G3x0)
set_option maxHeartbeats 0 in theorem s24_C3x0 : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := by decide +kernel
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_C3x0)
noncomputable def s24_G4x0 : List StP :=[([w58,w8,w0,w3,w16],[0,4,5,6,3,7,1,2,8,9,10,19,16,17]),([w100,w8,w0,w3,w16],[4,5,11,1,2,3,9,6,7,12,13,17,18]),([w24,w8,w0,w3,w16],[4,5,6,1,3,12,2,10,8,7,14,17,18]),([w8,w0,w3,w16,w48],[4,5,6,2,7,1,3,14,13,8,20,17])]
noncomputable def s24_D4 : BTree StP :=(BL s24_G4x0)
set_option maxHeartbeats 0 in theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := by decide +kernel
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
noncomputable def s24_G5x0 : List StP :=[([w8,w0,w3,w16],[0,1,2,3,4,5,6,7,8,16,17,18])]
noncomputable def s24_D5 : BTree StP :=(BL s24_G5x0)
set_option maxHeartbeats 0 in theorem s24_C5x0 : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := by decide +kernel
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LL s24_B s24_W s24_I4 s24_C5x0)
theorem s24_L : LowN true s24_R s24_T 6 := lowSearchT s24_B s24_I5 5 (rfl)
def s25_T : Nat := 0x7acfcfc07acfcfc07acfcfc07acfcfc
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,0,4),(3,16,24),(4,4,20)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3]),(0x33333333333333333333333333333333,6,[0,3,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[1,0,2,4]),(0x22222222222222222222222222222222,4,[2,3,4]),(0x11111111111111111111111111111111,4,[3,2,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4]),(0x55005500550055005500550055005500,4,[1,2,4]),(0xf000f000f000f000f000f000f000f00,4,[1,4,0]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0xf0f00000f0f00000f0f00000f0f0000,4,[1,3,0]),(0x550055005500550055005500550055,3,[1,2,4]),(0xcccc0000cccc0000cccc0000cccc0000,3,[3,2,0]),(0xff000000ff000000ff000000ff0000,3,[0,1,2])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=16) s25_B s21_B s21_L rfl,mkSlice (w:=0) s25_B s23_B s23_L rfl,mkSlice (w:=8) s25_B s24_B s24_L rfl,mkSlice (w:=1) s25_B s2_B s2_L rfl,mkSlice (w:=0) s25_B s20_B s20_L rfl,mkSlice (w:=1) s25_B s2_B s2_L rfl,mkSlice (w:=9) s25_B s6_B s6_L rfl,mkSlice (w:=8) s25_B s1_B s1_L rfl,mkSlice (w:=8) s25_B s13_B s13_L rfl,mkSlice (w:=17) s25_B s6_B s6_L rfl,mkSlice (w:=16) s25_B s13_B s13_L rfl,mkSlice (w:=0) s25_B s4_B s4_L rfl,mkSliceN (w:=18) s25_B s14_B s14_L rfl,mkSlice (w:=16) s25_B s14_B s14_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,1,2),(0,3,4)]))) (RL (9,[]))) (RN (RL (8,[])) (RL (9,[(1,0,1)])))) (RN (RN (RL (7,[])) (RL (0,[(1,1,2),(0,0,4)]))) (RN (RL (0,[(2,0,1)])) (RL (0,[(0,0,3),(1,1,2)]))))) (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,3)]))) (RN (RL (0,[(3,2,3)])) (RL (0,[(3,1,3),(2,0,4)])))) (RN (RN (RL (0,[(2,0,2)])) (RL (6,[(1,0,1)]))) (RN (RL (0,[(3,1,3)])) (RL (4,[(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,2),(0,0,4),(1,2,5)]))) (RL (6,[]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(1,1,2),(3,0,4)])))) (RN (RN (RL (4,[])) (RL (13,[]))) (RN (RL (10,[])) (RL (0,[(3,1,3),(1,2,4)]))))) (RN (RN (RN (RL (5,[])) (RL (7,[(1,0,1)]))) (RN (RL (3,[])) (RL (11,[])))) (RN (RN (RL (0,[(2,1,2)])) (RL (8,[(0,0,2)]))) (RN (RL (12,[])) (RL (1,[(0,1,2)])))))))
def s25_t : Tabs := (34,45,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (24,8))) (RL (23,31))) (RN (RN (RL (25,27)) (RL (2,8))) (RL (10,0)))) (RN (RN (RN (RL (19,27)) (RL (13,1))) (RL (18,16))) (RN (RN (RL (23,22)) (RL (25,28))) (RL (21,28))))) (RN (RN (RN (RN (RL (4,20)) (RL (25,9))) (RL (13,29))) (RN (RN (RL (5,1)) (RL (3,8))) (RL (18,27)))) (RN (RN (RN (RL (26,27)) (RL (26,28))) (RL (6,0))) (RN (RL (25,29)) (RL (2,1)))))) (RN (RN (RN (RN (RN (RL (4,0)) (RL (18,20))) (RL (12,0))) (RN (RN (RL (21,29)) (RL (11,1))) (RL (12,28)))) (RN (RN (RN (RL (21,20)) (RL (24,17))) (RL (3,0))) (RN (RL (5,0)) (RL (11,9))))) (RN (RN (RN (RN (RL (11,27)) (RL (25,17))) (RL (10,8))) (RN (RN (RL (24,16)) (RL (19,20))) (RL (4,1)))) (RN (RN (RN (RL (26,30)) (RL (12,8))) (RL (19,17))) (RN (RL (18,22)) (RL (4,8))))))),RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D4 : BTree StP := BL []
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := levelEmpty
noncomputable def s25_G5x0 : List StP :=[([w62,w0,w3,w45,w16,w77],[22,3,4,14,8,6,7,30,5,12,43,49]),([w26,w3,w45,w46,w16,w77],[3,4,34,6,7,39,1,41,22,2,20,21,5,12]),([w26,w392,w46,w16,w77],[3,5,12,33,44,1,34,4,20,21,39,2,7,68,79])]
noncomputable def s25_G5x1 : List StP :=[([w62,w3,w45,w46,w16,w77],[3,4,34,6,7,39,22,1,43,14,30,24,5,12]),([w36,w0,w3,w30,w16,w77],[1,3,4,5,6,7,17,2,25,20,40,51,61]),([w26,w7,w46,w16,w77],[3,5,12,33,1,45,34,44,4,39,11,7,70,65]),([w186,w0,w3,w30,w16,w77],[1,3,4,5,6,7,29,2,30,40,49,61])]
noncomputable def s25_G5x2 : List StP :=[([w399,w24,w8,w3,w46,w77],[3,35,5,6,1,34,12,41,22,2,27,10,38,42,68,76]),([w72,w26,w46,w16,w77],[3,5,4,12,1,34,7,21,39,20,33,22,2,6,70,51,65]),([w36,w3,w46,w16,w77],[3,5,6,33,1,34,12,24,7,4,17,20,39,2,61,51]),([w26,w3,w392,w46,w16,w77],[3,5,33,12,4,10,34,6,7,44,57]),([w400,w3,w46,w16,w77],[3,5,6,33,1,34,12,24,7,4,10,20,39,2,61,51]),([w8,w30,w46,w16,w77],[1,15,3,34,5,6,4,7,10,33,39,61,49,76])]
noncomputable def s25_D5 : BTree StP :=(BN (BL s25_G5x0) (BN (BL s25_G5x1) (BL s25_G5x2)))
set_option maxHeartbeats 0 in theorem s25_C5x0 : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s25_C5x1 : K true s25_T s25_t 4 s25_D4 s25_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s25_C5x2 : K true s25_T s25_t 4 s25_D4 s25_G5x2 = true := by decide +kernel
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LN (LL s25_B s25_W s25_I4 s25_C5x0) (LN (LL s25_B s25_W s25_I4 s25_C5x1) (LL s25_B s25_W s25_I4 s25_C5x2)))
noncomputable def s25_G6x0 : List StP :=[([w31,w0,w3,w16,w77],[1,2,3,4,5,6,7,8,9,12,11,59,50]),([w42,w186,w0,w3,w16,w77],[0,2,3,4,15,6,1,5,7,26,24,16,17,25,30,29,61,57,49,50]),([w36,w0,w3,w16,w77],[0,1,2,3,4,5,6,7,8,12,24,11,20,17,50,51,72])]
noncomputable def s25_G6x1 : List StP :=[([w399,w8,w0,w3,w16,w77],[3,6,4,1,2,5,7,8,10,24,33,11,20,12,15,67,54,49,50]),([w42,w36,w0,w3,w16,w77],[0,2,3,4,6,7,15,1,5,26,24,16,11,17,25,20,12,61,51,49,69]),([w62,w0,w3,w16,w77],[22,3,4,14,8,5,6,7,10,9,62,49,57]),([w8,w70,w3,w16,w77],[1,3,35,11,39,5,13,9,12,7,10,59,57]),([w8,w7,w46,w16,w77],[0,1,9,3,5,12,33,6,34,4,39,7,70,68,47]),([w186,w0,w3,w16,w77],[1,2,3,4,5,6,7,8,9,29,11,62,49,57])]
noncomputable def s25_G6x2 : List StP :=[([w401,w8,w3,w46,w16,w77],[3,35,5,6,34,36,1,7,10,20,21,12,8,22,2,30,61,49,65,57,66]),([w72,w8,w46,w16,w77],[0,3,35,5,1,9,7,34,12,39,2,6,70,54,51]),([w26,w8,w3,w46,w16,w77],[0,3,5,4,34,12,1,21,10,20,33,39,31,2,30,6,49,51,66,65,47]),([w26,w0,w3,w46,w16,w77],[3,5,4,6,12,16,7,33,10,8,1,2,34,61,51,49,50,73])]
noncomputable def s25_G6x3 : List StP :=[([w32,w24,w8,w0,w3,w77],[1,3,4,9,2,12,6,10,16,11,13,17,32,7,37,38,54,67]),([w26,w3,w46,w16,w77],[0,3,5,4,34,6,12,1,7,21,10,20,33,39,22,2,66,65,49,51,61,69]),([w8,w211,w0,w3,w77],[1,2,3,4,5,6,7,9,15,10,16,12,59,57]),([w8,w0,w3,w45,w16,w77],[1,2,3,4,6,7,8,12,24,11,36,20,5,41,67,54,73]),([w8,w0,w3,w269,w16,w77],[2,3,4,5,6,7,8,12,11,17,1,61,49,54]),([w8,w3,w269,w16,w77],[1,2,3,4,5,6,7,39,9,12,11,17,59,49,54]),([w0,w3,w97,w16,w77],[1,2,3,4,5,6,7,9,15,29,16,12,59,57])]
noncomputable def s25_G6x4 : List StP :=[([w42,w8,w0,w3,w30,w16,w77],[0,3,6,4,7,1,5,17,26,15,2,25,10,54,61]),([w26,w0,w3,w16,w77],[1,2,3,4,5,6,7,8,10,20,21,12,50,51,66]),([w8,w0,w3,w30,w16,w77],[0,1,3,4,5,6,7,10,15,24,40,2,20,54,75,73,49,61,76]),([w8,w0,w3,w45,w46,w16,w77],[0,3,6,4,7,16,12,8,33,1,2,34,5,54,61,73,77]),([w8,w3,w45,w46,w16,w77],[0,3,6,4,34,7,12,1,39,24,33,36,41,2,20,5,54,78,68,51,61,77])]
noncomputable def s25_G6x5 : List StP :=[([w399,w8,w3,w46,w16,w77],[0,3,35,6,5,34,1,7,24,10,8,2,25,20,12,61,54,49,51,68]),([w5,w8,w3,w46,w16,w77],[3,35,5,1,34,13,10,12,7,20,21,8,22,2,30,6,61,57]),([w42,w8,w3,w46,w16,w77],[0,3,35,6,1,34,5,7,24,17,8,2,25,20,10,39,61,54,49,51,57]),([w62,w0,w3,w46,w16,w77],[0,3,5,4,6,7,16,12,33,10,8,22,14,34,61,57,50,63]),([w62,w3,w46,w16,w77],[0,3,33,5,34,6,7,22,9,10,12,39,1,14,49,61,71,57,68,66]),([w24,w8,w3,w46,w16,w77],[0,3,35,1,34,9,6,12,39,2,5,29,7,68,51,49,74]),([w8,w17,w3,w16,w77],[1,2,3,4,5,13,9,8,7,12,10,59,51])]
noncomputable def s25_D6 : BTree StP :=(BN (BN (BN (BN (BL s25_G6x0) (BL s25_G6x1)) (BL s25_G6x2)) (BL s25_G6x3)) (BN (BL s25_G6x4) (BL s25_G6x5)))
set_option maxHeartbeats 0 in theorem s25_C6x0 : K true s25_T s25_t 5 s25_D5 s25_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s25_C6x1 : K true s25_T s25_t 5 s25_D5 s25_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s25_C6x2 : K true s25_T s25_t 5 s25_D5 s25_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s25_C6x3 : K true s25_T s25_t 5 s25_D5 s25_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s25_C6x4 : K true s25_T s25_t 5 s25_D5 s25_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s25_C6x5 : K true s25_T s25_t 5 s25_D5 s25_G6x5 = true := by decide +kernel
theorem s25_I6 : LevelNT true s25_T 6 s25_D6 := (LN (LN (LN (LN (LL s25_B s25_W s25_I5 s25_C6x0) (LL s25_B s25_W s25_I5 s25_C6x1)) (LL s25_B s25_W s25_I5 s25_C6x2)) (LL s25_B s25_W s25_I5 s25_C6x3)) (LN (LL s25_B s25_W s25_I5 s25_C6x4) (LL s25_B s25_W s25_I5 s25_C6x5)))
noncomputable def s25_G7x0 : List StP :=[([w32,w8,w0,w3,w16,w77],[0,1,3,4,6,7,9,2,10,16,11,17,5,15,18,54,56,49,50,51]),([w5,w8,w0,w3,w16,w77],[0,2,3,5,4,15,1,10,13,7,19,16,12,20,21,6,9,22,50,57,58]),([w42,w8,w0,w3,w16,w77],[0,2,3,6,4,15,1,5,7,19,24,16,17,20,10,25,51,54,60,57,61,47]),([w100,w8,w0,w3,w16,w77],[1,2,3,4,8,6,5,9,20,10,26,11,13,12,7,27,49,50,62]),([w24,w8,w0,w3,w16,w77],[0,1,2,3,4,9,15,6,12,16,13,5,7,29,50,51,63,64]),([w8,w0,w6,w3,w16,w77],[2,3,4,5,15,12,24,13,7,30,16,10,1,6,31,62,51,49]),([w8,w0,w20,w3,w16,w77],[0,1,3,6,4,7,2,5,9,16,26,12,11,10,15,32,59,49,54,47]),([w8,w0,w3,w7,w16,w77],[0,1,3,5,4,9,11,12,6,15,33,10,13,2,28,7,49,62,57,63])]
noncomputable def s25_G7x1 : List StP :=[([w10,w8,w3,w16,w77],[3,4,5,6,7,10,1,2,9,15,12,8,53,49,47,54,51,55]),([w72,w8,w0,w3,w16,w77],[0,1,3,4,5,11,7,9,10,15,12,2,14,6,57,59,54,47,48])]
noncomputable def s25_G7x2 : List StP :=[([w4,w8,w0,w3,w16,w77],[1,3,4,5,9,2,12,6,8,10,13,11,7,14,49,50,51,52]),([w11,w8,w0,w3,w16,w77],[3,4,5,6,7,10,1,16,9,12,8,2,23,59,49,54,47,55]),([w29,w8,w0,w3,w16,w77],[0,1,3,5,4,10,7,2,9,8,19,12,11,6,28,59,50,51,47]),([w8,w0,w3,w46,w16,w77],[0,3,5,6,4,12,16,7,33,10,8,1,2,34,49,55,51,54,47,57,61]),([w8,w3,w46,w16,w77],[0,3,35,5,6,1,34,9,7,12,10,8,2,55,49,54,47])]
noncomputable def s25_D7 : BTree StP :=(BN (BN (BL s25_G7x0) (BL s25_G7x1)) (BL s25_G7x2))
set_option maxHeartbeats 0 in theorem s25_C7x0 : K true s25_T s25_t 6 s25_D6 s25_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s25_C7x1 : K true s25_T s25_t 6 s25_D6 s25_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s25_C7x2 : K true s25_T s25_t 6 s25_D6 s25_G7x2 = true := by decide +kernel
theorem s25_I7 : LevelNT true s25_T 7 s25_D7 := (LN (LN (LL s25_B s25_W s25_I6 s25_C7x0) (LL s25_B s25_W s25_I6 s25_C7x1)) (LL s25_B s25_W s25_I6 s25_C7x2))
noncomputable def s25_G8x0 : List StP :=[([w8,w0,w3,w16,w77],[0,1,2,3,4,5,6,7,8,9,10,11,12,46,47,48])]
noncomputable def s25_D8 : BTree StP :=(BL s25_G8x0)
set_option maxHeartbeats 0 in theorem s25_C8x0 : K true s25_T s25_t 7 s25_D7 s25_G8x0 = true := by decide +kernel
theorem s25_I8 : LevelNT true s25_T 8 s25_D8 := (LL s25_B s25_W s25_I7 s25_C8x0)
theorem s25_L : LowN true s25_R s25_T 9 := lowSearchT s25_B s25_I8 48 (rfl)
def stop_T : Nat := 0x132253e213eee2ee132253e213eee2ee
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,8,24),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,10,[0,5,3,1,4]),(0xffff0000ffff0000ffff0000ffff,10,[2,1,0,3,5]),(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[2,5,0,4,1]),(0xffffffff00000000ffffffff,9,[2,0,1,4,3]),(0x50505050505050505050505050505050,7,[3,5,1,4]),(0xff00ff0000000000ff00ff00,7,[2,0,1,4]),(0xffff000000000000ffff00000000,7,[2,1,0,3]),(0xaaaa0000aaaa0000aaaa0000aaaa,6,[3,5,1,2]),(0x555555550000000055555555,6,[2,4,1,3]),(0xf0f0f0f000000000f0f0f0f000000000,6,[0,3,1,4]),(0x505000005050000050500000505,5,[3,5,1]),(0x80808080808080808080808080808080,4,[3,4,5]),(0x50005000500050005000500050005000,4,[5,1,4]),(0x30003000300030003000300030003000,4,[4,5,0]),(0x8888000088880000888800008888,4,[3,5,2]),(0x3030000030300000303000003030,4,[0,3,5]),(0x3300000033000000330000003300,4,[0,5,2]),(0x50505050000000005050505,4,[4,1,3]),(0x303030300000000030303030,4,[0,3,4]),(0x550055000000000055005500,4,[2,4,1]),(0x330033000000000033003300,4,[0,4,2]),(0x33330000000000003333000000000000,4,[0,3,2]),(0x3333000000000000333300000000,4,[0,3,2]),(0x333300000000000033330000,4,[0,3,2]),(0xf0f0000000000000f0f0000,4,[0,1,3]),(0xaa000000aa000000aa000000aa00,3,[5,1,2]),(0xf0000000f0000000f0000000f00000,3,[0,1,5]),(0xf0000000f0000000f0000000f0000,3,[0,1,5]),(0x50505050000000005050505000000000,3,[3,1,4]),(0xaa00aa0000000000aa00aa00,3,[4,1,2]),(0xf000f00000000000f000f000000000,3,[0,1,4]),(0xaaaa000000000000aaaa00000000,3,[3,1,2]),(0xff00000000000000ff0000000000,3,[0,1,2]),(0xff00000000000000ff00000000,3,[2,0,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) stop_B s12_B s12_L rfl,mkSlice (w:=0) stop_B s19_B s19_L rfl,mkSlice (w:=8) stop_B s22_B s22_L rfl,mkSlice (w:=0) stop_B s25_B s25_L rfl,mkSlice (w:=4) stop_B s5_B s5_L rfl,mkSlice (w:=8) stop_B s21_B s21_L rfl,mkSlice (w:=32) stop_B s15_B s15_L rfl,mkSliceN (w:=1) stop_B s17_B s17_L rfl,mkSlice (w:=0) stop_B s23_B s23_L rfl,mkSlice (w:=36) stop_B s9_B s9_L rfl,mkSlice (w:=0) stop_B s18_B s18_L rfl,mkSliceN (w:=7) stop_B s11_B s11_L rfl,mkSlice (w:=12) stop_B s1_B s1_L rfl,mkSlice (w:=12) stop_B s6_B s6_L rfl,mkSliceN (w:=3) stop_B s16_B s16_L rfl,mkSlice (w:=4) stop_B s2_B s2_L rfl,mkSlice (w:=8) stop_B s13_B s13_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=4) stop_B s2_B s2_L rfl,mkSlice (w:=8) stop_B s20_B s20_L rfl,mkSlice (w:=8) stop_B s13_B s13_L rfl,mkSlice (w:=48) stop_B s13_B s13_L rfl,mkSlice (w:=32) stop_B s13_B s13_L rfl,mkSlice (w:=16) stop_B s13_B s13_L rfl,mkSlice (w:=16) stop_B s1_B s1_L rfl,mkSliceN (w:=9) stop_B s14_B s14_L rfl,mkSlice (w:=20) stop_B s4_B s4_L rfl,mkSlice (w:=16) stop_B s4_B s4_L rfl,mkSlice (w:=36) stop_B s4_B s4_L rfl,mkSliceN (w:=9) stop_B s14_B s14_L rfl,mkSlice (w:=36) stop_B s4_B s4_L rfl,mkSliceN (w:=33) stop_B s14_B s14_L rfl,mkSliceN (w:=40) stop_B s14_B s14_L rfl,mkSlice (w:=32) stop_B s14_B s14_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (23,[(0,0,2)]))) (RL (1,[(3,1,2),(0,1,3)]))) (RN (RL (0,[(1,1,3)])) (RL (1,[(1,1,2),(0,3,5)])))) (RN (RN (RL (1,[(2,1,2)])) (RL (1,[(2,1,2),(2,3,5)]))) (RN (RL (0,[(3,0,2),(3,1,3)])) (RL (12,[]))))) (RN (RN (RN (RL (0,[(3,1,2)])) (RL (0,[(1,1,3),(3,0,5)]))) (RN (RL (15,[])) (RL (17,[])))) (RN (RN (RL (2,[(0,2,4)])) (RL (1,[(3,1,2),(2,3,5)]))) (RN (RL (0,[(3,0,3),(3,1,2)])) (RL (10,[(0,0,2)])))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,0,3),(3,0,3)]))) (RN (RL (14,[])) (RL (0,[(1,1,3),(0,2,5)])))) (RN (RN (RL (1,[(3,2,3)])) (RL (0,[(1,0,3),(0,2,3)]))) (RN (RL (5,[(1,1,2)])) (RL (0,[(1,1,3),(3,0,5),(2,2,6)]))))) (RN (RN (RN (RL (0,[(1,0,3)])) (RL (4,[(1,1,2)]))) (RN (RL (19,[])) (RL (21,[(0,0,2)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (2,[(1,2,4),(0,0,5)]))) (RN (RL (10,[])) (RL (25,[]))))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,1),(3,3,5)]))) (RN (RL (20,[])) (RL (0,[(3,1,3),(2,2,5)])))) (RN (RN (RL (2,[(3,2,4)])) (RL (0,[(0,2,3),(1,0,5)]))) (RN (RL (6,[(1,1,2)])) (RL (10,[(1,1,2)]))))) (RN (RN (RN (RL (3,[(2,1,2)])) (RL (1,[(0,1,2),(1,1,2)]))) (RN (RL (13,[])) (RL (5,[(1,1,2),(0,0,4)])))) (RN (RN (RL (0,[(0,2,3)])) (RL (1,[(3,2,3),(1,1,5)]))) (RN (RL (0,[(3,0,2),(3,3,5)])) (RL (4,[(0,0,2),(1,1,4)])))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(3,0,2),(1,0,3)]))) (RN (RL (6,[(3,1,3)])) (RL (31,[])))) (RN (RN (RL (1,[(0,1,2)])) (RL (0,[(1,0,1),(0,2,3)]))) (RN (RL (4,[(2,0,1)])) (RL (0,[(3,1,3),(1,0,5),(0,2,6)]))))) (RN (RN (RN (RL (1,[(3,1,3)])) (RL (0,[(3,1,3),(1,0,5)]))) (RN (RL (18,[])) (RL (32,[])))) (RN (RN (RL (2,[(1,2,4)])) (RL (29,[]))) (RN (RL (23,[])) (RL (16,[(0,0,2)])))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(0,1,3),(2,2,5)]))) (RN (RL (11,[])) (RL (1,[(0,2,3),(1,1,5)])))) (RN (RN (RL (0,[(3,0,3)])) (RL (0,[(2,2,3),(1,0,5)]))) (RN (RL (6,[(0,2,3)])) (RL (10,[(2,0,2)]))))) (RN (RN (RN (RL (1,[(3,1,2)])) (RL (1,[(0,1,2),(2,3,5)]))) (RN (RL (6,[(3,1,2)])) (RL (6,[(1,1,2),(0,0,4)])))) (RN (RN (RL (1,[(0,2,3)])) (RL (0,[(3,0,2),(1,3,5)]))) (RN (RL (0,[(1,0,3),(3,1,2)])) (RL (1,[(1,1,2),(0,0,5),(0,1,3)])))))) (RN (RN (RN (RN (RL (6,[])) (RL (1,[(0,2,3),(2,1,5)]))) (RN (RL (21,[])) (RL (28,[])))) (RN (RN (RL (0,[(3,0,2)])) (RL (1,[(1,1,2),(0,1,3)]))) (RN (RL (0,[(1,0,3),(3,1,5)])) (RL (30,[]))))) (RN (RN (RN (RL (0,[(2,2,3)])) (RL (1,[(1,1,2),(0,2,3)]))) (RN (RL (16,[])) (RL (4,[(2,0,1),(2,0,2)])))) (RN (RN (RL (3,[(1,1,2)])) (RL (1,[(1,1,2),(0,0,5)]))) (RN (RL (1,[(3,1,2),(3,2,3)])) (RL (0,[(1,0,3),(3,1,5),(2,2,6)]))))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,0,2),(0,3,5)]))) (RN (RL (4,[(2,0,2)])) (RL (0,[(1,0,1),(0,2,5)])))) (RN (RN (RL (3,[(3,1,2)])) (RL (1,[(0,1,3),(1,2,5)]))) (RN (RL (0,[(1,0,3),(3,1,3)])) (RL (20,[(0,0,2)]))))) (RN (RN (RN (RL (2,[(2,2,4)])) (RL (1,[(3,2,3),(2,1,5)]))) (RN (RL (4,[(3,1,2)])) (RL (6,[(1,1,2),(0,2,3)])))) (RN (RN (RL (1,[(0,1,3)])) (RL (3,[(1,1,2),(0,0,5)]))) (RN (RL (1,[(2,1,2),(3,1,2)])) (RL (24,[])))))) (RN (RN (RN (RN (RL (0,[(3,1,3)])) (RL (9,[]))) (RN (RL (4,[(0,0,2)])) (RL (33,[])))) (RN (RN (RL (8,[])) (RL (0,[(1,0,1),(0,3,5)]))) (RN (RL (5,[(2,1,2)])) (RL (27,[]))))) (RN (RN (RN (RL (7,[])) (RL (0,[(3,0,3),(2,2,5)]))) (RN (RL (6,[(3,2,3)])) (RL (26,[])))) (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(1,0,3),(0,2,5)]))) (RN (RL (22,[])) (RL (19,[(0,0,2)])))))))))
def stop_t : Tabs := (129,97,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (56,48))) (RN (RL (60,62)) (RL (53,29)))) (RN (RN (RL (38,34)) (RL (44,36))) (RL (2,8)))) (RN (RN (RN (RL (57,61)) (RL (15,45))) (RL (39,55))) (RN (RN (RL (40,8)) (RL (46,42))) (RL (39,36))))) (RN (RN (RN (RN (RL (2,34)) (RL (33,35))) (RL (1,11))) (RN (RN (RL (15,11)) (RL (3,43))) (RL (2,32)))) (RN (RN (RN (RL (9,11)) (RL (28,20))) (RL (60,52))) (RN (RN (RL (23,55)) (RL (25,26))) (RL (56,58)))))) (RN (RN (RN (RN (RN (RL (2,10)) (RL (14,4))) (RL (60,61))) (RN (RN (RL (44,12)) (RL (37,36))) (RL (1,32)))) (RN (RN (RN (RL (13,45)) (RL (15,31))) (RL (9,10))) (RN (RN (RL (25,27)) (RL (46,45))) (RL (33,43))))) (RN (RN (RN (RN (RL (14,10)) (RL (22,30))) (RL (53,52))) (RN (RN (RL (40,42)) (RL (17,29))) (RL (38,36)))) (RN (RN (RN (RL (18,50)) (RL (24,16))) (RL (21,29))) (RN (RN (RL (39,47)) (RL (24,26))) (RL (39,45))))))) (RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (18,16))) (RL (3,0))) (RN (RN (RL (49,48)) (RL (9,43))) (RL (19,51)))) (RN (RN (RN (RL (38,54)) (RL (9,0))) (RL (39,35))) (RN (RN (RL (1,35)) (RL (6,4))) (RL (49,51))))) (RN (RN (RN (RN (RL (13,29)) (RL (9,8))) (RL (46,62))) (RN (RN (RL (2,35)) (RL (41,32))) (RL (23,31)))) (RN (RN (RN (RL (17,16)) (RL (37,45))) (RL (1,8))) (RN (RN (RL (28,29)) (RL (6,34))) (RL (33,34)))))) (RN (RN (RN (RN (RN (RL (53,61)) (RL (60,63))) (RL (18,26))) (RN (RN (RL (3,11)) (RL (33,0))) (RL (25,29)))) (RN (RN (RN (RL (46,47)) (RL (53,54))) (RL (57,59))) (RN (RN (RL (40,32)) (RL (3,10))) (RL (41,43))))) (RN (RN (RN (RN (RL (53,55)) (RL (22,54))) (RL (2,11))) (RN (RN (RL (14,30)) (RL (24,48))) (RL (24,58)))) (RN (RN (RN (RL (24,8)) (RL (41,42))) (RL (15,47))) (RN (RN (RL (2,42)) (RL (24,27))) (RL (28,30)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D6 : BTree StP := BL []
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := levelEmpty
noncomputable def stop_G7x0 : List StP :=[([w402,w8,w0,w403,w16,w77,w404],[1,3,6,7,9,65,10,12,11,69,61,54,24,25,14,16,17,26,2,5,224,131,158]),([w8,w0,w250,w405,w16,w77,w404],[1,2,5,6,7,12,44,9,3,38,47,25,29,14,16,17,10,8,79,192,217,131,138]),([w8,w0,w250,w406,w16,w77,w404],[1,2,5,6,7,12,44,48,47,52,38,79,17,10,14,15,16,8,3,226,131]),([w8,w0,w190,w3,w405,w77,w404],[1,2,3,5,6,7,79,12,44,9,16,47,29,81,10,25,90,14,17,97,192,131])]
noncomputable def stop_G7x1 : List StP :=[([w402,w8,w0,w407,w16,w77,w404],[1,3,4,6,7,9,10,12,11,69,61,24,25,14,16,17,55,26,2,5,201,131,158]),([w5,w408,w0,w3,w16,w77,w404],[5,6,7,11,10,1,2,79,12,9,33,81,39,17,15,16,46,3,43,64,131,132,134]),([w409,w410,w0,w3,w16,w77,w404],[2,5,6,7,47,11,10,28,8,12,9,17,23,15,16,1,199,134]),([w411,w412,w0,w3,w16,w77,w404],[22,6,7,47,69,10,19,33,28,12,9,17,50,16,1,199,134]),([w35,w0,w250,w6,w16,w77,w404],[3,5,6,4,7,25,9,10,1,13,12,16,72,18,44,70,79,17,43,30,96,140,158,144])]
noncomputable def stop_G7x2 : List StP :=[([w8,w0,w41,w3,w413,w77,w404],[1,2,3,5,6,7,9,47,12,33,24,19,54,50,78,14,16,69,10,132,158]),([w8,w0,w250,w6,w413,w16,w77,w404],[5,6,3,11,7,10,52,69,12,60,54,16,25,1,2,47,62,140,217,131,158]),([w8,w0,w190,w6,w3,w413,w77,w404],[5,6,7,79,3,11,10,52,54,69,16,25,60,12,1,2,62,131,140,217]),([w8,w0,w190,w3,w413,w77,w404],[1,2,3,5,6,7,79,11,10,12,9,44,54,81,90,14,15,16,17,132,131]),([w412,w0,w41,w3,w16,w77,w404],[1,22,6,7,69,19,33,12,47,38,17,52,78,14,50,16,10,3,215,134])]
noncomputable def stop_G7x3 : List StP :=[([w414,w8,w0,w403,w16,w77,w404],[1,3,13,6,7,10,9,31,58,25,12,79,14,16,17,23,5,70,192,131,134]),([w415,w0,w6,w3,w16,w77,w404],[3,6,11,7,12,4,1,62,9,38,39,25,16,76,17,10,60,26,74,43,95,200,140]),([w8,w0,w250,w413,w16,w77,w404],[1,2,5,6,7,11,10,12,44,9,3,54,14,15,16,17,8,47,217,140]),([w8,w0,w407,w16,w77,w404,w416],[1,2,3,4,6,7,8,9,12,11,10,24,25,14,16,17,23,5,201,131])]
noncomputable def stop_G7x4 : List StP :=[([w417,w8,w79,w0,w250,w16,w77,w404],[5,6,7,12,9,38,48,47,28,69,1,2,11,62,63,23,131,138]),([w417,w8,w0,w250,w16,w77,w404],[5,6,7,47,69,12,28,9,95,38,48,11,15,16,17,10,8,1,131,225,134]),([w320,w418,w0,w3,w16,w77,w404],[5,34,6,7,19,68,1,3,41,4,21,16,39,9,43,15,17,92,20,70,131,132,134]),([w320,w0,w250,w16,w77,w404],[1,3,5,34,6,7,41,91,12,4,9,11,50,42,20,14,16,96,131,134,213]),([w418,w0,w6,w3,w16,w77,w404],[5,6,7,19,1,43,3,12,76,4,16,10,39,9,21,15,17,2,40,74,13,131,132,134]),([w419,w0,w3,w16,w77,w404],[1,46,2,68,5,6,7,35,71,19,41,9,42,15,16,31,12,131,132])]
noncomputable def stop_G7x5 : List StP :=[([w402,w24,w0,w250,w6,w16,w77,w404],[6,3,7,65,9,12,11,24,25,16,62,26,40,5,70,13,71,83,10,23,60,202,192]),([w402,w8,w0,w250,w190,w16,w77,w404],[1,6,7,79,10,42,12,69,11,60,24,52,25,26,2,3,5,28,192,217,218]),([w420,w0,w3,w16,w77,w404],[1,2,40,4,5,6,7,11,10,91,12,9,17,14,66,15,16,131,132]),([w320,w0,w190,w3,w16,w77,w404],[1,5,34,6,7,41,91,12,11,42,79,81,52,50,14,16,93,3,131,132,134]),([w421,w0,w197,w3,w16,w77,w404],[2,5,92,45,6,7,8,11,10,17,12,52,43,15,16,1,131,135,132]),([w421,w0,w3,w16,w77,w404],[1,2,40,4,5,6,7,8,35,11,10,9,17,43,15,16,12,132,138]),([w8,w0,w190,w422,w16,w77,w404],[1,2,5,6,7,11,10,12,44,42,79,52,81,14,15,16,55,3,192,201])]
noncomputable def stop_D7 : BTree StP :=(BN (BL stop_G7x0) (BN (BN (BL stop_G7x1) (BL stop_G7x2)) (BN (BL stop_G7x3) (BN (BL stop_G7x4) (BL stop_G7x5)))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := by decide +kernel
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x1) (LL stop_B stop_W stop_I6 stop_C7x2)) (LN (LL stop_B stop_W stop_I6 stop_C7x3) (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5)))))
noncomputable def stop_G8x0 : List StP :=[([w423,w8,w0,w250,w16,w77,w404],[0,3,4,13,6,7,12,9,10,8,25,18,16,17,23,1,5,84,203,131,202,206,189,204]),([w424,w8,w0,w250,w16,w77,w404],[1,2,6,7,10,9,27,5,78,12,65,29,8,70,14,16,17,31,3,32,11,203,202,204,206,155]),([w8,w0,w403,w18,w16,w77,w404],[0,1,3,5,6,12,13,7,65,10,9,11,16,54,25,44,14,15,17,2,131,134,190,202,102]),([w8,w0,w6,w3,w405,w16,w77,w404],[0,5,6,7,3,13,12,19,9,16,47,8,10,50,60,17,1,2,43,79,192,150,135,223,134,139]),([w8,w0,w3,w16,w425,w77,w404],[1,3,5,6,7,47,10,12,52,64,60,48,17,14,15,16,31,25,2,11,142,131,134,104])]
noncomputable def stop_G8x1 : List StP :=[([w424,w8,w0,w250,w6,w16,w77,w404],[6,7,5,78,13,12,10,9,8,65,29,16,17,31,1,2,3,32,43,11,192,200,204,152,203,206,155]),([w409,w8,w0,w3,w16,w77,w404,w426],[2,6,7,47,10,28,8,48,52,12,17,23,16,1,5,132,135,144]),([w24,w0,w6,w3,w16,w77,w404,w427],[6,7,3,5,77,10,12,1,52,39,62,48,44,16,17,15,28,76,40,70,13,11,73,55,131,132,134]),([w8,w0,w190,w3,w16,w77,w404,w427],[1,6,7,10,12,79,5,69,48,52,81,44,17,55,14,15,16,2,3,53,11,131,201,132]),([w8,w0,w197,w3,w16,w77,w404,w426],[2,6,7,47,10,28,8,48,12,52,17,31,16,60,1,5,132,135,144])]
noncomputable def stop_G8x2 : List StP :=[([w8,w428,w0,w3,w16,w77,w404],[1,5,20,6,7,64,69,77,9,10,19,39,50,70,16,78,17,131,132]),([w8,w429,w0,w3,w16,w77,w404],[1,2,5,6,7,10,12,9,79,48,27,78,55,14,15,16,17,25,3,135,210,131,158]),([w8,w430,w0,w3,w16,w77,w404],[2,5,20,45,6,7,83,9,10,48,27,12,55,18,15,16,17,25,135,210,131,158]),([w8,w0,w41,w3,w16,w77,w404,w427],[1,6,7,12,47,38,52,5,69,33,48,78,17,14,15,16,10,2,3,53,11,131,201,132]),([w8,w0,w403,w16,w77,w404],[0,1,2,3,5,6,7,11,10,12,9,44,54,28,14,15,16,17,158,204,131,190]),([w8,w0,w250,w16,w77,w404,w427],[0,1,3,6,7,10,12,47,52,5,69,48,61,17,14,15,16,78,8,2,53,11,131,203,204])]
noncomputable def stop_G8x3 : List StP :=[([w431,w8,w0,w190,w3,w16,w77,w404],[0,1,2,6,7,10,42,27,5,12,79,19,52,81,50,55,14,16,11,78,192,201,150,135]),([w414,w8,w0,w18,w3,w16,w77,w404],[0,1,3,6,7,45,13,12,10,9,25,44,16,20,14,17,19,5,69,192,131,134,132,169]),([w423,w24,w0,w6,w3,w16,w77,w404],[6,7,3,45,13,76,9,10,25,12,18,83,16,17,19,1,40,5,55,35,84,192,141,205,150]),([w423,w8,w0,w190,w3,w16,w77,w404],[0,13,6,7,83,55,10,42,79,25,12,81,52,18,16,27,19,1,3,5,84,192,201,150,135]),([w424,w8,w209,w0,w3,w77,w404],[1,2,6,7,9,78,10,3,5,27,30,29,65,55,71,16,83,31,11,85,132,135,207,104])]
noncomputable def stop_G8x4 : List StP :=[([w5,w8,w0,w3,w406,w16,w77,w404],[5,6,7,47,52,38,2,12,33,48,79,17,10,15,16,1,3,34,69,160,131,132,103,150]),([w432,w8,w0,w3,w16,w77,w404],[1,5,6,7,9,3,35,2,19,47,10,8,16,50,13,17,31,12,79,64,131,201,135,143]),([w42,w8,w0,w3,w406,w77,w404],[1,3,5,6,7,52,38,35,2,47,8,48,54,79,15,16,17,31,12,37,49,88,132,131,158]),([w42,w8,w433,w3,w16,w77,w404],[26,2,6,7,83,19,9,37,13,10,8,71,35,16,15,27,17,31,12,18,67,47,131,150]),([w8,w434,w0,w3,w435,w16,w77,w404],[1,5,6,7,12,38,52,2,20,19,47,8,50,17,13,14,16,10,79,64,192,210,136,135,142]),([w8,w79,w433,w3,w16,w77,w404],[26,6,7,83,9,47,28,2,13,8,19,38,12,16,18,48,15,27,17,10,37,64,135,210,131]),([w8,w0,w6,w3,w406,w16,w77,w404],[0,5,6,7,47,69,12,48,52,38,79,44,16,17,10,15,8,1,2,3,73,62,144,134,132,142,103]),([w8,w0,w3,w406,w16,w436,w77,w404],[2,5,6,7,44,48,47,10,52,12,79,17,24,35,90,15,16,1,20,132,208,131,142])]
noncomputable def stop_G8x5 : List StP :=[([w402,w8,w0,w250,w16,w77,w404],[0,1,3,4,6,7,9,10,12,11,69,61,24,25,14,16,17,8,26,2,5,203,131,202,138,189,158,204]),([w409,w42,w8,w79,w0,w3,w77,w404],[5,6,7,9,38,11,12,2,47,28,8,3,71,48,15,16,1,49,40,20,67,132,138,131,142]),([w305,w8,w79,w0,w3,w77,w404],[1,5,6,7,47,9,2,20,10,11,28,8,35,54,48,24,21,15,16,31,37,49,40,132,131,158]),([w24,w0,w250,w6,w16,w77,w404],[0,5,6,3,13,76,7,11,10,9,65,1,12,18,16,71,15,17,25,2,40,70,83,158,192,113,131,204,190]),([w8,w0,w250,w190,w16,w77,w404],[0,1,2,5,6,7,11,10,12,44,42,79,52,28,14,15,16,8,3,131,217,192,113,202,203,190])]
noncomputable def stop_G8x6 : List StP :=[([w437,w8,w0,w3,w406,w16,w77,w404],[2,5,6,7,47,52,38,44,48,12,79,50,8,17,35,10,16,1,3,132,208,144,131]),([w42,w8,w0,w190,w3,w77,w404],[1,3,5,6,7,11,10,9,2,79,12,8,54,81,14,15,16,17,31,46,37,49,131,201,150]),([w42,w412,w0,w3,w16,w77,w404],[1,22,6,7,10,19,35,9,3,69,71,55,17,50,16,31,12,58,37,43,47,131,132]),([w272,w0,w250,w6,w16,w77,w404],[0,3,5,6,7,41,65,12,43,76,42,1,48,16,54,25,52,18,70,15,2,13,30,131,158,213]),([w8,w209,w79,w0,w3,w77,w404],[1,5,6,7,9,47,38,2,3,11,28,8,35,71,48,15,16,49,92,13,132,138,113]),([w8,w79,w0,w250,w6,w16,w77,w404],[0,5,6,7,47,12,9,28,38,11,69,16,48,25,8,15,17,10,1,2,3,13,62,63,134,131,204,138,200,190,158,206]),([w8,w0,w3,w16,w438,w77,w404],[1,3,5,6,7,12,13,77,11,10,9,33,16,31,14,15,17,2,25,131,150,134,158,102])]
noncomputable def stop_G8x7 : List StP :=[([w402,w8,w0,w190,w6,w3,w16,w77,w404],[0,6,7,11,79,12,69,42,16,25,44,24,10,1,26,3,5,13,52,62,55,28,140,131,142,192,137]),([w5,w412,w0,w3,w16,w77,w404],[0,3,22,6,7,10,4,9,12,11,55,61,17,79,25,50,16,1,2,43,131,139,132]),([w42,w8,w0,w41,w3,w77,w404],[1,3,5,6,7,9,38,2,47,11,12,8,31,78,48,14,36,15,16,37,74,64,131,201,153]),([w439,w8,w0,w3,w413,w16,w77,w404],[2,5,6,7,33,1,19,10,9,3,54,39,16,50,89,69,17,70,47,132,209,147]),([w272,w412,w0,w3,w16,w77,w404],[3,6,11,7,50,1,45,43,41,35,55,42,16,20,52,17,25,61,13,12,132,131]),([w24,w412,w0,w3,w16,w77,w404],[22,13,6,7,55,10,1,3,45,9,11,39,17,50,16,27,25,40,70,121,140,113,131,141])]
noncomputable def stop_G8x8 : List StP :=[([w402,w377,w8,w0,w3,w16,w77,w404],[0,6,7,1,3,4,9,11,69,10,12,25,16,24,55,44,14,17,26,2,5,70,79,23,201,131,138,142,133]),([w402,w5,w100,w0,w3,w16,w77,w404],[6,7,9,40,4,11,24,12,55,1,61,25,39,10,16,17,2,3,5,70,56,62,143,131,142,150]),([w402,w100,w0,w6,w3,w16,w77,w404],[0,6,7,40,12,11,4,9,1,62,24,39,25,10,16,76,17,60,26,3,5,74,13,55,80,200,140,131,142]),([w402,w8,w0,w41,w3,w16,w77,w404],[0,1,6,7,9,47,11,69,12,24,33,25,78,10,17,14,16,26,2,3,5,201,142,140,150]),([w402,w8,w0,w379,w3,w16,w77,w404],[1,3,4,6,7,9,10,12,11,23,25,24,33,14,16,17,5,56,64,69,142,143,131,150]),([w440,w8,w0,w3,w16,w77,w404],[1,2,5,6,7,11,10,35,64,42,20,52,69,54,15,16,31,12,3,131,132]),([w8,w0,w190,w3,w16,w77,w404,w441],[0,1,2,6,7,12,44,79,10,11,42,81,16,52,90,48,14,5,78,222,215,150,131,135,137])]
noncomputable def stop_G8x9 : List StP :=[([w442,w409,w8,w0,w3,w16,w77,w404],[0,6,7,9,47,2,5,12,10,11,28,8,24,23,15,16,17,1,3,48,64,199,143,142,150]),([w442,w8,w0,w197,w3,w16,w77,w404],[6,7,2,5,47,12,11,10,9,28,44,17,24,15,16,55,31,1,20,13,48,200,140,131,142,137]),([w402,w8,w0,w197,w3,w16,w77,w404],[20,45,6,7,12,9,10,11,69,55,25,17,24,44,16,1,26,2,5,200,140,131,142,137]),([w408,w8,w0,w3,w16,w77,w404],[0,1,2,5,6,7,11,10,44,42,79,52,81,39,90,15,16,46,3,70,113,132,131,215,135,158]),([w443,w8,w0,w3,w16,w77,w404],[1,3,13,6,11,7,55,10,45,42,25,39,52,20,48,16,27,70,121,140,147,202,150]),([w8,w79,w0,w3,w16,w77,w444],[1,5,6,7,12,52,24,47,2,48,28,8,11,14,15,16,17,10,49,20,13,132,138,131,220]),([w8,w0,w250,w16,w77,w404,w445],[1,2,3,4,6,8,12,11,16,17,72,9,10,13,14,5,7,94,131,221])]
noncomputable def stop_G8x10 : List StP :=[([w402,w24,w0,w6,w3,w16,w77,w404],[0,6,7,3,45,9,11,12,62,1,10,39,25,44,24,16,17,76,26,40,5,70,13,55,143,121,140,150]),([w402,w8,w0,w190,w3,w16,w77,w404],[0,1,6,7,79,11,69,42,10,12,44,25,81,52,24,55,14,16,26,2,3,5,201,140,150,142,137]),([w446,w8,w0,w3,w16,w77,w404],[1,3,4,5,6,7,9,10,11,13,12,33,14,15,16,17,2,132,138,150]),([w432,w8,w0,w3,w435,w16,w77,w404],[1,5,6,7,35,19,2,9,20,16,8,47,10,17,50,13,12,3,64,192,210,135,158]),([w8,w410,w79,w0,w3,w16,w77,w404],[0,5,6,7,2,48,47,38,28,8,9,17,11,15,16,10,1,49,20,13,132,131,134,142]),([w410,w79,w0,w3,w16,w77,w404],[0,1,5,6,7,12,10,9,11,47,2,28,8,24,48,17,14,15,16,49,92,43,132,138,131])]
noncomputable def stop_G8x11 : List StP :=[([w402,w8,w0,w18,w3,w16,w77,w404],[0,1,3,6,7,45,12,9,11,10,60,25,16,24,20,14,17,44,5,13,69,82,140,134,121]),([w8,w412,w79,w0,w3,w16,w77,w404],[6,11,7,47,69,38,28,9,55,25,48,17,50,16,10,58,1,3,13,63,132,131,134,142,121]),([w8,w79,w0,w3,w413,w77,w404],[1,5,6,7,9,47,12,24,2,3,11,28,8,54,15,14,16,10,37,49,132,138,103]),([w412,w79,w0,w3,w16,w77,w404],[0,1,22,6,7,12,10,9,47,69,28,19,24,48,17,55,14,50,16,58,3,43,63,132,138,131])]
noncomputable def stop_G8x12 : List StP :=[([w447,w8,w0,w3,w16,w77,w404,w416],[6,7,9,3,1,2,11,10,12,45,8,25,24,20,14,16,17,23,5,70,78,60,201,131,150]),([w42,w8,w448,w3,w16,w77,w404],[1,5,6,7,11,10,9,37,35,2,71,8,13,15,16,27,17,31,12,47,64,132,211,138]),([w449,w8,w0,w3,w16,w77,w404],[1,2,5,6,7,11,10,9,35,27,3,31,55,36,15,16,17,12,20,132,211,131,135]),([w450,w8,w0,w3,w16,w77,w404],[2,3,5,70,6,7,11,47,10,9,39,27,55,15,16,17,31,12,132,211,131,135]),([w415,w8,w0,w3,w16,w77,w404],[0,1,3,4,6,11,7,64,69,9,38,25,39,16,17,10,70,142,131,145,132,158]),([w408,w412,w0,w3,w16,w77,w404],[0,22,43,6,7,55,10,17,11,1,79,39,81,52,50,16,93,25,46,3,70,150,131,113,216]),([w8,w434,w0,w3,w16,w77,w404],[1,5,6,7,12,9,20,45,38,2,11,8,13,14,15,16,17,10,3,48,64,135,140,113,142])]
noncomputable def stop_G8x13 : List StP :=[([w451,w8,w0,w3,w16,w77,w404],[1,5,20,45,6,7,11,10,64,42,60,12,52,14,15,16,2,142,138,153]),([w42,w452,w0,w3,w16,w77,w404],[1,5,6,7,11,10,9,35,2,3,8,31,36,15,16,17,12,67,47,64,132,211,133,135]),([w100,w8,w453,w0,w3,w16,w77,w404],[6,11,7,9,2,20,38,1,4,25,27,39,31,16,17,10,90,40,53,5,70,79,64,192,210,134]),([w452,w79,w0,w3,w16,w77,w404],[1,5,6,7,12,9,10,11,47,2,28,8,24,14,15,16,17,49,3,64,132,138,121,103,137]),([w454,w79,w0,w3,w16,w77,w404],[1,5,6,7,12,9,10,11,47,2,28,8,24,14,15,16,17,49,3,64,132,138,121,103,137]),([w8,w79,w448,w3,w16,w77,w404],[1,2,5,6,7,12,9,47,13,10,11,28,8,24,14,15,16,27,17,37,49,73,132,138,158])]
noncomputable def stop_G8x14 : List StP :=[([w377,w8,w0,w3,w16,w77,w404,w416],[0,6,7,1,2,3,4,11,8,9,12,10,25,16,24,14,17,60,5,70,28,23,201,131,140,142]),([w5,w8,w0,w3,w413,w16,w77,w404],[0,5,6,7,11,10,9,3,2,12,33,54,15,16,17,1,34,47,69,142,140,143,131,150]),([w8,w0,w6,w3,w413,w16,w77,w404],[0,5,6,7,3,11,10,9,69,12,44,54,16,25,15,17,8,1,2,47,62,132,140,143,142,131,158])]
noncomputable def stop_G8x15 : List StP :=[([w377,w36,w0,w3,w16,w77,w404],[0,5,6,7,1,2,3,19,41,12,8,70,35,54,9,86,50,16,42,43,14,79,64,131,132]),([w5,w455,w0,w3,w16,w77,w404],[3,4,5,6,7,9,10,11,34,33,12,1,30,15,16,17,13,83,131,132,134]),([w5,w186,w0,w3,w16,w77,w404],[3,4,5,6,7,9,10,11,2,68,12,70,35,15,16,17,1,13,131,132,134]),([w42,w8,w0,w407,w16,w77,w404],[0,1,5,6,7,11,10,9,3,2,12,8,54,70,14,15,16,17,31,37,13,47,131,201,134,204,190]),([w305,w0,w6,w3,w16,w77,w404],[5,6,7,19,1,43,76,35,10,40,12,17,16,54,52,15,31,2,3,131,132]),([w456,w8,w0,w3,w413,w16,w77,w404],[2,5,6,7,11,10,44,9,1,3,54,39,90,15,16,17,70,79,132,209,145]),([w8,w79,w0,w250,w16,w77,w404],[1,5,6,7,12,9,10,11,47,2,28,8,24,48,14,15,16,17,49,3,13,131,217,218,204,144,203,219]),([w209,w0,w6,w3,w16,w77,w404],[5,6,7,19,1,13,76,35,10,3,12,9,71,16,15,17,2,40,132,113,140])]
noncomputable def stop_G8x16 : List StP :=[([w447,w186,w0,w3,w16,w77,w404],[0,5,6,7,11,10,9,46,1,2,68,71,12,70,35,14,15,16,17,31,13,47,131,132]),([w5,w209,w0,w3,w16,w77,w404],[5,6,7,11,10,9,3,12,1,2,35,68,71,15,16,17,40,13,132,133,135]),([w457,w8,w0,w3,w16,w77,w404],[1,3,5,13,6,7,11,47,10,9,55,39,70,15,16,27,17,28,132,212,131,135])]
noncomputable def stop_G8x17 : List StP :=[([w402,w8,w0,w250,w6,w16,w77,w404],[0,3,6,4,7,9,11,12,10,69,25,16,24,79,8,17,60,1,26,5,13,62,23,200,131,140,158,192,202,189]),([w458,w8,w0,w250,w16,w77,w404],[1,2,5,6,44,17,47,11,10,12,16,31,70,25,8,14,15,71,42,3,7,87,131,158,204,203]),([w5,w193,w0,w3,w16,w77,w404],[0,5,6,7,9,40,4,38,11,1,2,35,68,12,15,16,17,10,3,13,64,131,132,134,121]),([w5,w194,w0,w3,w16,w77,w404],[40,4,5,6,7,11,10,9,12,1,64,35,23,17,15,16,2,43,131,132,104]),([w409,w193,w0,w3,w16,w77,w404],[0,5,6,7,9,40,4,38,1,2,11,8,35,12,15,16,17,10,68,3,64,132,138,121,137]),([w417,w8,w0,w6,w3,w16,w77,w404],[0,5,6,7,47,28,9,19,12,69,16,10,50,8,17,13,64,62,63,131,142,135,134,210]),([w459,w0,w197,w3,w16,w77,w404],[0,5,6,7,1,2,47,48,10,91,28,35,12,9,17,21,75,11,66,15,16,92,20,13,132,138]),([w272,w0,w197,w3,w16,w77,w404],[0,5,20,45,6,7,1,2,29,41,91,35,12,42,16,11,52,66,17,13,131,132]),([w194,w0,w6,w3,w16,w77,w404],[0,40,45,5,6,7,19,10,1,35,43,12,9,17,16,91,15,93,13,64,131,132]),([w8,w460,w0,w3,w16,w77,w404],[1,2,5,6,7,12,9,47,38,48,64,28,69,11,14,15,16,17,10,3,135,142])]
noncomputable def stop_G8x18 : List StP :=[([w417,w8,w79,w0,w6,w3,w16,w77,w404],[0,5,6,7,47,9,28,38,48,12,25,16,69,62,63,138,142,131]),([w42,w8,w0,w250,w16,w77,w404],[1,5,6,7,11,10,9,3,2,12,8,54,70,14,15,16,17,31,37,13,47,131,134,204,203,182]),([w14,w320,w0,w3,w16,w77,w404],[3,45,5,6,7,19,10,9,1,34,35,68,16,42,15,43,13,12,131,132,134]),([w35,w0,w6,w3,w16,w77,w404],[0,3,45,5,6,7,19,10,9,1,35,13,12,16,44,15,17,43,68,140,135,158]),([w320,w0,w6,w3,w16,w77,w404],[0,3,45,5,6,7,19,41,43,12,76,16,42,52,15,1,34,13,131,160,161,132,102]),([w320,w0,w3,w16,w77,w404],[0,1,3,45,5,34,6,7,76,35,41,19,9,42,43,15,16,12,131,132,135,158]),([w8,w0,w407,w16,w77,w404],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,158,204,131,190])]
noncomputable def stop_G8x19 : List StP :=[([w377,w8,w0,w41,w3,w16,w77,w404],[5,6,7,1,19,12,2,16,47,9,10,8,50,78,17,14,3,13,64,63,209,142,137,132,158]),([w461,w0,w6,w3,w16,w77,w404],[3,45,5,6,7,19,13,76,12,70,10,9,35,16,15,17,1,68,140,113,132]),([w272,w0,w190,w6,w3,w16,w77,w404],[0,5,6,7,79,41,43,12,76,48,42,1,39,81,16,52,25,15,46,2,3,70,13,131,132,134]),([w462,w8,w0,w3,w16,w77,w404],[1,2,5,6,7,11,10,44,9,3,30,45,90,15,16,83,17,20,132,113,214])]
noncomputable def stop_D8 : BTree StP :=(BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BL stop_G8x2))) (BN (BL stop_G8x3) (BL stop_G8x4))) (BN (BN (BN (BN (BL stop_G8x5) (BL stop_G8x6)) (BL stop_G8x7)) (BN (BL stop_G8x8) (BN (BL stop_G8x9) (BN (BL stop_G8x10) (BL stop_G8x11))))) (BN (BN (BL stop_G8x12) (BN (BL stop_G8x13) (BL stop_G8x14))) (BN (BN (BL stop_G8x15) (BL stop_G8x16)) (BN (BN (BL stop_G8x17) (BL stop_G8x18)) (BL stop_G8x19))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := by decide +kernel
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2))) (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LL stop_B stop_W stop_I7 stop_C8x4))) (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x5) (LL stop_B stop_W stop_I7 stop_C8x6)) (LL stop_B stop_W stop_I7 stop_C8x7)) (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LN (LL stop_B stop_W stop_I7 stop_C8x9) (LN (LL stop_B stop_W stop_I7 stop_C8x10) (LL stop_B stop_W stop_I7 stop_C8x11))))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LN (LL stop_B stop_W stop_I7 stop_C8x13) (LL stop_B stop_W stop_I7 stop_C8x14))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x15) (LL stop_B stop_W stop_I7 stop_C8x16)) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x17) (LL stop_B stop_W stop_I7 stop_C8x18)) (LL stop_B stop_W stop_I7 stop_C8x19))))))
noncomputable def stop_G9x0 : List StP :=[([w463,w42,w8,w0,w3,w16,w77,w404],[0,6,7,10,2,3,52,5,12,19,54,18,8,17,35,15,16,31,1,37,22,13,11,47,133,104,134,135,136,132]),([w463,w8,w79,w0,w3,w16,w77,w404],[0,6,7,2,47,38,52,28,5,12,18,8,19,17,15,16,10,1,49,3,22,13,11,135,137,104,103]),([w14,w8,w0,w3,w16,w77,w404,w464],[3,6,7,10,47,52,5,1,13,8,35,17,72,31,16,34,11,55,12,132,113,144,104]),([w100,w8,w0,w3,w16,w77,w404,w465],[0,2,6,7,33,1,20,38,52,4,25,39,17,13,16,10,19,40,5,28,12,142,113,131,158,104])]
noncomputable def stop_G9x1 : List StP :=[([w5,w8,w0,w3,w16,w77,w404,w427],[0,3,6,7,10,47,52,5,12,55,48,61,17,15,16,31,1,2,53,11,57,60,131,139,104,121,142]),([w14,w8,w0,w3,w16,w77,w404,w427],[3,6,7,10,47,52,5,1,48,35,69,17,8,15,16,31,60,13,11,55,57,12,73,131,132,134,121]),([w272,w8,w0,w3,w16,w77,w404,w427],[3,6,7,1,41,5,47,35,52,48,55,42,31,61,16,15,2,53,11,62,69,12,131,132,117]),([w24,w8,w0,w3,w16,w77,w404,w427],[0,6,7,10,1,3,52,5,69,48,77,39,33,17,60,15,16,28,46,2,53,20,70,11,121,147,131,104,174,132]),([w8,w79,w0,w3,w16,w77,w404,w426],[0,1,6,7,12,10,2,47,52,48,28,8,17,24,14,16,49,5,31,23,132,135,144,104,103]),([w8,w79,w0,w3,w16,w77,w404,w427],[1,6,7,12,10,5,52,47,28,48,69,24,17,55,14,15,16,58,2,3,53,11,63,23,132,135,131,144,104,121]),([w8,w0,w6,w3,w16,w77,w404,w427],[0,3,6,7,5,47,10,12,52,69,48,16,28,17,8,15,60,1,13,11,73,62,55,131,148,104,102,113,169,150])]
noncomputable def stop_G9x2 : List StP :=[([w466,w42,w8,w0,w3,w16,w77,w404],[0,1,6,7,10,5,52,30,2,3,8,48,31,17,12,36,15,16,37,11,28,23,131,132,104,103]),([w42,w8,w0,w3,w16,w77,w404,w427],[0,1,6,7,10,35,3,52,5,69,48,54,55,17,15,16,31,12,58,2,53,11,47,59,23,131,132,104,103]),([w100,w8,w0,w3,w16,w77,w404,w427],[0,6,7,1,20,38,52,5,69,33,47,39,48,17,15,16,10,31,2,3,40,53,70,11,131,104,145,113])]
noncomputable def stop_G9x3 : List StP :=[([w423,w8,w0,w6,w3,w16,w77,w404],[0,3,6,7,4,9,10,13,12,25,8,16,28,17,19,5,43,55,18,113,148,131,150,151,135,121,127]),([w424,w5,w8,w0,w3,w16,w77,w404],[6,7,10,9,31,5,2,12,64,65,29,4,55,16,17,1,3,32,34,13,11,142,139,152,150,132,153]),([w424,w14,w8,w0,w3,w16,w77,w404],[0,6,7,10,9,31,5,1,13,8,29,30,65,16,17,18,2,3,32,34,11,12,132,135,152,150,103,154]),([w424,w272,w8,w0,w3,w16,w77,w404],[6,7,1,2,42,41,5,31,65,29,30,64,16,52,55,18,3,32,43,13,11,12,132,152,135,103,104]),([w424,w8,w0,w6,w3,w16,w77,w404],[0,6,7,5,31,13,12,10,9,65,8,29,16,17,1,2,3,32,43,11,150,148,152,132,155]),([w8,w0,w433,w3,w16,w77,w404],[0,3,4,5,6,7,12,9,18,13,19,10,16,50,27,17,2,102,103,150,131,135]),([w8,w0,w3,w435,w16,w77,w404],[0,1,2,5,6,7,12,33,20,42,38,19,47,52,50,13,14,16,10,3,102,103,142,104]),([w8,w0,w3,w406,w16,w77,w404],[0,1,2,5,6,7,12,33,48,47,38,52,17,79,10,14,15,16,69,3,103,144,104,158,198,113])]
noncomputable def stop_G9x4 : List StP :=[([w42,w8,w79,w0,w3,w77,w404],[0,1,5,6,7,9,38,11,12,3,47,28,2,8,31,30,48,36,15,16,37,49,131,135,104,138]),([w8,w412,w0,w3,w16,w77,w404],[0,3,13,6,11,7,55,10,4,9,25,50,17,77,16,27,1,113,103,131,176,150,108]),([w8,w467,w0,w3,w16,w77,w404],[0,1,3,6,11,7,50,12,10,4,2,42,64,52,20,14,16,25,13,121,138,140,103,185,104]),([w8,w0,w250,w6,w16,w77,w404],[0,3,5,6,4,7,9,10,11,13,12,8,16,77,25,15,17,1,2,43,113,131,158,189,110,190]),([w412,w0,w3,w16,w77,w404],[0,1,3,45,22,43,6,7,33,35,10,19,9,17,50,16,69,12,103,176,150,113,127])]
noncomputable def stop_G9x5 : List StP :=[([w402,w42,w8,w0,w3,w16,w77,w404],[0,1,6,7,9,3,10,11,35,31,55,58,24,25,36,16,17,12,26,2,5,47,23,59,143,132,140,104,131,103,121,133]),([w402,w100,w8,w0,w3,w16,w77,w404],[0,6,7,9,20,1,4,11,55,24,61,25,39,10,60,16,17,26,2,3,40,5,30,145,140,131,104,121,146,113,142,102])]
noncomputable def stop_G9x6 : List StP :=[([w442,w8,w79,w0,w3,w16,w77,w404],[0,1,6,7,9,5,12,24,47,2,28,11,8,10,14,15,16,17,49,48,31,23,138,132,104,103,137]),([w402,w5,w8,w0,w3,w16,w77,w404],[0,3,4,6,7,9,10,11,12,23,25,24,33,16,17,55,1,2,5,8,56,57,121,138,139,140,141,127,142]),([w402,w14,w8,w0,w3,w16,w77,w404],[3,4,6,7,9,10,1,11,58,35,24,25,60,16,17,8,26,5,13,55,57,12,143,144,102,113,127,103,121]),([w402,w272,w8,w0,w3,w16,w77,w404],[0,3,6,7,4,9,1,11,41,55,35,24,42,61,20,25,16,2,5,56,60,12,62,143,144,121,117,103]),([w402,w24,w8,w0,w3,w16,w77,w404],[0,6,7,9,3,1,10,45,11,55,44,25,39,24,16,17,46,26,2,5,20,30,121,140,147,104,141]),([w402,w8,w79,w0,w3,w16,w77,w404],[0,1,6,7,9,47,11,12,24,28,55,58,10,25,14,16,17,26,2,3,5,23,63,143,144,104,103,121,137]),([w402,w8,w0,w6,w3,w16,w77,w404],[0,3,6,7,4,9,11,12,10,60,25,16,8,24,28,17,1,26,5,13,62,55,148,140,131,121,149,127,102,150])]
noncomputable def stop_G9x7 : List StP :=[([w42,w8,w0,w3,w16,w77,w404,w416],[0,1,6,7,9,35,2,3,10,8,11,31,24,25,36,16,17,12,37,5,28,23,143,140,104,131,103,133]),([w452,w0,w3,w16,w77,w404],[0,1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,64,17,102,103,153]),([w8,w448,w0,w3,w16,w77,w404],[0,1,3,4,5,6,7,9,10,11,12,13,14,15,16,27,17,2,102,103,132,104]),([w8,w0,w3,w413,w16,w77,w404],[0,1,2,5,6,7,11,10,12,33,9,3,54,14,15,16,69,17,47,103,140,104,158,196,113])]
noncomputable def stop_G9x8 : List StP :=[([w5,w42,w8,w0,w3,w16,w77,w404],[0,5,6,7,11,10,9,3,12,2,54,55,15,16,17,31,66,1,34,47,64,58,67,131,134,109,153,102,113,136,139]),([w5,w100,w0,w3,w16,w77,w404],[0,5,6,7,9,40,4,38,2,33,11,12,1,39,25,15,16,17,10,3,13,30,131,142,158,153,159,102,113,109,122]),([w42,w36,w8,w0,w3,w16,w77,w404],[0,5,6,7,2,3,11,10,9,30,8,54,50,42,41,70,16,31,35,1,37,64,28,132,131,158,113]),([w100,w194,w8,w0,w3,w16,w77,w404],[5,6,7,1,20,19,10,42,64,4,16,23,39,50,52,2,40,70,28,142,131,113,109]),([w305,w8,w0,w3,w16,w77,w404],[0,1,2,5,6,7,11,10,35,33,42,20,52,54,69,15,16,31,3,102,132,143,103,104,171,122,113]),([w8,w186,w0,w3,w16,w77,w404],[0,2,3,4,5,6,7,8,9,10,11,70,35,13,15,16,17,1,113,132,140,158,116,169,104,179]),([w8,w79,w0,w3,w16,w77,w404,w468],[6,7,9,47,2,11,12,18,8,24,28,50,48,77,10,16,17,1,51,49,3,5,13,135,104,131,121,184,103]),([w8,w0,w250,w16,w77,w404],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,158,113,189,190,191,110])]
noncomputable def stop_G9x9 : List StP :=[([w447,w42,w8,w0,w3,w16,w77,w404],[0,5,6,7,11,10,9,1,3,2,12,8,54,14,15,16,17,31,37,30,64,28,131,134,142,137,128,132,136,109]),([w100,w0,w6,w3,w16,w77,w404],[0,5,6,7,19,1,13,40,12,8,4,9,16,10,39,15,17,2,3,43,74,113,131,150,128,168,102]),([w8,w0,w41,w3,w16,w77,w404],[0,1,2,5,6,7,12,33,9,47,38,48,78,17,11,14,15,16,69,10,3,102,142,186,109,103,104,113]),([w8,w0,w3,w469,w16,w77,w404],[0,1,2,5,6,7,11,10,12,33,9,3,77,13,14,15,16,17,20,121,103,104,197])]
noncomputable def stop_G9x10 : List StP :=[([w377,w8,w0,w3,w16,w77,w404],[0,5,6,7,1,2,3,4,19,10,12,9,8,16,50,13,14,17,30,64,28,113,131,150,156,128,103,109]),([w42,w14,w8,w0,w3,w16,w77,w404],[5,6,7,11,10,9,3,1,35,54,58,15,16,17,31,8,69,37,2,34,13,47,12,132,131,134,122]),([w42,w272,w8,w0,w3,w16,w77,w404],[5,6,7,1,41,11,3,9,35,54,2,50,42,16,55,66,31,67,47,64,62,69,12,131,132,116]),([w42,w8,w0,w6,w3,w16,w77,w404],[0,5,6,7,3,11,10,9,12,69,54,16,25,8,15,17,31,1,37,2,13,47,62,131,134,128,150,102,113,136,148,111]),([w470,w8,w0,w3,w16,w77,w404],[0,3,4,5,6,7,12,9,10,11,18,2,64,15,16,17,13,121,103,131,164,135,104]),([w14,w8,w209,w0,w3,w16,w77,w404],[0,5,6,7,11,10,9,3,1,13,8,35,71,15,16,17,2,34,20,132,113,140,104]),([w455,w8,w0,w3,w16,w77,w404],[0,3,4,5,13,6,7,9,10,11,55,1,30,15,16,27,17,12,113,132,169,158,104,170]),([w8,w209,w0,w3,w16,w77,w404],[0,1,2,5,6,7,11,10,44,9,35,3,71,15,16,17,55,20,132,113,133,116,177,178,103,104]),([w8,w0,w379,w3,w16,w77,w404],[0,1,3,4,5,6,7,9,10,11,12,64,23,14,15,16,17,2,142,131,113,109,187,188,121,103])]
noncomputable def stop_G9x11 : List StP :=[([w5,w8,w79,w0,w3,w16,w77,w404],[0,5,6,7,9,47,38,11,28,12,2,48,55,66,15,16,17,10,1,49,3,34,64,58,137,160,134,142,128,161,139,109,162]),([w409,w8,w79,w0,w3,w16,w77,w404],[0,5,6,7,9,47,38,2,28,11,8,12,48,15,16,17,10,1,49,3,64,137,160,109,163,142,128,135]),([w193,w8,w0,w3,w16,w77,w404],[0,5,6,7,9,20,45,38,1,2,11,8,35,13,15,16,17,10,3,64,12,113,132,140,165,103,104,116,122]),([w14,w8,w79,w0,w3,w16,w77,w404],[0,5,6,7,9,47,38,11,1,28,69,35,48,8,15,16,17,10,2,3,34,13,63,12,132,138,102,113,128,137]),([w459,w8,w79,w0,w3,w16,w77,w404],[0,5,6,7,1,48,9,10,2,47,28,8,35,75,21,11,15,16,17,49,3,64,12,135,140,137,116]),([w272,w8,w79,w0,w3,w16,w77,w404],[0,5,6,7,1,48,47,42,41,2,35,28,24,52,55,11,66,15,16,49,3,64,62,69,12,132,138,137,116]),([w194,w8,w0,w3,w16,w77,w404],[0,1,5,20,45,6,7,11,10,64,42,35,23,52,15,16,2,43,12,142,138,113,122,169,135,158,104,173]),([w8,w79,w0,w6,w3,w16,w77,w404],[0,5,6,7,47,12,9,28,38,19,69,48,16,8,15,17,10,1,2,3,13,62,63,160,131,161,128,137,182,148,150,109,183,102,113]),([w8,w0,w197,w3,w16,w77,w404],[0,2,5,20,45,6,7,8,11,10,12,9,17,13,15,16,1,113,131,150,180,128,158,103])]
noncomputable def stop_G9x12 : List StP :=[([w377,w42,w8,w0,w3,w16,w77,w404],[0,5,6,7,1,19,10,9,12,3,2,8,54,16,50,14,17,31,37,13,47,30,131,134,150,109,128,113,136,111]),([w5,w14,w0,w3,w16,w77,w404],[0,3,4,5,6,7,9,10,11,1,34,12,35,68,15,16,17,2,13,132,102,135,157,121,113]),([w193,w8,w79,w0,w3,w16,w77,w404],[0,5,6,7,9,38,1,47,2,48,28,8,35,11,15,16,17,10,49,20,13,12,135,140,113,137,104,122,128]),([w14,w0,w6,w3,w16,w77,w404],[0,3,45,5,6,7,19,10,9,1,35,13,12,8,16,15,17,34,43,113,132,102,166,150]),([w35,w8,w0,w3,w16,w77,w404],[0,1,3,4,5,6,7,9,10,11,13,35,44,15,16,17,2,12,68,102,132,135,116,103,104,167]),([w272,w0,w6,w3,w16,w77,w404],[0,3,5,6,7,45,41,19,12,1,35,43,76,42,50,16,52,20,2,13,102,132,134,135,113,150,172]),([w8,w79,w0,w197,w3,w16,w77,w404],[0,5,6,7,2,48,47,10,8,28,9,12,17,24,11,15,16,1,49,20,13,160,131,161,128,137,180,113,150,181])]
noncomputable def stop_G9x13 : List StP :=[([w42,w8,w186,w0,w3,w16,w77,w404],[0,5,6,7,11,10,9,3,2,70,8,54,35,15,16,17,31,1,37,13,47,132,131,134,158,113]),([w42,w8,w0,w3,w16,w77,w404,w468],[6,7,9,3,2,10,11,12,50,8,54,18,16,35,17,31,1,37,51,5,13,47,131,104,136,121]),([w100,w8,w0,w379,w3,w16,w77,w404],[5,6,7,9,20,38,1,4,11,64,23,39,25,15,16,17,10,2,3,40,12,142,131,113,102,122]),([w24,w0,w6,w3,w16,w77,w404],[0,5,6,7,3,45,13,76,9,1,10,11,39,12,16,15,17,25,2,40,70,102,150,113,175,128]),([w8,w0,w190,w6,w3,w16,w77,w404],[0,5,6,7,13,12,11,10,77,8,42,16,28,52,25,15,1,2,3,43,113,131,192,128,193,150,148,137]),([w8,w0,w190,w3,w16,w77,w404],[0,1,2,5,6,7,11,10,12,44,42,77,52,28,14,15,16,55,3,113,137,150,128,193,194,103]),([w8,w0,w18,w3,w16,w77,w404],[0,1,3,5,6,7,12,45,13,19,10,9,16,50,44,20,14,17,2,102,134,128,121,103,195])]
noncomputable def stop_D9 : BTree StP :=(BN (BN (BN (BL stop_G9x0) (BN (BL stop_G9x1) (BL stop_G9x2))) (BL stop_G9x3)) (BN (BN (BL stop_G9x4) (BN (BL stop_G9x5) (BL stop_G9x6))) (BN (BL stop_G9x7) (BN (BN (BL stop_G9x8) (BN (BL stop_G9x9) (BL stop_G9x10))) (BN (BN (BL stop_G9x11) (BL stop_G9x12)) (BL stop_G9x13))))))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x3 : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x4 : K true stop_T stop_t 8 stop_D8 stop_G9x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x5 : K true stop_T stop_t 8 stop_D8 stop_G9x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x6 : K true stop_T stop_t 8 stop_D8 stop_G9x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x7 : K true stop_T stop_t 8 stop_D8 stop_G9x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x8 : K true stop_T stop_t 8 stop_D8 stop_G9x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x9 : K true stop_T stop_t 8 stop_D8 stop_G9x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x10 : K true stop_T stop_t 8 stop_D8 stop_G9x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x11 : K true stop_T stop_t 8 stop_D8 stop_G9x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x12 : K true stop_T stop_t 8 stop_D8 stop_G9x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C9x13 : K true stop_T stop_t 8 stop_D8 stop_G9x13 = true := by decide +kernel
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LN (LL stop_B stop_W stop_I8 stop_C9x1) (LL stop_B stop_W stop_I8 stop_C9x2))) (LL stop_B stop_W stop_I8 stop_C9x3)) (LN (LN (LL stop_B stop_W stop_I8 stop_C9x4) (LN (LL stop_B stop_W stop_I8 stop_C9x5) (LL stop_B stop_W stop_I8 stop_C9x6))) (LN (LL stop_B stop_W stop_I8 stop_C9x7) (LN (LN (LL stop_B stop_W stop_I8 stop_C9x8) (LN (LL stop_B stop_W stop_I8 stop_C9x9) (LL stop_B stop_W stop_I8 stop_C9x10))) (LN (LN (LL stop_B stop_W stop_I8 stop_C9x11) (LL stop_B stop_W stop_I8 stop_C9x12)) (LL stop_B stop_W stop_I8 stop_C9x13))))))
noncomputable def stop_G10x0 : List StP :=[([w463,w8,w0,w3,w16,w77,w404],[0,2,3,6,7,10,4,9,8,5,12,18,13,19,20,21,15,16,17,1,11,22,102,103,104]),([w424,w8,w0,w3,w16,w77,w404],[0,1,2,6,7,10,9,12,4,5,27,28,29,30,8,16,17,31,3,11,32,103,104,106]),([w8,w0,w3,w16,w77,w404,w427],[0,1,3,6,7,10,12,47,9,5,23,8,48,52,14,15,16,17,31,2,11,53,103,130,104,102,101])]
noncomputable def stop_G10x1 : List StP :=[([w402,w8,w0,w3,w16,w77,w404],[0,1,3,4,6,7,9,10,12,11,8,23,24,25,14,16,17,2,5,26,103,105,104,101,102])]
noncomputable def stop_G10x2 : List StP :=[([w42,w8,w0,w3,w16,w77,w404],[0,1,5,6,7,11,10,9,35,2,3,8,31,15,16,17,12,36,13,28,37,104,111,112,100,102,103]),([w100,w8,w0,w3,w16,w77,w404],[0,2,5,6,7,9,33,1,20,38,19,4,39,29,13,16,17,10,3,30,40,113,102,104,118,119,103,100]),([w8,w0,w3,w16,w77,w404,w468],[0,2,3,4,6,7,8,9,10,11,12,18,50,16,13,17,1,5,51,103,102,104,129,113])]
noncomputable def stop_G10x3 : List StP :=[([w5,w8,w0,w3,w16,w77,w404],[0,3,4,5,6,7,9,10,11,2,12,33,15,16,17,1,13,34,102,107,108,109,103,110]),([w14,w8,w0,w3,w16,w77,w404],[0,3,4,5,6,7,9,10,11,1,13,8,35,15,16,17,2,34,12,113,102,114,115,116,117,103,110]),([w272,w8,w0,w3,w16,w77,w404],[0,3,5,6,7,4,29,2,1,9,41,35,33,42,20,11,16,13,12,43,102,120,121,122,103,104,114]),([w24,w8,w0,w3,w16,w77,w404],[0,2,5,6,7,11,10,9,44,3,1,45,39,15,16,17,8,20,30,46,102,104,123,100,103]),([w8,w79,w0,w3,w16,w77,w404],[0,1,5,6,7,12,9,10,11,28,2,47,8,24,48,14,15,16,17,3,13,49,104,124,125,100,102,103]),([w8,w0,w6,w3,w16,w77,w404],[0,3,5,6,7,4,9,10,11,13,12,8,16,25,28,15,17,1,2,43,113,102,110,126,127,128,103,114])]
noncomputable def stop_D10 : BTree StP :=(BN (BL stop_G10x0) (BN (BL stop_G10x1) (BN (BL ([] : List StP)) (BN (BL stop_G10x2) (BL stop_G10x3)))))
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C10x1 : K true stop_T stop_t 9 stop_D9 stop_G10x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C10x2 : K true stop_T stop_t 9 stop_D9 stop_G10x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem stop_C10x3 : K true stop_T stop_t 9 stop_D9 stop_G10x3 = true := by decide +kernel
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LN (LL stop_B stop_W stop_I9 stop_C10x0) (LN (LL stop_B stop_W stop_I9 stop_C10x1) (LN levelEmpty (LN (LL stop_B stop_W stop_I9 stop_C10x2) (LL stop_B stop_W stop_I9 stop_C10x3)))))
noncomputable def stop_G11x0 : List StP :=[([w8,w0,w3,w16,w77,w404],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,98,99,100,101])]
noncomputable def stop_D11 : BTree StP :=(BL stop_G11x0)
set_option maxHeartbeats 0 in theorem stop_C11x0 : K true stop_T stop_t 10 stop_D10 stop_G11x0 = true := by decide +kernel
theorem stop_I11 : LevelNT true stop_T 11 stop_D11 := (LL stop_B stop_W stop_I10 stop_C11x0)
theorem stop_L : LowN true stop_R stop_T 12 := lowSearchT stop_B stop_I11 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (17067987407318621457 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 314848795556104035248243939850025245969
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : neg graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨1, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨1, by omega⟩ ⟨11, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨11, by omega⟩ ⟨15, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨1, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨11, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨15, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 12) :
    ∀ k, k < 12 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 14 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [7, 14]⟩, ⟨.not, [17]⟩, ⟨.or, [16, 18]⟩], 19⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 14 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127885__k14

theorem PEqualNP.Outside.V_meta_127885__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17067987407318621457 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17067987407318621457 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127885__k14.Main.upper, PEqualNP.Outside.V_meta_127885__k14.LB.lower⟩
