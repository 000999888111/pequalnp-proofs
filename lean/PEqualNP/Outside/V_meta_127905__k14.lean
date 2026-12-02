import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127905__k14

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
def w0:=0x44444444444444444444444444444444
def w1:=0xfafafafafafafafafafafafafafafafa
def w2:=0x50505050505050505050505050505050
def w3:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w4:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w5:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w6:=0xcccccccccccccccccccccccccccccccc
def w7:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w8:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w9:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w10:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w11:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w12:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w13:=0x22222222222222222222222222222222
def w14:=0x88888888888888888888888888888888
def w15:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w16:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w17:=0x33003300330033003300330033003300
def w18:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w19:=0xf000f000f000f000f000f000f000f000
def w20:=0x5f005f005f005f005f005f005f005f00
def w21:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w22:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w23:=0xecececececececececececececececec
def w24:=0xeecceecceecceecceecceecceecceecc
def w25:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w26:=0x30303030303030303030303030303030
def w27:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w28:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w29:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w30:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w31:=0x32323232323232323232323232323232
def w32:=0x54545454545454545454545454545454
def w33:=0xfc54fc54fc54fc54fc54fc54fc54fc54
def w34:=0xffccffccffccffccffccffccffccffcc
def w35:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w36:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w37:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w38:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w39:=0xbbee0000bbee0000bbee0000bbee0000
def w40:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w41:=0xff888888ff888888ff888888ff888888
def w42:=0xffff0000ffff0000ffff0000ffff0000
def w43:=0xff880000ff880000ff880000ff880000
def w44:=0xaf8caf00af8caf00af8caf00af8caf00
def w45:=0xff000000ff000000ff000000ff000000
def w46:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w47:=0xfccc0000fccc0000fccc0000fccc0000
def w48:=0xcc444444cc444444cc444444cc444444
def w49:=0xf0505050f0505050f0505050f0505050
def w50:=0xffccccccffccccccffccccccffcccccc
def w51:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w52:=0xffeeaaaaffeeaaaaffeeaaaaffeeaaaa
def w53:=0xff444444ff444444ff444444ff444444
def w54:=0xf050f050f050f050f050f050f050f050
def w55:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w56:=0xfaf00000faf00000faf00000faf0000
def w57:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w58:=0xfcdcdcdcfcdcdcdcfcdcdcdcfcdcdcdc
def w59:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w60:=0xcccc0000cccc0000cccc0000cccc0000
def w61:=0xffccff00ffccff00ffccff00ffccff00
def w62:=0x30bababa30bababa30bababa30bababa
def w63:=0x70707070707070707070707070707070
def w64:=0x77227722772277227722772277227722
def w65:=0x11221122112211221122112211221122
def w66:=0x55aa55aa55aa55aa55aa55aa55aa55aa
def w67:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w68:=0x30ba000030ba000030ba000030ba0000
def w69:=0x30ba30ba30ba30ba30ba30ba30ba30ba
def w70:=0x3310ff503310ff503310ff503310ff50
def w71:=0x33222222332222223322222233222222
def w72:=0xbbeebbeebbeebbeebbeebbeebbeebbee
def w73:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w74:=0x11441144114411441144114411441144
def w75:=0x55445544554455445544554455445544
def w76:=0xddeeddeeddeeddeeddeeddeeddeeddee
def w77:=0xff440000ff440000ff440000ff440000
def w78:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w79:=0xcccccc00cccccc00cccccc00cccccc
def w80:=0xff000000ff000000ff000000ff0000
def w81:=0x8f88ff888f88ff888f88ff888f88ff88
def w82:=0xbb000000bb000000bb000000bb0000
def w83:=0xff505050ff505050ff505050ff505050
def w84:=0xff222222ff222222ff222222ff222222
def w85:=0xdcdcdc00dcdcdc00dcdcdc00dcdcdc
def w86:=0x3ab000003ab000003ab000003ab0000
def w87:=0x55cc00cc55cc00cc55cc00cc55cc00cc
def w88:=0xcc888888cc888888cc888888cc888888
def w89:=0xbaba3030baba3030baba3030baba3030
def w90:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w91:=0xff55ff00ff55ff00ff55ff00ff55ff00
def w92:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w93:=0xdd000000dd000000dd000000dd0000
def w94:=0x33223322332233223322332233223322
def w95:=0xb8b80000b8b80000b8b80000b8b80000
def w96:=0xbaba0000baba0000baba0000baba0000
def w97:=0xfcfc3030fcfc3030fcfc3030fcfc3030
def w98:=0x30b0b0b030b0b0b030b0b0b030b0b0b0
def w99:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w100:=0xaa22aa22aa22aa22aa22aa22aa22aa22
def w101:=0xfc54cc44fc54cc44fc54cc44fc54cc44
def w102:=0xfcdcfcdcfcdcfcdcfcdcfcdcfcdcfcdc
def w103:=0xcceeeeeecceeeeeecceeeeeecceeeeee
def w104:=0x30ff000030ff000030ff000030ff0000
def w105:=0xbabababababababababababababababa
def w106:=0x77007700770077007700770077007700
def w107:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w108:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w109:=0xbbaa0000bbaa0000bbaa0000bbaa0000
def w110:=0xf222faaaf222faaaf222faaaf222faaa
def w111:=0xf444fcccf444fcccf444fcccf444fccc
def w112:=0xf888f000f888f000f888f000f888f000
def w113:=0xbababa00bababa00bababa00bababa
def w114:=0x30707070307070703070707030707070
def w115:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w116:=0xff550000ff550000ff550000ff550000
def w117:=0xba000000ba000000ba000000ba000000
def w118:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w119:=0xf030f030f030f030f030f030f030f030
def w120:=0xff450000ff450000ff450000ff450000
def w121:=0x33220000332200003322000033220000
def w122:=0x3322ffaa3322ffaa3322ffaa3322ffaa
def w123:=0x4444cccc4444cccc4444cccc4444cccc
def w124:=0xcc40cc40cc40cc40cc40cc40cc40cc40
def w125:=0xba000000ba000000ba000000ba0000
def w126:=0x77707700777077007770770077707700
def w127:=0xbb880000bb880000bb880000bb880000
def w128:=0xbb88bb88bb88bb88bb88bb88bb88bb88
def w129:=0xff303030ff303030ff303030ff303030
def w130:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w131:=0xba00ba00ba00ba00ba00ba00ba00ba
def w132:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w133:=0xff22aaaaff22aaaaff22aaaaff22aaaa
def w134:=0xf00ff000f00ff000f00ff000f00ff00
def w135:=0x88880000888800008888000088880000
def w136:=0xfc540000fc540000fc540000fc540000
def w137:=0x3322aaaa3322aaaa3322aaaa3322aaaa
def w138:=0x55cc55cc55cc55cc55cc55cc55cc55cc
def w139:=0xba003000ba003000ba003000ba0030
def w140:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w141:=0xf8880000f8880000f8880000f8880000
def w142:=0xf888f888f888f888f888f888f888f888
def w143:=0xff44ccccff44ccccff44ccccff44cccc
def w144:=0xffee00aaffee00aaffee00aaffee00aa
def w145:=0xb800b800b800b800b800b800b800b8
def w146:=0x222aaaa0222aaaa0222aaaa0222aaaa
def w147:=0x33330000333300003333000033330000
def w148:=0xaaff0000aaff0000aaff0000aaff0000
def w149:=0x55005500550055005500550055005500
def w150:=0xdddd0000dddd0000dddd0000dddd0000
def w151:=0x3030f0f03030f0f03030f0f03030f0f0
def w152:=0x5544ffcc5544ffcc5544ffcc5544ffcc
def w153:=0x22aaaa0022aaaa0022aaaa0022aaaa
def w154:=0x22ffaa0022ffaa0022ffaa0022ffaa
def w155:=0xff300000ff300000ff300000ff300000
def w156:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w157:=0xcfccff00cfccff00cfccff00cfccff00
def w158:=0xdcdc5050dcdc5050dcdc5050dcdc5050
def w159:=0xfc003000fc003000fc003000fc0030
def w160:=0x54fc44cc54fc44cc54fc44cc54fc44cc
def w161:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w162:=0xf0c0f000f0c0f000f0c0f000f0c0f000
def w163:=0xf8880000f8880000f8880000f888
def w164:=0xff88ff00ff88ff00ff88ff00ff88ff00
def w165:=0xcf000000cf000000cf000000cf0000
def w166:=0xccddccccccddccccccddccccccddcccc
def w167:=0x88aa000088aa000088aa000088aa0000
def w168:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w169:=0xff44ff00ff44ff00ff44ff00ff44ff00
def w170:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w171:=0xff220000ff220000ff220000ff220000
def w172:=0xaa88ffccaa88ffccaa88ffccaa88ffcc
def w173:=0xba300000ba300000ba300000ba300000
def w174:=0x30101010301010103010101030101010
def w175:=0x55440000554400005544000055440000
def w176:=0x55550000555500005555000055550000
def w177:=0x5500ff005500ff005500ff005500ff00
def w178:=0x74547454745474547454745474547454
def w179:=0x30ba303030ba303030ba303030ba3030
def w180:=0x55445500554455005544550055445500
def w181:=0xf080f080f080f080f080f080f080f080
def w182:=0xfc545454fc545454fc545454fc545454
def w183:=0xcceecceecceecceecceecceecceeccee
def w184:=0xff88ffccff88ffccff88ffccff88ffcc
def w185:=0x88aaaaaa88aaaaaa88aaaaaa88aaaaaa
def w186:=0xff500000ff500000ff500000ff500000
def w187:=0xdd00cc00dd00cc00dd00cc00dd00cc
def w188:=0x880088008800880088008800880088
def w189:=0x22aaaaaa22aaaaaa22aaaaaa22aaaaaa
def w190:=0x66666666666666666666666666666666
def w191:=0xaa000000aa000000aa000000aa0000
def w192:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w193:=0x33000000330000003300000033000000
def w194:=0x77447744774477447744774477447744
def w195:=0xaa20aa20aa20aa20aa20aa20aa20aa20
def w196:=0x33aa33aa33aa33aa33aa33aa33aa33aa
def w197:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w198:=0xdc00dc00dc00dc00dc00dc00dc00dc
def w199:=0xf050f0f0f050f0f0f050f0f0f050f0f0
def w200:=0x50dc50dc50dc50dc50dc50dc50dc50dc
def w201:=0xcf000000cf000000cf000000cf000000
def w202:=0xfcccf000fcccf000fcccf000fcccf000
def w203:=0xbbbb0000bbbb0000bbbb0000bbbb0000
def w204:=0x20aa20aa20aa20aa20aa20aa20aa20aa
def w205:=0x3300ff003300ff003300ff003300ff00
def w206:=0xcceecccccceecccccceecccccceecccc
def w207:=0xccfcccccccfcccccccfcccccccfccccc
def w208:=0xf0f00000f0f00000f0f00000f0f00000
def w209:=0xb8b8b8b8b8b8b8b8b8b8b8b8b8b8b8b8
def w210:=0xffc00000ffc00000ffc00000ffc00000
def w211:=0x55ff000055ff000055ff000055ff0000
def w212:=0xf0303030f0303030f0303030f0303030
def w213:=0xba00ba00ba00ba00ba00ba00ba00ba00
def w214:=0xccdd0000ccdd0000ccdd0000ccdd0000
def w215:=0xdcdc0000dcdc0000dcdc0000dcdc0000
def w216:=0x330000003300000033000000330000
def w217:=0xf000f000f000f000f000f000f000f0
def w218:=0x77770000777700007777000077770000
def w219:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w220:=0xee00ee00ee00ee00ee00ee00ee00ee
def w221:=0xeeeeee00eeeeee00eeeeee00eeeeee
def w222:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w223:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w224:=0xddcc0000ddcc0000ddcc0000ddcc0000
def w225:=0xddcc5500ddcc5500ddcc5500ddcc5500
def w226:=0xafaf0000afaf0000afaf0000afaf0000
def w227:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w228:=0xeeee0000eeee0000eeee0000eeee0000
def w229:=0xff110000ff110000ff110000ff110000
def w230:=0xff44ffccff44ffccff44ffccff44ffcc
def w231:=0xfc30fc30fc30fc30fc30fc30fc30fc30
def w232:=0xcc880000cc880000cc880000cc880000
def w233:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w234:=0xff22ffaaff22ffaaff22ffaaff22ffaa
def w235:=0x30fc30fc30fc30fc30fc30fc30fc30fc
def w236:=0xff330000ff330000ff330000ff330000
def w237:=0x74747474747474747474747474747474
def w238:=0xdc50dc50dc50dc50dc50dc50dc50dc50
def w239:=0xbb000000bb000000bb000000bb000000
def w240:=0x88f888f888f888f888f888f888f888f8
def w241:=0x88a888a888a888a888a888a888a888a8
def w242:=0xffdd0000ffdd0000ffdd0000ffdd0000
def w243:=0x770000007700000077000000770000
def w244:=0xba30ba30ba30ba30ba30ba30ba30ba30
def w245:=0xffa00000ffa00000ffa00000ffa00000
def w246:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w247:=0xaabb0000aabb0000aabb0000aabb0000
def w248:=0xcc000000cc000000cc000000cc0000
def w249:=0x33ff000033ff000033ff000033ff0000
def w250:=0x70507050705070507050705070507050
def w251:=0xaa880000aa880000aa880000aa880000
def w252:=0xccfc0000ccfc0000ccfc0000ccfc0000
def w253:=0xff88ffaaff88ffaaff88ffaaff88ffaa
def w254:=0x550000005500000055000000550000
def w255:=0xf0fafafaf0fafafaf0fafafaf0fafafa
def w256:=0xf8faf8faf8faf8faf8faf8faf8faf8fa
def w257:=0xff22ff00ff22ff00ff22ff00ff22ff00
def w258:=0x55770000557700005577000055770000
def w259:=0xccfc00f0ccfc00f0ccfc00f0ccfc00f0
def w260:=0xffcc0000ffcc0000ffcc0000ffcc
def w261:=0xfc00cc00fc00cc00fc00cc00fc00cc
def w262:=0xf030f0f0f030f0f0f030f0f0f030f0f0
def w263:=0xccff0000ccff0000ccff0000ccff0000
def w264:=0x30ff303030ff303030ff303030ff3030
def w265:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w266:=0xff880000ff880000ff880000ff88
def w267:=0xfff00000fff00000fff00000fff0000
def w268:=0xaf000000af000000af000000af0000
def w269:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w270:=0x220022002200220022002200220022
def w271:=0x22002200220022002200220022002200
def w272:=0xaa000000aa000000aa000000aa000000
def w273:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w274:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w275:=0xcc000000cc000000cc000000cc000000
def w276:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w277:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w278:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w279:=0x88008800880088008800880088008800
def w280:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w281:=0x3f003f003f003f003f003f003f003f00
def w282:=0x30f030f030f030f030f030f030f030f0
def w283:=0xddccddccddccddccddccddccddccddcc
def w284:=0xddddccccddddccccddddccccddddcccc
def w285:=0xaf00af00af00af00af00af00af00af00
def w286:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w287:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w288:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w289:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w290:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w291:=0xf0000000f0000000f0000000f00000
def w292:=0xcc00cccccc00cccccc00cccccc00cccc
def w293:=0x8888cccc8888cccc8888cccc8888cccc
def w294:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w295:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w296:=0x5f5f00005f5f00005f5f00005f5f0000
def w297:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w298:=0xff33ff00ff33ff00ff33ff00ff33ff00
def w299:=0x22220000222200002222000022220000
def w300:=0xeeeecccceeeecccceeeecccceeeecccc
def w301:=0x3f3f00003f3f00003f3f00003f3f0000
def w302:=0xccffccccccffccccccffccccccffcccc
def w303:=0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w304:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w305:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w306:=0xf000f000f000f000f000f000f000f00
def w307:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w308:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w309:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w310:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w311:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w312:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w313:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w314:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w315:=0x55405540554055405540554055405540
def w316:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w317:=0xffc0c0c0ffc0c0c0ffc0c0c0ffc0c0c0
def w318:=0xa8fc88cca8fc88cca8fc88cca8fc88cc
def w319:=0x30f0c0f030f0c0f030f0c0f030f0c0f0
def w320:=0x3333cccc3333cccc3333cccc3333cccc
def w321:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w322:=0xc0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0
def w323:=0xffc0aa80ffc0aa80ffc0aa80ffc0aa80
def w324:=0xa0b0a0b0a0b0a0b0a0b0a0b0a0b0a0b0
def w325:=0xcccc0000cccc0000cccc0000cccc
def w326:=0xf003f000f003f000f003f000f003f00
def w327:=0x33ff330033ff330033ff330033ff3300
def w328:=0xc0ffc0c0c0ffc0c0c0ffc0c0c0ffc0c0
def w329:=0xf0f04040f0f04040f0f04040f0f04040
def w330:=0xffff5540ffff5540ffff5540ffff5540
def w331:=0xaaaa0000aaaa0000aaaa0000aaaa
def w332:=0x33332222333322223333222233332222
def w333:=0xc050d000c050d000c050d000c050d0
def w334:=0x3f3f2a2a3f3f2a2a3f3f2a2a3f3f2a2a
def w335:=0xfff03f00fff03f00fff03f00fff03f00
def w336:=0xf0c0c000f0c0c000f0c0c000f0c0c0
def w337:=0x40f0404040f0404040f0404040f04040
def w338:=0xf333c000f333c000f333c000f333c000
def w339:=0xffffccccffffccccffffccccffffcccc
def w340:=0x5540000055400000554000005540
def w341:=0xf050f000f050f000f050f000f050f0
def w342:=0xfff0ffc0fff0ffc0fff0ffc0fff0ffc0
def w343:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w344:=0xffeaaaaaffeaaaaaffeaaaaaffeaaaaa
def w345:=0xc0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0
def w346:=0xcccc8888cccc8888cccc8888cccc8888
def w347:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w348:=0xffcceeccffcceeccffcceeccffcceecc
def w349:=0xc0f00000c0f00000c0f00000c0f0
def w350:=0xf3f03300f3f03300f3f03300f3f03300
def w351:=0xffcfaa8affcfaa8affcfaa8affcfaa8a
def w352:=0xcc003300cc003300cc003300cc003300
def w353:=0xfc00cc00fc00cc00fc00cc00fc00cc00
def w354:=0xffff3300ffff3300ffff3300ffff3300
def w355:=0xc0c0d0d0c0c0d0d0c0c0d0d0c0c0d0d0
def w356:=0xffff4444ffff4444ffff4444ffff4444
def w357:=0xff003300ff003300ff003300ff003300
def w358:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w359:=0xff00ffccff00ffccff00ffccff00ffcc
def w360:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w361:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w362:=0xf0f00000f0f00000f0f00000f0f0
def w363:=0x40f0404040f0404040f0404040f0404
def w364:=0x44ff444444ff444444ff444444ff4444
def w365:=0xff0faa0aff0faa0aff0faa0aff0faa0a
def w366:=0xff0fcc0cff0fcc0cff0fcc0cff0fcc0c
def w367:=0xf0505000f0505000f0505000f05050
def w368:=0xffcc5040ffcc5040ffcc5040ffcc5040
def w369:=0xf0c0e0c0f0c0e0c0f0c0e0c0f0c0e0c0
def w370:=0x33cc000033cc000033cc000033cc
def w371:=0x54544444545444445454444454544444
def w372:=0xf0c05040f0c05040f0c05040f0c05040
def w373:=0xffcc5544ffcc5544ffcc5544ffcc5544
def w374:=0xf0c3f0c0f0c3f0c0f0c3f0c0f0c3f0c
def w375:=0xc040c000c040c000c040c000c040c0
def w376:=0xf000c000f000c000f000c000f000c000
def w377:=0x303030003030300030303000303030
def w378:=0xfafaaaaafafaaaaafafaaaaafafaaaaa
def w379:=0x3f303f003f303f003f303f003f303f00
def w380:=0x44554444445544444455444444554444
def w381:=0xfcccccccfcccccccfcccccccfccccccc
def w382:=0xff005544ff005544ff005544ff005544
def w383:=0xdc00dcdcdc00dcdcdc00dcdcdc00dcdc
def w384:=0xffccaa88ffccaa88ffccaa88ffccaa88
def w385:=0xffc00000ffc00000ffc00000ffc0
def w386:=0xd0cddcc0d0cddcc0d0cddcc0d0cddcc
def w387:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w388:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w389:=0x30302020303020203030202030302020
def w390:=0xd5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0
def w391:=0xff4f4444ff4f4444ff4f4444ff4f4444
def w392:=0xf5f05500f5f05500f5f05500f5f05500
def w393:=0xf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0
def w394:=0x3f3f3f003f3f3f003f3f3f003f3f3f00
def w395:=0xffff5544ffff5544ffff5544ffff5544
def w396:=0xffc05540ffc05540ffc05540ffc05540
def w397:=0xf0c0f000f0c0f000f0c0f000f0c0f0
def w398:=0xf0faaaa0f0faaaa0f0faaaa0f0faaaa
def w399:=0x3300cc003300cc003300cc003300cc00
def w400:=0xffc0eac0ffc0eac0ffc0eac0ffc0eac0
def w401:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w402:=0xeaffaaaaeaffaaaaeaffaaaaeaffaaaa
def w403:=0x301030003010300030103000301030
def w404:=0x305070003050700030507000305070
def w405:=0xffff3000ffff3000ffff3000ffff3000
def w406:=0x30a0b00030a0b00030a0b00030a0b0
def w407:=0xffff3f00ffff3f00ffff3f00ffff3f00
def w408:=0x30303000303030003030300030303000
def w409:=0xff00cc00ff00cc00ff00cc00ff00cc
def w410:=0x30307070303070703030707030307070
def w411:=0xff33cc00ff33cc00ff33cc00ff33cc00
def w412:=0xff335010ff335010ff335010ff335010
def w413:=0xf0003000f0003000f0003000f00030
def w414:=0xf3f0f3c0f3f0f3c0f3f0f3c0f3f0f3c0
def w415:=0xffcceeeeffcceeeeffcceeeeffcceeee
def w416:=0xffcfeeceffcfeeceffcfeeceffcfeece
def w417:=0xbbb0bb00bbb0bb00bbb0bb00bbb0bb00
def w418:=0xffcfc0c0ffcfc0c0ffcfc0c0ffcfc0c0
def w419:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc
def w420:=0x8cff8c8c8cff8c8c8cff8c8c8cff8c8c
def w421:=0xcfcfeeeecfcfeeeecfcfeeeecfcfeeee
def w422:=0xffcccc00ffcccc00ffcccc00ffcccc
def w423:=0xfcfc8c8cfcfc8c8cfcfc8c8cfcfc8c8c
def w424:=0x3f3f15003f3f15003f3f15003f3f1500
def w425:=0xc0ff0000c0ff0000c0ff0000c0ff0000
def w426:=0xffff33ccffff33ccffff33ccffff33cc
def w427:=0xfff0ff40fff0ff40fff0ff40fff0ff40
def w428:=0x44f4444444f4444444f4444444f44444
def w429:=0xff000000ff000000ff000000ff00
def w430:=0xff00ffc0ff00ffc0ff00ffc0ff00ffc0
def w431:=0x33003330330033303300333033003330
def w432:=0xc0c00000c0c00000c0c00000c0c0
def w433:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w434:=0xcccccc00cccccc00cccccc00cccccc00
def w435:=0x30003030300030303000303030003030
def w436:=0xccccccfcccccccfcccccccfcccccccfc
def w437:=0xc0c08080c0c08080c0c08080c0c08080
def w438:=0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
def w439:=0xf4f44444f4f44444f4f44444f4f44444
def w440:=0xffffff00ffffff00ffffff00ffffff00
def w441:=0xc0c0ffc0c0c0ffc0c0c0ffc0c0c0ffc0
def w442:=0xffccff88ffccff88ffccff88ffccff88
def w443:=0xff33aa22ff33aa22ff33aa22ff33aa22
def w444:=0xff00ccccff00ccccff00ccccff00cccc
def w445:=0xc0f0c0c0c0f0c0c0c0f0c0c0c0f0c0c
def w446:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w447:=0xff33ff22ff33ff22ff33ff22ff33ff22
def w448:=0x55005544550055445500554455005544
def w449:=0xffcc3300ffcc3300ffcc3300ffcc3300
def w450:=0x300030003000300030003000300030
def w451:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w452:=0x3333aaaa3333aaaa3333aaaa3333aaaa
def w453:=0xaa00aa88aa00aa88aa00aa88aa00aa88
def w454:=0xaa80aa80aa80aa80aa80aa80aa80aa80
def w455:=0x30300000303000003030000030300000
def w456:=0xd0c0d0c0d0c0d0c0d0c0d0c0d0c0d0c0
def w457:=0xd0d0c0c0d0d0c0c0d0d0c0c0d0d0c0c0
def w458:=0xffaa0000ffaa0000ffaa0000ffaa
def w459:=0xccccffccccccffccccccffccccccffcc
def w460:=0xffaaaa00ffaaaa00ffaaaa00ffaaaa
def w461:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w462:=0xc0c0c000c0c0c000c0c0c000c0c0c0
def w463:=0xff00aa00ff00aa00ff00aa00ff00aa
def w464:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w465:=0xcc44cc00cc44cc00cc44cc00cc44cc
def w466:=0xcccc0c0ccccc0c0ccccc0c0ccccc0c0c
def w467:=0xffcfccccffcfccccffcfccccffcfcccc
def w468:=0xf0f03030f0f03030f0f03030f0f03030
def w469:=0xffff1010ffff1010ffff1010ffff1010
def w470:=0xffff0030ffff0030ffff0030ffff0030
def w471:=0x33333300333333003333330033333300
def w472:=0xf0f000f0f0f000f0f0f000f0f0f000f0
def w473:=0xc0c0f0c0c0c0f0c0c0c0f0c0c0c0f0c0
def w474:=0xffc0ff00ffc0ff00ffc0ff00ffc0ff00
def w475:=0xeeee0000eeee0000eeee0000eeee
def w476:=0xf030f000f030f000f030f000f030f0
def w477:=0xffff5500ffff5500ffff5500ffff5500
def w478:=0xf000c000f000c000f000c000f000c0
def w479:=0xc0d0c0d0c0d0c0d0c0d0c0d0c0d0c0d0
def w480:=0xee00eeeeee00eeeeee00eeeeee00eeee
def w481:=0xe0eeeee0e0eeeee0e0eeeee0e0eeeee
def w482:=0xbfbfaaaabfbfaaaabfbfaaaabfbfaaaa
def w483:=0x30003000300030003000300030003000
def w484:=0xf000f030f000f030f000f030f000f030
def w485:=0xcfcf8a8acfcf8a8acfcf8a8acfcf8a8a
def w486:=0x3030000030300000303000003030
def w487:=0xff00ffeeff00ffeeff00ffeeff00ffee
def w488:=0xffff0000ffff0000ffff0000ffff00
def w489:=0xc0f00000c0f00000c0f00000c0f00000
def w490:=0xffff5050ffff5050ffff5050ffff5050
def w491:=0xf0f01010f0f01010f0f01010f0f01010
def w492:=0xf0f03000f0f03000f0f03000f0f03000
def w493:=0xf0f05000f0f05000f0f05000f0f05000
def w494:=0xf0f0c000f0f0c000f0f0c000f0f0c000
def w495:=0xfcf0cc00fcf0cc00fcf0cc00fcf0cc00
def w496:=0xaabaaabaaabaaabaaabaaabaaabaaaba
def w497:=0xffff00ccffff00ccffff00ccffff00cc
def w498:=0x33331010333310103333101033331010
def w499:=0xcfffcccccfffcccccfffcccccfffcccc
def w500:=0xccccaaaaccccaaaaccccaaaaccccaaaa
def w501:=0x77335500773355007733550077335500
def w502:=0x20302030203020302030203020302030
def w503:=0xbabaaaaababaaaaababaaaaababaaaaa
def w504:=0x33303300333033003330330033303300
def w505:=0x33331100333311003333110033331100
def w506:=0x33333000333330003333300033333000
def w507:=0xff00aaaaff00aaaaff00aaaaff00aaaa
def w508:=0xcccc00cccccc00cccccc00cccccc00cc
def w509:=0xf0000000f0000000f0000000f0
def w510:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w511:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w512:=0xcc000000cc000000cc000000cc
def w513:=0xc000c000c000c000c000c000c000c0
def w514:=0xc0c00000c0c00000c0c00000c0c00000
def w515:=0xffffffccffffffccffffffccffffffcc
def w516:=0x10101010101010101010101010101010
def w517:=0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0
def w518:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w519:=0xffff00f0ffff00f0ffff00f0ffff00f0
def w520:=0xffff3030ffff3030ffff3030ffff3030
def w521:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w522:=0xfffff000fffff000fffff000fffff000
def w523:=0xff005500ff005500ff005500ff005500
def w524:=0x55555500555555005555550055555500
def w525:=0xffff00aaffff00aaffff00aaffff00aa
def w526:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w527:=0x55554444555544445555444455554444
def w528:=0xffff8888ffff8888ffff8888ffff8888
def w529:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w530:=0xffffffff00000000ffffffff00000000
def s1_T : Nat := 0xbebebebebebebebebebebebebebebebe
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,6,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RL (2,0))) (RN (RN (RL (7,6)) (RL (4,6))) (RL (2,6)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0 : List StP :=[([w0,w1],[1,4]),([w2,w3],[1,6])]
noncomputable def s1_D1 : BTree StP :=(BL s1_G1x0)
set_option maxHeartbeats 0 in theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := by decide +kernel
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0 : List StP :=[([w0,w4,w5],[0,4,5,1,2]),([w2,w4,w6],[0,3,6,1,2]),([w4,w6,w1],[0,3,6,1,2]),([w4,w3,w5],[0,4,5,1,2])]
noncomputable def s1_D2 : BTree StP :=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := by decide +kernel
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0 : List StP :=[([w4,w6,w5],[0,1,2,3,4,5,6])]
noncomputable def s1_D3 : BTree StP :=(BL s1_G3x0)
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := by decide +kernel
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0 : List StP :=[([w7,w6],[1,5]),([w4,w8],[1,2])]
noncomputable def s2_D1 : BTree StP :=(BL s2_G1x0)
set_option maxHeartbeats 0 in theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := by decide +kernel
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0 : List StP :=[([w9,w4,w6],[0,3,4,1,5]),([w10,w4,w6],[0,1,2,3,5]),([w11,w4,w6],[3,4,2]),([w4,w12,w6],[1,2,4])]
noncomputable def s2_D2 : BTree StP :=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := by decide +kernel
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0 : List StP :=[([w4,w6,w5],[0,1,2,3,4,5])]
noncomputable def s2_D3 : BTree StP :=(BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := by decide +kernel
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x28282828282828282828282828282828
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (3,1)) (RL (5,1))) (RL (5,4))) (RN (RN (RL (3,2)) (RL (5,7))) (RL (3,7)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0 : List StP :=[([w9,w13],[1,3]),([w14,w11],[1,6])]
noncomputable def s3_D1 : BTree StP :=(BL s3_G1x0)
set_option maxHeartbeats 0 in theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := by decide +kernel
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0 : List StP :=[([w9,w4,w6],[0,1,6,2,3]),([w13,w4,w5],[0,4,5,2,3]),([w14,w4,w5],[0,4,5,2,3]),([w11,w4,w6],[0,1,6,2,3])]
noncomputable def s3_D2 : BTree StP :=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := by decide +kernel
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0 : List StP :=[([w4,w6,w5],[0,1,2,3,4,5,6])]
noncomputable def s3_D3 : BTree StP :=(BL s3_G3x0)
set_option maxHeartbeats 0 in theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := by decide +kernel
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,5,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (2,0)) (RL (5,4))) (RL (2,6))) (RN (RL (5,7)) (RL (5,1)))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0 : List StP :=[([w6,w15],[1,2]),([w16,w5],[1,5])]
noncomputable def s4_D1 : BTree StP :=(BL s4_G1x0)
set_option maxHeartbeats 0 in theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := by decide +kernel
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0 : List StP :=[([w13,w6,w5],[3,4,2]),([w2,w6,w5],[0,1,2,3,5]),([w11,w6,w5],[1,2,4]),([w6,w3,w5],[0,3,4,1,5])]
noncomputable def s4_D2 : BTree StP :=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := by decide +kernel
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0 : List StP :=[([w4,w6,w5],[0,1,2,3,4,5])]
noncomputable def s4_D3 : BTree StP :=(BL s4_G3x0)
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := by decide +kernel
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,4,s5_C.map (mkCut true s5_Z),(RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (2,0)) (RL (5,4)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0 : List StP :=[([w4,w6,w5],[1,2,3,4])]
noncomputable def s5_D2 : BTree StP :=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := by decide +kernel
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 63 (rfl)
def s6_T : Nat := 0xacacacacacacacacacacacacacacacac
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,4,s6_C.map (mkCut true s6_Z),(RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (2,6)) (RL (3,1)))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0 : List StP :=[([w4,w6,w5],[1,2,3,4])]
noncomputable def s6_D2 : BTree StP :=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := by decide +kernel
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 63 (rfl)
def s7_T : Nat := 0x9bf89bf89bf89bf89bf89bf89bf89bf8
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x33333333333333333333333333333333,4,[2,3,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[3,0,1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[2,1,0]),(0x55555555555555555555555555555555,3,[2,3,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s7_B s1_B s1_L rfl,mkSlice (w:=0) s7_B s2_B s2_L rfl,mkSliceN (w:=4) s7_B s3_B s3_L rfl,mkSliceN (w:=8) s7_B s4_B s4_L rfl,mkSlice (w:=0) s7_B s5_B s5_L rfl,mkSlice (w:=0) s7_B s6_B s6_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (3,[(0,0,2)]))) (RL (4,[]))) (RN (RL (2,[])) (RL (0,[(3,0,2)])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RN (RL (3,[])) (RL (2,[(2,0,2)])))))
def s7_t : Tabs := (9,25,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RL (3,1)) (RL (11,10))) (RN (RL (6,2)) (RL (9,10)))) (RN (RN (RL (4,0)) (RL (9,1))) (RL (3,0)))) (RN (RN (RN (RL (3,2)) (RL (3,10))) (RL (15,14))) (RN (RN (RL (8,0)) (RL (11,1))) (RL (4,14))))) (RN (RN (RN (RN (RL (12,14)) (RL (4,1))) (RL (6,14))) (RN (RN (RL (5,13)) (RL (6,10))) (RL (6,0)))) (RN (RN (RN (RL (12,13)) (RL (5,1))) (RL (8,10))) (RN (RN (RL (9,13)) (RL (12,0))) (RL (15,13)))))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0 : List StP :=[([w13,w17,w4,w5,w18],[5,8,13,1,15,12,19,6,4,23,26]),([w17,w4,w6,w19,w5],[3,4,1,7,5,10,15,9,12,8,28]),([w20,w4,w6,w5,w18],[1,2,3,5,17,18,6,10,8,31]),([w4,w6,w21,w5,w18],[1,3,5,12,11,6,9,10,8,24,27]),([w4,w6,w22,w5,w18],[1,2,3,11,5,8,10,28,31]),([w4,w6,w23,w5,w18],[3,5,6,9,7,10,1,18,4,16,30]),([w4,w6,w24,w5,w18],[3,5,10,7,9,11,1,4,16,25,29]),([w4,w6,w5,w25,w18],[3,5,10,21,9,4,1,26,30])]
noncomputable def s7_D4 : BTree StP :=(BL s7_G4x0)
set_option maxHeartbeats 0 in theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := by decide +kernel
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
noncomputable def s7_G5x0 : List StP :=[([w13,w4,w6,w5,w18],[0,5,6,10,8,2,3,11,9,7,12,1,4,13,30,27,28,29,31]),([w26,w4,w6,w5,w18],[0,3,4,6,10,9,1,12,7,5,2,14,31,28,26,29,30]),([w17,w4,w6,w5,w18],[0,3,4,5,8,1,10,9,6,12,15,27,29,32,33,30,31]),([w11,w4,w6,w5,w18],[0,1,6,7,2,3,5,16,9,10,17,8,4,18,30,26,34,27]),([w27,w4,w6,w5,w18],[0,1,5,8,2,3,10,7,16,9,6,17,19,30,26,27,28,31]),([w4,w6,w19,w5,w18],[0,1,2,3,4,5,7,9,20,21,6,8,22,31,29,26,27,30])]
noncomputable def s7_D5 : BTree StP :=(BL s7_G5x0)
set_option maxHeartbeats 0 in theorem s7_C5x0 : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := by decide +kernel
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_C5x0)
noncomputable def s7_G6x0 : List StP :=[([w4,w6,w5,w18],[0,1,2,3,4,5,6,7,8,9,10,26,27,28,29])]
noncomputable def s7_D6 : BTree StP :=(BL s7_G6x0)
set_option maxHeartbeats 0 in theorem s7_C6x0 : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := by decide +kernel
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LL s7_B s7_W s7_I5 s7_C6x0)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearchT s7_B s7_I6 5 (rfl)
def s8_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,7,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RN (RL (4,6)) (RL (4,5)))) (RN (RN (RL (1,5)) (RL (4,0))) (RL (3,2)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0 : List StP :=[([w4,w28],[1,7]),([w29,w5],[1,7])]
noncomputable def s8_D1 : BTree StP :=(BL s8_G1x0)
set_option maxHeartbeats 0 in theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := by decide +kernel
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0 : List StP :=[([w26,w4,w5],[1,7,2]),([w0,w4,w5],[0,2,6,4,3]),([w4,w12,w5],[0,1,7,5,3]),([w4,w3,w5],[2,6,1])]
noncomputable def s8_D2 : BTree StP :=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := by decide +kernel
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0 : List StP :=[([w4,w6,w5],[0,1,2,3,4,5,6,7])]
noncomputable def s8_D3 : BTree StP :=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := by decide +kernel
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0x6060606060606060606060606060606
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,6,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (1,0)) (RL (2,0))) (RL (1,5))) (RN (RN (RL (1,3)) (RL (2,3))) (RL (2,6)))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D0 : BTree StP := BL []
theorem s9_I0 : LevelNT true s9_T 0 s9_D0 := levelEmpty
noncomputable def s9_G1x0 : List StP :=[([w9,w10],[1,6]),([w1,w30],[1,6])]
noncomputable def s9_D1 : BTree StP :=(BL s9_G1x0)
set_option maxHeartbeats 0 in theorem s9_C1x0 : K true s9_T s9_t 0 s9_D0 s9_G1x0 = true := by decide +kernel
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := (LL s9_B s9_W s9_I0 s9_C1x0)
noncomputable def s9_G2x0 : List StP :=[([w9,w6,w5],[0,2,5,3,4]),([w10,w4,w5],[0,1,6,3,4]),([w4,w5,w30],[0,1,6,3,4]),([w6,w5,w1],[0,2,5,3,4])]
noncomputable def s9_D2 : BTree StP :=(BL s9_G2x0)
set_option maxHeartbeats 0 in theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := by decide +kernel
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
noncomputable def s9_G3x0 : List StP :=[([w4,w6,w5],[0,1,2,3,4,5,6])]
noncomputable def s9_D3 : BTree StP :=(BL s9_G3x0)
set_option maxHeartbeats 0 in theorem s9_C3x0 : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := by decide +kernel
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_C3x0)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 63 (rfl)
def s10_T : Nat := 0x98989898989898989898989898989898
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,5,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (3,1)) (RL (4,0))) (RL (3,2))) (RN (RL (4,6)) (RL (4,5)))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D0 : BTree StP := BL []
theorem s10_I0 : LevelNT true s10_T 0 s10_D0 := levelEmpty
noncomputable def s10_G1x0 : List StP :=[([w31,w4],[1,5]),([w32,w6],[1,2])]
noncomputable def s10_D1 : BTree StP :=(BL s10_G1x0)
set_option maxHeartbeats 0 in theorem s10_C1x0 : K true s10_T s10_t 0 s10_D0 s10_G1x0 = true := by decide +kernel
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := (LL s10_B s10_W s10_I0 s10_C1x0)
noncomputable def s10_G2x0 : List StP :=[([w26,w4,w6],[3,4,2]),([w2,w4,w6],[1,2,4]),([w4,w6,w1],[0,1,2,3,5]),([w4,w6,w30],[0,3,4,1,5])]
noncomputable def s10_D2 : BTree StP :=(BL s10_G2x0)
set_option maxHeartbeats 0 in theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := by decide +kernel
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
noncomputable def s10_G3x0 : List StP :=[([w4,w6,w5],[0,1,2,3,4,5])]
noncomputable def s10_D3 : BTree StP :=(BL s10_G3x0)
set_option maxHeartbeats 0 in theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := by decide +kernel
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 63 (rfl)
def s11_T : Nat := 0x3980398039803980398039803980398
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0x55555555555555555555555555555555,4,[2,3,1]),(0x33333333333333333333333333333333,4,[3,0,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[3,0,1]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,3,1]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s11_B s8_B s8_L rfl,mkSlice (w:=0) s11_B s9_B s9_L rfl,mkSlice (w:=0) s11_B s8_B s8_L rfl,mkSliceN (w:=4) s11_B s1_B s1_L rfl,mkSlice (w:=0) s11_B s4_B s4_L rfl,mkSlice (w:=0) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (3,[(1,0,1)]))) (RL (4,[(2,0,1)]))) (RN (RN (RL (4,[])) (RL (1,[(1,0,2),(1,1,2)]))) (RL (3,[(1,0,2)])))) (RN (RN (RN (RL (2,[])) (RL (3,[(3,0,1),(1,0,2)]))) (RL (1,[(2,0,2)]))) (RN (RN (RL (2,[(3,0,1)])) (RL (5,[(1,1,2),(3,0,3)]))) (RL (1,[(1,0,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (4,[(1,0,1)]))) (RL (0,[(3,0,1)]))) (RN (RN (RL (5,[])) (RL (2,[(3,0,1),(2,2,3)]))) (RL (0,[(1,0,1)])))) (RN (RN (RN (RL (3,[])) (RL (5,[(1,1,2)]))) (RL (1,[(1,1,2)]))) (RN (RL (3,[(3,0,1)])) (RL (2,[(1,0,1)]))))))
def s11_t : Tabs := (23,15,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (3,1)) (RL (8,10))) (RN (RL (4,0)) (RL (7,13)))) (RN (RN (RL (3,11)) (RL (7,15))) (RN (RL (4,6)) (RL (8,1))))) (RN (RN (RN (RL (3,2)) (RL (8,0))) (RN (RL (4,5)) (RL (3,5)))) (RN (RN (RL (4,12)) (RL (9,11))) (RL (9,13))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D1 : BTree StP := BL []
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := levelEmpty
noncomputable def s11_G2x0 : List StP :=[([w33,w34],[1,7,2,5])]
noncomputable def s11_D2 : BTree StP :=(BL s11_G2x0)
set_option maxHeartbeats 0 in theorem s11_C2x0 : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := by decide +kernel
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_C2x0)
noncomputable def s11_G3x0 : List StP :=[([w35,w30,w34],[0,2,14,10,5,6,9,34,36]),([w6,w33,w18],[0,1,2,8,4,7,10,37,38])]
noncomputable def s11_D3 : BTree StP :=(BL s11_G3x0)
set_option maxHeartbeats 0 in theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := by decide +kernel
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
noncomputable def s11_G4x0 : List StP :=[([w35,w26,w6,w18],[1,5,9,2,6,4,10,8,14,3,22,26,23,25]),([w35,w6,w5,w34],[0,2,6,5,4,9,10,8,1,22,27,21,34]),([w35,w6,w30,w18],[0,2,4,14,5,6,10,7,8,1,3,22,23,29,30,35]),([w26,w6,w18,w36],[1,5,8,2,3,6,15,9,14,4,25,33,22,29]),([w4,w30,w18,w34],[0,2,5,12,14,3,6,7,4,28,35,18,36]),([w6,w30,w18,w36],[2,3,15,14,5,8,6,7,1,4,32,35,25,29])]
noncomputable def s11_D4 : BTree StP :=(BL s11_G4x0)
set_option maxHeartbeats 0 in theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := by decide +kernel
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
noncomputable def s11_G5x0 : List StP :=[([w35,w6,w5,w18],[0,1,5,9,2,6,4,7,8,10,3,17,21,22,23,24]),([w26,w4,w6,w18],[0,2,3,4,6,1,5,9,8,7,18,20,25,26]),([w4,w6,w5,w18,w34],[0,2,5,6,8,3,9,11,12,1,4,13,18,21,27,28,16,20]),([w4,w6,w30,w18],[0,2,3,10,5,7,8,6,14,1,19,18,29,30]),([w6,w5,w18,w36],[0,1,5,8,7,3,2,6,9,11,15,4,16,21,31,32,33])]
noncomputable def s11_D5 : BTree StP :=(BL s11_G5x0)
set_option maxHeartbeats 0 in theorem s11_C5x0 : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := by decide +kernel
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_C5x0)
noncomputable def s11_G6x0 : List StP :=[([w4,w6,w5,w18],[0,1,2,3,4,5,6,7,8,9,16,17,18,19,20,21])]
noncomputable def s11_D6 : BTree StP :=(BL s11_G6x0)
set_option maxHeartbeats 0 in theorem s11_C6x0 : K true s11_T s11_t 5 s11_D5 s11_G6x0 = true := by decide +kernel
theorem s11_I6 : LevelNT true s11_T 6 s11_D6 := (LL s11_B s11_W s11_I5 s11_C6x0)
theorem s11_L : LowN true s11_R s11_T 7 := lowSearchT s11_B s11_I6 5 (rfl)
def s12_T : Nat := 0x6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,8,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (3,7)) (RL (3,2)))) (RN (RN (RL (6,7)) (RL (6,4))) (RN (RL (5,7)) (RL (5,4))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D0 : BTree StP := BL []
theorem s12_I0 : LevelNT true s12_T 0 s12_D0 := levelEmpty
noncomputable def s12_G1x0 : List StP :=[([w4,w12],[1,2])]
noncomputable def s12_D1 : BTree StP :=(BL s12_G1x0)
set_option maxHeartbeats 0 in theorem s12_C1x0 : K true s12_T s12_t 0 s12_D0 s12_G1x0 = true := by decide +kernel
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := (LL s12_B s12_W s12_I0 s12_C1x0)
noncomputable def s12_G2x0 : List StP :=[([w10,w4,w6],[0,1,7]),([w26,w4,w5],[0,1,8]),([w4,w12],[1,2,3,5]),([w4,w12,w6],[1,2,4]),([w4,w12,w5],[1,2,3])]
noncomputable def s12_D2 : BTree StP :=(BL s12_G2x0)
set_option maxHeartbeats 0 in theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := by decide +kernel
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0 : List StP :=[([w4,w6,w5],[0,1,2,3,4,5,6])]
noncomputable def s12_D3 : BTree StP :=(BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := by decide +kernel
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 63 (rfl)
def s13_T : Nat := 0x1af01af01af01af01af01af01af01af0
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[2,0,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s13_B s4_B s4_L rfl,mkSlice (w:=0) s13_B s12_B s12_L rfl,mkSlice (w:=8) s13_B s8_B s8_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (0,[(1,0,1)]))) (RL (1,[]))) (RN (RN (RL (0,[])) (RL (0,[(1,0,1),(0,2,3)]))) (RL (0,[(2,0,1)]))))
def s13_t : Tabs := (6,14,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (4,0)) (RL (12,13))) (RN (RL (12,14)) (RL (5,1)))) (RN (RN (RL (5,13)) (RL (5,0))) (RL (11,10)))) (RN (RN (RN (RL (11,15)) (RL (11,3))) (RN (RL (6,14)) (RL (4,1)))) (RN (RN (RL (9,8)) (RL (6,0))) (RL (9,1))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0 : List StP :=[([w4,w6,w5,w37],[1,2,3,6,9,5,20])]
noncomputable def s13_D3 : BTree StP :=(BL s13_G3x0)
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := by decide +kernel
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
noncomputable def s13_G4x0 : List StP :=[([w9,w4,w6,w5,w18],[3,5,10,9,1,6,4,2,11,12,18,17]),([w2,w4,w6,w5,w18],[3,5,6,2,4,13,1,11,7,9,16,17]),([w11,w4,w6,w5,w18],[3,5,6,1,4,13,12,8,7,9,14,16,17]),([w4,w6,w5,w1,w18],[0,3,5,13,6,2,9,1,14,4,19,15,17])]
noncomputable def s13_D4 : BTree StP :=(BL s13_G4x0)
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := by decide +kernel
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
noncomputable def s13_G5x0 : List StP :=[([w4,w6,w5,w18],[0,1,2,3,4,5,6,7,8,9,15,16,17])]
noncomputable def s13_D5 : BTree StP :=(BL s13_G5x0)
set_option maxHeartbeats 0 in theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := by decide +kernel
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 5 (rfl)
def s14_T : Nat := 0x28cc28cc28cc28cc28cc28cc28cc28cc
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s14_B s12_B s12_L rfl,mkSlice (w:=4) s14_B s4_B s4_L rfl,mkSlice (w:=8) s14_B s3_B s3_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (1,[]))) (RL (0,[])))
def s14_t : Tabs := (3,8,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RL (2,0)) (RL (11,10))) (RN (RL (2,10)) (RL (13,12)))) (RN (RN (RL (13,15)) (RL (11,15))) (RN (RL (13,5)) (RL (13,9))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0 : List StP :=[([w4,w6,w5,w18],[1,2,3,4,5,6,7,8,9,10,11])]
noncomputable def s14_D5 : BTree StP :=(BL s14_G5x0)
set_option maxHeartbeats 0 in theorem s14_C5x0 : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := by decide +kernel
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_C5x0)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 5 (rfl)
def s15_T : Nat := 0xa8eca8eca8eca8eca8eca8eca8eca8ec
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  intro s hs; cases hs
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s15_t : Tabs := (0,8,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RL (2,0)) (RL (11,10))) (RN (RL (5,1)) (RL (5,9)))) (RN (RN (RL (2,10)) (RL (2,4))) (RN (RL (5,4)) (RL (11,1))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0 : List StP :=[([w4,w6,w5,w18],[1,2,3,4,5,6,7,8])]
noncomputable def s15_D3 : BTree StP :=(BL s15_G3x0)
set_option maxHeartbeats 0 in theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := by decide +kernel
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearchT s15_B s15_I3 5 (rfl)
def s16_T : Nat := 0x398bb100398bb100398bb100398bb10
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[4,3,1,0]),(0xffff0000ffff0000ffff0000ffff0000,7,[0,1,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,3,4,1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[4,1,2,0]),(0x11111111111111111111111111111111,4,[2,3,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1,3,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[3,1,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[0,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[0,3,4]),(0xf000f000f000f000f000f000f000f0,4,[0,1,4]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0x55550000555500005555000055550000,4,[2,3,1]),(0x33330000333300003333000033330000,4,[3,0,2]),(0xf0f00000f0f00000f0f00000f0f00000,4,[3,0,1]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,3,1]),(0xff000000ff000000ff000000ff0000,4,[0,1,2]),(0x30303030303030303030303030303030,3,[4,0,3]),(0xf0f00000f0f00000f0f00000f0f0,3,[1,0,3])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSliceN (w:=4) s16_B s7_B s7_L rfl,mkSlice (w:=16) s16_B s11_B s11_L rfl,mkSlice (w:=1) s16_B s13_B s13_L rfl,mkSlice (w:=0) s16_B s14_B s14_L rfl,mkSliceN (w:=8) s16_B s15_B s15_L rfl,mkSlice (w:=0) s16_B s2_B s2_L rfl,mkSlice (w:=5) s16_B s4_B s4_L rfl,mkSlice (w:=1) s16_B s12_B s12_L rfl,mkSlice (w:=6) s16_B s3_B s3_L rfl,mkSlice (w:=2) s16_B s3_B s3_L rfl,mkSliceN (w:=4) s16_B s2_B s2_L rfl,mkSlice (w:=17) s16_B s8_B s8_L rfl,mkSlice (w:=16) s16_B s9_B s9_L rfl,mkSlice (w:=16) s16_B s8_B s8_L rfl,mkSliceN (w:=20) s16_B s1_B s1_L rfl,mkSlice (w:=16) s16_B s4_B s4_L rfl,mkSlice (w:=16) s16_B s10_B s10_L rfl,mkSliceN (w:=4) s16_B s6_B s6_L rfl,mkSliceN (w:=4) s16_B s5_B s5_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(0,2,3),(1,1,4)]))) (RL (17,[]))) (RN (RN (RL (0,[(3,2,3)])) (RL (15,[(0,0,2)]))) (RL (7,[(0,1,2)])))) (RN (RN (RN (RL (13,[])) (RL (9,[(2,0,2)]))) (RL (8,[(2,0,1)]))) (RN (RN (RL (0,[(0,0,2)])) (RL (0,[(0,0,2),(2,1,4)]))) (RL (2,[(3,0,2)]))))) (RN (RN (RN (RN (RL (1,[(2,0,3)])) (RL (0,[(0,0,3),(1,1,4)]))) (RL (0,[(3,1,3),(0,2,3)]))) (RN (RN (RL (6,[])) (RL (6,[(1,0,1)]))) (RL (0,[(0,0,2),(2,3,4)])))) (RN (RN (RN (RL (10,[])) (RL (15,[(2,0,1)]))) (RL (2,[(2,0,2)]))) (RN (RN (RL (0,[(1,1,2)])) (RL (0,[(3,1,3),(0,0,4)]))) (RL (2,[(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(3,1,2),(2,3,4)]))) (RL (9,[(2,0,1)]))) (RN (RN (RL (0,[(2,1,2)])) (RL (12,[(1,0,2)]))) (RL (16,[(3,1,2)])))) (RN (RN (RN (RL (7,[])) (RL (12,[(2,0,2)]))) (RL (1,[(2,0,3),(1,1,3)]))) (RN (RN (RL (1,[(1,0,3)])) (RL (11,[(1,0,1)]))) (RL (0,[(0,0,3),(2,1,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,1,2),(1,1,3)]))) (RL (14,[]))) (RN (RN (RL (11,[])) (RL (1,[(1,1,3),(3,0,4)]))) (RL (1,[(1,0,3),(3,1,2)])))) (RN (RN (RN (RL (16,[])) (RL (0,[(2,0,1),(0,2,3)]))) (RL (9,[(0,0,2)]))) (RN (RL (4,[])) (RL (1,[(3,0,3),(1,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (9,[(0,0,1)]))) (RL (1,[(2,0,3),(3,1,2)]))) (RN (RN (RL (1,[(3,1,2)])) (RL (1,[(2,0,1)]))) (RL (10,[(0,1,2)])))) (RN (RN (RN (RL (0,[(3,1,2)])) (RL (2,[(1,0,2),(0,3,4)]))) (RL (12,[(1,1,2)]))) (RN (RN (RL (1,[(1,0,1)])) (RL (1,[(2,0,3),(1,1,2),(3,4,5)]))) (RL (0,[(2,0,3),(2,1,2)]))))) (RN (RN (RN (RN (RL (0,[(3,1,3)])) (RL (1,[(1,0,3),(1,1,2)]))) (RL (5,[(0,0,2)]))) (RN (RN (RL (0,[(0,2,3)])) (RL (13,[(3,1,2)]))) (RL (1,[(0,0,3),(3,1,2)])))) (RN (RN (RN (RL (15,[])) (RL (16,[(3,0,2)]))) (RL (8,[]))) (RN (RN (RL (1,[(1,1,2)])) (RL (6,[(1,0,1),(0,2,3)]))) (RL (1,[(3,0,2),(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,2),(1,1,4)]))) (RL (13,[(3,0,1)]))) (RN (RN (RL (0,[(2,0,2)])) (RL (12,[(2,1,2)]))) (RL (16,[(1,1,2)])))) (RN (RN (RN (RL (9,[])) (RL (11,[(3,0,1)]))) (RL (1,[(2,0,3),(1,1,2)]))) (RN (RN (RL (1,[(1,1,3)])) (RL (16,[(1,1,2),(3,0,3)]))) (RL (13,[(1,0,1)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (5,[(2,1,2)]))) (RL (5,[(0,1,2)]))) (RN (RN (RL (0,[(0,0,3)])) (RL (0,[(0,2,3),(2,1,4)]))) (RL (0,[(0,1,2)])))) (RN (RN (RN (RL (0,[(2,0,1)])) (RL (0,[(2,0,1),(3,1,3)]))) (RL (10,[(0,0,2)]))) (RN (RL (18,[])) (RL (2,[(0,0,2)]))))))))
def s16_t : Tabs := (94,96,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RN (RN (RL (4,0)) (RL (24,27))) (RL (20,21))) (RN (RN (RL (9,0)) (RL (20,5))) (RL (24,16)))) (RN (RN (RN (RL (11,10)) (RL (13,28))) (RL (11,26))) (RN (RN (RL (20,16)) (RL (23,3))) (RL (11,3))))) (RN (RN (RN (RN (RL (8,0)) (RL (8,28))) (RL (4,21))) (RN (RN (RL (19,27)) (RL (24,18))) (RL (9,3)))) (RN (RN (RN (RL (23,7)) (RL (23,30))) (RL (9,5))) (RN (RN (RL (24,26)) (RL (19,2))) (RL (23,18)))))) (RN (RN (RN (RN (RN (RL (4,6)) (RL (24,29))) (RL (23,21))) (RN (RN (RL (13,5)) (RL (12,2))) (RL (15,6)))) (RN (RN (RN (RL (19,3)) (RL (11,14))) (RL (8,2))) (RN (RN (RL (13,29)) (RL (25,21))) (RL (15,31))))) (RN (RN (RN (RN (RL (11,27)) (RL (19,26))) (RL (4,1))) (RN (RN (RL (12,0)) (RL (19,7))) (RL (11,1)))) (RN (RN (RN (RL (20,28)) (RL (9,17))) (RL (8,16))) (RN (RN (RL (8,10)) (RL (9,28))) (RL (19,31))))))) (RN (RN (RN (RN (RN (RN (RL (4,5)) (RL (8,26))) (RL (4,22))) (RN (RN (RL (12,14)) (RL (12,29))) (RL (11,2)))) (RN (RN (RN (RL (25,29)) (RL (25,26))) (RL (4,2))) (RN (RN (RL (4,28)) (RL (20,0))) (RL (24,0))))) (RN (RN (RN (RN (RL (23,31)) (RL (20,6))) (RL (9,10))) (RN (RN (RL (24,28)) (RL (13,21))) (RL (25,17)))) (RN (RN (RN (RL (19,17)) (RL (15,27))) (RL (4,16))) (RN (RN (RL (4,7)) (RL (8,18))) (RL (23,17)))))) (RN (RN (RN (RN (RN (RL (25,27)) (RL (24,10))) (RL (15,10))) (RN (RN (RL (4,14)) (RL (12,5))) (RL (20,29)))) (RN (RN (RN (RL (19,18)) (RL (13,14))) (RL (15,29))) (RN (RN (RL (23,22)) (RL (11,7))) (RL (25,1))))) (RN (RN (RN (RN (RL (12,28)) (RL (9,27))) (RL (8,1))) (RN (RN (RL (15,7)) (RL (25,28))) (RL (20,30)))) (RN (RN (RN (RL (15,14)) (RL (23,29))) (RL (20,22))) (RN (RN (RL (8,14)) (RL (24,2))) (RL (19,16)))))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0 : List StP :=[([w38,w4,w39,w5,w18],[1,10,2,3,4,20,80,12]),([w6,w5,w40,w41,w42],[2,71,3,29,9,15,41,59])]
noncomputable def s16_G4x1 : List StP :=[([w14,w6,w5,w40,w43],[2,21,26,7,22,3,31,9,75,65]),([w4,w44,w6,w5,w45],[1,2,3,4,10,26,7,9]),([w4,w46,w5,w47,w18],[1,2,3,5,7,9,8,31,80]),([w48,w49,w18,w50,w42],[1,5,11,22,9,57,12,3,47,8,109,136]),([w46,w5,w18,w51,w52],[1,3,29,22,5,80,8]),([w6,w49,w18,w53,w42],[1,5,9,11,64,22,12,29,30,47,68]),([w6,w54,w18,w53,w42],[1,5,9,11,64,22,12,29,30,47,68])]
noncomputable def s16_G4x2 : List StP :=[([w55,w56,w6,w45,w40],[3,11,22,14,1,45,29,95,49]),([w26,w17,w4,w18,w43],[1,10,2,7,8,55,5,31,50,11,65]),([w26,w6,w18,w43,w57],[5,71,1,22,31,29,42,8])]
noncomputable def s16_G4x3 : List StP :=[([w55,w58,w18,w50,w42],[1,42,5,9,11,57,29,30,34,47,93,109]),([w26,w59,w4,w6,w51],[2,26,7,9,5,57,19,42]),([w26,w60,w18,w57,w50],[2,5,12,71,1,44,72,148]),([w26,w6,w45,w57,w61],[1,31,22,29,5,57,42,8,60]),([w26,w6,w18,w57,w51],[2,5,41,9,73,71,19,42,8]),([w62,w6,w18,w57,w42],[1,39,5,31,14,22,95,37,45,11]),([w63,w6,w18,w43,w57],[1,3,29,22,5,71,8]),([w64,w6,w5,w18,w43],[1,2,3,29,22,40,21,41,8])]
noncomputable def s16_D4 : BTree StP :=(BN (BL s16_G4x0) (BN (BN (BL s16_G4x1) (BL s16_G4x2)) (BL s16_G4x3)))
set_option maxHeartbeats 0 in theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C4x1 : K true s16_T s16_t 3 s16_D3 s16_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C4x2 : K true s16_T s16_t 3 s16_D3 s16_G4x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C4x3 : K true s16_T s16_t 3 s16_D3 s16_G4x3 = true := by decide +kernel
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LN (LL s16_B s16_W s16_I3 s16_C4x0) (LN (LN (LL s16_B s16_W s16_I3 s16_C4x1) (LL s16_B s16_W s16_I3 s16_C4x2)) (LL s16_B s16_W s16_I3 s16_C4x3)))
noncomputable def s16_G5x0 : List StP :=[([w65,w66,w6,w5,w18,w42],[1,40,7,8,51,22,3,2,30,31,9,11,4]),([w26,w67,w60,w18,w42],[2,40,12,1,22,21,8,14,31,84,65,72,48,145,156,146]),([w68,w69,w4,w6,w18,w42],[39,5,31,14,15,33,9,1,46,7,8,25]),([w70,w4,w6,w5,w18,w42],[3,9,8,11,21,15,14,28,1,22,99]),([w71,w5,w18,w57,w50,w42],[1,22,3,5,41,19,9,71,29,2,30,34,44,93,104]),([w38,w4,w72,w5,w18,w42],[0,1,10,20,80,7,8,2,3,14,12,65,105]),([w14,w6,w5,w40,w73,w42],[0,2,21,7,22,8,15,3,31,9,75,51,65,107])]
noncomputable def s16_G5x1 : List StP :=[([w74,w38,w4,w5,w18,w42],[1,20,7,8,85,22,2,9,3,30,14,12]),([w38,w75,w4,w5,w18,w42],[1,43,31,35,80,7,8,22,10,9]),([w66,w6,w76,w5,w18,w42],[1,40,7,52,8,22,31,27,35,2,3,9,65])]
noncomputable def s16_G5x2 : List StP :=[([w55,w6,w5,w77,w78,w42],[1,43,35,22,2,50,11,85,37,5,47,8,15,107]),([w79,w71,w4,w5,w18,w42],[1,5,66,9,13,19,3,29,31,10,30,8,14,65]),([w80,w0,w6,w54,w18,w42],[1,9,64,12,25,65,5,7,3,30,26,8,36,11,21,22]),([w81,w4,w6,w5,w18,w42],[1,2,3,4,57,15,7,9,46,37,8,22,104])]
noncomputable def s16_G5x3 : List StP :=[([w82,w4,w6,w5,w18,w53],[1,2,14,68,10,5,7,11,46,37,26,40,47,8,35,99]),([w2,w6,w5,w18,w41,w42],[0,3,29,5,9,41,6,2,59,1,37,8,36,16,67]),([w14,w6,w5,w45,w40,w42],[0,22,2,3,9,29,57,11,15,37,26,75,93,64,21,89,107]),([w14,w6,w5,w18,w83,w42],[2,5,8,11,24,22,3,31,9,16,64,15,99,109]),([w6,w5,w18,w84,w57,w42],[1,3,29,22,5,54,73,11,2,9,93])]
noncomputable def s16_G5x4 : List StP :=[([w55,w71,w6,w5,w18,w42],[1,5,9,11,3,19,22,31,28,2,30,34,47,8,14,111]),([w85,w4,w6,w5,w18,w42],[3,4,5,9,27,24,11,28,1,2,22,109]),([w86,w4,w6,w33,w18,w42],[42,5,9,14,54,1,7,69,53,8,11,25,15,189,99]),([w26,w4,w6,w5,w18,w43],[2,5,7,9,8,6,19,1,3,31,32,128]),([w87,w4,w6,w5,w34,w42],[1,2,12,7,22,31,85,11,20,5,18,15,60]),([w88,w5,w18,w57,w50,w42],[1,5,77,41,22,2,3,29,37,34,38,9,44,14,109]),([w6,w5,w18,w41,w57,w42],[1,3,29,22,5,71,41,2,37,9,73,128]),([w6,w5,w18,w41,w36,w42],[1,3,29,22,41,40,71,2,37,5,9,8,12])]
noncomputable def s16_G5x5 : List StP :=[([w26,w4,w89,w6,w45,w18],[2,9,8,5,31,19,14,1,26,41,7,11,35,68,10,107]),([w26,w4,w6,w18,w84,w42],[5,9,27,11,19,31,1,4,10,42,2,57,93,107]),([w26,w6,w45,w18,w90,w57],[1,31,22,14,5,57,29,42,37,79,41,11,71,136]),([w17,w4,w6,w30,w91,w42],[2,7,1,10,8,57,9,42,20,5,18,11,14,15,107]),([w92,w4,w30,w18,w50],[1,4,42,5,21,35,2,7,9,18,11,37,128,105,143]),([w4,w6,w30,w18,w90,w34],[2,7,1,9,10,8,57,42,5,31,83,18,11,105])]
noncomputable def s16_G5x6 : List StP :=[([w93,w26,w4,w6,w18,w42],[2,12,5,1,31,25,54,29,42,45,55,11,14,21,107]),([w26,w17,w14,w18,w36,w42],[7,1,22,8,57,2,37,40,55,11,64,14,35,65,99]),([w26,w94,w4,w45,w18,w42],[1,10,31,9,14,64,29,79,57,7,11,21,99,107]),([w26,w6,w18,w57,w50,w42],[0,2,5,41,9,71,1,22,37,31,73,29,109]),([w26,w6,w18,w57,w34,w42],[0,2,41,9,1,22,31,57,37,5,43,72,18,11,14,147]),([w4,w44,w6,w5,w18,w42],[0,1,2,3,4,10,7,9,8,21,15]),([w4,w6,w30,w18,w84,w42],[5,9,27,1,42,10,11,19,2,30,31,57,93,35,109])]
noncomputable def s16_G5x7 : List StP :=[([w26,w17,w4,w18,w73,w42],[0,1,10,2,7,9,8,11,31,53,55,14,65,99]),([w26,w59,w4,w6,w34,w42],[0,2,7,9,1,10,31,85,11,37,26,5,18,14]),([w26,w4,w95,w6,w18],[2,5,7,9,8,21,1,31,19,11,33,42,129,143]),([w26,w4,w96,w6,w45,w18],[2,11,1,31,10,14,5,29,42,37,40,79,41,7,21,107,134]),([w26,w4,w6,w97,w45,w18],[2,9,8,5,19,31,11,1,34,26,55,7,73,14,68,108]),([w26,w4,w6,w18,w90,w34],[2,7,9,1,22,8,57,5,43,31,18,11,14,105])]
noncomputable def s16_G5x8 : List StP :=[([w55,w98,w6,w45,w18,w42],[1,31,35,22,2,9,11,29,37,5,47,8,15,107]),([w55,w28,w6,w45,w18,w42],[1,31,35,22,2,9,11,29,37,5,47,8,15,107]),([w55,w6,w5,w18,w90],[1,2,3,5,8,11,9,24,14,22,31,128,136]),([w80,w4,w6,w5,w18,w53],[1,2,7,14,68,10,11,5,46,37,26,40,47,8,35,99]),([w63,w4,w6,w5,w18,w43],[2,3,4,5,7,9,8,19,1,26]),([w99,w6,w5,w18,w90],[1,2,3,5,6,7,8,9,14,22,31,11,136,111]),([w6,w5,w18,w90,w57,w50],[1,5,77,22,29,2,9,41,3,37,73,44,128])]
noncomputable def s16_G5x9 : List StP :=[([w79,w71,w5,w18,w57,w42],[1,5,73,11,9,19,3,22,31,2,30,66,14]),([w64,w6,w5,w18,w73,w42],[0,1,2,3,29,22,7,9,11,40,8,93]),([w100,w6,w5,w18,w90],[1,2,3,4,5,7,13,9,77,10,8,19,136,111]),([w4,w46,w5,w25,w18,w42],[0,1,2,5,7,9,8,80,18,14,3,57,35,107]),([w4,w6,w5,w101,w18,w42],[1,2,5,7,9,14,15,48,13,37,53,44,25,99])]
noncomputable def s16_G5x10 : List StP :=[([w35,w6,w5,w18,w53,w42],[0,1,11,14,29,22,5,2,9,37,40,47,12,15,35,68,99]),([w55,w48,w5,w18,w50,w42],[0,1,5,11,2,24,14,29,22,3,30,37,47,9,109,128,136]),([w55,w6,w5,w45,w78,w42],[1,43,35,22,2,5,50,11,29,37,47,8,15,107]),([w55,w6,w5,w18,w53,w42],[0,1,5,11,14,29,22,2,37,40,47,9,8,15,35,68,99]),([w80,w26,w4,w6,w18,w51],[2,7,12,5,1,31,57,8,25,42,26,47,45,11,147]),([w80,w69,w4,w6,w18,w42],[1,39,31,14,10,33,5,25,26,9,7,11,15]),([w80,w4,w6,w33,w18,w42],[1,42,9,14,10,5,7,25,26,17,53,8,11,15,188]),([w80,w4,w6,w102,w18,w42],[9,1,42,12,10,48,5,25,30,26,31,57,7,11,21])]
noncomputable def s16_G5x11 : List StP :=[([w55,w103,w5,w18,w50,w42],[1,5,11,24,14,9,29,28,22,2,47,38,68,109,136]),([w26,w4,w6,w5,w45,w61],[2,9,7,8,5,19,31,1,3,26,32,55,128]),([w104,w4,w105,w6,w18,w42],[5,31,14,15,39,1,25,33,45,9,8]),([w106,w14,w6,w5,w40,w42],[7,22,8,2,21,3,31,5,9,51,64,12,15,107]),([w6,w103,w5,w18,w57,w42],[1,5,77,9,41,14,28,2,3,46,38,73,35,136,107,109])]
noncomputable def s16_G5x12 : List StP :=[([w107,w6,w5,w18,w90],[1,2,3,5,8,9,12,24,29,10,27,71,136,107]),([w26,w4,w6,w45,w18,w90],[2,1,31,10,14,5,11,29,42,37,40,79,7,21,107,136]),([w26,w4,w6,w45,w18,w108],[2,9,1,31,22,7,8,14,42,5,11,21,105,168]),([w26,w4,w6,w91,w34,w42],[2,57,7,9,8,15,1,22,43,31,47,18,11,14,99]),([w63,w106,w6,w18,w36,w42],[1,3,29,22,7,8,11,2,37,40,50,99]),([w99,w109,w6,w5,w18],[1,2,3,5,6,7,8,9,14,22,31,11,136,111]),([w4,w6,w5,w110,w18,w42],[1,3,5,8,24,16,12,10,18,29,7,64,21,104]),([w4,w6,w5,w111,w18,w42],[1,2,5,18,14,8,9,24,41,7,21,90,22,105]),([w4,w6,w5,w112,w18,w42],[1,2,3,5,6,8,16,18,59,31,9,7,90,22,128])]
noncomputable def s16_G5x13 : List StP :=[([w55,w26,w6,w18,w57,w42],[0,5,11,1,31,14,19,22,42,2,47,41,8,107,136]),([w113,w26,w4,w6,w18,w42],[2,5,11,31,19,14,22,1,37,47,69,9,7,35,67,171]),([w80,w4,w28,w6,w45,w18],[1,2,31,35,10,9,7,8,11,46,37,26,47,99]),([w26,w38,w4,w18,w42],[1,10,2,43,31,7,14,8,12,55,11,9,85,108]),([w26,w66,w6,w18,w42],[2,40,7,9,8,52,31,1,22,14,50,11,12,4,42,109]),([w26,w92,w6,w45,w18,w57],[1,31,10,14,5,41,57,11,42,37,79,8,73,21,107])]
noncomputable def s16_G5x14 : List StP :=[([w55,w26,w6,w18,w50,w42],[2,5,11,9,1,57,22,37,31,47,8,68,29,109,136]),([w26,w17,w4,w6,w18,w90],[2,7,8,9,1,22,57,42,5,31,55,11,14,107,136]),([w114,w6,w45,w18,w57,w42],[1,3,29,22,2,5,11,37,40,47,41,71,99]),([w63,w6,w45,w18,w57,w42],[1,3,29,22,2,5,11,37,40,47,41,71,99]),([w4,w105,w6,w115,w45,w18],[31,11,14,8,5,45,1,39,10,26,69,95,9,44,88,105])]
noncomputable def s16_G5x15 : List StP :=[([w80,w26,w4,w6,w18,w116],[2,7,1,31,14,10,11,5,8,42,37,26,40,79,25,99]),([w26,w17,w4,w6,w91,w42],[2,7,8,57,9,1,22,42,5,31,55,11,14,15,107]),([w26,w4,w117,w96,w6,w18],[2,1,31,10,14,5,11,4,42,37,40,79,7,21,107,134]),([w26,w4,w6,w118,w108,w42],[2,7,19,31,9,8,21,1,26,45,79,18,14,71,22,108]),([w38,w4,w119,w18,w42],[1,10,2,20,31,7,14,53,8,12,11,9,18,56]),([w4,w6,w5,w18,w90,w50],[1,2,5,6,7,9,22,29,3,37,8,44,128])]
noncomputable def s16_G5x16 : List StP :=[([w79,w6,w5,w18,w90,w57],[1,5,24,73,11,2,9,3,37,29,128,107]),([w80,w63,w4,w6,w45,w18],[1,2,3,4,10,11,9,46,37,34,26,47,41,8,99]),([w26,w4,w6,w18,w120,w42],[2,5,1,31,10,4,49,57,33,42,7,12,99]),([w121,w122,w4,w6,w5,w18],[1,57,9,10,3,31,93,8,21,73,44,64,60,104]),([w123,w4,w5,w25,w18,w42],[1,2,5,8,9,24,18,14,3,41,7,21,90,35,107,128]),([w14,w124,w5,w18,w40,w42],[9,35,7,13,22,3,31,1,5,15,108]),([w4,w6,w30,w91,w34,w42],[2,57,7,1,9,10,8,15,42,31,47,83,18,11,99])]
noncomputable def s16_G5x17 : List StP :=[([w35,w105,w6,w115,w18,w42],[31,14,1,5,39,49,8,88,69,45,9,7,12,81,173]),([w125,w26,w4,w6,w18,w42],[2,1,31,14,10,33,5,49,42,40,11,21,25,99]),([w0,w6,w49,w45,w18,w42],[0,1,9,64,22,12,65,11,3,30,5,47,7,21,136,109]),([w0,w6,w54,w45,w18,w42],[0,1,9,64,22,12,65,11,3,30,5,47,7,36,21,136]),([w126,w4,w6,w5,w18,w42],[1,2,3,57,15,7,8,31,10,33,38]),([w4,w127,w128,w6,w5,w18],[1,2,3,4,10,57,7,5,9,8,11,105,136,143]),([w4,w6,w5,w18,w43,w50],[1,2,5,6,9,22,7,29,3,8,44,93,128]),([w48,w6,w49,w45,w18,w42],[0,1,9,64,22,12,5,11,3,30,47,53,8,15,136,109])]
noncomputable def s16_G5x18 : List StP :=[([w55,w6,w5,w45,w61],[1,3,29,2,9,22,5,24,8,26,41,136,128,132]),([w55,w6,w5,w18,w51],[1,2,3,5,8,11,9,24,29,22,12,136,111]),([w107,w6,w5,w45,w18,w57],[1,3,10,29,11,5,79,2,41,8,71,104,111]),([w107,w6,w5,w45,w18,w36],[1,3,10,29,9,11,2,5,41,8,71,104,111]),([w59,w4,w6,w5,w51,w34],[1,2,9,7,10,31,85,11,3,26,5,18,82]),([w4,w6,w5,w18,w43,w41],[1,2,3,4,10,5,21,9,41,8,104,128])]
noncomputable def s16_G5x19 : List StP :=[([w55,w26,w6,w18,w129,w42],[2,5,8,11,9,19,31,29,1,55,109]),([w55,w26,w6,w18,w118,w42],[2,8,11,9,31,14,12,1,5,45,18,19,22]),([w4,w6,w5,w78,w51],[1,2,5,6,43,7,8,50,10,4,18,11,136,127,170]),([w4,w6,w130,w45,w61],[1,2,3,10,9,8,5,24,78,31,26,128,105,136])]
noncomputable def s16_G5x20 : List StP :=[([w55,w6,w49,w18,w50,w42],[0,5,11,1,57,9,22,29,39,3,47,8,12,68,136]),([w131,w4,w6,w115,w18,w42],[39,31,14,1,5,49,69,9,22,45,7,73,25,67,105]),([w14,w6,w5,w18,w43,w57],[0,1,5,6,3,29,22,41,9,7,8,73,65,128]),([w14,w6,w5,w18,w43,w36],[0,1,3,29,22,9,40,21,5,75,41,8,65,104]),([w4,w127,w6,w5,w18],[1,2,3,4,5,6,7,8,9,10,11,128,105]),([w4,w46,w5,w18,w51],[0,1,2,3,4,5,7,80,8,9,10,11,136]),([w6,w5,w18,w43,w57],[0,1,3,29,5,77,22,2,9,41,73,11,8,104,128])]
noncomputable def s16_G5x21 : List StP :=[([w35,w6,w5,w18,w51,w52],[0,1,3,29,22,5,12,41,11,2,17,79,9,8,28]),([w80,w26,w4,w6,w18,w90],[2,7,1,31,14,10,5,25,42,26,40,47,8,11,81,136]),([w132,w6,w5,w18,w51,w52],[1,3,4,10,5,21,41,9,7,8,12]),([w4,w6,w5,w45,w18,w133],[1,3,4,10,93,5,79,2,41,8,11,60,104])]
noncomputable def s16_G5x22 : List StP :=[([w35,w6,w5,w51,w34,w52],[1,43,57,22,85,5,28,2,3,17,53,50,83,8,119,170]),([w134,w107,w4,w6,w5,w18],[1,3,26,8,7,12,31,13,2,5,27,64,63,28,77,145]),([w134,w123,w4,w6,w5,w18],[1,2,9,26,8,72,7,13,35,3,5,63,104]),([w134,w135,w4,w6,w5,w18],[1,2,9,3,31,7,13,26,5,69,72,12,63,104]),([w4,w6,w136,w33,w18,w42],[42,5,9,15,14,1,11,48,46,17,53,7,25,134,117,128])]
noncomputable def s16_G5x23 : List StP :=[([w35,w4,w6,w5,w47,w18],[0,1,3,7,13,9,5,31,8,2,17,79,75,137,145]),([w137,w6,w5,w45,w18,w57],[1,3,22,5,57,73,11,2,31,44,93,64,71,136,111]),([w138,w4,w6,w5,w18,w51],[1,2,31,79,7,8,12,22,4,5,17,55,57,18,11]),([w11,w6,w5,w18,w53,w42],[5,9,11,64,24,13,35,12,1,2,3,47,16,68,22,67])]
noncomputable def s16_G5x24 : List StP :=[([w139,w26,w4,w6,w18,w42],[2,7,9,5,8,31,14,22,1,23,18,19,11,58,171]),([w80,w26,w4,w96,w6,w18],[2,7,1,31,14,10,33,5,42,46,26,40,47,11,107]),([w26,w68,w4,w6,w18,w42],[2,5,1,31,14,15,33,9,42,46,7,8,25,99]),([w38,w4,w5,w18,w51],[1,10,2,3,4,20,7,80,8,12,43,9,11]),([w75,w4,w140,w5,w18,w51],[1,7,8,43,80,31,4,22,10,55,9,18]),([w14,w6,w5,w18,w51,w52],[1,5,6,3,29,22,12,9,41,7,8,28,65]),([w4,w6,w5,w141,w142,w18],[1,2,3,5,6,7,8,16,18,31,143,104,128]),([w4,w6,w5,w45,w18,w143],[1,2,14,29,10,9,5,57,41,8,35,105,136]),([w4,w6,w5,w18,w51,w144],[1,3,4,10,5,21,9,12,7]),([w6,w5,w18,w57,w51,w50],[1,2,5,77,12,22,29,3,41,73,44,128]),([w6,w5,w18,w57,w51,w34],[1,2,9,41,22,31,57,3,5,43,72,18,8,11,104])]
noncomputable def s16_G5x25 : List StP :=[([w26,w4,w6,w45,w18,w51],[0,2,1,31,10,4,5,57,11,42,7,93,21,136]),([w26,w4,w6,w45,w18,w61],[2,9,1,31,22,7,8,42,5,11,21,94,105,146]),([w63,w4,w6,w18,w43,w73],[1,2,3,4,10,9,7,11,5,8,104]),([w4,w6,w5,w47,w18,w61],[1,2,3,9,31,7,8,21,5,11,6,128,108])]
noncomputable def s16_G5x26 : List StP :=[([w145,w26,w4,w6,w18,w42],[2,7,9,5,8,31,11,22,1,55,57,23,18,14,99,107]),([w146,w4,w6,w5,w47,w18],[1,3,5,24,8,12,2,26,31,69,7,82,28,145,128]),([w26,w147,w4,w148,w6,w18],[2,5,7,1,10,21,8,12,42,26,31,72,73,14,99]),([w26,w149,w4,w6,w18,w51],[7,8,1,31,79,4,22,2,21,42,5,17,9,12]),([w26,w4,w60,w45,w18,w50],[0,2,1,10,5,11,29,57,9,8,14,21,68,148]),([w26,w4,w6,w150,w45,w18],[2,11,1,31,22,9,27,5,29,42,47,55,82,93,21,99]),([w151,w4,w6,w45,w18,w61],[1,2,3,4,10,9,5,41,8,21,105]),([w152,w4,w6,w5,w18,w51],[1,2,31,57,8,9,6,22,4,43,41,7,18,104]),([w4,w6,w30,w18,w43],[2,5,21,7,1,42,10,8,9,18,11,31,128,136])]
noncomputable def s16_G5x27 : List StP :=[([w153,w75,w6,w5,w18,w51],[1,31,79,6,12,8,2,22,4,9,7,18,82,108,136]),([w26,w4,w6,w18,w36,w51],[7,1,31,10,79,9,8,21,42,2,5,40,65,105,108,168]),([w26,w60,w6,w45,w18,w57],[0,2,5,73,12,57,1,11,22,42,31,8,14,71,148]),([w66,w6,w54,w18,w42],[1,3,29,40,9,7,52,8,22,12,50,16,11,99])]
noncomputable def s16_G5x28 : List StP :=[([w154,w4,w6,w5,w18,w51],[1,3,79,9,28,6,4,31,22,7,108,128]),([w80,w26,w4,w6,w18,w155],[2,7,1,31,14,10,11,5,8,42,46,26,40,47,12,99]),([w4,w6,w156,w18,w43,w73],[1,2,3,29,10,75,7,11,5,8,104]),([w4,w6,w130,w18,w51,w61],[1,2,3,10,31,9,8,78,5,87,21,105])]
noncomputable def s16_G5x29 : List StP :=[([w26,w4,w6,w18,w43],[0,2,5,7,9,8,21,1,10,31,4,19,11,42,136,128]),([w26,w6,w115,w45,w18,w57],[2,5,31,73,12,19,11,14,1,42,46,47,8,71,29,95,107]),([w4,w60,w6,w157,w5,w18],[1,2,26,21,12,3,31,66,69,7,78,11,105]),([w4,w6,w158,w5,w45,w18],[3,9,11,10,5,8,31,28,27,26,19,44,87,108,119,127]),([w4,w6,w30,w18,w36,w51],[7,1,42,10,18,9,79,8,2,5,40,31,11,105,168,190])]
noncomputable def s16_G5x30 : List StP :=[([w153,w6,w5,w18,w43,w73],[1,3,29,2,9,22,57,71,5,41,12]),([w26,w6,w18,w129,w57,w42],[2,5,73,9,11,19,31,29,1,37,55,109]),([w2,w14,w6,w5,w18,w43],[0,5,7,8,6,3,31,9,1,2,36,16,65,128])]
noncomputable def s16_G5x31 : List StP :=[([w159,w26,w4,w6,w18,w42],[2,7,9,5,8,31,22,1,55,23,18,19,11,14,58,105,107]),([w80,w26,w94,w4,w18,w42],[1,31,9,14,64,10,25,57,7,11,21,60]),([w80,w14,w6,w5,w40,w42],[2,22,3,9,12,33,48,57,26,31,75,7,11,64,15,107]),([w137,w4,w6,w5,w45,w18],[1,3,93,11,10,5,57,27,2,31,8,44,64,21,136]),([w122,w4,w6,w5,w45,w18],[1,3,9,11,10,31,8,93,5,79,73,44,64,21,104]),([w160,w4,w6,w5,w18,w42],[1,2,5,7,12,48,15,4,13,40,27,25,99]),([w161,w6,w5,w18,w90],[1,2,3,37,7,5,6,9,29,22,136,107]),([w4,w6,w162,w5,w45,w61],[2,3,4,7,8,9,18,16,1,5,45,19,58,22])]
noncomputable def s16_G5x32 : List StP :=[([w163,w4,w6,w5,w142,w18],[1,2,3,5,24,16,18,31,69,7,8,104,128,169]),([w125,w26,w4,w96,w6,w18],[2,1,31,14,10,33,5,42,26,40,7,11,21,107,129]),([w26,w104,w92,w4,w6,w18],[5,8,1,31,14,2,7,9,15,42,69,73,12,60,129]),([w151,w4,w6,w18,w51,w61],[1,2,3,4,10,9,7,5,8,11,21,105]),([w14,w4,w6,w5,w141,w18],[1,5,6,7,8,2,3,31,38,9,143,128,145]),([w59,w4,w6,w5,w51],[0,1,2,3,4,26,7,5,6,9,10,12,128]),([w4,w6,w5,w141,w18],[1,2,3,5,6,7,8,9,31,11,128,145])]
noncomputable def s16_G5x33 : List StP :=[([w26,w4,w6,w18,w51,w61],[2,9,1,31,22,7,8,21,42,5,11,85,105,108]),([w4,w6,w19,w5,w18,w43],[2,3,7,8,9,31,5,18,16,1,45,19,11,22]),([w4,w6,w5,w45,w164],[1,2,3,4,10,9,7,8,5,24,26,105,128]),([w4,w6,w5,w18,w43],[1,2,3,4,5,6,7,8,9,10,11,128,105])]
noncomputable def s16_G5x34 : List StP :=[([w165,w26,w4,w6,w45,w18],[2,31,1,14,10,9,7,8,12,42,46,26,47,107]),([w80,w26,w4,w166,w18,w42],[1,2,31,14,64,25,5,19,26,7,11,21]),([w106,w4,w6,w5,w18,w43],[1,2,3,7,29,10,8,57,5,38,50,9,11,104]),([w14,w6,w5,w18,w36,w51],[1,7,3,29,22,9,40,21,2,5,75,8,12,65,104]),([w167,w109,w67,w6,w5,w18],[1,3,40,14,6,22,2,5,7,111,107,117]),([w4,w168,w6,w5,w51],[1,2,3,4,5,6,7,8,12,10,11,136,111]),([w4,w6,w5,w45,w57,w61],[1,3,4,10,5,79,2,41,7,8,60,136]),([w4,w6,w30,w18,w51,w61],[2,1,42,10,9,18,7,8,5,31,11,21,105]),([w6,w5,w45,w57,w61],[0,1,3,29,22,2,9,5,24,41,73,8,60,128,136,156]),([w6,w5,w18,w43,w73,w57],[1,3,29,22,2,9,57,71,5,8,104]),([w6,w5,w18,w57,w51],[0,1,2,3,29,5,77,41,12,22,73,9,11,128,104])]
noncomputable def s16_G5x35 : List StP :=[([w17,w4,w6,w5,w18,w43],[0,1,2,7,8,9,22,3,57,20,5,31,11,104,170]),([w4,w6,w5,w169,w51],[1,2,3,4,5,6,7,8,9,10,11,128,105])]
noncomputable def s16_G5x36 : List StP :=[([w4,w60,w6,w5,w45,w40],[9,22,3,11,26,5,24,34,31,75,73,44,93,87,21,108,119,127]),([w4,w6,w115,w45,w18,w129],[2,31,11,22,9,29,5,19,26,69,55,8,73]),([w4,w6,w115,w45,w18,w118],[2,31,11,22,14,69,9,12,26,5,95,44,110])]
noncomputable def s16_G5x37 : List StP :=[([w55,w6,w5,w18,w51,w50],[1,2,5,12,24,22,11,29,3,8,68,128,136]),([w55,w6,w5,w18,w51,w34],[1,2,9,8,11,22,31,3,5,43,57,18,104]),([w107,w4,w6,w5,w18,w170],[1,3,5,8,24,10,27,29,2,26,64,14,12,110]),([w26,w4,w6,w21,w108,w42],[2,7,9,8,19,31,14,1,42,26,5,23,22,108]),([w123,w4,w6,w5,w18,w170],[1,2,5,8,9,24,14,13,35,3,26,69,41,7,107]),([w60,w6,w5,w18,w57,w50],[0,1,2,5,77,12,22,3,41,78,44,29,111])]
noncomputable def s16_G5x38 : List StP :=[([w55,w26,w6,w115,w45,w18],[2,5,31,8,12,19,11,14,1,42,46,26,47,69,73,29,173]),([w55,w6,w58,w45,w18,w42],[0,1,42,9,22,12,5,11,30,34,31,47,57,8,15,99,107,109]),([w131,w4,w6,w21,w18,w42],[39,31,14,7,9,11,37,5,19,107]),([w26,w4,w6,w18,w171,w42],[2,5,1,31,10,54,4,12,42,55,7,33,107]),([w69,w4,w6,w45,w18,w42],[1,39,31,10,14,5,11,29,37,47,9,7,15,99,107]),([w62,w4,w6,w45,w18,w42],[0,1,39,31,10,14,5,11,29,37,47,45,8,15,99]),([w172,w4,w6,w5,w18,w51],[1,2,31,57,7,9,10,29,26,5,43,18,8,82,111])]
noncomputable def s16_G5x39 : List StP :=[([w55,w62,w6,w45,w18,w42],[0,31,14,1,22,39,5,11,29,37,47,45,9,8,15]),([w131,w69,w4,w6,w18,w42],[39,31,14,7,9,11,1,37,5,23,19,22]),([w26,w121,w4,w6,w18,w90],[2,5,1,10,21,31,7,54,42,66,38,8,14,12,107,136]),([w26,w147,w4,w6,w18,w90],[2,5,7,1,10,21,31,54,42,66,38,8,14,12,81,136]),([w26,w4,w173,w6,w18,w42],[2,5,1,31,10,4,33,15,57,42,7]),([w26,w4,w6,w18,w51,w52],[5,21,1,10,31,4,42,2,41,7,8,12]),([w0,w4,w30,w18,w51],[5,7,21,1,4,2,42,18,8,11,31,9,190,136,167]),([w4,w6,w156,w18,w43],[1,2,3,5,21,7,29,10,75,8,11,128,136]),([w4,w6,w30,w45,w61],[2,1,42,10,5,57,7,8,9,18,26,31,128,105,136])]
noncomputable def s16_G5x40 : List StP :=[([w153,w6,w5,w18,w36,w51],[1,3,29,22,79,71,9,8,2,5,75,41,12,104,111]),([w35,w105,w6,w21,w18,w42],[31,14,7,11,1,9,5,84,12,90,107]),([w55,w56,w6,w49,w45,w18],[0,3,29,5,11,1,9,8,12,39,46,26,47,69,64,107,173]),([w55,w174,w6,w45,w18,w42],[31,1,14,22,9,12,29,39,42,5,47,8,11,15,107]),([w4,w6,w30,w18,w43,w73],[2,1,42,10,9,7,18,8,11,5,31,105])]
noncomputable def s16_G5x41 : List StP :=[([w153,w6,w5,w18,w43],[1,3,5,24,8,12,2,9,29,22,71,41,136,128]),([w26,w175,w4,w6,w18,w51],[0,5,1,31,21,22,29,2,9,42,7,8,82,12,105]),([w26,w176,w4,w6,w18,w51],[0,5,7,1,31,2,22,9,29,21,42,47,8,82,12,99]),([w26,w4,w6,w115,w18,w116],[2,5,8,31,9,11,15,14,1,42,69,79,73,25,29,93,99]),([w4,w60,w5,w45,w18,w53],[1,2,11,29,10,3,5,40,43,38,8,87,68,96,119]),([w4,w6,w58,w45,w18,w42],[9,1,42,10,12,5,11,30,34,31,47,57,7,21,99,107,108]),([w4,w6,w102,w45,w18,w42],[9,1,42,10,12,5,11,30,34,31,47,57,7,21,99,107,108])]
noncomputable def s16_G5x42 : List StP :=[([w55,w6,w49,w45,w40,w42],[0,3,14,11,5,15,45,22,1,26,47,9,75,12,49,29,107,109]),([w55,w6,w49,w18,w83,w42],[3,5,8,11,14,15,57,1,109]),([w55,w6,w49,w18,w40,w42],[3,8,11,14,9,12,31,1,5,75,15,22,109]),([w26,w177,w4,w6,w118,w42],[2,8,11,9,31,14,45,12,1,5,18,19,22]),([w26,w92,w4,w6,w18,w155],[5,8,1,31,10,14,2,11,42,26,40,79,41,12,68,107]),([w26,w4,w140,w18,w51],[2,7,9,8,5,1,10,31,19,4,11,12,85,55,18,108,105]),([w151,w4,w6,w45,w61],[1,2,3,4,10,9,7,8,5,24,26,105,128])]
noncomputable def s16_G5x43 : List StP :=[([w26,w4,w6,w45,w61],[0,2,9,7,8,5,1,31,10,57,4,19,42,26,105,146,136]),([w178,w6,w18,w42],[1,42,65,5,7,15,8,9,57,11,12,99,107,109])]
noncomputable def s16_G5x44 : List StP :=[([w80,w179,w4,w6,w18,w42],[1,2,31,14,10,33,5,25,26,40,7,15,136]),([w26,w4,w6,w18,w43,w73],[0,2,9,7,1,31,22,57,8,42,5,53,11,105]),([w2,w4,w6,w5,w45,w61],[0,3,4,5,7,8,19,1,2,26,9,36,10,127]),([w180,w4,w6,w5,w45,w61],[1,3,29,22,2,7,8,5,17,79,9,60,4,10]),([w63,w4,w6,w18,w43],[0,1,2,3,4,5,7,10,21,8,9,19,11,136]),([w4,w6,w181,w5,w18,w43],[2,3,5,6,7,8,9,31,18,16,22]),([w4,w6,w30,w18,w51,w52],[5,21,1,42,10,7,12,2,31,41,8,27,190]),([w6,w182,w18,w42],[1,42,5,8,11,9,64,15,57,18,12,99,109,186])]
noncomputable def s16_D5 : BTree StP :=(BN (BN (BN (BN (BN (BL s16_G5x0) (BL s16_G5x1)) (BN (BN (BL s16_G5x2) (BL s16_G5x3)) (BL s16_G5x4))) (BN (BL s16_G5x5) (BN (BL s16_G5x6) (BL s16_G5x7)))) (BN (BN (BN (BL s16_G5x8) (BL s16_G5x9)) (BN (BL s16_G5x10) (BL s16_G5x11))) (BN (BN (BN (BL s16_G5x12) (BL s16_G5x13)) (BL s16_G5x14)) (BN (BL s16_G5x15) (BL s16_G5x16))))) (BN (BN (BN (BN (BN (BL s16_G5x17) (BL s16_G5x18)) (BN (BL s16_G5x19) (BL s16_G5x20))) (BN (BN (BL s16_G5x21) (BL s16_G5x22)) (BN (BL s16_G5x23) (BL s16_G5x24)))) (BN (BN (BN (BL s16_G5x25) (BL s16_G5x26)) (BL s16_G5x27)) (BN (BN (BL s16_G5x28) (BL s16_G5x29)) (BL s16_G5x30)))) (BN (BN (BN (BL s16_G5x31) (BN (BL s16_G5x32) (BL s16_G5x33))) (BN (BN (BL s16_G5x34) (BL s16_G5x35)) (BN (BL s16_G5x36) (BL s16_G5x37)))) (BN (BN (BN (BL s16_G5x38) (BL s16_G5x39)) (BN (BL s16_G5x40) (BL s16_G5x41))) (BN (BN (BL s16_G5x42) (BL s16_G5x43)) (BL s16_G5x44))))))
set_option maxHeartbeats 0 in theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x1 : K true s16_T s16_t 4 s16_D4 s16_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x2 : K true s16_T s16_t 4 s16_D4 s16_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x3 : K true s16_T s16_t 4 s16_D4 s16_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x4 : K true s16_T s16_t 4 s16_D4 s16_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x5 : K true s16_T s16_t 4 s16_D4 s16_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x6 : K true s16_T s16_t 4 s16_D4 s16_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x7 : K true s16_T s16_t 4 s16_D4 s16_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x8 : K true s16_T s16_t 4 s16_D4 s16_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x9 : K true s16_T s16_t 4 s16_D4 s16_G5x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x10 : K true s16_T s16_t 4 s16_D4 s16_G5x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x11 : K true s16_T s16_t 4 s16_D4 s16_G5x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x12 : K true s16_T s16_t 4 s16_D4 s16_G5x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x13 : K true s16_T s16_t 4 s16_D4 s16_G5x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x14 : K true s16_T s16_t 4 s16_D4 s16_G5x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x15 : K true s16_T s16_t 4 s16_D4 s16_G5x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x16 : K true s16_T s16_t 4 s16_D4 s16_G5x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x17 : K true s16_T s16_t 4 s16_D4 s16_G5x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x18 : K true s16_T s16_t 4 s16_D4 s16_G5x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x19 : K true s16_T s16_t 4 s16_D4 s16_G5x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x20 : K true s16_T s16_t 4 s16_D4 s16_G5x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x21 : K true s16_T s16_t 4 s16_D4 s16_G5x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x22 : K true s16_T s16_t 4 s16_D4 s16_G5x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x23 : K true s16_T s16_t 4 s16_D4 s16_G5x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x24 : K true s16_T s16_t 4 s16_D4 s16_G5x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x25 : K true s16_T s16_t 4 s16_D4 s16_G5x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x26 : K true s16_T s16_t 4 s16_D4 s16_G5x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x27 : K true s16_T s16_t 4 s16_D4 s16_G5x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x28 : K true s16_T s16_t 4 s16_D4 s16_G5x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x29 : K true s16_T s16_t 4 s16_D4 s16_G5x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x30 : K true s16_T s16_t 4 s16_D4 s16_G5x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x31 : K true s16_T s16_t 4 s16_D4 s16_G5x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x32 : K true s16_T s16_t 4 s16_D4 s16_G5x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x33 : K true s16_T s16_t 4 s16_D4 s16_G5x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x34 : K true s16_T s16_t 4 s16_D4 s16_G5x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x35 : K true s16_T s16_t 4 s16_D4 s16_G5x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x36 : K true s16_T s16_t 4 s16_D4 s16_G5x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x37 : K true s16_T s16_t 4 s16_D4 s16_G5x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x38 : K true s16_T s16_t 4 s16_D4 s16_G5x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x39 : K true s16_T s16_t 4 s16_D4 s16_G5x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x40 : K true s16_T s16_t 4 s16_D4 s16_G5x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x41 : K true s16_T s16_t 4 s16_D4 s16_G5x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x42 : K true s16_T s16_t 4 s16_D4 s16_G5x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x43 : K true s16_T s16_t 4 s16_D4 s16_G5x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C5x44 : K true s16_T s16_t 4 s16_D4 s16_G5x44 = true := by decide +kernel
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x0) (LL s16_B s16_W s16_I4 s16_C5x1)) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x2) (LL s16_B s16_W s16_I4 s16_C5x3)) (LL s16_B s16_W s16_I4 s16_C5x4))) (LN (LL s16_B s16_W s16_I4 s16_C5x5) (LN (LL s16_B s16_W s16_I4 s16_C5x6) (LL s16_B s16_W s16_I4 s16_C5x7)))) (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x8) (LL s16_B s16_W s16_I4 s16_C5x9)) (LN (LL s16_B s16_W s16_I4 s16_C5x10) (LL s16_B s16_W s16_I4 s16_C5x11))) (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x12) (LL s16_B s16_W s16_I4 s16_C5x13)) (LL s16_B s16_W s16_I4 s16_C5x14)) (LN (LL s16_B s16_W s16_I4 s16_C5x15) (LL s16_B s16_W s16_I4 s16_C5x16))))) (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x17) (LL s16_B s16_W s16_I4 s16_C5x18)) (LN (LL s16_B s16_W s16_I4 s16_C5x19) (LL s16_B s16_W s16_I4 s16_C5x20))) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x21) (LL s16_B s16_W s16_I4 s16_C5x22)) (LN (LL s16_B s16_W s16_I4 s16_C5x23) (LL s16_B s16_W s16_I4 s16_C5x24)))) (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x25) (LL s16_B s16_W s16_I4 s16_C5x26)) (LL s16_B s16_W s16_I4 s16_C5x27)) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x28) (LL s16_B s16_W s16_I4 s16_C5x29)) (LL s16_B s16_W s16_I4 s16_C5x30)))) (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x31) (LN (LL s16_B s16_W s16_I4 s16_C5x32) (LL s16_B s16_W s16_I4 s16_C5x33))) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x34) (LL s16_B s16_W s16_I4 s16_C5x35)) (LN (LL s16_B s16_W s16_I4 s16_C5x36) (LL s16_B s16_W s16_I4 s16_C5x37)))) (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x38) (LL s16_B s16_W s16_I4 s16_C5x39)) (LN (LL s16_B s16_W s16_I4 s16_C5x40) (LL s16_B s16_W s16_I4 s16_C5x41))) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x42) (LL s16_B s16_W s16_I4 s16_C5x43)) (LL s16_B s16_W s16_I4 s16_C5x44))))))
noncomputable def s16_G6x0 : List StP :=[([w80,w26,w4,w6,w18,w118,w42],[0,2,12,31,14,7,22,19,1,26,5,69,45,9,18,11,15,110,129]),([w80,w4,w6,w5,w18,w116],[0,1,2,3,7,4,11,5,10,9,8,24,14,25,13,37,26,79,111,128]),([w17,w176,w4,w6,w30,w18,w42],[0,1,2,7,22,42,57,27,9,48,20,37,5,18,8,11,14,12,10,107,179,109]),([w14,w183,w5,w18,w42],[1,5,6,7,8,2,9,35,29,22,11,30,99,104,108]),([w4,w6,w5,w18,w184,w42],[0,1,2,31,7,9,48,10,57,8,6,11,33,4,5,99,104,127,107,109])]
noncomputable def s16_G6x1 : List StP :=[([w35,w14,w6,w19,w5,w18,w42],[7,3,9,1,8,2,5,18,16,11,40,31,50,14,15,22,108,117,133]),([w99,w6,w5,w18,w42],[1,2,3,5,6,7,8,9,14,22,31,11,12,99,109]),([w185,w6,w5,w18,w42],[1,2,3,5,6,7,8,9,14,22,31,11,12,99,109]),([w59,w4,w6,w5,w34,w42],[0,1,2,7,9,10,31,57,15,85,13,6,18,12,27,49,4,3,5,138,109,99]),([w4,w6,w5,w18,w77,w42],[1,2,3,4,5,10,11,9,24,33,13,47,7,12,21,128,105,99,107]),([w4,w6,w5,w18,w186,w42],[1,2,3,4,5,10,11,15,9,57,12,13,7,33,128,119,99,108,110]),([w6,w5,w45,w18,w90,w57],[0,1,3,29,22,5,24,2,9,11,13,37,79,41,71,128,119])]
noncomputable def s16_G6x2 : List StP :=[([w187,w4,w6,w5,w18,w42],[1,2,31,7,48,12,5,13,10,19,8,25,9,54,4,57,108,104]),([w26,w4,w60,w6,w5,w45,w18],[0,2,5,8,12,19,11,31,13,1,3,26,32,55,73,14,68,108,128,135]),([w71,w6,w5,w45,w18,w57,w42],[0,1,22,3,5,11,19,31,9,2,30,34,47,41,14,12,71,111,104,128]),([w92,w4,w6,w5,w45,w18,w50],[0,1,10,2,11,5,57,9,29,3,37,79,41,7,8,21,68,4,128,119,136]),([w92,w4,w6,w5,w45,w18,w34],[1,10,2,11,31,9,8,57,4,3,37,5,43,41,18,21,127,104,105,119])]
noncomputable def s16_G6x3 : List StP :=[([w188,w4,w6,w19,w5,w18,w42],[7,2,3,1,8,16,18,11,5,31,45,57,9,19,14,12,22,161,107]),([w189,w6,w5,w18,w42],[1,2,3,5,8,11,9,24,14,10,31,12,15,99,109]),([w190,w6,w5,w18,w42],[1,2,30,74,5,7,10,9,27,6,19,11,12,99,105,108]),([w100,w4,w6,w19,w5,w18,w42],[3,7,8,4,5,1,54,12,18,2,45,19,28,22,99,141,107,109]),([w4,w46,w6,w19,w5,w18,w42],[0,2,7,8,9,5,1,14,16,3,53,45,57,19,11,35,22,107,117,99])]
noncomputable def s16_G6x4 : List StP :=[([w191,w4,w6,w5,w45,w18],[1,3,4,2,10,9,7,8,5,24,11,14,13,37,26,79,128,111,136,107]),([w192,w94,w4,w5,w18,w42],[1,9,7,28,31,10,20,54,3,8,11,4,18,48,57,14,99,108]),([w192,w67,w6,w5,w18,w42],[1,2,7,12,40,13,65,22,9,8,19,54,3,20,57,99,108,111,141,109]),([w80,w4,w6,w54,w18,w42],[0,1,3,9,14,12,10,5,7,8,57,25,31,16,26,11,21,110,127,174,104]),([w134,w92,w4,w6,w5,w18],[0,1,3,4,2,9,7,13,26,8,6,37,5,63,107,135,119,143]),([w17,w4,w6,w5,w78,w42],[1,2,7,8,10,50,57,14,6,35,11,33,3,5,43,99,131,105,107]),([w17,w109,w67,w6,w5,w18],[0,1,22,7,3,57,14,8,2,9,6,11,20,37,40,65,111,143,153,119]),([w38,w4,w6,w5,w18,w42],[0,1,2,7,8,12,10,9,11,3,20,5,43,31,57,99,109,105]),([w4,w6,w5,w45,w18,w53,w42],[0,1,2,14,10,29,11,5,37,40,47,9,35,119,128]),([w4,w6,w5,w45,w18,w78,w42],[1,2,31,10,35,9,11,29,37,5,7,119,127,99])]
noncomputable def s16_G6x5 : List StP :=[([w35,w17,w4,w5,w34,w42],[1,7,10,3,14,50,8,57,43,6,4,18,51,11,2,5,53,99,131,111]),([w35,w66,w6,w5,w18,w42],[0,1,3,7,13,14,17,9,22,51,31,8,16,52,2,5,40,99,111,109]),([w69,w4,w6,w5,w18,w42],[2,5,31,35,7,9,8,15,1,19,11,33,129,107,104,128]),([w193,w92,w4,w6,w5,w18],[1,10,3,2,7,5,6,14,8,9,13,31,37,26,73,68,128,136,105,107]),([w194,w4,w6,w5,w18,w42],[1,2,31,35,57,7,10,8,6,11,33,5,9,99,108,105,153]),([w14,w6,w5,w18,w40,w42],[0,7,22,2,15,3,9,8,12,29,11,16,33,5,64,108,133,142,107]),([w195,w4,w6,w5,w18,w118,w42],[31,7,22,19,8,14,15,10,11,4,1,2,5,45,18,12,107,99]),([w4,w6,w5,w45,w18,w41,w42],[0,1,2,3,4,10,5,11,57,37,47,9,7,21,104,128]),([w4,w6,w5,w45,w18,w73,w42],[1,2,3,4,10,9,11,37,5,57,7,21,104,128,157]),([w4,w6,w5,w45,w40,w42],[0,3,9,22,14,5,11,15,24,12,51,13,29,10,26,47,21,110,109,119,108,127]),([w4,w6,w5,w18,w83,w42],[0,3,5,9,8,11,22,14,24,15,12,10,31,1,2,109,110,99,108,119])]
noncomputable def s16_G6x6 : List StP :=[([w153,w4,w6,w5,w18,w51,w42],[1,3,5,6,4,10,12,57,2,8,128,105,108,107]),([w35,w75,w6,w5,w34,w42],[1,7,2,21,43,22,8,17,50,52,4,18,51,11,5,14,12,99,127,111,162]),([w192,w38,w4,w5,w18,w42],[0,1,2,7,13,12,10,20,31,55,4,9,18,8,56,3,5,43,99,109,105]),([w80,w13,w4,w6,w5,w45,w18],[1,3,9,10,11,29,5,7,19,27,2,30,46,34,26,47,8,14,12,99,111,128]),([w80,w0,w4,w6,w5,w45,w18],[0,1,2,14,4,10,11,5,7,3,30,46,37,26,40,47,9,8,35,109,127,99,111]),([w80,w14,w4,w6,w5,w45,w18],[0,1,2,3,5,7,8,24,11,46,37,34,26,31,47,38,9,14,67,104,109]),([w80,w4,w6,w3,w5,w45,w18],[1,9,14,10,4,11,5,57,7,8,2,3,46,26,47,38,12,35,136]),([w13,w6,w5,w45,w18,w57,w42],[0,1,10,3,29,5,11,19,2,47,9,41,14,12,71,104,111,128]),([w26,w27,w4,w6,w115,w18,w42],[31,2,5,12,4,1,8,49,27,42,40,69,57,9,7,14,25,15,110,129]),([w196,w4,w6,w5,w18,w42],[1,3,9,7,19,8,14,10,54,16,11,2,5,40,53,57,99,111,109]),([w138,w4,w6,w5,w18,w42],[1,2,31,7,19,8,12,22,4,54,18,11,10,5,17,55,57,99,109,111]),([w14,w6,w5,w45,w18,w57,w42],[0,1,3,29,22,5,11,57,2,37,47,9,7,14,21,128,104,111]),([w14,w6,w5,w45,w18,w36,w42],[0,1,3,29,22,9,11,40,2,37,5,79,57,75,7,14,12,21,104,111]),([w14,w6,w5,w18,w73,w36,w42],[0,1,7,3,29,22,9,57,2,37,40,75,8,11,71,65,104,109]),([w92,w4,w6,w5,w18,w170],[0,1,3,4,5,8,10,21,2,13,9,19,37,41,128,110,127]),([w4,w128,w6,w5,w18,w42],[0,1,2,3,4,57,7,10,8,6,11,33,5,9,99,108,105,157]),([w4,w6,w5,w45,w18,w84,w42],[0,1,3,4,10,9,5,11,19,2,47,27,12,54,104,128]),([w4,w6,w5,w45,w18,w197,w42],[1,3,4,10,9,12,11,5,79,7,19,54,104,128,141]),([w4,w6,w5,w45,w18,w90],[0,1,2,3,4,10,5,11,9,24,13,37,79,7,21,128,119,136]),([w4,w6,w5,w45,w18,w108],[0,1,2,3,4,10,9,7,8,79,11,86,13,5,21,104,144,105,127]),([w4,w6,w5,w18,w186,w40,w42],[3,9,22,4,12,15,11,14,1,5,75,7,89,110,109,127,107]),([w4,w6,w5,w77,w78,w42],[0,1,2,43,10,35,5,11,50,24,85,33,13,47,7,21,105,119,107,117,127,99]),([w4,w6,w5,w91,w34,w42],[0,1,2,57,7,9,10,31,15,8,6,4,18,11,49,3,43,47,138,99,111,127])]
noncomputable def s16_G6x7 : List StP :=[([w191,w55,w6,w5,w45,w18],[0,1,3,14,5,24,2,9,8,11,29,22,13,37,26,79,41,128,136,111]),([w198,w4,w6,w5,w18,w42],[3,4,9,7,22,28,13,5,19,8,49,10,1,57,142,127,104,107,108,128]),([w80,w4,w6,w199,w18,w42],[1,2,3,14,12,5,7,24,8,25,10,31,9,26,11,21,128,174,110]),([w134,w14,w4,w6,w5,w18,w42],[0,1,7,15,2,3,29,13,6,37,5,38,9,14,63,22,104,135,107,108]),([w38,w4,w5,w18,w42],[0,1,10,2,3,4,20,7,80,8,12,43,9,11,109,111,99]),([w200,w4,w6,w5,w18,w42],[3,4,5,9,7,10,28,8,15,19,11,1,99,108,104,128,163]),([w66,w6,w5,w18,w42],[0,1,2,3,29,40,7,52,8,9,22,50,11,12,109,111,99]),([w138,w4,w6,w5,w34,w42],[1,2,12,7,8,43,57,22,19,4,54,6,18,10,5,55,99,162]),([w64,w14,w6,w5,w18,w42],[0,1,40,6,7,8,2,3,29,12,22,28,11,33,30,9,99,107,104]),([w14,w6,w5,w18,w36,w34,w42],[0,1,7,22,2,31,57,9,8,3,37,40,75,18,11,12,71,65,99,104,108,153]),([w99,w67,w6,w5,w18,w42],[0,1,3,57,7,14,22,8,6,11,2,20,5,40,99,111,108,109,153]),([w92,w4,w6,w5,w18,w50],[0,1,5,6,10,68,8,2,9,7,4,13,3,37,27,143,136]),([w4,w168,w6,w5,w34,w42],[0,1,2,7,12,10,57,4,8,6,11,3,5,43,50,162,99,105,109]),([w4,w6,w5,w18,w57,w50,w42],[0,1,5,6,7,10,29,4,2,3,41,27,44,104,107,105,108,109,111,170]),([w4,w6,w5,w18,w36,w50,w42],[0,1,7,10,29,57,9,19,2,3,5,40,8,44,11,65,105,108,170,99,109,111]),([w88,w6,w5,w45,w18,w57,w42],[0,1,3,22,5,11,57,2,37,34,31,47,38,9,41,14,71,128,156,99,111]),([w6,w5,w18,w57,w50,w42],[0,1,2,5,77,41,12,22,29,13,9,3,73,44,111,109,107,104]),([w6,w5,w18,w57,w34,w42],[0,1,2,41,9,22,31,57,73,77,29,18,12,11,3,5,43,111,109,157,156])]
noncomputable def s16_G6x8 : List StP :=[([w80,w4,w6,w5,w18,w51],[0,1,2,3,7,12,5,4,24,8,10,25,9,26,47,11,70,128,111]),([w13,w26,w4,w6,w45,w18,w42],[0,1,10,5,11,31,9,19,29,42,2,47,57,7,64,14,12,21,99,147,107]),([w26,w4,w140,w18,w34,w42],[0,2,7,9,1,10,8,43,14,31,4,11,53,12,85,5,57,18,108,99,105]),([w26,w4,w6,w201,w18,w42],[2,5,31,8,11,9,4,1,57,15,14,12,25,42,7,21,22,129,110,99,107]),([w26,w4,w6,w18,w73,w42],[0,2,7,9,1,31,10,57,8,4,11,21,33,42,5,53,14,99,105,129,107,161]),([w4,w6,w5,w47,w18,w42],[1,2,3,5,6,12,31,25,9,7,14,70,22,128,110,99,145,109]),([w4,w6,w5,w202,w18,w42],[1,2,3,5,6,8,12,18,59,31,25,9,7,22,108,111,99,145,164])]
noncomputable def s16_G6x9 : List StP :=[([w55,w26,w6,w18,w42],[0,2,5,8,11,9,1,31,14,19,22,57,12,15,42,99,147,173,109]),([w80,w4,w6,w23,w5,w18,w42],[1,9,35,28,5,7,8,24,25,2,3,26,76,11,21,10,128,99,108,110]),([w107,w4,w6,w19,w5,w18,w42],[0,3,8,12,1,5,57,27,18,29,2,45,19,64,14,21,25,28,22,145,99,109,119]),([w26,w177,w4,w6,w18,w42],[0,2,8,11,9,1,31,14,22,21,12,54,10,42,5,109,172,99,107,129]),([w26,w27,w6,w18,w36,w42],[0,7,1,31,10,8,2,40,12,9,71,4,84,11,14,42,5,57,107,99,147]),([w26,w4,w203,w6,w18],[2,5,7,9,8,21,1,10,31,14,19,11,33,42,99,107,105]),([w26,w4,w6,w18,w78,w42],[2,7,9,1,31,14,10,11,8,33,5,18,99,107,105]),([w122,w4,w6,w5,w18,w42],[0,1,3,57,9,8,28,10,31,6,48,19,27,7,64,99,119,145,109]),([w123,w4,w6,w19,w5,w18,w42],[0,2,8,9,14,1,5,57,16,3,45,72,41,7,19,21,25,35,22,143,99,109]),([w135,w4,w6,w19,w5,w18,w42],[0,2,3,8,1,5,21,16,18,29,45,9,41,7,19,14,12,25,22,143,99,109]),([w4,w6,w30,w18,w90],[0,2,5,21,7,1,42,10,8,9,35,18,11,31,117,136,144,187,107,128,166])]
noncomputable def s16_G6x10 : List StP :=[([w35,w26,w4,w6,w21,w18,w42],[0,7,31,14,1,11,9,8,15,42,2,5,23,19,52,22,107,99,129]),([w35,w26,w4,w6,w45,w18,w42],[0,1,31,14,10,9,11,5,29,42,2,47,17,57,7,15,136,107,110,172]),([w55,w26,w4,w6,w45,w18,w42],[0,1,31,14,10,5,11,57,29,42,2,47,8,15,136,107,109,110]),([w204,w26,w4,w6,w21,w18,w42],[7,31,14,1,19,8,15,9,27,42,2,5,23,22,129,107]),([w26,w69,w4,w6,w18,w42],[0,2,5,7,9,8,31,14,15,19,11,33,1,35,129,107,105]),([w26,w17,w176,w4,w6,w18,w42],[0,1,2,7,22,57,14,9,27,42,37,5,31,55,8,11,12,107,171,99,108,109]),([w26,w17,w14,w4,w18,w42],[0,7,8,57,1,10,2,31,14,11,21,33,29,5,55,9,35,4,99,108,105,107]),([w26,w205,w4,w6,w18,w42],[2,8,11,9,1,31,14,10,21,12,42,5,109,99,105,129,107]),([w26,w14,w6,w18,w36,w42],[0,7,40,8,2,21,1,22,31,9,33,19,11,29,42,5,14,12,99,107,147,108,117]),([w26,w4,w168,w6,w18,w42],[2,7,1,14,10,8,11,4,12,42,5,9,71,99,147,107]),([w26,w4,w6,w5,w18,w108,w42],[2,7,9,8,21,31,6,1,3,5,32,79,11,14,107,129,108,111,127,165]),([w26,w4,w6,w18,w197,w42],[0,9,7,1,31,10,19,12,8,11,4,54,42,5,55,14,108,99,105]),([w4,w6,w5,w18,w51,w52,w42],[1,3,4,10,5,21,12,2,7,128,105,99])]
noncomputable def s16_G6x11 : List StP :=[([w80,w4,w6,w206,w5,w18,w42],[1,2,12,5,7,24,8,14,25,3,26,11,21,35,128,105,110]),([w80,w4,w6,w207,w5,w18,w42],[1,2,12,5,7,24,8,48,3,26,11,21,25,128,148,110]),([w26,w106,w4,w6,w18,w42],[2,7,8,57,1,31,14,10,12,11,21,42,5,50,9,109,99,105,129,107]),([w26,w4,w6,w22,w18,w42],[2,7,9,1,31,14,22,19,27,54,8,11,12,10,42,5,99,147,108]),([w26,w4,w6,w18,w155,w118,w42],[2,31,19,12,11,14,15,22,33,29,1,5,45,7,18,129,110]),([w151,w205,w4,w6,w18,w42],[1,2,3,8,11,9,10,31,21,14,12,5,99,128,110]),([w205,w4,w60,w6,w208,w5,w18],[2,1,8,3,9,31,11,21,28,6,5,69,7,44,14,87,128,146,108]),([w2,w14,w6,w5,w45,w18,w42],[0,3,29,9,67,2,5,11,24,1,37,47,7,16,64,12,21,13,107,129,109]),([w2,w14,w6,w5,w18,w73,w42],[0,7,3,29,67,2,57,8,9,6,1,5,16,12,71,65,177,142,161]),([w75,w4,w6,w5,w18,w51,w42],[1,31,57,4,22,2,21,33,5,43,17,9,7,18,10,105,128,99,107]),([w4,w209,w6,w18,w42],[1,2,5,21,31,35,7,10,8,11,33,117,105,99]),([w4,w60,w6,w5,w18,w90],[0,1,2,5,6,8,3,9,10,31,27,34,7,44,128,119,107,111,117,127,136])]
noncomputable def s16_G6x12 : List StP :=[([w165,w26,w4,w6,w18,w42],[0,2,12,5,31,14,7,1,10,8,57,15,9,42,11,21,25,129,110,99,107]),([w80,w26,w4,w6,w45,w18],[0,2,1,31,14,10,9,7,8,11,5,57,12,25,19,29,42,26,47,147,105,109,136]),([w26,w176,w4,w6,w18,w34,w42],[0,1,2,7,9,22,31,57,29,37,5,43,18,8,11,14,12,171,107]),([w4,w6,w21,w18,w118,w42],[2,31,14,7,11,9,1,19,12,22,8,15,25,10,45,23,108,107,147]),([w4,w6,w130,w18,w61,w42],[0,1,2,3,8,9,10,31,21,78,12,5,87,105,99,164,142,146])]
noncomputable def s16_G6x13 : List StP :=[([w26,w4,w96,w6,w18],[0,2,5,7,9,8,21,1,10,31,14,19,11,33,42,107,129,143,172,117]),([w26,w4,w6,w18,w90],[0,2,5,7,9,8,21,1,10,31,14,19,11,42,107,136,172,117,151]),([w26,w6,w45,w18,w57,w42],[0,1,31,22,2,14,5,11,9,57,29,12,19,42,47,41,71,147,109,99,107,156]),([w14,w6,w30,w18,w36,w42],[7,40,21,2,1,42,22,8,18,9,33,11,48,5,31,12,35,117,99,148,107]),([w4,w203,w6,w30,w18],[2,5,21,7,1,42,10,8,9,35,18,11,33,31,117,105]),([w4,w6,w5,w18,w210,w42],[1,2,3,4,5,6,10,28,11,9,7,128,105,99,107]),([w4,w6,w30,w18,w197,w42],[9,7,1,42,10,19,12,18,11,8,54,48,30,5,31,108,99,105,128]),([w6,w30,w18,w57,w42],[2,5,71,41,1,42,22,12,35,9,18,73,11,31,117,109,156,107])]
noncomputable def s16_G6x14 : List StP :=[([w35,w4,w6,w5,w51,w34,w42],[1,43,50,57,10,6,4,5,2,3,47,17,53,7,18,15,139,99,105,157]),([w13,w4,w6,w30,w45,w18,w42],[0,1,10,42,9,5,11,19,2,30,34,31,47,57,7,12,21,35,99,128,105,108,117]),([w26,w211,w4,w6,w5,w18,w42],[2,5,12,15,31,7,27,14,1,3,40,32,8,107,129,109]),([w26,w59,w4,w6,w18,w42],[0,2,7,9,1,31,14,10,15,11,27,12,49,42,5,171,107,109,99,108]),([w27,w4,w6,w5,w51,w34,w42],[1,10,43,4,2,12,57,21,3,5,47,50,7,83,19,15,111]),([w172,w4,w6,w5,w18,w34,w42],[0,1,2,7,9,10,31,57,29,37,43,18,8,11,48,15,138,183]),([w4,w6,w3,w30,w45,w18,w42],[1,10,5,11,57,9,35,42,2,47,7,76,14,12,21,136,107,108]),([w4,w6,w212,w45,w18,w42],[1,2,31,10,14,5,11,9,57,29,12,19,42,47,7,21,109,105,107,99,110,136]),([w4,w6,w119,w45,w18,w42],[1,2,31,10,14,5,11,9,57,29,18,12,19,47,7,21,147,105,107,99,110,136]),([w4,w6,w5,w18,w43,w73,w42],[1,2,3,4,10,57,21,9,33,5,7,104,128,157]),([w4,w6,w30,w18,w73,w42],[0,2,7,1,42,10,57,9,18,8,11,21,33,48,5,31,99,105,161])]
noncomputable def s16_G6x15 : List StP :=[([w35,w4,w6,w5,w18,w51,w42],[1,3,4,10,5,9,2,47,17,57,7,15,136,105,108,119,128,139]),([w26,w4,w213,w6,w18,w42],[2,7,1,31,10,5,4,8,11,12,14,49,42,40,57,9,109,107,105,162,147]),([w0,w4,w30,w18,w34,w42],[0,7,1,4,2,57,35,18,8,11,21,33,42,30,5,31,9,181,105,99,108,109,167]),([w132,w4,w6,w5,w18,w51,w42],[1,3,4,10,5,21,2,33,9,7,136,157,105,128]),([w92,w4,w6,w5,w18,w118,w42],[31,22,14,19,2,8,10,15,1,5,45,41,7,18,12,99,119,107,109,128,127]),([w4,w168,w6,w30,w42],[2,5,21,7,1,42,10,8,12,35,11,14,109,99]),([w4,w6,w150,w30,w18,w42],[2,5,21,1,42,27,12,22,48,10,9,18,31,7,128,179,99]),([w4,w6,w30,w18,w78,w42],[2,7,1,18,35,10,9,11,8,33,5,31,117,105]),([w4,w30,w18,w50,w42],[0,1,4,42,2,5,21,7,12,35,9,18,11,108,109,167])]
noncomputable def s16_G6x16 : List StP :=[([w35,w26,w4,w6,w115,w18,w42],[0,31,14,1,8,5,9,49,42,2,69,17,57,7,73,25,15,173,129]),([w35,w4,w6,w5,w25,w18,w42],[0,1,7,18,5,9,13,8,2,3,17,57,75,15,22,137,107,99,104,117]),([w107,w4,w6,w208,w5,w18],[0,3,5,24,8,1,7,12,27,31,28,48,15,11,2,69,64,145,134,149]),([w17,w196,w4,w6,w5,w42],[1,50,7,8,10,3,14,57,19,6,54,51,2,5,53,99,111]),([w17,w14,w6,w5,w18,w36,w42],[0,1,7,8,22,3,57,2,9,37,40,31,75,11,14,12,71,99,108,157]),([w123,w4,w6,w208,w5,w18],[0,2,5,9,8,24,1,72,7,35,27,15,11,33,3,69,59,129,143,109]),([w138,w4,w6,w5,w18,w34,w42],[0,1,2,7,12,22,31,11,4,43,57,18,19,71,111,99]),([w135,w4,w6,w208,w5,w18],[0,5,6,1,8,2,3,9,7,31,27,48,11,33,69,72,78,12,129,145,109]),([w92,w4,w6,w5,w18,w51,w34],[0,1,10,2,31,57,8,9,21,4,3,37,5,43,41,7,18,108,104,128])]
noncomputable def s16_G6x17 : List StP :=[([w26,w17,w4,w60,w18,w42],[0,2,1,10,55,8,12,31,21,14,9,27,5,7,48,68,29,108,99,147]),([w26,w4,w6,w150,w18,w42],[0,2,5,12,21,1,31,22,27,29,9,19,10,42,7,99,108,171,109]),([w17,w4,w6,w5,w91,w42],[0,1,2,7,8,57,10,3,9,14,15,6,48,11,49,5,31,111,180,157,99]),([w71,w4,w6,w5,w45,w18,w42],[0,1,9,10,3,5,11,19,31,2,30,34,47,7,14,12,21,111,104,107,108,128]),([w94,w4,w6,w5,w45,w18,w42],[0,1,9,10,3,57,11,19,12,2,30,34,31,79,7,21,99,108,119,128]),([w38,w4,w5,w18,w34,w42],[0,1,10,2,7,12,43,31,13,80,4,9,18,8,3,20,57,108,111,99]),([w2,w4,w6,w5,w18,w61,w42],[0,3,4,7,21,8,9,10,1,2,5,36,11,12,63,107,142,127,99,111]),([w180,w4,w6,w5,w18,w61,w42],[0,1,3,7,29,22,2,21,8,57,9,11,4,10,99,170]),([w75,w4,w140,w5,w18,w34,w42],[0,1,7,2,22,31,43,8,80,4,14,3,30,57,9,18,19,10]),([w106,w14,w6,w5,w18,w36,w42],[0,1,7,3,29,22,8,57,2,37,40,9,11,14,12,99,109]),([w4,w6,w214,w5,w18,w42],[1,2,3,5,6,12,8,25,48,31,10,9,27,7,108,119,128,99,104]),([w4,w6,w215,w5,w18,w42],[1,2,3,5,6,12,27,48,10,31,9,7,25,128,119,109,108,127]),([w4,w6,w16,w5,w45,w18,w42],[0,9,10,3,5,11,24,28,1,2,30,34,31,47,7,21,89,128,108,99,110,117])]
noncomputable def s16_G6x18 : List StP :=[([w216,w80,w26,w4,w6,w18,w42],[0,2,1,12,25,5,31,57,7,33,42,26,66,45,11,14,21,105,108]),([w35,w17,w67,w6,w5,w42],[1,7,3,14,22,57,8,50,6,51,11,2,5,40,65,111,99,109,153]),([w192,w4,w6,w5,w18,w90],[0,1,2,7,5,31,13,9,10,8,19,4,18,54,3,20,57,136,107,117,127,119,128,141]),([w151,w4,w6,w18,w61,w42],[0,1,2,3,4,7,10,9,21,8,12,5,11,105,99,128,108]),([w17,w4,w6,w5,w18,w78,w42],[1,2,7,10,9,8,11,14,3,31,57,35,99,127,107]),([w176,w4,w6,w30,w18,w34,w42],[0,1,2,7,22,9,57,18,42,37,5,31,83,8,27,11,12,10,108,105,128,109,179]),([w106,w4,w6,w5,w18,w73,w42],[0,1,2,3,7,29,10,8,57,38,9,11,12,104,109]),([w14,w4,w6,w5,w142,w18,w42],[0,1,5,6,7,8,2,3,18,31,38,16,22,108,104,107,161]),([w4,w28,w6,w45,w18,w42],[0,1,2,31,10,35,5,11,9,24,29,12,13,47,7,21,105,119,110,99]),([w4,w140,w6,w5,w18,w90],[1,2,7,9,8,5,3,14,10,54,19,11,43,31,57,136,144,107,117,119,128]),([w4,w6,w5,w142,w18,w42],[0,1,2,3,5,6,7,8,16,29,18,11,25,33,22,107,104,161,128,108])]
noncomputable def s16_G6x19 : List StP :=[([w55,w92,w6,w5,w45,w18],[0,1,3,11,4,2,5,10,9,8,24,14,13,37,26,79,41,128,136,111]),([w165,w4,w6,w5,w18,w42],[1,2,3,14,5,12,7,24,8,10,15,31,9,11,21,25,129,110,99,107,128]),([w93,w4,w6,w5,w18,w42],[0,1,2,3,12,5,4,7,24,8,25,48,10,54,9,11,21,128,104,99,107]),([w217,w218,w4,w6,w5,w18,w42],[2,3,29,9,7,13,5,33,22,49,1,23,8,19,107,109]),([w80,w26,w219,w4,w6,w18,w42],[31,14,1,2,5,7,8,57,25,33,42,26,9,19,11,21,67,10,99,107]),([w26,w4,w6,w18,w51,w42],[0,2,5,12,21,1,10,31,4,9,19,42,7,105,108,136,107]),([w26,w4,w6,w18,w61,w42],[0,2,7,9,1,31,10,21,8,4,12,42,5,11,14,85,105,99,129,108,147,164]),([w17,w4,w6,w5,w18,w73,w42],[0,1,2,7,10,9,8,3,57,31,11,14,99,111,157]),([w2,w106,w14,w6,w5,w18,w42],[0,7,8,3,31,57,67,2,12,6,1,5,50,9,64,28,107,142,109]),([w4,w124,w6,w5,w18,w40,w42],[0,9,7,22,12,13,14,15,1,3,5,75,8,35,108,99,109]),([w4,w60,w6,w5,w202,w18,w42],[1,2,5,6,12,3,8,18,31,44,59,25,22,108,164,110]),([w4,w6,w22,w5,w18,w197,w42],[1,3,9,7,28,29,13,22,30,99])]
noncomputable def s16_G6x20 : List StP :=[([w35,w4,w6,w5,w45,w34,w42],[1,43,50,11,10,57,4,5,2,3,17,53,7,18,24,21,15,111,99,105,157]),([w35,w4,w6,w5,w18,w50,w42],[1,7,29,10,5,9,11,2,3,17,57,8,44,15,65,131,136,105,109,107]),([w55,w4,w6,w5,w18,w50,w42],[1,5,11,24,29,10,4,2,3,47,7,8,68,136,119,108,109,105]),([w220,w4,w6,w5,w45,w18,w42],[1,31,9,35,28,22,11,29,5,47,57,7,15,119,128,99,110]),([w221,w4,w6,w5,w45,w18,w42],[1,9,14,29,10,11,5,57,2,47,8,12,15,35,136,109,119,110]),([w0,w6,w5,w18,w197,w42],[1,7,2,40,30,9,28,65,13,22,84,8,33,54,3,5,99,107]),([w222,w6,w5,w18,w36,w42],[1,7,2,40,12,77,9,65,13,22,8,16,3,5,99,111,141,109]),([w14,w6,w5,w18,w197,w42],[1,7,2,40,3,9,28,29,13,22,8,84,33,54,30,5,99,107]),([w100,w6,w5,w18,w36,w42],[0,1,3,4,7,10,9,19,71,8,12,16,11,28,2,5,99,127,104]),([w92,w4,w6,w223,w5,w18,w42],[5,6,22,3,35,2,8,10,1,31,41,7,12,143,99,107,119]),([w4,w6,w115,w18,w118,w42],[0,2,31,14,12,45,1,69,22,15,9,27,10,5,7,90,91,129,110,107]),([w4,w6,w224,w5,w18,w42],[1,2,3,5,6,12,29,22,27,9,10,7,128,119,111,108]),([w4,w6,w225,w5,w18,w42],[1,2,3,57,8,12,29,6,22,27,19,10,17,99,111,145,109]),([w4,w6,w5,w18,w84,w42],[0,1,3,4,5,9,27,10,11,19,28,57,54,2,104,107,109,156]),([w4,w6,w5,w18,w197,w42],[1,3,4,9,7,28,10,13,19,8,54,5,99,104,108]),([w4,w6,w30,w18,w51,w42],[2,5,21,1,42,10,12,9,18,31,7,70,48,128,105,108,99,107,167]),([w4,w6,w30,w18,w61,w42],[0,2,7,1,42,10,9,21,18,8,12,5,31,11,105,99,164,108,146])]
noncomputable def s16_G6x21 : List StP :=[([w35,w0,w6,w5,w45,w18,w42],[0,1,14,9,11,65,22,2,5,3,37,40,47,7,36,12,15,35,111,119,136]),([w35,w4,w6,w115,w5,w18,w42],[1,3,14,5,9,8,49,2,43,69,17,57,75,7,73,25,15,173,128,99]),([w55,w0,w6,w5,w45,w18,w42],[0,1,14,5,11,65,22,2,3,37,40,47,9,8,15,35,109,119,104,128,136]),([w55,w2,w6,w5,w18,w42],[3,5,8,11,14,9,24,67,15,12,31,1,2,173,99,109]),([w55,w48,w6,w5,w45,w18,w42],[0,1,5,11,14,2,22,57,3,30,37,47,9,8,15,35,109,136,104,128,156]),([w55,w6,w3,w5,w45,w18,w42],[1,14,10,5,11,57,74,9,28,2,3,47,8,15,35,136,119]),([w55,w6,w5,w18,w50,w42],[0,1,2,5,11,9,24,29,22,12,13,3,47,8,68,111,109,136,119]),([w55,w6,w5,w18,w34,w42],[0,1,2,8,9,11,22,31,57,18,24,12,29,3,5,43,99,111,109]),([w192,w6,w5,w18,w57,w42],[1,2,41,12,5,31,13,22,19,29,18,9,73,54,3,20,57,156,109,141,107]),([w79,w4,w6,w5,w18,w57,w42],[0,1,5,27,24,11,29,10,4,2,3,8,73,156,107,104,109,136]),([w79,w6,w5,w18,w57,w42],[0,1,2,5,73,9,11,24,29,22,12,54,3,156,109,107]),([w17,w4,w6,w5,w18,w90],[0,1,2,7,8,10,3,57,9,14,6,11,20,5,31,111,136,107,144,119,127]),([w27,w4,w6,w115,w5,w18,w42],[1,3,4,8,2,5,12,49,27,40,69,57,9,7,25,15,99,110,128]),([w4,w60,w6,w208,w5,w18,w61],[2,1,8,3,9,31,7,21,28,6,5,66,69,78,44,11,128,108,135,164]),([w4,w6,w183,w5,w45,w18,w42],[1,9,14,10,5,11,57,2,3,47,7,12,21,35,136,108,104,109,110,153]),([w4,w6,w103,w5,w45,w18,w42],[0,1,9,14,10,5,11,57,2,3,47,38,7,12,21,35,136,108,109,110]),([w4,w6,w158,w5,w18,w42],[0,3,5,6,9,8,10,28,31,27,48,1,108,119,109,127,149]),([w4,w6,w5,w18,w77,w78,w42],[1,2,31,10,35,9,11,29,37,5,7,119,127,99]),([w4,w6,w5,w18,w116,w34,w42],[1,2,10,31,57,11,9,29,3,37,5,43,7,18,12,21,138,128,99])]
noncomputable def s16_G6x22 : List StP :=[([w55,w6,w103,w5,w45,w18,w42],[0,1,5,11,24,14,9,22,28,2,3,47,38,8,15,35,136,109,119]),([w55,w6,w5,w18,w57,w42],[0,1,3,5,11,24,14,22,31,13,2,47,41,8,104,109,119,136,107,156]),([w55,w6,w5,w18,w36,w42],[0,1,3,8,11,14,57,9,22,19,16,31,2,5,40,119,99,109,104]),([w80,w0,w11,w6,w5,w18,w42],[1,64,2,9,12,5,7,27,24,25,33,35,65,3,26,16,11,21,67,109]),([w14,w4,w6,w5,w18,w170,w42],[1,5,21,13,10,3,2,29,37,38,9,7,14,177,128]),([w99,w6,w5,w18,w36,w42],[0,1,3,7,14,57,9,22,8,6,31,16,11,2,5,40,99,111,109,153]),([w132,w6,w5,w18,w36,w42],[1,3,4,7,10,40,6,9,2,8,33,16,11,5,12,99,127,104,108]),([w4,w226,w6,w5,w45,w18],[1,2,3,4,11,10,5,8,9,24,12,13,26,47,73,128,110,107,108]),([w4,w203,w6,w5,w18,w34],[0,1,2,7,9,10,31,57,8,6,4,18,11,33,3,5,43,143,99,105]),([w4,w227,w5,w18,w34,w42],[1,2,7,9,10,31,43,6,8,3,4,18,48,11,33,5,14,99,127,107]),([w4,w6,w228,w5,w45,w18],[1,2,3,4,11,10,5,8,9,24,12,13,26,79,73,128,119,136]),([w4,w6,w19,w5,w18,w73,w42],[0,2,3,7,4,9,8,1,57,18,16,5,24,11,22,92,110,109,129]),([w4,w6,w5,w18,w229,w42],[1,2,3,4,5,10,11,15,9,57,12,13,7,33,99,128,119]),([w4,w6,w5,w18,w41,w42],[0,1,2,3,4,5,6,7,10,13,33,9,8,104,105,107,109]),([w4,w6,w5,w18,w73,w42],[0,1,2,3,4,7,10,9,57,8,6,11,33,5,99,104,161,127]),([w4,w6,w5,w78,w34,w42],[0,1,2,7,50,10,43,57,8,6,4,18,11,33,5,53,14,131,99,105])]
noncomputable def s16_G6x23 : List StP :=[([w35,w168,w6,w5,w42],[1,3,7,13,14,5,2,12,51,22,8,15,65,40,99,109]),([w26,w92,w4,w6,w18,w118,w42],[0,31,14,2,8,19,22,10,15,1,5,45,41,7,18,12,171,172,107]),([w38,w4,w6,w5,w42],[1,2,12,20,5,6,7,8,53,10,56,99,105,108]),([w4,w203,w6,w5,w45,w18],[1,2,3,4,11,10,5,9,24,33,13,47,41,7,21,128,105,99,107]),([w4,w46,w5,w18,w34,w42],[0,1,2,7,9,10,31,53,8,14,80,4,18,11,33,35,3,5,57,99,127,105]),([w4,w6,w5,w45,w78,w42],[0,1,2,43,10,35,5,11,50,24,29,33,13,47,7,21,105,119,107,117,127,99]),([w4,w6,w5,w18,w53,w42],[0,1,2,5,11,14,10,29,24,33,35,13,47,9,7,21,68,105,119,109,107])]
noncomputable def s16_G6x24 : List StP :=[([w35,w26,w149,w6,w18,w42],[0,7,1,31,14,22,2,8,12,17,9,11,52,50,42,5,57,107,99,132]),([w79,w4,w30,w18,w42],[2,5,8,57,11,1,4,42,9,35,18,12,15,31,109,99]),([w107,w6,w5,w18,w36,w42],[0,1,3,8,10,29,9,57,77,12,27,19,16,28,2,5,119,99,109,145]),([w26,w4,w6,w45,w18,w57,w42],[0,1,31,10,14,5,11,57,29,42,2,47,7,21,147,99]),([w26,w4,w6,w45,w18,w36,w42],[0,1,31,10,9,11,14,57,29,42,2,5,40,79,7,21,105,151,99,171]),([w4,w6,w5,w18,w230,w42],[1,2,31,35,7,10,9,57,8,24,33,5,11,105,99,127,107,109]),([w4,w6,w231,w18,w42],[1,2,5,7,18,14,10,12,54,8,11,9,19,99,105,106,108]),([w4,w6,w30,w78,w42],[2,5,21,7,1,83,35,10,8,50,11,33,43,117,105])]
noncomputable def s16_G6x25 : List StP :=[([w35,w26,w105,w6,w18,w42],[0,7,5,31,14,15,2,10,9,8,11,33,1,57,12,35,107,99,147,130]),([w131,w26,w4,w6,w18,w42],[0,2,7,9,5,31,14,22,8,11,33,49,10,1,57,23,18,107,105,131,99,117]),([w192,w26,w17,w4,w18,w42],[0,2,7,1,10,8,55,12,31,11,4,14,9,42,5,57,109,99,105,108]),([w26,w4,w6,w18,w36,w34,w42],[0,7,1,10,31,9,57,8,2,53,18,19,11,14,71,65,99,172,105,108]),([w222,w4,w30,w18,w42],[2,5,7,1,42,4,11,12,19,35,18,8,15,31,109,99]),([w14,w6,w156,w18,w36,w42],[7,1,3,29,40,21,22,2,8,75,33,11,5,9,35,28,117,99,104,109]),([w4,w232,w6,w5,w18,w90],[0,1,2,5,6,3,8,9,10,31,27,7,44,14,128,119,107,111,117,127,136]),([w4,w6,w5,w18,w43,w42],[1,2,3,4,5,6,10,9,33,7,12,128,105,104,107]),([w4,w6,w5,w18,w164,w42],[0,1,2,3,4,7,10,9,21,8,33,6,5,11,105,99,127,107,109])]
noncomputable def s16_G6x26 : List StP :=[([w191,w80,w26,w4,w6,w18,w42],[0,1,31,14,2,10,5,7,25,42,26,40,8,12,15,136,172,110,147]),([w55,w26,w6,w45,w18,w42],[0,1,31,2,22,14,5,11,9,57,29,12,19,42,47,8,15,147,136,109,107,173]),([w55,w6,w30,w18,w42],[0,2,5,8,57,11,1,42,9,22,35,18,12,15,31,109,99]),([w26,w94,w4,w18,w42],[0,1,10,31,57,9,7,14,8,64,54,19,11,107,108,172]),([w26,w4,w105,w6,w45,w18,w42],[0,31,2,5,11,4,19,10,1,39,37,47,55,9,7,21,35,107,147,99,129]),([w26,w4,w6,w45,w18,w50,w42],[0,2,1,10,5,11,57,12,29,31,47,7,21,105,109]),([w26,w4,w6,w45,w18,w34,w42],[0,2,1,10,31,9,11,29,57,37,5,43,7,18,14,21,105,99]),([w26,w67,w6,w18,w42],[0,2,40,7,9,1,14,22,21,8,12,84,11,65,42,107,108,147]),([w26,w6,w18,w57,w42],[0,2,5,41,9,71,1,22,31,14,73,12,19,11,42,107,147,156,109]),([w99,w6,w30,w18,w42],[0,2,5,21,7,1,42,8,9,22,35,18,11,12,31,108,99,109]),([w92,w4,w233,w6,w5,w18],[1,3,2,9,7,26,8,31,13,54,10,14,37,5,105,107,111,119]),([w4,w6,w5,w18,w234,w42],[1,3,4,9,7,28,10,57,8,54,19,5,11,99,104,127,107,109]),([w4,w6,w156,w18,w73,w42],[0,1,2,3,7,29,10,75,57,8,11,21,33,5,99,104,161]),([w4,w6,w30,w18,w116,w42],[2,5,1,42,10,11,15,48,57,9,18,35,37,31,7,12,128,99,179]),([w4,w6,w30,w18,w91,w42],[0,2,7,1,42,10,9,15,18,11,8,35,49,5,31,117,179,99,107,108])]
noncomputable def s16_G6x27 : List StP :=[([w26,w17,w4,w6,w18,w36,w42],[0,7,1,10,9,8,14,57,42,2,31,55,19,11,71,99,105,107,108]),([w26,w149,w4,w6,w18,w34,w42],[0,7,1,2,22,12,31,57,8,4,53,50,9,18,19,11,14,99,147]),([w26,w195,w4,w6,w18,w118,w42],[7,31,8,19,14,15,22,10,11,4,1,2,5,45,18,12,107,99]),([w152,w4,w6,w5,w18,w34,w42],[0,1,2,8,9,22,31,57,21,4,43,41,7,18,14,54,183,99]),([w4,w6,w162,w5,w18,w61,w42],[0,2,3,7,4,9,8,21,6,18,16,1,5,11,22,108,164]),([w4,w6,w5,w18,w155,w118,w42],[2,31,22,19,14,12,15,11,33,29,1,5,45,7,18,89,110,129]),([w4,w24,w30,w18,w42],[1,4,42,2,5,21,7,8,9,35,18,11,12,108,99,109])]
noncomputable def s16_G6x28 : List StP :=[([w26,w92,w4,w6,w45,w18],[0,1,31,10,2,11,5,8,14,9,57,29,19,42,37,26,79,41,136,110,107,128]),([w26,w4,w227,w18,w42],[2,5,7,9,8,21,1,10,31,14,19,11,33,18,99,107,105]),([w26,w4,w6,w78,w42],[2,5,7,50,8,21,1,10,43,14,19,11,33,83,99,107,105]),([w235,w4,w6,w18,w42],[1,42,4,2,5,7,10,9,8,15,19,11,12,99,109]),([w17,w4,w109,w6,w5,w18],[0,1,2,7,8,10,3,57,9,14,6,11,20,5,31,111,143,119,136]),([w17,w4,w203,w6,w5,w18],[1,2,7,8,10,3,57,9,14,6,11,33,20,5,31,99,143,105,107]),([w63,w4,w6,w45,w18,w42],[0,1,2,3,4,10,5,11,9,57,12,19,47,7,21,104,105,110,107]),([w63,w4,w6,w18,w73,w42],[0,1,2,3,4,7,10,9,57,8,11,21,33,5,99,104,129,107]),([w4,w6,w5,w18,w90,w34],[0,1,2,7,9,10,31,57,8,6,4,18,11,3,5,43,127,119,136,111,128,107,157])]
noncomputable def s16_G6x29 : List StP :=[([w192,w17,w4,w119,w18,w42],[0,2,7,1,10,8,20,12,31,11,55,4,14,9,18,56,42,5,57,99,108,105]),([w217,w4,w6,w5,w18,w236,w42],[2,3,4,11,9,5,13,33,49,22,1,7,23,19,107,109]),([w237,w4,w6,w18,w42],[1,42,4,2,5,7,10,21,8,19,11,33,99,107,105]),([w92,w4,w6,w30,w45,w18],[0,1,42,10,2,11,5,8,57,35,9,18,37,26,31,79,41,128,136,144,117]),([w92,w6,w5,w45,w18,w57],[0,1,3,4,10,5,11,24,41,2,9,73,13,37,79,8,21,119,128]),([w4,w60,w6,w5,w18,w40,w42],[0,9,22,12,3,8,15,31,1,5,75,7,44,14,108,105,109,127,119,128]),([w4,w6,w238,w5,w18,w42],[3,5,9,7,10,14,12,15,27,18,16,8,19,11,1,99,109,104,128,108]),([w4,w6,w181,w5,w18,w73,w42],[0,2,3,7,4,57,9,8,6,18,16,1,5,22,110,161])]
noncomputable def s16_G6x30 : List StP :=[([w55,w6,w49,w5,w18,w42],[3,5,8,11,14,24,9,15,12,31,1,2,36,109,173,99]),([w26,w99,w6,w18,w42],[2,5,7,9,8,21,1,31,14,22,11,12,15,42,99,108,147]),([w26,w4,w6,w3,w45,w18,w42],[1,10,5,11,57,9,14,4,2,31,47,38,7,12,21,35,136,107]),([w63,w106,w4,w6,w18,w42],[0,1,2,3,7,29,10,8,57,12,11,14,21,5,50,9,99,104,129,107]),([w92,w4,w6,w5,w18,w51],[1,3,4,5,6,8,10,2,9,37,41,7,128,136,111,107,127]),([w4,w6,w5,w18,w36,w51,w42],[1,3,4,10,57,9,21,2,5,40,7,105,170,104,111,128]),([w4,w6,w30,w18,w36,w34,w42],[0,7,1,10,9,18,57,8,42,2,31,19,11,71,80,99,181,105,108,187]),([w67,w60,w6,w5,w18,w42],[0,1,2,40,12,6,3,8,22,9,7,44,14,156,108,119,111,109]),([w67,w6,w30,w18,w42],[2,40,7,21,1,42,22,9,35,12,8,11,14,117,108,109])]
noncomputable def s16_G6x31 : List StP :=[([w26,w4,w168,w6,w42],[2,5,7,8,12,21,1,10,14,19,11,4,42,99,107,105]),([w26,w4,w6,w18,w116,w42],[0,2,5,1,31,10,11,4,15,9,57,14,42,37,7,12,99,171,107,105,128,129]),([w26,w4,w6,w18,w91,w42],[0,2,7,9,1,31,14,10,15,8,11,49,42,5,171,107,99,108,117]),([w63,w14,w6,w18,w36,w42],[0,7,1,3,29,40,22,21,8,2,9,33,84,11,5,75,14,12,99,107,104]),([w4,w239,w203,w6,w5,w18],[1,2,3,4,10,5,11,9,24,33,13,47,7,21,128,105,119,99])]
noncomputable def s16_G6x32 : List StP :=[([w35,w4,w6,w5,w18,w51],[0,1,3,7,4,13,9,5,10,8,16,2,17,79,136,108,127,128,142,137,138]),([w55,w60,w6,w5,w45,w18],[0,1,2,3,11,5,9,8,24,31,22,12,13,34,26,73,68,128,136,111]),([w26,w219,w4,w6,w45,w18,w42],[31,2,1,14,22,5,11,57,29,42,37,47,9,7,21,67,10,136,107]),([w147,w4,w6,w30,w18,w36,w42],[1,10,42,7,57,9,54,18,2,34,5,40,31,8,48,156,128]),([w14,w240,w4,w6,w5,w18,w42],[5,6,7,8,22,2,3,31,1,38,35,28,67,108,184]),([w27,w4,w6,w5,w18,w51],[1,3,4,7,10,8,5,2,12,11,40,79,9,136,146,128,124]),([w132,w4,w6,w5,w18,w51],[0,1,3,4,5,6,7,8,10,2,11,9,136,108,127,170,124]),([w4,w6,w49,w45,w18,w42],[0,1,3,4,9,10,5,11,12,57,47,7,21,110,104,109,136,107,108]),([w4,w6,w54,w45,w18,w42],[0,1,3,4,9,10,5,11,12,57,16,47,7,21,104,109,110,136,107,108]),([w4,w6,w208,w5,w18,w73,w42],[2,3,4,57,6,9,7,1,33,48,46,5,8,25,110,135,128])]
noncomputable def s16_G6x33 : List StP :=[([w35,w4,w6,w5,w51,w34],[0,1,43,50,57,7,10,5,8,6,4,18,51,11,2,3,26,17,53,136,131,138]),([w80,w4,w28,w6,w18,w42],[0,1,2,31,35,12,5,7,24,8,25,10,9,26,11,21,105,107,99,110]),([w14,w4,w6,w5,w18,w43,w73],[0,1,7,2,3,29,10,57,8,5,38,9,11,4,104]),([w241,w6,w5,w18,w42],[1,2,3,5,6,7,8,9,29,22,11,12,35,99,109]),([w27,w4,w6,w5,w51,w34],[1,10,43,2,12,7,8,4,57,5,6,18,3,26,79,50,162,136,111]),([w4,w6,w5,w18,w171,w197,w42],[1,3,4,10,9,12,19,54,5,7,11,104,128,141]),([w4,w6,w5,w18,w236,w36,w42],[1,3,4,10,11,57,9,54,2,5,40,7,156,128]),([w4,w6,w5,w18,w43,w73],[0,1,2,3,4,10,9,7,57,8,6,11,5,127,104,105,128,170])]
noncomputable def s16_G6x34 : List StP :=[([w55,w6,w49,w45,w18,w42],[0,3,29,1,22,9,5,11,12,57,14,39,47,8,15,174,104,136,107,109,173]),([w192,w4,w6,w5,w18,w51],[1,2,7,12,5,31,13,10,8,19,4,18,9,3,20,57,105,108,136,124,142]),([w165,w80,w26,w4,w6,w18,w42],[0,2,12,31,14,1,22,5,42,26,40,7,25,15,110,129]),([w80,w13,w26,w4,w6,w18,w42],[0,1,5,7,9,31,10,12,27,19,25,42,2,26,57,11,64,14,21,99,108,147]),([w26,w4,w6,w5,w18,w61,w42],[0,2,7,9,8,21,31,6,1,3,5,32,11,14,85,129,108,164]),([w4,w148,w6,w30,w18,w42],[2,5,21,1,42,10,12,35,8,9,18,31,7,128,148,107]),([w4,w140,w6,w5,w18,w51],[0,1,2,7,9,8,5,3,10,19,11,12,43,31,57,105,108,136,128,142,124]),([w4,w60,w6,w130,w45,w18],[0,2,1,3,5,8,9,87,24,10,31,27,12,34,26,44,11,128,136,146,142])]
noncomputable def s16_G6x35 : List StP :=[([w26,w4,w6,w45,w18,w129,w42],[0,2,31,5,11,9,29,19,22,1,37,47,55,8,15,109,110]),([w26,w4,w6,w45,w18,w118,w42],[0,2,31,11,14,12,22,19,29,1,5,45,9,7,18,15,86,110,107,109]),([w151,w4,w6,w5,w18,w61,w42],[2,3,4,7,9,8,21,6,1,5,11,128,107]),([w0,w4,w6,w5,w18,w51],[0,1,5,7,6,8,2,4,10,11,3,30,9,136,108,124,170,111,128,142,127]),([w14,w4,w6,w5,w18,w51],[0,1,5,6,7,8,2,3,29,10,11,38,9,4,136,108,111,128,142,127,124]),([w4,w105,w6,w115,w18,w42],[0,5,21,31,14,1,39,8,10,27,33,69,9,7,88,129,110,107]),([w4,w60,w6,w5,w18,w170],[0,1,2,5,8,12,21,3,13,10,31,9,19,27,34,44,89,128,108,146,145]),([w4,w60,w3,w5,w45,w18],[1,10,11,5,8,38,19,3,28,27,4,31,13,2,34,26,136,119,108]),([w4,w6,w5,w45,w61],[0,1,2,3,4,10,9,7,8,5,24,26,128,136,105,127,111,124]),([w4,w6,w5,w18,w51],[1,2,3,4,5,6,7,8,9,10,11,12,108,136,111,170,127]),([w4,w6,w5,w18,w242],[1,2,3,4,5,6,7,8,9,10,11,12,99,104,108])]
noncomputable def s16_G6x36 : List StP :=[([w35,w147,w0,w5,w18,w42],[1,5,72,2,15,3,22,14,13,31,33,65,35,40,8,12,48,99,104,108,119]),([w55,w26,w6,w5,w18,w42],[2,5,8,11,9,19,31,14,57,12,15,1,3,32,109,173,99]),([w192,w4,w6,w5,w18,w90,w42],[1,2,5,31,10,54,4,3,20,57,7,18,12,81,104,119,128,111,107]),([w80,w14,w6,w5,w18,w36,w42],[1,3,9,29,22,2,33,40,7,25,48,5,57,75,8,11,14,12,21,60,111]),([w26,w147,w149,w4,w6,w18,w42],[0,1,2,57,22,54,12,31,7,33,42,5,66,17,9,8,14,105,108]),([w4,w6,w5,w45,w18,w51,w50],[0,1,2,10,5,12,57,29,11,3,7,21,111,105,128,124]),([w4,w6,w5,w45,w18,w51,w34],[0,1,2,10,31,9,29,57,11,3,5,43,7,18,12,21,105,127])]
noncomputable def s16_G6x37 : List StP :=[([w243,w4,w6,w5,w18,w42],[0,1,2,3,4,5,6,7,8,9,25,33,48,10,11,15,128,105,104]),([w80,w13,w4,w6,w30,w18,w42],[1,5,7,9,42,10,12,27,19,25,48,2,30,26,31,57,11,21,35,99,128,148]),([w80,w4,w6,w3,w30,w18,w42],[1,5,7,57,8,10,9,35,12,25,42,2,26,76,11,14,21,99,108]),([w26,w147,w4,w6,w18,w36,w42],[0,1,10,31,7,57,9,54,42,2,5,40,66,8,14,156,108]),([w4,w244,w6,w5,w18,w42],[2,5,31,7,10,12,19,13,4,8,14,15,1,129,107,109,104,128]),([w4,w6,w5,w47,w18],[0,1,2,3,5,6,7,8,9,31,11,12,108,111,145,142,128]),([w4,w6,w5,w18,w245,w42],[1,2,3,4,5,6,10,11,12,9,7,33,128,104,99,107,108,110])]
noncomputable def s16_G6x38 : List StP :=[([w80,w63,w4,w6,w18,w42],[0,1,2,3,14,12,5,7,10,57,8,25,31,9,19,26,11,21,105,104,110]),([w151,w205,w4,w6,w5,w18,w42],[2,3,8,11,9,31,21,6,1,5,128,107]),([w75,w4,w6,w5,w18,w51],[0,1,31,79,7,8,2,6,4,22,18,10,11,5,17,9,108,170,127,136,124]),([w14,w6,w5,w18,w246,w42],[1,7,2,84,3,9,29,12,22,6,8,11,16,33,5,64,99,107]),([w4,w247,w6,w5,w18,w34,w42],[1,2,10,31,57,8,9,21,33,4,3,5,43,7,18,119,128])]
noncomputable def s16_G6x39 : List StP :=[([w26,w27,w4,w6,w18,w118,w42],[7,31,2,8,14,11,12,22,15,4,10,1,5,9,18,19,84,107]),([w121,w4,w6,w5,w18,w90],[0,1,2,5,6,10,3,7,9,31,13,54,66,8,14,12,128,119,111,127]),([w147,w4,w6,w5,w18,w90],[0,1,2,5,7,6,10,3,9,31,13,54,66,8,14,12,81,128,119,111,127]),([w0,w11,w6,w5,w45,w18,w42],[0,1,64,2,9,22,5,11,65,12,35,3,47,7,84,16,21,81,67,136,109,117]),([w149,w4,w6,w5,w18,w51],[0,1,3,7,8,29,2,79,22,12,6,11,4,10,5,17,9,146,136,108,127,124]),([w4,w6,w5,w18,w51,w52],[0,1,3,4,5,6,10,7,12,27,11,28,2,41,8,170,136,108,128,111])]
noncomputable def s16_G6x40 : List StP :=[([w79,w4,w60,w5,w45,w18],[1,2,11,29,3,5,10,9,8,24,31,27,13,12,26,44,128,105,119]),([w80,w4,w6,w5,w78,w42],[1,2,5,43,35,7,10,50,8,24,33,25,26,11,21,105,127,107,99,117]),([w26,w235,w4,w6,w18,w42],[2,5,7,9,8,15,31,4,19,11,12,1,42,55,14,129,108,99,105]),([w26,w4,w148,w6,w18,w42],[0,2,5,12,21,1,10,31,14,8,9,19,42,7,107,147,99,108,109]),([w26,w4,w6,w5,w18,w116,w42],[2,5,11,9,15,31,29,13,1,3,37,32,55,7,12,171,128,109,107]),([w0,w4,w60,w5,w45,w18],[0,1,11,2,3,5,8,10,31,4,19,27,13,26,38,64,68,105,119,136,108,111]),([w175,w4,w6,w5,w18,w51,w34],[0,1,2,22,31,57,9,29,7,3,5,43,18,8,82,11,12,119,127]),([w176,w4,w6,w5,w18,w51,w34],[0,1,2,7,9,22,31,57,29,3,5,43,18,8,82,11,12,127,104,128])]
noncomputable def s16_G6x41 : List StP :=[([w82,w4,w203,w6,w5,w18],[1,2,3,14,5,7,24,8,9,25,33,10,31,26,11,21,128,105,119]),([w26,w92,w4,w6,w21,w18,w42],[0,31,14,1,19,2,8,9,42,26,5,41,7,23,12,25,22,109,110,99,129,172]),([w4,w6,w5,w18,w90,w34,w42],[1,2,10,31,57,4,21,9,3,5,43,7,18,12,81,104,111,119,128])]
noncomputable def s16_G6x42 : List StP :=[([w35,w80,w0,w6,w5,w18,w42],[0,1,14,9,2,7,65,5,25,33,3,26,40,8,36,11,12,15,35,22,111]),([w35,w149,w6,w54,w18,w42],[0,3,7,29,1,22,8,11,17,9,12,51,14,16,52,39,5,45,99,174,107]),([w248,w4,w6,w5,w45,w18],[1,2,3,4,10,9,7,8,5,24,11,12,13,34,26,105,111,124,104]),([w26,w4,w6,w115,w45,w18],[0,2,5,8,31,11,9,1,14,19,27,12,29,57,42,46,26,47,69,110,108,136,128]),([w249,w2,w4,w6,w5,w18,w42],[3,5,14,15,9,7,12,10,1,2,43,8,36,59,105,128,107,109]),([w4,w6,w5,w18,w129,w42],[2,5,31,8,11,22,9,19,4,57,14,12,15,10,1,129,110,99,107,109])]
noncomputable def s16_G6x43 : List StP :=[([w153,w4,w6,w5,w18,w51],[0,1,3,5,24,4,8,12,10,21,28,2,7,82,136,108,128,169,124,104,142,127,170]),([w191,w4,w6,w5,w18,w90],[1,3,14,2,5,7,24,8,9,10,31,26,11,21,128,136,111,107,117,119]),([w151,w4,w60,w6,w45,w18],[0,2,1,3,5,8,12,24,11,10,31,27,9,26,44,14,13,128,136,105,108]),([w250,w99,w6,w18,w42],[3,5,7,8,14,21,1,9,22,12,31,11,15,39,99,108,104]),([w251,w4,w6,w5,w18,w51],[1,3,4,5,6,10,2,8,9,41,7,12,128,136,104,111,127]),([w4,w6,w252,w5,w18,w42],[1,2,3,5,6,12,8,35,10,31,9,27,7,25,128,110,99,107,109]),([w4,w6,w150,w5,w45,w18],[0,1,2,3,11,29,5,27,9,22,24,12,13,10,47,82,21,104,128,108]),([w4,w6,w5,w18,w253,w42],[0,1,3,4,9,33,7,10,57,8,6,19,11,5,99,104,127,107,109])]
noncomputable def s16_G6x44 : List StP :=[([w254,w80,w26,w4,w6,w18,w42],[0,1,31,14,2,25,5,9,7,42,26,45,8,11,12,21,147,171,105]),([w35,w217,w14,w6,w5,w18,w42],[7,2,3,9,13,29,22,5,1,40,50,75,23,8,14,15,108,109]),([w55,w6,w255,w18,w42],[3,5,8,57,11,1,39,29,75,22,14,33,15,9,109,99]),([w26,w92,w4,w6,w5,w45,w18],[2,11,5,8,9,31,19,14,13,1,3,37,26,32,79,41,68,107,128,119]),([w26,w4,w60,w6,w45,w18],[0,2,5,8,12,1,31,11,10,57,27,9,19,42,26,14,68,105,108,136,146,126]),([w0,w6,w54,w18,w42],[0,1,5,7,9,64,8,12,21,22,16,11,15,65,3,30,99,108,104]),([w63,w4,w6,w5,w18,w73,w42],[0,2,3,4,7,9,57,8,6,1,5,129,110]),([w14,w6,w54,w18,w42],[1,5,7,8,21,3,9,29,22,12,16,11,15,64,99,104,108]),([w99,w6,w256,w18,w42],[3,5,21,7,29,39,1,28,22,8,75,11,14,9,142,104]),([w4,w60,w6,w5,w45,w18,w61],[0,1,2,3,10,31,9,8,12,5,7,73,44,11,21,29,105,146,127]),([w4,w6,w5,w18,w51,w61],[0,1,2,3,4,10,9,7,21,8,12,6,5,11,127,136,146,124,108,170])]
noncomputable def s16_G6x45 : List StP :=[([w80,w2,w14,w6,w5,w18,w42],[0,3,67,2,9,12,29,33,5,7,48,1,26,8,19,16,11,64,21,175,107]),([w26,w4,w6,w231,w18,w42],[2,5,7,12,19,8,14,11,9,15,1,43,31,18,129,108,99,105]),([w161,w6,w5,w18,w36,w42],[0,1,3,7,29,9,57,22,54,8,33,16,19,11,2,5,14,99,119,108,109]),([w4,w6,w115,w5,w45,w18],[1,2,3,4,11,5,8,9,24,27,12,13,26,47,69,128,110,108]),([w4,w6,w5,w18,w171,w42],[0,1,2,3,4,5,10,54,11,12,24,9,13,7,33,128,104,109,108]),([w4,w6,w5,w18,w257,w42],[1,2,3,4,7,10,9,13,54,8,12,5,99,128,110]),([w4,w6,w5,w18,w155,w42],[1,2,3,4,5,10,11,15,9,33,57,13,7,128,110,99,107,108])]
noncomputable def s16_G6x46 : List StP :=[([w55,w6,w49,w18,w42],[0,3,5,8,11,14,1,57,9,15,12,22,31,39,99,104,109,173]),([w192,w4,w226,w6,w5,w18,w42],[1,2,12,5,31,8,54,10,29,3,20,57,7,18,110,128]),([w258,w4,w6,w5,w18,w34,w42],[1,2,7,9,22,31,57,33,29,3,5,43,18,8,11,138,128])]
noncomputable def s16_G6x47 : List StP :=[([w80,w4,w6,w119,w18,w42],[1,2,31,14,12,5,7,10,8,57,25,18,9,19,26,11,21,147,127,105]),([w80,w4,w6,w5,w18,w236],[1,2,3,7,4,11,5,10,9,8,24,33,25,13,34,26,15,105,111,99]),([w80,w4,w6,w5,w40,w42],[0,3,14,5,9,22,26,15,12,7,24,51,10,11,58,110,127,119,108,176]),([w80,w4,w6,w30,w18,w36,w42],[1,42,35,10,9,7,57,25,2,5,40,31,18,8,11,21,60,148,128]),([w4,w60,w6,w259,w5,w18,w42],[2,5,6,22,12,3,8,31,9,1,44,48,13,108,185])]
noncomputable def s16_G6x48 : List StP :=[([w260,w35,w4,w6,w5,w34],[1,43,50,57,7,26,8,6,10,4,18,51,11,58,2,34,5,53,52,168,131,138,105]),([w260,w27,w4,w6,w5,w34],[1,2,43,7,8,10,12,4,57,26,6,18,58,34,5,50,60,111,162,138]),([w261,w4,w6,w5,w18,w42],[1,2,31,35,7,12,5,13,10,19,8,9,49,57,25,142,127,99,107,109]),([w80,w26,w4,w6,w3,w18,w42],[1,5,7,8,57,10,9,14,12,25,4,2,26,31,38,11,21,35,99,107]),([w80,w4,w6,w262,w18,w42],[1,2,3,14,12,5,7,24,8,25,10,31,9,26,11,21,128,147]),([w26,w211,w4,w6,w18,w42],[2,5,12,1,31,14,15,22,7,57,27,9,10,42,8,99,147,107,109,129]),([w26,w4,w89,w6,w18,w42],[0,2,5,8,9,21,31,14,10,19,27,33,1,7,35,129,107,109,110]),([w26,w4,w6,w263,w18,w42],[2,5,12,21,1,31,14,8,10,25,9,19,27,42,7,108,147,99,107])]
noncomputable def s16_G6x49 : List StP :=[([w80,w4,w6,w30,w18,w34,w42],[2,1,12,10,7,18,57,25,42,5,31,50,8,11,21,83,105,108,128]),([w26,w264,w4,w6,w18,w42],[2,5,7,9,8,31,14,15,25,57,12,1,48,129,110,99,107,147]),([w4,w6,w30,w18,w90,w42],[2,5,21,1,42,10,35,9,18,31,7,12,81,128,187,166,107]),([w4,w6,w30,w18,w108,w42],[2,7,1,42,10,9,21,35,8,54,18,5,31,79,11,187,99,165,117,144])]
noncomputable def s16_G6x50 : List StP :=[([w35,w80,w4,w6,w30,w18,w42],[0,1,42,35,9,7,5,25,10,2,26,31,17,57,18,8,11,15,148,128]),([w248,w4,w6,w5,w18,w51],[1,2,12,3,4,5,7,24,8,10,9,26,11,21,105,128,136,108,111,142,127]),([w147,w4,w148,w6,w5,w18],[0,1,2,5,7,6,8,3,10,12,31,13,33,54,9,34,14,119,128,109]),([w149,w4,w6,w5,w18,w51,w34],[1,7,2,22,31,12,57,8,4,3,53,79,50,9,18,11,136,104]),([w218,w4,w6,w19,w5,w18,w42],[2,3,7,29,1,5,16,59,33,49,18,25,45,9,8,19,22,104,128]),([w14,w4,w6,w5,w18,w43],[0,1,5,6,7,8,2,3,29,10,11,38,9,4,136,128,127]),([w92,w4,w6,w5,w265,w18],[1,5,6,2,9,7,8,70,13,35,3,69,27,12,135,134,107,111,143]),([w4,w6,w5,w18,w43],[0,1,2,3,4,5,6,7,8,9,10,11,128,136,127,170,104])]
noncomputable def s16_G6x51 : List StP :=[([w35,w4,w6,w5,w265,w18,w42],[0,1,7,48,5,9,15,13,35,2,3,17,57,75,8,44,25,134,107,137]),([w80,w26,w4,w105,w6,w18,w42],[0,31,14,2,10,5,7,19,33,1,39,26,9,8,11,21,35,107,147,129]),([w26,w104,w4,w6,w18,w42],[0,2,5,12,1,31,14,15,7,25,57,9,42,8,110,147,99,107,108,109,129]),([w26,w4,w6,w5,w18,w73,w42],[0,2,7,9,57,8,31,6,1,3,5,32,53,14,129,110,161]),([w205,w4,w60,w6,w5,w45],[1,2,8,21,3,5,12,24,11,10,31,13,9,34,128,136,111,124]),([w211,w4,w6,w30,w18,w42],[2,5,1,42,7,12,15,35,22,57,10,9,18,27,31,8,128,148,99]),([w27,w4,w6,w5,w265,w18,w42],[0,1,7,48,2,5,12,15,13,3,40,57,9,8,44,25,162,109,105,107,135]),([w4,w60,w6,w5,w45,w18,w50],[0,1,2,5,12,24,11,22,3,7,8,44,87,21,29,108,136,111,128,124]),([w4,w60,w6,w5,w45,w18,w34],[1,2,9,8,11,22,31,57,3,5,43,18,73,44,87,12,21,29,127,105,111]),([w4,w6,w263,w30,w18,w42],[2,5,21,1,42,8,12,35,10,25,9,18,27,31,7,128,105,148]),([w4,w6,w5,w18,w36,w51],[0,1,3,4,7,10,79,9,8,6,16,11,2,5,40,127,170,108,128,104,105]),([w4,w6,w5,w18,w51,w34,w52],[0,1,10,31,57,4,12,7,2,3,5,43,41,18,8,11,127,124,119,170])]
noncomputable def s16_G6x52 : List StP :=[([w80,w26,w4,w6,w18,w36,w42],[0,1,31,14,10,9,7,57,25,42,2,5,40,8,11,21,60,147,99,105,107]),([w134,w4,w60,w6,w5,w18],[0,1,2,9,7,3,26,8,31,13,6,12,27,34,5,63,108,135,145]),([w2,w4,w60,w6,w5,w45,w18],[0,3,11,5,8,31,9,10,27,19,1,2,34,26,36,44,87,12,108,105,111,119]),([w63,w106,w4,w6,w5,w18,w42],[2,3,7,29,8,57,12,6,1,5,50,9,129,108]),([w4,w140,w5,w18,w51,w34],[0,1,2,9,7,10,13,31,43,80,3,4,18,8,12,34,5,57,108,111])]
noncomputable def s16_G6x53 : List StP :=[([w217,w107,w4,w6,w5,w18,w42],[0,3,8,12,29,5,22,54,27,28,10,1,2,23,19,64,14,145,104,109]),([w217,w123,w4,w6,w5,w18,w42],[0,2,8,9,14,5,22,57,35,1,3,72,41,7,23,19,21,143,109,104]),([w217,w135,w4,w6,w5,w18,w42],[2,3,8,9,29,5,22,21,1,41,7,23,19,14,12,143,109,104,128]),([w27,w4,w6,w5,w18,w51,w34],[0,1,10,31,7,2,8,12,11,4,3,5,43,57,9,18,71,111,127]),([w4,w60,w6,w5,w18,w51,w61],[0,1,2,12,3,22,31,21,8,5,9,7,44,29,105,111]),([w4,w6,w5,w45,w18,w51],[0,1,2,3,4,10,5,11,9,24,12,13,7,21,128,124,136,170]),([w4,w6,w5,w45,w18,w61],[0,1,2,3,4,10,9,7,8,11,13,5,21,111,127,104,105,146])]
noncomputable def s16_G6x54 : List StP :=[([w266,w4,w6,w5,w18,w73],[0,1,2,9,3,31,57,7,10,8,6,11,4,26,105,104,127,110,135]),([w35,w80,w26,w4,w6,w18,w42],[0,1,31,14,9,7,10,5,25,42,2,26,17,57,8,11,15,147,99,107,110]),([w192,w4,w5,w265,w18,w42],[1,2,7,12,5,31,13,15,48,4,9,18,19,35,3,57,108,105,142,109,134]),([w80,w26,w4,w6,w18,w34,w42],[0,2,12,1,7,22,31,57,25,5,43,66,50,18,11,14,21,105,108]),([w107,w4,w6,w5,w45,w18],[0,1,3,10,5,8,24,11,12,29,27,13,28,2,26,64,136,178,145,127]),([w26,w4,w96,w6,w18,w42],[0,2,5,21,1,10,31,14,33,9,19,42,7,110,172,129,143,109,117]),([w26,w4,w6,w97,w18,w42],[0,2,5,8,9,21,31,19,27,12,1,7,14,48,68,108,129,99,105,109]),([w26,w4,w6,w18,w90,w42],[0,2,5,21,1,10,31,14,9,19,42,7,12,81,107,172,136,151,108,117]),([w26,w4,w6,w18,w108,w42],[0,2,7,9,1,31,10,21,8,14,54,42,5,79,11,172,99,107,108,129,165]),([w123,w4,w6,w5,w45,w18],[0,1,2,9,8,5,24,11,14,10,4,27,13,35,3,26,7,105,119,143,127,136]),([w135,w4,w6,w5,w45,w18],[0,1,2,3,5,8,9,11,29,10,24,27,13,26,14,12,105,128,104,127]),([w4,w60,w6,w5,w45,w18,w57],[0,1,3,11,10,5,57,27,2,34,31,8,73,44,87,21,119,128,136,170]),([w4,w60,w6,w5,w45,w18,w36],[0,1,3,11,10,31,9,8,79,2,34,5,40,73,44,87,21,127,104,105,119]),([w4,w6,w23,w5,w45,w18,w42],[1,9,35,5,11,24,22,28,2,3,47,7,76,21,10,136,108,109,107,110]),([w60,w6,w5,w45,w18,w57],[0,1,2,3,11,5,22,9,73,24,31,12,13,34,8,44,71,128,119,111,136])]
noncomputable def s16_G6x55 : List StP :=[([w80,w94,w4,w6,w5,w18,w42],[0,1,9,3,28,22,57,7,8,19,25,48,2,30,31,11,21,60,111,104]),([w80,w4,w6,w5,w18,w90],[0,1,2,3,7,14,5,24,8,9,10,25,31,26,47,11,81,128,111]),([w26,w4,w6,w18,w155,w42],[0,2,5,1,31,10,11,4,15,9,33,57,14,42,7,110,99,107,108,129,128]),([w4,w226,w140,w6,w5,w18,w42],[1,2,8,9,3,5,14,10,12,49,43,31,57,7,110,128]),([w4,w105,w6,w21,w18,w42],[0,31,14,7,1,39,19,10,8,15,25,11,33,5,9,23,88,129,107,99]),([w4,w60,w6,w30,w45,w18],[0,2,5,8,57,11,1,42,10,12,27,9,18,34,26,31,44,128,136,146,108,114])]
noncomputable def s16_G6x56 : List StP :=[([w217,w100,w4,w6,w5,w18,w42],[3,4,7,13,12,5,28,22,54,10,1,2,23,8,19,99,107,109]),([w217,w4,w46,w6,w5,w18,w42],[2,7,9,13,14,5,35,22,8,1,3,53,57,23,19,107,109]),([w267,w14,w4,w6,w5,w18,w42],[1,5,21,8,59,2,3,25,29,33,45,38,9,7,14,177,128]),([w4,w6,w30,w18,w51],[0,2,5,21,7,1,42,10,8,9,18,11,12,31,108,136,146,128,167])]
noncomputable def s16_G6x57 : List StP :=[([w217,w4,w6,w5,w18,w116,w42],[2,3,4,11,9,5,13,49,22,1,37,7,23,19,12,109,107]),([w80,w4,w6,w16,w5,w18,w42],[9,10,3,28,5,7,27,24,48,1,2,30,26,31,11,21,128,108,110,111,117]),([w2,w4,w6,w5,w18,w236,w42],[3,4,5,15,9,11,10,12,1,2,7,36,13,182,128,107,109]),([w4,w60,w6,w5,w45,w61],[0,1,2,12,8,21,3,5,24,10,31,26,11,29,128,136,105,111]),([w4,w60,w6,w5,w18,w51],[1,2,5,6,12,3,8,10,31,9,27,7,44,29,128,136,111,108,142,127]),([w4,w60,w5,w45,w18,w50],[1,2,10,11,5,29,9,24,44,3,68,31,13,12,34,8,21,128,105,119,111])]
noncomputable def s16_G6x58 : List StP :=[([w268,w4,w6,w5,w18,w42],[1,2,3,14,5,12,7,24,8,10,15,31,9,11,21,25,128,110,99,142]),([w82,w4,w6,w5,w18,w42],[1,2,3,14,5,7,24,8,9,25,33,10,31,26,11,21,128,105,119]),([w80,w4,w6,w183,w5,w18,w42],[1,9,14,28,5,7,8,24,25,2,3,26,11,21,35,127,111,104,109,110]),([w26,w4,w244,w6,w18,w42],[0,2,5,7,12,31,19,8,4,11,10,14,15,1,129,107,99,105,109])]
noncomputable def s16_G6x59 : List StP :=[([w82,w4,w6,w5,w78,w42],[1,2,43,35,10,5,7,50,8,24,33,25,26,11,21,105,127,107,99,117]),([w26,w4,w6,w18,w129,w42],[2,5,8,11,9,31,19,4,22,57,14,12,15,10,1,129,110,99,107,109]),([w26,w4,w6,w18,w51],[0,2,5,7,9,8,21,1,10,31,4,19,11,12,42,108,136,105]),([w69,w4,w6,w18,w42],[0,1,39,5,31,14,7,10,9,8,15,19,11,33,99,129,171,107]),([w14,w4,w6,w5,w18,w269,w42],[0,1,7,15,8,6,10,3,2,31,11,33,5,38,9,14,135,99,107]),([w92,w4,w6,w5,w25,w18,w42],[0,1,5,6,18,2,8,9,3,41,7,12,25,22,143,128,110,109,119])]
noncomputable def s16_G6x60 : List StP :=[([w35,w26,w4,w6,w18,w118,w42],[7,31,14,9,11,22,8,15,1,2,5,18,19,52,10,107,99,129]),([w80,w4,w203,w6,w5,w18],[1,2,3,7,14,5,24,8,9,25,33,10,31,26,11,21,128,105,119]),([w80,w4,w6,w166,w5,w18,w42],[0,1,2,12,5,7,24,8,25,48,3,26,11,21,128,105]),([w175,w4,w6,w5,w18,w51],[0,1,3,5,6,29,2,22,9,7,27,11,4,10,8,82,12,128,136,108,111,127,170]),([w176,w4,w6,w5,w18,w51],[0,1,3,5,7,6,29,2,22,9,27,11,4,10,47,8,82,12,128,99,105,108,111,127]),([w4,w6,w33,w18,w42],[0,1,42,5,9,7,14,10,54,8,11,18,15,99,109,179,102,117,186]),([w4,w6,w102,w18,w42],[0,5,21,9,7,1,42,10,8,12,18,11,48,30,31,108,99,110])]
noncomputable def s16_G6x61 : List StP :=[([w153,w4,w6,w5,w18,w51,w34],[0,1,31,57,10,12,21,4,2,3,5,43,7,18,8,82,108,136,124,104,142]),([w26,w4,w209,w6,w18,w42],[0,2,5,7,21,8,31,19,11,33,29,1,38,9,14,35,129,108,105,99,107,109]),([w147,w149,w4,w6,w30,w18,w42],[1,2,57,22,54,42,7,33,18,34,5,31,17,9,8,12,48,10,105,128]),([w251,w4,w6,w5,w18,w51,w34],[0,1,10,31,57,4,2,21,9,3,5,43,41,7,18,8,12,104])]
noncomputable def s16_D6 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s16_G6x0) (BL s16_G6x1)) (BN (BL s16_G6x2) (BL s16_G6x3))) (BN (BN (BL s16_G6x4) (BL s16_G6x5)) (BN (BL s16_G6x6) (BL s16_G6x7)))) (BN (BN (BN (BL s16_G6x8) (BL s16_G6x9)) (BN (BL s16_G6x10) (BL s16_G6x11))) (BN (BN (BL s16_G6x12) (BL s16_G6x13)) (BN (BL s16_G6x14) (BL s16_G6x15))))) (BN (BN (BN (BN (BL s16_G6x16) (BL s16_G6x17)) (BN (BL s16_G6x18) (BL s16_G6x19))) (BN (BN (BL s16_G6x20) (BL s16_G6x21)) (BN (BL s16_G6x22) (BL s16_G6x23)))) (BN (BN (BN (BL s16_G6x24) (BL s16_G6x25)) (BN (BL s16_G6x26) (BL s16_G6x27))) (BN (BN (BL s16_G6x28) (BL s16_G6x29)) (BN (BL s16_G6x30) (BL s16_G6x31)))))) (BN (BN (BN (BN (BN (BL s16_G6x32) (BL s16_G6x33)) (BN (BL s16_G6x34) (BL s16_G6x35))) (BN (BN (BL s16_G6x36) (BL s16_G6x37)) (BN (BL s16_G6x38) (BL s16_G6x39)))) (BN (BN (BL s16_G6x40) (BN (BL s16_G6x41) (BL s16_G6x42))) (BN (BN (BL s16_G6x43) (BL s16_G6x44)) (BN (BL s16_G6x45) (BL s16_G6x46))))) (BN (BN (BN (BN (BL s16_G6x47) (BL s16_G6x48)) (BN (BL s16_G6x49) (BL s16_G6x50))) (BN (BN (BL s16_G6x51) (BL s16_G6x52)) (BN (BL s16_G6x53) (BL s16_G6x54)))) (BN (BN (BN (BL s16_G6x55) (BL s16_G6x56)) (BL s16_G6x57)) (BN (BN (BL s16_G6x58) (BL s16_G6x59)) (BN (BL s16_G6x60) (BL s16_G6x61)))))))
set_option maxHeartbeats 0 in theorem s16_C6x0 : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x1 : K true s16_T s16_t 5 s16_D5 s16_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x2 : K true s16_T s16_t 5 s16_D5 s16_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x3 : K true s16_T s16_t 5 s16_D5 s16_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x4 : K true s16_T s16_t 5 s16_D5 s16_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x5 : K true s16_T s16_t 5 s16_D5 s16_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x6 : K true s16_T s16_t 5 s16_D5 s16_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x7 : K true s16_T s16_t 5 s16_D5 s16_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x8 : K true s16_T s16_t 5 s16_D5 s16_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x9 : K true s16_T s16_t 5 s16_D5 s16_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x10 : K true s16_T s16_t 5 s16_D5 s16_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x11 : K true s16_T s16_t 5 s16_D5 s16_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x12 : K true s16_T s16_t 5 s16_D5 s16_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x13 : K true s16_T s16_t 5 s16_D5 s16_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x14 : K true s16_T s16_t 5 s16_D5 s16_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x15 : K true s16_T s16_t 5 s16_D5 s16_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x16 : K true s16_T s16_t 5 s16_D5 s16_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x17 : K true s16_T s16_t 5 s16_D5 s16_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x18 : K true s16_T s16_t 5 s16_D5 s16_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x19 : K true s16_T s16_t 5 s16_D5 s16_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x20 : K true s16_T s16_t 5 s16_D5 s16_G6x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x21 : K true s16_T s16_t 5 s16_D5 s16_G6x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x22 : K true s16_T s16_t 5 s16_D5 s16_G6x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x23 : K true s16_T s16_t 5 s16_D5 s16_G6x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x24 : K true s16_T s16_t 5 s16_D5 s16_G6x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x25 : K true s16_T s16_t 5 s16_D5 s16_G6x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x26 : K true s16_T s16_t 5 s16_D5 s16_G6x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x27 : K true s16_T s16_t 5 s16_D5 s16_G6x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x28 : K true s16_T s16_t 5 s16_D5 s16_G6x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x29 : K true s16_T s16_t 5 s16_D5 s16_G6x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x30 : K true s16_T s16_t 5 s16_D5 s16_G6x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x31 : K true s16_T s16_t 5 s16_D5 s16_G6x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x32 : K true s16_T s16_t 5 s16_D5 s16_G6x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x33 : K true s16_T s16_t 5 s16_D5 s16_G6x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x34 : K true s16_T s16_t 5 s16_D5 s16_G6x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x35 : K true s16_T s16_t 5 s16_D5 s16_G6x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x36 : K true s16_T s16_t 5 s16_D5 s16_G6x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x37 : K true s16_T s16_t 5 s16_D5 s16_G6x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x38 : K true s16_T s16_t 5 s16_D5 s16_G6x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x39 : K true s16_T s16_t 5 s16_D5 s16_G6x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x40 : K true s16_T s16_t 5 s16_D5 s16_G6x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x41 : K true s16_T s16_t 5 s16_D5 s16_G6x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x42 : K true s16_T s16_t 5 s16_D5 s16_G6x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x43 : K true s16_T s16_t 5 s16_D5 s16_G6x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x44 : K true s16_T s16_t 5 s16_D5 s16_G6x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x45 : K true s16_T s16_t 5 s16_D5 s16_G6x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x46 : K true s16_T s16_t 5 s16_D5 s16_G6x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x47 : K true s16_T s16_t 5 s16_D5 s16_G6x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x48 : K true s16_T s16_t 5 s16_D5 s16_G6x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x49 : K true s16_T s16_t 5 s16_D5 s16_G6x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x50 : K true s16_T s16_t 5 s16_D5 s16_G6x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x51 : K true s16_T s16_t 5 s16_D5 s16_G6x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x52 : K true s16_T s16_t 5 s16_D5 s16_G6x52 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x53 : K true s16_T s16_t 5 s16_D5 s16_G6x53 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x54 : K true s16_T s16_t 5 s16_D5 s16_G6x54 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x55 : K true s16_T s16_t 5 s16_D5 s16_G6x55 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x56 : K true s16_T s16_t 5 s16_D5 s16_G6x56 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x57 : K true s16_T s16_t 5 s16_D5 s16_G6x57 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x58 : K true s16_T s16_t 5 s16_D5 s16_G6x58 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x59 : K true s16_T s16_t 5 s16_D5 s16_G6x59 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x60 : K true s16_T s16_t 5 s16_D5 s16_G6x60 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C6x61 : K true s16_T s16_t 5 s16_D5 s16_G6x61 = true := by decide +kernel
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LN (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I5 s16_C6x0) (LL s16_B s16_W s16_I5 s16_C6x1)) (LN (LL s16_B s16_W s16_I5 s16_C6x2) (LL s16_B s16_W s16_I5 s16_C6x3))) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x4) (LL s16_B s16_W s16_I5 s16_C6x5)) (LN (LL s16_B s16_W s16_I5 s16_C6x6) (LL s16_B s16_W s16_I5 s16_C6x7)))) (LN (LN (LN (LL s16_B s16_W s16_I5 s16_C6x8) (LL s16_B s16_W s16_I5 s16_C6x9)) (LN (LL s16_B s16_W s16_I5 s16_C6x10) (LL s16_B s16_W s16_I5 s16_C6x11))) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x12) (LL s16_B s16_W s16_I5 s16_C6x13)) (LN (LL s16_B s16_W s16_I5 s16_C6x14) (LL s16_B s16_W s16_I5 s16_C6x15))))) (LN (LN (LN (LN (LL s16_B s16_W s16_I5 s16_C6x16) (LL s16_B s16_W s16_I5 s16_C6x17)) (LN (LL s16_B s16_W s16_I5 s16_C6x18) (LL s16_B s16_W s16_I5 s16_C6x19))) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x20) (LL s16_B s16_W s16_I5 s16_C6x21)) (LN (LL s16_B s16_W s16_I5 s16_C6x22) (LL s16_B s16_W s16_I5 s16_C6x23)))) (LN (LN (LN (LL s16_B s16_W s16_I5 s16_C6x24) (LL s16_B s16_W s16_I5 s16_C6x25)) (LN (LL s16_B s16_W s16_I5 s16_C6x26) (LL s16_B s16_W s16_I5 s16_C6x27))) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x28) (LL s16_B s16_W s16_I5 s16_C6x29)) (LN (LL s16_B s16_W s16_I5 s16_C6x30) (LL s16_B s16_W s16_I5 s16_C6x31)))))) (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I5 s16_C6x32) (LL s16_B s16_W s16_I5 s16_C6x33)) (LN (LL s16_B s16_W s16_I5 s16_C6x34) (LL s16_B s16_W s16_I5 s16_C6x35))) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x36) (LL s16_B s16_W s16_I5 s16_C6x37)) (LN (LL s16_B s16_W s16_I5 s16_C6x38) (LL s16_B s16_W s16_I5 s16_C6x39)))) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x40) (LN (LL s16_B s16_W s16_I5 s16_C6x41) (LL s16_B s16_W s16_I5 s16_C6x42))) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x43) (LL s16_B s16_W s16_I5 s16_C6x44)) (LN (LL s16_B s16_W s16_I5 s16_C6x45) (LL s16_B s16_W s16_I5 s16_C6x46))))) (LN (LN (LN (LN (LL s16_B s16_W s16_I5 s16_C6x47) (LL s16_B s16_W s16_I5 s16_C6x48)) (LN (LL s16_B s16_W s16_I5 s16_C6x49) (LL s16_B s16_W s16_I5 s16_C6x50))) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x51) (LL s16_B s16_W s16_I5 s16_C6x52)) (LN (LL s16_B s16_W s16_I5 s16_C6x53) (LL s16_B s16_W s16_I5 s16_C6x54)))) (LN (LN (LN (LL s16_B s16_W s16_I5 s16_C6x55) (LL s16_B s16_W s16_I5 s16_C6x56)) (LL s16_B s16_W s16_I5 s16_C6x57)) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x58) (LL s16_B s16_W s16_I5 s16_C6x59)) (LN (LL s16_B s16_W s16_I5 s16_C6x60) (LL s16_B s16_W s16_I5 s16_C6x61)))))))
noncomputable def s16_G7x0 : List StP :=[([w270,w4,w6,w5,w18,w42],[0,1,7,3,4,5,6,9,8,28,10,11,2,19,14,108,104,97,98,103]),([w35,w0,w6,w5,w18,w42],[0,1,7,5,14,13,9,2,4,15,22,8,16,35,33,3,40,12,99,107,104,117,109,101]),([w35,w14,w6,w5,w18,w42],[0,1,7,2,5,3,9,8,29,11,15,22,16,33,40,50,14,99,104,133,108,109,100]),([w35,w4,w6,w5,w18,w42],[1,3,7,14,5,9,13,10,8,15,31,16,2,17,19,99,104,109,107,97,103]),([w55,w4,w6,w5,w18,w42],[0,1,3,5,8,11,24,14,10,31,15,2,99,104,109,107,97,103]),([w271,w4,w6,w5,w18,w42],[0,1,7,10,3,2,5,6,27,14,12,31,9,8,11,19,4,108,104,109]),([w99,w4,w6,w5,w18,w42],[0,1,3,5,6,7,8,14,10,31,11,2,99,104,109,107,108,97,103]),([w272,w4,w6,w5,w18,w42],[1,3,4,10,2,5,8,11,9,24,12,15,7,21,99,109,104,101]),([w27,w4,w6,w5,w18,w42],[1,3,4,7,10,8,5,2,12,15,11,40,57,9,99,109,104]),([w59,w4,w6,w5,w18,w42],[0,1,2,3,4,7,10,9,13,15,12,27,49,5,104,109,99,108]),([w132,w4,w6,w5,w18,w42],[0,1,3,4,5,6,7,8,10,2,11,33,9,99,104,108,142,107]),([w4,w60,w6,w30,w18,w42],[0,2,5,21,12,8,1,10,42,9,18,27,31,7,44,48,99,105,121,109,114]),([w4,w6,w183,w5,w18,w42],[0,1,5,6,9,7,8,14,28,10,35,11,2,3,99,108,104,97,103]),([w4,w6,w24,w5,w18,w42],[0,1,2,5,6,7,8,9,10,4,11,12,3,99,108,111])]
noncomputable def s16_G7x1 : List StP :=[([w35,w4,w6,w19,w5,w18,w42],[0,3,7,1,9,8,14,5,18,16,11,25,49,2,17,21,15,22,107,111,109,131,117,99,102]),([w35,w4,w6,w5,w34,w42],[0,1,7,5,43,50,24,8,10,21,15,4,18,51,11,2,3,17,53,99,131,139,100,137]),([w55,w6,w5,w18,w42],[0,1,2,3,5,8,11,9,24,14,22,31,12,15,99,109,101]),([w220,w4,w6,w5,w18,w42],[0,1,31,35,9,7,28,13,5,10,8,15,19,99,107,117,119,97,103,127]),([w17,w4,w67,w6,w5,w18,w42],[0,1,7,10,3,57,14,8,6,11,2,20,19,4,111,108,99,153]),([w99,w6,w5,w18,w42],[0,1,2,3,5,6,7,8,9,14,22,31,11,12,99,109,108,104,111]),([w27,w4,w6,w5,w34,w42],[0,1,7,8,10,43,2,12,4,5,57,15,6,18,3,50,19,99,162,109,111]),([w4,w6,w273,w5,w18,w42],[1,2,3,4,7,10,9,8,5,15,11,12,57,99,109,111]),([w4,w6,w5,w18,w116,w42],[0,1,2,3,4,5,10,11,15,9,57,13,37,7,12,104,99,111,107,128,142,101]),([w4,w6,w5,w18,w91,w42],[0,1,2,3,4,7,10,9,13,15,8,49,5,104,107,117,111,127,99,108])]
noncomputable def s16_G7x2 : List StP :=[([w35,w27,w6,w5,w18,w42],[1,3,7,13,4,10,2,12,5,9,15,8,16,14,40,17,99,111,97]),([w192,w4,w6,w19,w5,w18,w42],[0,2,7,1,31,8,12,5,18,16,11,54,4,25,3,45,55,19,21,22,108,111,109,107,142,99,141]),([w192,w4,w6,w5,w18,w42],[1,2,7,12,5,31,13,10,8,19,4,18,9,15,3,20,24,99,105,109,108,97,103]),([w79,w4,w6,w5,w18,w42],[0,1,2,5,8,11,9,24,29,10,12,15,4,3,105,109,99,108,97,103]),([w274,w4,w6,w5,w18,w42],[1,2,5,6,7,8,12,31,10,18,11,29,3,99,109,105,108,97,100,103]),([w4,w275,w6,w5,w18,w42],[0,1,2,3,5,8,11,9,24,14,10,31,12,15,7,21,29,99,109,105,97,100,103]),([w4,w140,w6,w5,w18,w42],[1,2,7,9,8,5,3,14,10,15,19,11,12,43,31,57,99,109,105,97,103]),([w4,w233,w6,w5,w18,w42],[0,1,2,3,7,9,31,13,15,10,14,54,12,5,105,109,99,107,97,103]),([w4,w227,w6,w5,w18,w42],[0,1,2,5,6,7,8,9,3,10,11,33,48,31,99,105,107,117,115,103]),([w4,w6,w5,w78,w42],[0,1,2,5,6,43,35,7,8,50,10,11,33,99,107,105,117])]
noncomputable def s16_G7x3 : List StP :=[([w188,w4,w6,w5,w18,w42],[0,1,7,2,3,4,5,13,9,10,8,19,33,15,24,14,12,105,99,129,97,103,127]),([w192,w4,w140,w5,w18,w42],[1,2,7,13,9,3,14,10,31,5,12,19,4,18,8,15,20,43,99,109,97]),([w192,w4,w6,w5,w34,w42],[1,2,12,7,8,5,24,31,10,21,15,4,18,19,11,20,43,99,108,97]),([w80,w11,w4,w6,w5,w18,w42],[0,3,1,9,5,7,35,24,27,12,25,31,8,22,39,2,26,11,21,10,104,110,109,99,108,111,127,105,117,112]),([w276,w4,w6,w5,w18,w42],[1,3,4,5,7,8,21,16,22,11,15,2,36,10,99,107,104,103]),([w277,w4,w6,w5,w18,w42],[1,2,5,7,9,8,21,18,10,19,11,12,3,32,99,108,105,97,103]),([w13,w0,w6,w5,w18,w42],[0,1,5,7,27,6,9,28,2,30,10,65,19,11,33,3,14,99,108,105]),([w13,w14,w6,w5,w18,w42],[0,1,5,7,27,6,2,3,9,28,29,10,19,11,33,30,38,99,108,104,97]),([w13,w4,w6,w5,w18,w42],[0,1,5,7,6,10,3,9,27,28,29,19,8,11,2,30,14,99,104,108,109]),([w278,w4,w6,w5,w18,w42],[1,3,5,7,14,10,54,9,27,31,8,19,16,11,2,99,111,109,104,107]),([w17,w67,w6,w5,w18,w42],[0,1,7,22,2,3,57,8,9,14,6,12,11,20,40,65,108,111]),([w222,w4,w6,w5,w18,w42],[0,1,2,5,7,12,4,13,10,8,19,15,3,55,57,99,109,105,108,97,100,103]),([w279,w4,w6,w5,w18,w42],[1,7,8,5,2,3,14,10,12,54,31,19,11,57,9,4,99,109,104,97,103]),([w14,w4,w6,w19,w5,w18,w42],[0,7,8,5,1,21,2,3,29,18,11,25,33,45,38,9,19,14,22,107,108,104,111,118,100]),([w14,w4,w6,w5,w18,w42],[0,1,5,6,7,8,2,3,29,10,11,33,38,9,14,99,104,118,109,100,103]),([w14,w6,w3,w5,w18,w42],[0,1,5,6,7,8,10,38,9,28,2,76,11,33,74,3,14,99,108,105]),([w100,w4,w6,w5,w18,w42],[0,1,3,4,5,7,10,8,54,12,19,11,28,2,99,104,107,163]),([w4,w140,w6,w5,w34,w42],[0,1,2,7,9,8,5,43,57,10,80,15,6,19,12,3,31,99,108]),([w4,w140,w6,w280,w18,w42],[2,7,1,9,8,5,3,10,14,11,19,12,15,43,18,24,99,111,109,103]),([w4,w46,w6,w5,w18,w42],[0,1,2,5,7,9,8,14,10,15,35,19,11,33,3,53,57,99,105,115,129,100,103])]
noncomputable def s16_G7x4 : List StP :=[([w192,w17,w4,w6,w5,w18,w42],[0,1,2,7,8,12,10,11,9,3,5,31,24,99,108,105,109]),([w134,w4,w6,w5,w18,w42],[0,1,2,3,4,7,9,13,15,6,12,25,5,22,63,135,109,107,103,99,108]),([w281,w4,w6,w5,w18,w42],[1,2,3,4,7,10,9,13,24,8,12,6,5,142,111,99,107]),([w20,w4,w6,w5,w18,w42],[1,2,3,4,7,9,13,22,19,8,6,12,5,117,111,99,108,103]),([w106,w4,w6,w5,w18,w42],[0,1,2,3,7,29,10,8,57,12,6,11,14,5,50,9,109,99,111,107,108]),([w4,w28,w6,w18,w42],[0,1,2,5,6,31,35,7,8,9,10,11,12,99,110,117,108,97]),([w4,w6,w21,w5,w18,w42],[1,2,3,4,7,9,8,19,15,11,12,25,5,23,22,109,111,108,103,99,107,129]),([w4,w6,w5,w45,w18,w50,w42],[0,1,2,10,29,5,11,9,24,12,13,4,3,47,7,21,111,109,105,104,119]),([w4,w6,w5,w45,w18,w34,w42],[0,1,2,10,31,11,9,4,57,18,12,24,13,3,5,43,7,21,111,109,105,104,119,124,99,157])]
noncomputable def s16_G7x5 : List StP :=[([w282,w4,w6,w18,w42],[1,2,3,4,5,7,10,21,8,9,19,11,12,99,109,107,105,97,108,111]),([w193,w4,w6,w5,w18,w42],[0,1,2,10,3,5,6,7,14,12,13,31,9,8,15,29,108,111,100,99]),([w17,w99,w4,w6,w5,w18,w42],[0,1,7,8,57,3,14,10,6,11,2,20,5,31,99,109,111,107,108]),([w17,w4,w6,w5,w18,w42],[0,1,2,7,8,10,3,57,9,14,6,11,12,20,5,31,108,111,99,100]),([w205,w4,w6,w5,w18,w42],[0,1,2,3,8,11,9,10,31,21,14,12,6,5,109,99,111,107,108]),([w176,w4,w6,w30,w18,w42],[0,5,21,1,42,2,7,22,48,9,15,10,18,27,11,35,37,31,8,12,117,105,126,107,108,109]),([w4,w6,w5,w18,w40,w42],[0,3,9,7,22,14,15,12,13,8,31,16,10,1,5,107,109,108,119,102,103,127,99,100]),([w67,w6,w5,w18,w42],[0,1,2,3,65,40,7,22,9,6,8,12,11,100,108,111,109])]
noncomputable def s16_G7x6 : List StP :=[([w191,w80,w4,w6,w5,w18,w42],[0,1,3,14,2,5,7,24,8,9,25,10,31,26,12,15,128,111,119,105,112]),([w35,w149,w6,w5,w18,w42],[0,1,3,7,29,13,22,2,12,9,17,8,51,16,14,52,5,19,109,99,111,107]),([w192,w149,w4,w6,w5,w18,w42],[0,1,7,2,31,8,12,19,22,4,11,54,18,10,3,5,17,55,9,24,99,109,111,107]),([w17,w0,w4,w6,w5,w18,w42],[0,1,7,2,57,8,10,14,6,35,11,33,3,30,5,55,9,4,99,108,105,109,153,111]),([w17,w14,w4,w6,w5,w18,w42],[0,1,7,8,57,2,10,3,6,11,33,48,20,5,31,9,14,99,108,105,109,100]),([w17,w99,w6,w5,w18,w42],[0,1,7,8,2,57,3,9,22,14,6,11,12,20,5,31,108,111,99,109,100]),([w94,w4,w6,w5,w18,w42],[0,1,57,9,7,8,10,3,54,28,19,11,48,2,30,31,108,100,119,99]),([w92,w4,w6,w5,w45,w18],[0,1,3,4,10,2,11,5,8,9,24,13,37,26,41,79,119,128,136,111,107,100,144]),([w4,w168,w6,w5,w18,w42],[0,1,2,3,4,7,10,13,12,8,5,9,71,109,99,111,100,108]),([w4,w6,w16,w5,w18,w42],[0,5,6,9,7,10,3,27,28,18,8,11,48,1,2,30,31,108,100,110,113,109,103]),([w4,w6,w283,w5,w18,w42],[0,1,2,57,7,9,31,19,27,22,18,8,11,12,21,29,10,3,108,100,111,99]),([w4,w6,w284,w5,w18,w42],[0,1,2,5,6,7,12,27,48,22,29,9,11,10,3,104,108,109]),([w4,w6,w5,w45,w18,w57,w42],[0,1,3,4,10,5,11,24,13,2,47,7,21,111,119,109,99,105]),([w4,w6,w5,w45,w18,w36,w42],[0,1,3,4,10,9,11,57,19,16,13,2,5,40,79,7,21,119,109,111,99,104,105]),([w6,w5,w45,w18,w57,w42],[0,1,3,29,22,2,5,11,9,24,12,13,47,41,71,111,109,119,101])]
noncomputable def s16_G7x7 : List StP :=[([w35,w17,w4,w6,w5,w18,w42],[0,1,7,3,9,10,14,8,11,16,2,20,5,31,24,50,109,99,111,108,100]),([w192,w17,w4,w5,w18,w42],[0,1,2,7,10,13,12,31,3,20,14,4,55,8,9,18,56,5,24,109,99,111,108]),([w217,w92,w4,w6,w5,w18,w42],[0,3,4,2,8,5,22,9,21,10,1,41,7,23,19,12,110,107,109,143,120,99,119,127,144]),([w13,w4,w6,w22,w5,w18,w42],[0,1,7,3,9,19,27,28,29,10,54,22,8,11,2,30,5,14,99,104,108]),([w147,w4,w60,w6,w5,w18],[1,2,5,6,12,8,3,7,10,31,13,27,15,9,33,34,44,105,108,99,97]),([w177,w4,w6,w5,w18,w42],[0,1,2,3,8,11,9,29,22,21,14,12,6,54,10,5,119,109,99,108]),([w106,w14,w4,w6,w5,w18,w42],[0,1,7,8,57,2,3,29,10,6,11,33,5,38,14,12,99,104,107,109,117,100]),([w4,w285,w6,w5,w18,w42],[1,2,3,4,7,10,9,8,15,11,12,5,109,111,100,108,99,103]),([w4,w6,w22,w5,w18,w42],[0,1,2,3,7,9,29,13,22,19,8,54,14,12,10,5,109,99,111,108,107]),([w4,w6,w5,w18,w36,w34,w42],[0,1,7,10,31,9,57,8,6,4,18,16,11,2,3,53,19,71,127,99,111,107,108,109,119,124,157])]
noncomputable def s16_G7x8 : List StP :=[([w80,w26,w4,w6,w5,w18,w42],[0,2,12,5,7,31,8,19,14,57,9,1,3,26,32,11,21,110,112,99,109,107,108,111,127,104,119]),([w26,w149,w4,w6,w18,w42],[0,7,8,1,31,14,57,2,22,12,54,19,11,10,42,5,17,9,107,147,99,105,108,109]),([w26,w4,w105,w6,w18,w42],[0,5,7,21,31,14,8,2,10,19,11,33,1,39,9,35,107,108,99,110,117,114]),([w26,w4,w6,w21,w18,w42],[0,2,7,9,8,31,14,19,1,15,11,12,25,42,5,23,22,108,129,147,107,99,103,105,109]),([w26,w4,w6,w45,w18,w42],[0,2,1,31,10,14,5,11,9,57,29,12,19,42,47,7,21,105,109,114,110,99,107,108]),([w26,w4,w6,w18,w34,w42],[0,2,7,9,1,10,57,8,31,4,11,12,21,5,43,18,14,108,99,105,107,114]),([w14,w4,w6,w156,w18,w42],[0,5,21,7,1,8,2,3,10,29,11,33,38,75,35,99,104,118,109,103])]
noncomputable def s16_G7x9 : List StP :=[([w26,w17,w4,w6,w18,w42],[0,2,7,8,1,10,57,9,14,11,12,21,42,5,31,55,108,99,147,105,107]),([w26,w4,w6,w18,w36,w42],[0,7,1,31,10,14,57,9,8,54,19,11,42,2,5,40,107,99,151,108,117,114]),([w2,w4,w6,w5,w45,w18,w42],[0,3,4,5,11,9,10,24,12,13,1,2,47,7,36,21,110,109,119,99,105,108,111,117]),([w176,w4,w6,w5,w18,w34,w42],[0,1,2,7,31,57,22,9,29,13,6,18,27,4,10,3,37,5,43,8,12,157,105,111,108,128,124,107,104,109,127])]
noncomputable def s16_G7x10 : List StP :=[([w26,w0,w4,w6,w18,w42],[0,5,7,2,8,21,1,10,14,19,11,33,4,31,9,64,35,99,107,105,114]),([w26,w14,w4,w6,w18,w42],[0,5,7,8,21,2,1,10,31,19,11,33,29,42,38,9,14,99,105,108,129,118]),([w26,w4,w6,w3,w18,w42],[0,5,7,8,21,1,10,9,14,12,19,11,4,2,31,38,35,108,99,105]),([w4,w60,w6,w5,w18,w34,w42],[0,1,2,12,57,8,10,31,6,9,18,27,3,5,43,7,44,29,105,108,99,111,142,127]),([w4,w6,w5,w18,w286,w42],[0,1,2,31,7,9,14,10,24,8,11,18,12,6,5,142,99,107,105,109,127])]
noncomputable def s16_G7x11 : List StP :=[([w26,w4,w140,w6,w18,w42],[0,2,7,9,8,5,1,10,14,15,19,11,12,42,43,31,57,99,105,108,109,129]),([w2,w4,w60,w6,w5,w18,w42],[0,5,6,3,8,9,10,31,12,27,15,1,2,7,36,44,14,108,99,119,121,109,111]),([w4,w12,w6,w5,w45,w18,w42],[2,1,31,5,11,24,10,28,4,13,9,14,42,3,47,7,21,105,109,99,107,104,119,142,136,114]),([w4,w6,w5,w18,w51,w42],[0,1,2,3,4,5,6,12,10,9,7,108,124,128,105,117,99,111,142]),([w4,w6,w5,w18,w61,w42],[0,1,2,3,4,7,10,9,21,8,12,6,5,11,99,124,111,127,107,164]),([w4,w6,w30,w18,w36,w42],[0,7,1,42,10,35,57,9,54,8,18,11,2,5,40,31,117,99,109,166,107,108,126])]
noncomputable def s16_G7x12 : List StP :=[([w26,w27,w4,w6,w18,w42],[0,7,8,1,31,10,5,4,2,12,15,14,11,42,40,57,9,99,147,107,105,109]),([w4,w60,w6,w208,w5,w18],[0,2,5,6,1,8,3,7,12,31,27,9,11,33,66,69,78,44,108,134,121,145,110]),([w4,w60,w6,w5,w18,w36,w42],[0,1,3,8,57,9,10,31,6,27,19,16,2,5,40,7,44,14,119,99,107,109,105,108,117,128,127,145]),([w4,w6,w30,w45,w18,w42],[0,2,1,42,10,5,11,57,12,35,9,18,31,47,7,21,109,105,126,99,108,117,114])]
noncomputable def s16_G7x13 : List StP :=[([w216,w80,w4,w6,w5,w18,w42],[0,1,2,3,12,4,25,5,7,24,8,33,10,9,26,11,14,21,128,111,105,104,119]),([w107,w4,w6,w5,w18,w42],[0,1,3,5,8,24,10,12,29,27,21,28,2,64,14,99,104,109,149,107,98]),([w287,w4,w6,w5,w18,w42],[1,3,4,5,7,10,21,8,16,28,19,11,2,142,104,107]),([w123,w4,w6,w5,w18,w42],[0,1,2,5,8,9,24,14,10,27,21,35,33,4,3,72,7,105,99,109,129,103,97,100]),([w288,w4,w6,w5,w18,w42],[1,2,5,7,9,8,21,35,10,19,11,12,3,62,99,108,105,97,100]),([w63,w4,w6,w18,w42],[0,1,2,3,4,5,7,10,21,8,9,19,11,12,99,110,103,107,108,97]),([w135,w4,w6,w5,w18,w42],[0,1,5,6,2,3,8,9,29,10,27,33,7,14,12,105,99,109,128,103,97]),([w4,w6,w30,w18,w34,w42],[0,2,7,1,10,9,57,18,8,11,12,21,42,5,31,80,108,99,105,109,117,126,167])]
noncomputable def s16_G7x14 : List StP :=[([w80,w4,w6,w5,w45,w18],[0,1,2,3,4,10,11,9,7,8,5,24,14,12,25,13,26,47,111,109,97]),([w17,w4,w6,w5,w18,w36,w42],[0,1,7,10,3,9,14,8,57,6,16,11,2,31,55,19,71,111,99,109,153,108,127]),([w17,w4,w5,w18,w34,w42],[0,1,10,2,7,9,8,3,31,57,14,6,4,18,11,12,20,43,108,111,97]),([w0,w4,w60,w5,w18,w42],[0,1,5,6,3,2,8,14,10,31,27,35,33,4,38,72,64,70,99,119,145,129,98]),([w149,w4,w6,w5,w18,w34,w42],[0,1,7,2,31,22,12,8,57,4,6,18,11,10,3,53,50,9,19,111,99,109,157,108]),([w75,w4,w6,w5,w18,w34,w42],[0,1,7,2,31,57,22,8,4,6,18,10,11,33,43,9,19,14,108,99,157,119,127,105])]
noncomputable def s16_G7x15 : List StP :=[([w248,w4,w6,w5,w18,w42],[0,1,2,12,5,3,4,7,24,8,10,15,9,11,14,21,99,105,111,97,103,127,124]),([w289,w4,w6,w5,w18,w42],[1,2,5,7,9,8,24,48,10,11,12,21,35,3,62,105,108,99,126]),([w26,w4,w6,w115,w18,w42],[0,2,5,12,21,31,14,8,1,19,9,27,42,7,25,69,110,108,105,107,99,121]),([w4,w60,w6,w19,w5,w18,w42],[0,2,1,5,3,8,12,21,18,16,31,25,27,45,7,19,44,14,22,108,111,99,145,121,119]),([w4,w6,w5,w25,w18,w42],[0,1,2,5,6,7,12,18,8,9,11,25,3,22,108,111,107,125,99,98,103]),([w4,w6,w5,w18,w90],[0,1,2,3,4,5,6,7,8,9,10,11,107,119,117,100,123])]
noncomputable def s16_G7x16 : List StP :=[([w35,w4,w6,w5,w18,w34,w42],[0,1,7,31,9,10,13,8,4,18,16,2,3,5,43,50,24,99,127,108,111,109,100,104,107,131,137,138,125]),([w55,w6,w5,w45,w18,w42],[0,1,3,29,2,22,9,11,5,24,12,14,13,47,8,15,109,111,104,99,100]),([w13,w4,w6,w5,w18,w197,w42],[0,1,7,10,3,9,29,28,19,13,27,54,8,30,5,4,99,104,108,109]),([w151,w4,w60,w6,w18,w42],[0,2,5,12,21,1,3,8,10,31,9,19,27,7,44,14,105,99,108,128,121]),([w14,w6,w5,w18,w36,w42],[0,1,7,3,29,40,6,8,2,9,22,16,33,11,5,14,12,156,100,107,117,111,108,99]),([w27,w4,w6,w5,w18,w34,w42],[0,1,7,10,31,2,8,12,4,11,18,3,5,43,57,9,71,111,99,109]),([w132,w4,w6,w5,w18,w34,w42],[0,1,7,10,31,57,2,8,4,6,18,11,33,3,5,43,9,99,108,104,111,127,107]),([w4,w168,w6,w5,w42],[0,1,2,3,4,5,6,7,8,12,10,11,99,109,107,105,111,100]),([w4,w6,w150,w5,w18,w42],[0,1,2,3,5,6,12,29,22,27,9,10,7,104,108,99,142,109]),([w4,w6,w5,w18,w197,w42],[0,1,3,4,9,7,28,10,13,19,8,54,5,99,108,104,142,141,127]),([w6,w5,w18,w57,w42],[0,1,2,3,29,5,77,41,12,22,73,9,11,107,111,100,109,123])]
noncomputable def s16_G7x17 : List StP :=[([w35,w17,w4,w6,w5,w42],[0,1,7,8,3,14,50,10,24,5,21,15,16,11,2,43,19,99,111,109,100,131]),([w35,w4,w6,w5,w45,w18,w42],[0,1,3,4,10,9,11,5,14,16,13,2,47,17,7,19,15,104,109,111,136,105,119,100]),([w55,w4,w6,w5,w45,w18,w42],[0,1,3,4,10,5,11,24,14,13,2,47,8,15,111,104,109,136,105,107]),([w192,w4,w6,w5,w18,w36,w42],[0,1,7,31,9,10,13,19,8,4,54,18,16,2,3,5,40,55,24,99,127,107,111,109,105,108,117]),([w26,w92,w4,w6,w5,w18,w42],[0,5,6,2,8,31,9,14,19,1,3,32,41,7,12,107,99,110,120,109,111,119]),([w26,w4,w60,w6,w18,w42],[0,2,5,12,21,8,1,10,31,9,19,27,42,7,14,68,105,99,108,129,121,126]),([w17,w4,w140,w6,w5,w42],[1,2,7,8,9,5,3,57,14,10,19,6,12,15,20,43,99,108,97]),([w2,w4,w140,w6,w5,w18,w42],[0,7,8,5,3,9,10,14,15,12,19,11,1,2,43,31,57,36,108,109,99,158,117]),([w176,w4,w140,w6,w5,w18,w42],[1,2,7,3,5,9,27,15,22,14,48,19,11,10,37,43,31,57,8,12,99,111,107,160,117,104,108,109]),([w4,w140,w6,w5,w18,w36,w42],[0,1,7,3,9,10,14,8,19,54,16,11,2,5,40,31,53,57,111,99,109,160,107,117])]
noncomputable def s16_G7x18 : List StP :=[([w192,w4,w6,w5,w18,w34,w42],[0,1,2,7,12,10,13,31,8,9,4,18,105,108,99,109,142]),([w13,w4,w6,w5,w45,w18,w42],[0,1,10,3,9,29,5,11,19,28,57,13,2,30,47,7,14,21,104,108,109,105,117,122,110,100,136]),([w282,w4,w140,w6,w18,w42],[2,7,9,8,1,5,3,14,10,15,19,11,12,43,31,57,99,111,152]),([w17,w27,w4,w6,w5,w42],[1,7,8,10,3,5,2,57,14,12,15,6,40,43,55,50,99,109,100]),([w0,w4,w6,w5,w45,w18,w42],[0,1,2,14,5,11,10,24,4,33,35,13,3,30,47,9,7,21,119,105,109,107,117,99,110,111]),([w14,w4,w6,w5,w45,w18,w42],[0,1,2,3,5,11,24,29,10,33,13,47,38,9,7,14,21,104,105,109,107,117,110,111,100]),([w14,w4,w6,w5,w18,w73,w42],[0,1,7,2,3,57,8,29,10,6,11,33,5,38,9,4,99,104,107,117,109,100,161]),([w27,w6,w5,w18,w36,w42],[0,1,3,4,7,10,13,2,12,40,9,77,8,16,5,57,111,100,109]),([w4,w140,w6,w5,w18,w34,w42],[0,1,2,7,9,8,10,11,12,3,5,31,57,105,108,99,109,142]),([w4,w140,w5,w18,w34,w42],[0,1,2,7,9,10,13,3,31,14,43,80,4,18,8,12,5,57,111,108,99,109]),([w4,w60,w6,w5,w18,w61,w42],[0,1,2,12,21,3,8,10,31,9,27,6,5,7,44,29,105,99,111,108,128,164]),([w4,w6,w115,w5,w18,w42],[0,1,2,3,4,5,6,12,8,9,27,69,7,25,110,108,105,107,121,99,109,103]),([w4,w6,w3,w5,w45,w18,w42],[0,1,10,14,9,5,11,24,28,4,35,13,2,3,47,38,7,21,119,99,108,109,117,104,105,110,111,136]),([w4,w6,w5,w18,w170,w42],[0,1,2,3,4,5,10,21,12,13,9,19,7,109,110,107,108]),([w4,w6,w5,w18,w73,w42],[0,1,2,3,4,7,10,9,57,8,6,11,33,5,99,104,127,161,107,157,108,105,98])]
noncomputable def s16_G7x19 : List StP :=[([w192,w17,w4,w6,w5,w42],[0,1,2,7,8,12,5,24,20,10,21,55,19,11,15,56,3,31,99,108]),([w192,w4,w6,w5,w45,w18,w42],[0,1,2,31,11,10,12,5,4,19,18,9,13,3,20,47,7,24,15,105,109,99,124,104,119,136,141]),([w79,w4,w6,w5,w45,w18,w42],[0,1,2,5,11,9,24,29,10,12,13,4,3,47,8,15,109,105,99,124,104,119,136]),([w0,w4,w6,w5,w18,w34,w42],[0,1,7,2,57,10,4,8,6,11,33,5,31,53,9,14,65,99,108,105,109,142,127,124,157]),([w14,w4,w6,w5,w18,w34,w42],[0,1,7,2,57,8,10,31,6,18,11,33,29,3,5,43,38,9,4,99,108,105,109,142,127]),([w4,w6,w5,w18,w78,w42],[0,1,2,31,35,7,10,9,13,8,33,5,99,107,105,117,127,108]),([w4,w6,w5,w18,w50,w42],[0,1,2,5,6,7,12,10,29,13,9,4,3,8,44,108,111,124,99,107]),([w4,w6,w5,w18,w34,w42],[0,1,2,7,9,10,31,57,8,6,4,18,11,12,3,5,43,108,111,99,124,157])]
noncomputable def s16_G7x20 : List StP :=[([w192,w4,w6,w119,w18,w42],[0,2,7,12,1,5,31,8,11,10,19,4,18,9,15,20,14,21,99,105,108,106,129]),([w192,w4,w6,w30,w18,w42],[0,2,7,5,12,1,10,18,11,8,19,9,15,42,20,31,24,99,105,106,108,109]),([w63,w14,w4,w6,w18,w42],[0,5,7,8,21,1,2,3,10,29,19,11,33,38,9,14,99,104,108,129,118]),([w4,w140,w6,w30,w18,w42],[0,2,7,5,9,8,1,10,42,15,35,19,11,12,57,18,14,80,109,99,105])]
noncomputable def s16_G7x21 : List StP :=[([w192,w4,w6,w290,w18,w42],[2,7,1,5,31,11,12,10,9,8,19,4,18,15,42,20,24,99,105,109,142,103,106]),([w291,w80,w4,w6,w5,w18,w42],[0,2,3,1,35,28,5,10,7,24,8,31,9,26,11,21,25,128,111,109,104,105,110,119,135]),([w13,w4,w6,w30,w18,w42],[0,5,7,21,1,10,9,27,42,12,19,18,8,11,48,2,30,31,35,108,99,105,109]),([w0,w4,w6,w30,w18,w42],[0,5,7,21,2,1,10,8,35,11,33,42,30,9,14,99,117,105,109,126]),([w14,w4,w6,w30,w18,w42],[0,5,21,7,8,2,1,10,42,18,11,33,48,31,9,76,35,99,105,118,109]),([w4,w6,w3,w30,w18,w42],[0,5,21,7,1,10,8,9,35,12,11,42,2,76,14,108,99,105]),([w4,w6,w119,w18,w42],[0,1,2,5,31,7,9,8,21,10,14,18,19,11,12,99,110,103,107,108,97])]
noncomputable def s16_G7x22 : List StP :=[([w4,w203,w6,w5,w18],[0,1,2,3,4,5,6,7,8,9,10,11,33,99,107,105,117]),([w4,w292,w6,w5,w18,w42],[1,2,5,7,9,8,24,14,10,48,15,12,3,111,99,97,103]),([w4,w60,w6,w130,w18,w42],[0,2,5,21,1,12,3,8,10,31,9,27,78,44,48,105,99,121,109,103])]
noncomputable def s16_G7x23 : List StP :=[([w35,w4,w6,w30,w18,w42],[0,7,1,42,5,9,35,10,11,8,15,18,2,31,17,19,99,102,109,140,117]),([w26,w176,w4,w6,w18,w42],[0,5,1,31,2,7,15,9,22,14,57,27,29,11,10,42,37,8,12,107,105,114,108,117]),([w17,w176,w4,w6,w5,w18,w42],[0,1,2,7,3,57,22,9,27,14,6,48,11,10,20,37,5,31,8,12,111,153,99,104,108,154,107,124]),([w293,w4,w6,w5,w18,w42],[0,1,2,5,6,7,8,9,48,10,29,11,33,3,99,104,107,117,109,97,103]),([w294,w4,w6,w5,w18,w42],[1,2,5,6,7,8,9,3,10,18,11,12,48,31,32,99,108,105,97,103]),([w27,w4,w6,w30,w18,w42],[0,7,1,42,10,8,5,2,12,15,35,18,11,40,31,57,9,109,99,105]),([w4,w295,w6,w5,w18,w42],[1,2,5,7,9,8,21,3,10,35,19,11,12,31,62,109,99,105,97,103]),([w4,w60,w3,w5,w18,w42],[0,1,5,6,10,38,28,8,3,14,27,31,35,4,2,72,48,99,119,108,142])]
noncomputable def s16_G7x24 : List StP :=[([w192,w26,w4,w6,w18,w42],[0,2,7,12,5,8,1,11,10,31,19,4,9,15,55,18,24,14,99,105,108,129,106]),([w217,w80,w4,w6,w5,w18,w42],[2,3,14,12,7,22,5,8,57,31,9,10,1,23,19,11,21,58,109,110,111,127]),([w13,w26,w4,w6,w18,w42],[0,5,7,1,10,21,8,9,31,19,27,12,11,29,42,2,14,64,108,99,105]),([w26,w4,w6,w18,w42],[2,5,7,9,8,21,1,10,31,14,19,11,12,42,99,110,103,107,108,114,97]),([w151,w4,w6,w18,w42],[1,2,3,4,5,7,10,21,8,9,19,11,12,99,110,103,107,108,114,97]),([w149,w4,w60,w6,w5,w18,w42],[0,1,2,57,3,8,12,31,6,22,27,19,10,5,17,9,7,44,14,99,111,107,109,108,128,145]),([w149,w4,w6,w30,w18,w42],[0,7,1,42,2,57,8,22,54,18,12,35,10,11,5,31,17,9,109,99,107,159,108,117]),([w296,w4,w6,w5,w18,w42],[1,2,3,4,5,12,21,22,27,13,9,19,7,117,110,99,108])]
noncomputable def s16_G7x25 : List StP :=[([w17,w4,w60,w6,w5,w18,w42],[0,1,2,57,8,12,10,3,6,9,27,20,5,31,7,14,70,108,99,111,109,124]),([w17,w4,w6,w30,w18,w42],[0,2,7,1,10,8,57,42,9,35,11,12,21,20,5,18,14,108,109,99,105,117]),([w205,w4,w60,w6,w5,w18,w42],[0,1,2,3,8,9,21,10,31,12,27,6,5,44,11,14,105,99,111,108,109,128,124]),([w2,w14,w6,w5,w18,w42],[0,5,7,8,6,3,29,67,2,9,12,15,11,33,1,16,64,108,104,118,107,142]),([w4,w6,w5,w18,w51,w34,w42],[0,1,2,12,10,31,57,6,4,9,18,3,5,43,7,108,124,99,157,105,111,127])]
noncomputable def s16_G7x26 : List StP :=[([w35,w26,w4,w6,w18,w42],[0,7,1,31,14,10,5,9,8,11,15,42,2,17,19,99,107,130,103,102]),([w35,w4,w6,w54,w5,w18,w42],[3,7,14,5,9,8,15,16,11,31,1,17,12,21,99,107,104,102]),([w192,w2,w4,w6,w5,w18,w42],[0,7,5,31,9,10,8,15,12,18,11,4,19,1,2,3,20,24,36,108,99,106,111,104,127]),([w192,w176,w4,w6,w5,w18,w42],[1,2,7,5,31,15,9,13,22,29,18,19,27,4,10,3,20,37,8,24,12,99,141,104,107,109,117,105,108,111,127,124])]
noncomputable def s16_G7x27 : List StP :=[([w217,w4,w60,w6,w5,w18,w42],[0,2,12,5,22,21,3,8,31,9,27,10,1,7,23,19,44,14,108,110,109,145,121,99,127,105,119,146]),([w26,w14,w4,w6,w5,w18,w42],[0,5,7,8,6,2,31,19,11,33,29,1,3,32,38,9,14,129,108,105,118,99,107,109,117]),([w26,w27,w4,w6,w5,w18,w42],[0,7,8,5,2,31,12,15,4,14,11,1,3,40,32,57,9,109,107,99,150,142]),([w26,w4,w140,w6,w5,w18,w42],[2,7,9,8,5,15,14,19,11,12,1,3,43,31,57,62,129,108,99,105,106,109]),([w147,w27,w4,w6,w5,w18,w42],[1,10,3,7,2,5,15,12,13,31,33,34,40,57,9,8,14,99,111,108,105,107,109,128]),([w218,w4,w6,w5,w18,w42],[0,1,2,3,5,29,10,6,7,9,33,15,13,8,105,104,109,128,107]),([w4,w60,w6,w5,w45,w18],[0,1,2,3,11,5,8,9,24,10,31,27,12,13,34,26,44,128,136,111,108,105,146]),([w4,w6,w5,w18,w51],[0,1,2,3,4,5,6,7,8,9,10,11,12,108,142,124])]
noncomputable def s16_G7x28 : List StP :=[([w80,w4,w6,w5,w18,w36,w42],[0,1,3,14,10,9,7,57,8,19,25,31,16,2,5,40,11,21,60,111,119,127,99,105,109,110]),([w26,w92,w4,w6,w18,w42],[0,5,21,1,10,31,14,2,8,9,19,42,41,7,12,99,110,114,107,120]),([w147,w149,w4,w6,w5,w18,w42],[0,1,2,57,3,7,22,31,12,54,33,13,19,10,34,5,17,9,8,14,119,111,105,108,99,107,109,128]),([w92,w4,w6,w30,w18,w42],[0,5,21,1,42,10,35,2,8,9,18,31,41,7,12,99,120,126,109]),([w4,w6,w5,w18,w90,w42],[0,1,2,3,4,5,6,10,9,7,12,81,119,107,117,111,99,123,108]),([w4,w6,w5,w18,w108,w42],[0,1,2,3,4,7,10,9,21,8,6,54,5,79,11,119,99,111,127,108,165,100])]
noncomputable def s16_G7x29 : List StP :=[([w80,w4,w12,w6,w5,w18,w42],[2,1,31,5,7,28,24,14,10,8,9,25,59,42,3,26,11,21,105,109,107,99,111,127,114,104,119,142]),([w80,w4,w6,w5,w18,w34,w42],[0,1,2,12,31,7,10,57,8,25,4,9,18,24,3,5,43,11,21,111,127,124,99,104,109,110,119]),([w4,w6,w5,w18,w246,w42],[0,1,3,4,9,7,10,12,19,11,8,6,16,5,117,99,108,104,109,103,127])]
noncomputable def s16_G7x30 : List StP :=[([w260,w4,w6,w5,w18,w34],[0,1,2,9,7,31,24,10,8,21,4,18,11,34,26,43,108,111,124,127,104,105,119]),([w35,w80,w4,w6,w5,w18,w42],[0,1,3,14,9,7,5,10,8,25,31,16,2,26,17,19,11,15,111,127,104,112,105,107,110]),([w192,w80,w4,w6,w5,w18,w42],[0,1,2,12,31,7,5,8,10,19,25,4,18,9,3,20,26,24,11,15,105,111,127,112,104,108,110,119]),([w26,w147,w4,w6,w18,w42],[0,2,5,1,10,21,12,7,31,15,33,9,11,42,8,14,66,108,105,99]),([w0,w11,w6,w5,w18,w42],[0,5,7,6,1,64,27,9,2,12,35,22,11,33,65,3,16,67,99,108,104,117,97]),([w14,w11,w6,w5,w18,w42],[0,5,6,7,27,1,2,3,9,29,12,22,11,33,64,67,75,76,99,108,104,97]),([w92,w4,w6,w208,w5,w18],[0,3,5,6,4,8,1,2,7,9,48,11,69,73,12,78,107,134,119,120,143,110]),([w4,w6,w5,w18,w118,w42],[0,2,31,7,22,14,12,19,13,15,8,18,9,10,1,5,45,108,129,107,109,110,103,106,99,127])]
noncomputable def s16_G7x31 : List StP :=[([w35,w4,w6,w297,w18,w42],[3,7,4,1,11,9,5,10,8,14,15,16,39,17,19,99,104,109,117,103,102]),([w192,w4,w6,w208,w5,w18,w42],[0,2,1,7,5,31,28,15,9,11,4,18,19,3,20,46,8,24,25,108,105,106,134,104,107,109,135,127,141]),([w211,w4,w6,w5,w18,w42],[0,1,2,3,5,14,12,15,22,7,57,27,31,9,10,8,104,109,99,108,111]),([w4,w140,w6,w208,w5,w18,w42],[2,1,7,3,5,9,15,35,33,11,14,19,46,43,31,57,8,25,108,111,135,134,104,107,109,160]),([w4,w6,w263,w5,w18,w42],[0,1,2,3,5,6,14,12,8,25,10,31,9,27,7,111,108,105,109,99,107])]
noncomputable def s16_G7x32 : List StP :=[([w35,w217,w4,w6,w5,w18,w42],[0,3,7,14,13,9,22,5,8,31,16,10,49,1,2,17,23,21,15,109,107,127,111,108]),([w26,w219,w4,w6,w18,w42],[0,5,7,8,21,31,14,2,1,22,19,11,33,42,9,10,67,99,107,110]),([w14,w4,w6,w208,w5,w18,w42],[0,5,6,1,7,2,3,29,33,48,11,46,38,9,8,14,25,104,108,135,107,109,118]),([w4,w6,w54,w18,w42],[0,1,3,4,5,9,7,10,21,8,12,16,11,15,99,110,103,107,108])]
noncomputable def s16_G7x33 : List StP :=[([w35,w4,w6,w54,w18,w42],[0,3,7,14,1,5,9,10,8,11,15,31,16,17,45,12,99,104,107,102,127]),([w35,w4,w6,w208,w5,w18,w42],[0,3,1,7,5,9,35,15,31,11,16,2,46,17,8,19,25,104,107,131,102,134,105,109,135,100,127,101]),([w80,w2,w4,w6,w5,w18,w42],[0,3,14,5,7,9,10,8,24,12,31,1,2,26,36,11,21,110,119,111,112,99,108,109,127,105]),([w267,w4,w6,w5,w18,w42],[0,1,2,3,4,5,12,21,8,25,59,19,9,7,110,111,107,99,108,112]),([w27,w4,w6,w208,w5,w18,w42],[0,3,4,1,7,2,5,15,28,11,48,12,46,40,57,9,8,25,107,111,135,134,162,105,109]),([w92,w4,w6,w19,w5,w18,w42],[0,3,4,1,5,2,8,21,16,18,9,25,45,41,7,19,12,22,107,111,99,143,120,119]),([w4,w226,w6,w5,w18,w42],[0,1,2,3,4,5,6,12,10,8,9,7,110,119,108,99,109,120]),([w4,w6,w228,w5,w18,w42],[0,1,2,3,4,5,6,12,10,8,9,7,99,119,107,117]),([w4,w6,w5,w18,w236,w42],[0,1,2,3,4,5,10,54,11,12,24,33,9,13,7,105,99,111,107,128,142]),([w4,w6,w5,w18,w298,w42],[1,2,3,4,7,10,9,13,15,8,54,12,5,105,108,142,111,127,99,107])]
noncomputable def s16_G7x34 : List StP :=[([w192,w217,w4,w6,w5,w18,w42],[0,2,7,12,13,31,22,5,8,54,4,18,9,10,1,3,23,19,21,55,109,108,127,107,110]),([w147,w4,w6,w30,w18,w42],[0,2,5,21,1,10,7,42,33,9,15,18,11,34,31,8,48,108,105,99]),([w249,w4,w6,w5,w18,w42],[0,1,2,3,5,14,10,12,54,7,24,31,9,59,8,105,109,99,107,111]),([w4,w203,w6,w5,w18,w42],[0,1,2,3,4,5,6,10,33,9,7,105,107,99,117,109])]
noncomputable def s16_G7x35 : List StP :=[([w216,w4,w6,w5,w18,w42],[0,1,2,3,4,5,6,7,8,9,25,33,10,11,14,15,108,111,124,127,99,105,107]),([w254,w80,w4,w6,w5,w18,w42],[0,1,3,2,14,25,5,7,24,9,8,10,48,31,26,11,12,21,128,111,104,105]),([w80,w4,w6,w30,w18,w42],[0,2,1,42,5,7,12,57,35,10,8,25,9,18,26,31,11,21,105,109,112,128,148,99,108,117,114])]
noncomputable def s16_G7x36 : List StP :=[([w192,w4,w6,w119,w5,w18,w42],[2,7,12,5,31,8,19,18,11,4,9,15,1,20,14,21,129,108,99,105,106]),([w299,w4,w6,w5,w18,w42],[0,1,5,6,10,3,2,7,8,9,29,54,11,12,27,14,33,99,108,104,109]),([w63,w14,w4,w6,w5,w18,w42],[0,5,7,8,6,2,3,29,19,11,33,1,38,9,14,129,108,104,118,107]),([w161,w4,w6,w5,w18,w42],[0,1,3,5,6,7,8,33,29,10,11,2,14,74,99,104,108,142,109,97,98,103]),([w219,w4,w6,w5,w18,w42],[1,3,4,5,6,7,8,2,22,11,33,9,67,10,99,107,104,103]),([w4,w6,w223,w5,w18,w42],[0,2,5,6,7,22,8,3,9,35,11,12,10,1,31,109,108,107,104,110,97,100,103])]
noncomputable def s16_G7x37 : List StP :=[([w35,w26,w4,w6,w5,w18,w42],[0,7,5,9,31,8,14,15,11,16,1,2,3,32,17,19,99,107,102,111,105,100,127]),([w35,w147,w4,w6,w5,w18,w42],[0,1,3,7,5,9,10,15,13,31,16,2,34,17,8,19,14,99,111,108,105,107,109,128,127,119,100,132,116]),([w80,w26,w4,w6,w18,w42],[0,2,12,1,31,14,5,7,10,8,57,25,9,19,42,26,11,21,105,147,110,114,112,99,107,108]),([w26,w4,w6,w5,w45,w18,w42],[0,2,5,11,31,9,19,4,13,57,12,14,1,3,32,47,7,21,109,110,142,99,107,104,111,119]),([w4,w6,w23,w5,w18,w42],[0,1,5,6,9,7,8,35,28,22,11,2,3,76,10,99,108,104,97,103]),([w4,w6,w300,w5,w18,w42],[1,2,5,6,7,8,9,10,14,35,11,12,4,3,99,108,119]),([w4,w6,w5,w18,w51,w34],[0,1,2,9,7,10,31,57,8,6,4,18,11,12,3,5,43,108,127,124])]
noncomputable def s16_G7x38 : List StP :=[([w192,w26,w4,w6,w5,w18,w42],[2,7,12,5,8,19,31,11,4,9,15,1,32,55,18,24,14,129,108,99,105,106,109]),([w147,w0,w4,w5,w18,w42],[0,1,5,10,2,7,54,3,14,31,33,13,19,35,4,38,8,48,119,105,108,142,98]),([w147,w4,w6,w5,w18,w36,w42],[0,1,10,3,7,57,9,31,54,13,19,16,2,34,5,40,8,14,119,99,108,109,105,107,127,156,111,128,123]),([w147,w4,w3,w5,w18,w42],[1,10,5,54,3,38,72,14,28,31,13,19,35,4,2,34,8,74,119,108,98]),([w301,w4,w6,w5,w18,w42],[1,2,3,4,5,10,21,12,59,9,19,13,7,142,105,99,107]),([w4,w6,w302,w5,w18,w42],[1,2,5,6,7,8,9,14,25,48,10,11,12,3,111,108,99,107]),([w4,w6,w5,w265,w18,w42],[0,1,2,5,6,7,12,48,13,9,35,3,8,44,25,135,108,107,97,99,109,103])]
noncomputable def s16_G7x39 : List StP :=[([w217,w14,w4,w6,w5,w18,w42],[0,7,2,3,5,22,8,21,29,13,10,33,1,38,9,23,19,14,108,107,109,118,104,110,127]),([w26,w4,w60,w6,w5,w18,w42],[0,2,5,12,6,8,31,19,9,27,1,3,32,7,14,68,129,108,99,121,105,109,135]),([w151,w4,w60,w6,w5,w18,w42],[0,2,5,12,6,3,8,31,19,9,27,1,7,44,14,128,108,99,121,105]),([w17,w92,w4,w6,w5,w18,w42],[0,1,10,3,57,14,2,8,6,9,20,5,31,41,7,12,111,99,119,143,155,107]),([w147,w92,w4,w6,w5,w18],[0,1,5,6,8,3,10,2,7,9,31,13,15,14,12,72,73,99,128,105,107,143,104,100]),([w11,w4,w6,w5,w45,w18,w42],[0,3,4,1,9,5,11,24,22,13,12,35,39,2,47,7,21,10,104,109,117,136,105,108,110]),([w92,w4,w6,w5,w18,w34,w42],[0,1,10,31,57,2,8,9,6,4,18,3,5,43,41,7,12,99,124,108,111,107,117,109,119,127,143]),([w4,w148,w6,w5,w18,w42],[0,1,2,3,4,5,6,12,10,8,9,7,111,107,104,109,99,108])]
noncomputable def s16_G7x40 : List StP :=[([w191,w4,w6,w5,w18,w42],[0,1,3,14,5,2,7,24,8,9,10,15,31,11,12,21,99,104,111,97,103,127,119]),([w303,w4,w6,w5,w18,w42],[1,3,4,5,7,8,24,33,22,11,21,28,2,10,61,99,135,107,98]),([w26,w4,w6,w18,w118,w42],[0,2,7,12,31,14,19,8,11,22,15,9,10,1,5,45,18,108,129,107,110,99,103,106]),([w304,w4,w6,w5,w18,w42],[1,3,4,5,7,10,8,24,12,33,15,2,111,99,107,109]),([w4,w6,w5,w18,w269,w42],[0,1,2,3,4,7,10,9,15,8,11,6,12,5,135,107,108,99,109,127,103])]
noncomputable def s16_G7x41 : List StP :=[([w248,w80,w4,w6,w5,w18,w42],[0,1,2,12,3,4,5,7,24,8,25,10,9,26,14,15,128,111,124,104,105,119,112]),([w80,w13,w4,w6,w5,w18,w42],[0,1,3,9,5,7,28,10,27,19,29,25,48,57,8,2,30,26,11,14,21,104,108,105,111,117,128,110,119,127]),([w80,w0,w4,w6,w5,w18,w42],[0,1,2,14,5,7,8,24,10,33,4,25,35,3,30,26,9,11,21,105,119,111,107,117,128,110,127,112]),([w80,w14,w4,w6,w5,w18,w42],[0,1,2,3,5,7,8,24,29,10,33,25,48,26,38,9,11,14,21,104,105,111,107,117,128,110,127,112]),([w80,w4,w6,w3,w5,w18,w42],[0,1,5,7,9,14,8,24,28,10,4,25,35,2,3,26,38,11,21,119,99,108,109,117,127,104,105,110,111]),([w305,w4,w6,w5,w18,w42],[1,3,4,5,7,10,21,8,2,28,11,15,9,109,99,104])]
noncomputable def s16_D7 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s16_G7x0) (BL s16_G7x1)) (BN (BL s16_G7x2) (BL s16_G7x3))) (BN (BN (BL s16_G7x4) (BL s16_G7x5)) (BN (BL s16_G7x6) (BL s16_G7x7)))) (BN (BN (BL s16_G7x8) (BL s16_G7x9)) (BN (BN (BL s16_G7x10) (BL s16_G7x11)) (BN (BL s16_G7x12) (BL s16_G7x13))))) (BN (BN (BN (BL s16_G7x14) (BL s16_G7x15)) (BN (BN (BL s16_G7x16) (BL s16_G7x17)) (BN (BL s16_G7x18) (BL s16_G7x19)))) (BN (BN (BN (BL s16_G7x20) (BL s16_G7x21)) (BN (BL s16_G7x22) (BL s16_G7x23))) (BN (BL s16_G7x24) (BN (BL s16_G7x25) (BL s16_G7x26)))))) (BN (BN (BN (BL s16_G7x27) (BN (BL s16_G7x28) (BL s16_G7x29))) (BN (BL s16_G7x30) (BN (BN (BL s16_G7x31) (BL s16_G7x32)) (BN (BL s16_G7x33) (BL s16_G7x34))))) (BN (BN (BN (BL s16_G7x35) (BL s16_G7x36)) (BN (BL s16_G7x37) (BL s16_G7x38))) (BN (BL s16_G7x39) (BN (BL s16_G7x40) (BL s16_G7x41))))))
set_option maxHeartbeats 0 in theorem s16_C7x0 : K true s16_T s16_t 6 s16_D6 s16_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x1 : K true s16_T s16_t 6 s16_D6 s16_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x2 : K true s16_T s16_t 6 s16_D6 s16_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x3 : K true s16_T s16_t 6 s16_D6 s16_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x4 : K true s16_T s16_t 6 s16_D6 s16_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x5 : K true s16_T s16_t 6 s16_D6 s16_G7x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x6 : K true s16_T s16_t 6 s16_D6 s16_G7x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x7 : K true s16_T s16_t 6 s16_D6 s16_G7x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x8 : K true s16_T s16_t 6 s16_D6 s16_G7x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x9 : K true s16_T s16_t 6 s16_D6 s16_G7x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x10 : K true s16_T s16_t 6 s16_D6 s16_G7x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x11 : K true s16_T s16_t 6 s16_D6 s16_G7x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x12 : K true s16_T s16_t 6 s16_D6 s16_G7x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x13 : K true s16_T s16_t 6 s16_D6 s16_G7x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x14 : K true s16_T s16_t 6 s16_D6 s16_G7x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x15 : K true s16_T s16_t 6 s16_D6 s16_G7x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x16 : K true s16_T s16_t 6 s16_D6 s16_G7x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x17 : K true s16_T s16_t 6 s16_D6 s16_G7x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x18 : K true s16_T s16_t 6 s16_D6 s16_G7x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x19 : K true s16_T s16_t 6 s16_D6 s16_G7x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x20 : K true s16_T s16_t 6 s16_D6 s16_G7x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x21 : K true s16_T s16_t 6 s16_D6 s16_G7x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x22 : K true s16_T s16_t 6 s16_D6 s16_G7x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x23 : K true s16_T s16_t 6 s16_D6 s16_G7x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x24 : K true s16_T s16_t 6 s16_D6 s16_G7x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x25 : K true s16_T s16_t 6 s16_D6 s16_G7x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x26 : K true s16_T s16_t 6 s16_D6 s16_G7x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x27 : K true s16_T s16_t 6 s16_D6 s16_G7x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x28 : K true s16_T s16_t 6 s16_D6 s16_G7x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x29 : K true s16_T s16_t 6 s16_D6 s16_G7x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x30 : K true s16_T s16_t 6 s16_D6 s16_G7x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x31 : K true s16_T s16_t 6 s16_D6 s16_G7x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x32 : K true s16_T s16_t 6 s16_D6 s16_G7x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x33 : K true s16_T s16_t 6 s16_D6 s16_G7x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x34 : K true s16_T s16_t 6 s16_D6 s16_G7x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x35 : K true s16_T s16_t 6 s16_D6 s16_G7x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x36 : K true s16_T s16_t 6 s16_D6 s16_G7x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x37 : K true s16_T s16_t 6 s16_D6 s16_G7x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x38 : K true s16_T s16_t 6 s16_D6 s16_G7x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x39 : K true s16_T s16_t 6 s16_D6 s16_G7x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x40 : K true s16_T s16_t 6 s16_D6 s16_G7x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C7x41 : K true s16_T s16_t 6 s16_D6 s16_G7x41 = true := by decide +kernel
theorem s16_I7 : LevelNT true s16_T 7 s16_D7 := (LN (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I6 s16_C7x0) (LL s16_B s16_W s16_I6 s16_C7x1)) (LN (LL s16_B s16_W s16_I6 s16_C7x2) (LL s16_B s16_W s16_I6 s16_C7x3))) (LN (LN (LL s16_B s16_W s16_I6 s16_C7x4) (LL s16_B s16_W s16_I6 s16_C7x5)) (LN (LL s16_B s16_W s16_I6 s16_C7x6) (LL s16_B s16_W s16_I6 s16_C7x7)))) (LN (LN (LL s16_B s16_W s16_I6 s16_C7x8) (LL s16_B s16_W s16_I6 s16_C7x9)) (LN (LN (LL s16_B s16_W s16_I6 s16_C7x10) (LL s16_B s16_W s16_I6 s16_C7x11)) (LN (LL s16_B s16_W s16_I6 s16_C7x12) (LL s16_B s16_W s16_I6 s16_C7x13))))) (LN (LN (LN (LL s16_B s16_W s16_I6 s16_C7x14) (LL s16_B s16_W s16_I6 s16_C7x15)) (LN (LN (LL s16_B s16_W s16_I6 s16_C7x16) (LL s16_B s16_W s16_I6 s16_C7x17)) (LN (LL s16_B s16_W s16_I6 s16_C7x18) (LL s16_B s16_W s16_I6 s16_C7x19)))) (LN (LN (LN (LL s16_B s16_W s16_I6 s16_C7x20) (LL s16_B s16_W s16_I6 s16_C7x21)) (LN (LL s16_B s16_W s16_I6 s16_C7x22) (LL s16_B s16_W s16_I6 s16_C7x23))) (LN (LL s16_B s16_W s16_I6 s16_C7x24) (LN (LL s16_B s16_W s16_I6 s16_C7x25) (LL s16_B s16_W s16_I6 s16_C7x26)))))) (LN (LN (LN (LL s16_B s16_W s16_I6 s16_C7x27) (LN (LL s16_B s16_W s16_I6 s16_C7x28) (LL s16_B s16_W s16_I6 s16_C7x29))) (LN (LL s16_B s16_W s16_I6 s16_C7x30) (LN (LN (LL s16_B s16_W s16_I6 s16_C7x31) (LL s16_B s16_W s16_I6 s16_C7x32)) (LN (LL s16_B s16_W s16_I6 s16_C7x33) (LL s16_B s16_W s16_I6 s16_C7x34))))) (LN (LN (LN (LL s16_B s16_W s16_I6 s16_C7x35) (LL s16_B s16_W s16_I6 s16_C7x36)) (LN (LL s16_B s16_W s16_I6 s16_C7x37) (LL s16_B s16_W s16_I6 s16_C7x38))) (LN (LL s16_B s16_W s16_I6 s16_C7x39) (LN (LL s16_B s16_W s16_I6 s16_C7x40) (LL s16_B s16_W s16_I6 s16_C7x41))))))
noncomputable def s16_G8x0 : List StP :=[([w35,w4,w6,w5,w18,w42],[0,1,3,7,4,10,13,9,5,8,14,15,16,2,6,17,99,100,101,102,103,104,97]),([w27,w4,w6,w5,w18,w42],[0,1,3,4,7,10,8,5,2,12,15,11,9,19,40,99,109,104,100,97,98,103,111])]
noncomputable def s16_G8x1 : List StP :=[([w192,w4,w6,w5,w18,w42],[0,1,2,7,12,5,13,4,18,10,19,8,9,15,3,6,20,99,105,106,98,100,103,97]),([w13,w4,w6,w5,w18,w42],[0,1,5,7,6,10,3,9,27,28,29,19,8,11,2,14,30,104,108,100,113,99,98,103]),([w0,w4,w6,w5,w18,w42],[0,1,5,7,6,8,2,14,10,35,11,33,4,3,30,9,100,105,107,117,97,98,103]),([w14,w4,w6,w5,w18,w42],[0,1,5,6,7,8,2,3,29,10,11,33,9,14,38,104,100,105,118,98,103,97]),([w4,w140,w6,w5,w18,w42],[0,1,2,7,9,8,5,3,14,10,15,19,11,12,31,24,43,99,109,105,97,98,100,103,111]),([w4,w6,w3,w5,w18,w42],[0,1,5,6,7,8,10,14,9,28,35,11,4,2,3,38,100,108,99,117,122,97,103]),([w4,w6,w19,w5,w18,w42],[0,2,3,7,8,4,5,1,16,21,12,18,11,25,19,22,45,103,111,107,97,108,98,100])]
noncomputable def s16_G8x2 : List StP :=[([w17,w4,w6,w5,w18,w42],[0,1,2,7,8,10,3,24,9,14,21,11,12,20,5,31,108,111,115,98,100,103]),([w149,w4,w6,w5,w18,w42],[0,1,3,7,8,29,2,19,22,12,21,11,14,10,5,17,9,100,109,111,107,97,98,103])]
noncomputable def s16_G8x3 : List StP :=[([w4,w6,w5,w45,w18,w42],[0,1,2,3,4,10,5,11,9,24,12,13,7,21,47,109,98,97,100,103]),([w4,w6,w5,w18,w36,w42],[0,1,3,4,7,10,9,19,8,21,16,11,2,5,40,100,107,117,123,97,98,103]),([w4,w6,w5,w18,w34,w42],[0,1,2,7,9,10,31,24,8,21,4,18,11,12,3,5,43,108,124,125,100,103,98])]
noncomputable def s16_G8x4 : List StP :=[([w26,w4,w6,w18,w42],[0,2,5,7,9,8,21,1,10,31,14,19,11,12,3,114,103,97]),([w2,w4,w6,w5,w18,w42],[0,3,4,5,7,8,6,9,10,12,15,11,1,2,36,103,100,108,110,97,98]),([w176,w4,w6,w5,w18,w42],[0,1,3,5,6,29,2,22,9,7,27,15,11,14,10,8,12,37,100,98,107,117,97,103]),([w4,w12,w6,w5,w18,w42],[0,2,5,6,7,8,9,1,31,14,13,28,10,3,42,103,99,105,107,108,97,98,100]),([w4,w60,w6,w5,w18,w42],[0,1,2,5,6,12,3,8,10,31,9,27,7,14,44,99,98,121,100,103,97]),([w4,w6,w30,w18,w42],[0,2,5,21,7,1,42,10,8,9,35,18,11,12,31,97,126])]
noncomputable def s16_G8x5 : List StP :=[([w217,w4,w6,w5,w18,w42],[0,2,3,4,7,9,13,5,10,21,8,12,22,1,19,23,103,107,108,109,97,110,98,100]),([w80,w4,w6,w5,w18,w42],[0,1,2,3,14,12,5,7,24,8,10,25,9,18,11,21,26,111,98,112,100,103]),([w26,w4,w6,w5,w18,w42],[0,2,5,7,9,8,6,14,31,19,11,12,1,3,32,103,97,107,108,110,98,100]),([w147,w4,w6,w5,w18,w42],[0,1,2,5,6,10,3,7,12,31,15,13,33,9,8,14,34,108,98,105,116,100,103]),([w11,w4,w6,w5,w18,w42],[0,3,5,6,7,4,8,1,9,13,12,35,22,2,10,39,103,99,104,108,97,107,98]),([w92,w4,w6,w5,w18,w42],[0,1,3,4,5,6,10,2,8,9,7,12,41,99,98,119,120,100,103]),([w4,w6,w208,w5,w18,w42],[0,2,3,5,6,4,12,1,7,33,35,9,11,8,25,46,103,98,107,108,97,100])]
noncomputable def s16_D8 : BTree StP :=(BN (BN (BN (BN (BN (BL s16_G8x0) (BL s16_G8x1)) (BL s16_G8x2)) (BL ([] : List StP))) (BN (BL s16_G8x3) (BL s16_G8x4))) (BL s16_G8x5))
set_option maxHeartbeats 0 in theorem s16_C8x0 : K true s16_T s16_t 7 s16_D7 s16_G8x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C8x1 : K true s16_T s16_t 7 s16_D7 s16_G8x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C8x2 : K true s16_T s16_t 7 s16_D7 s16_G8x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C8x3 : K true s16_T s16_t 7 s16_D7 s16_G8x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C8x4 : K true s16_T s16_t 7 s16_D7 s16_G8x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s16_C8x5 : K true s16_T s16_t 7 s16_D7 s16_G8x5 = true := by decide +kernel
theorem s16_I8 : LevelNT true s16_T 8 s16_D8 := (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I7 s16_C8x0) (LL s16_B s16_W s16_I7 s16_C8x1)) (LL s16_B s16_W s16_I7 s16_C8x2)) levelEmpty) (LN (LL s16_B s16_W s16_I7 s16_C8x3) (LL s16_B s16_W s16_I7 s16_C8x4))) (LL s16_B s16_W s16_I7 s16_C8x5))
noncomputable def s16_G9x0 : List StP :=[([w4,w6,w5,w18,w42],[0,1,2,3,4,5,6,7,8,9,10,11,12,97,98])]
noncomputable def s16_D9 : BTree StP :=(BL s16_G9x0)
set_option maxHeartbeats 0 in theorem s16_C9x0 : K true s16_T s16_t 8 s16_D8 s16_G9x0 = true := by decide +kernel
theorem s16_I9 : LevelNT true s16_T 9 s16_D9 := (LL s16_B s16_W s16_I8 s16_C9x0)
theorem s16_L : LowN true s16_R s16_T 10 := lowSearchT s16_B s16_I9 48 (rfl)
def s17_T : Nat := 0x6720672067206720672067206720672
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[2,3,0]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[3,0,1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0x33333333333333333333333333333333,3,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[2,0,1])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s4_B s4_L rfl,mkSlice (w:=2) s17_B s9_B s9_L rfl,mkSlice (w:=0) s17_B s4_B s4_L rfl,mkSlice (w:=8) s17_B s9_B s9_L rfl,mkSlice (w:=0) s17_B s5_B s5_L rfl,mkSlice (w:=0) s17_B s5_B s5_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (3,[(1,0,2)]))) (RL (4,[]))) (RN (RL (2,[])) (RL (2,[(0,0,2)])))) (RN (RN (RL (1,[])) (RL (5,[]))) (RN (RL (3,[])) (RL (1,[(1,0,2)])))))
def s17_t : Tabs := (9,25,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (1,13))) (RN (RL (5,13)) (RL (4,8)))) (RN (RN (RL (6,7)) (RL (6,12))) (RL (10,11)))) (RN (RN (RN (RL (4,0)) (RL (4,7))) (RL (9,8))) (RN (RN (RL (10,14)) (RL (9,12))) (RL (6,2))))) (RN (RN (RN (RN (RL (1,3)) (RL (9,11))) (RL (5,7))) (RN (RN (RL (10,2)) (RL (6,3))) (RL (1,7)))) (RN (RN (RN (RL (4,12)) (RL (4,13))) (RL (9,13))) (RN (RN (RL (10,8)) (RL (1,2))) (RL (6,14)))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0 : List StP :=[([w306,w4,w6,w1,w18],[2,8,17,12,3,4,1,22,6,23,29]),([w0,w6,w5,w1,w18],[4,6,1,23,2,5,3,19,22,8,27]),([w4,w307,w6,w5,w18],[2,3,4,12,9,1,10,21,8,13,24,28]),([w4,w308,w6,w5,w18],[2,3,4,12,9,8,1,10,27,30]),([w4,w6,w309,w5,w18],[2,3,4,12,9,1,10,21,8,13,30]),([w4,w6,w5,w310,w18],[1,2,4,5,10,6,3,9,29,31]),([w4,w6,w5,w311,w18],[1,2,4,5,10,3,9,21,6,7,25,26]),([w4,w6,w5,w280,w18],[1,2,4,5,10,3,9,21,6,7,31])]
noncomputable def s17_D4 : BTree StP :=(BL s17_G4x0)
set_option maxHeartbeats 0 in theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := by decide +kernel
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
noncomputable def s17_G5x0 : List StP :=[([w10,w4,w6,w5,w18],[0,1,4,6,13,3,10,12,9,5,2,7,14,30,27,26,29,31]),([w306,w4,w6,w5,w18],[0,1,2,8,13,3,4,10,5,9,15,16,12,6,17,31,28,26,27,30]),([w0,w4,w6,w5,w18],[0,3,4,6,7,1,2,9,12,10,11,18,5,8,19,30,26,28,29,31]),([w149,w4,w6,w5,w18],[0,2,3,8,7,1,9,5,10,12,4,11,20,31,29,27,28,30]),([w4,w140,w6,w5,w18],[0,1,3,13,7,2,4,5,10,9,12,16,18,21,30,27,32,26]),([w4,w6,w5,w1,w18],[0,2,4,6,8,5,12,10,9,1,3,22,26,28,33,34,30,31])]
noncomputable def s17_D5 : BTree StP :=(BL s17_G5x0)
set_option maxHeartbeats 0 in theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := by decide +kernel
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
noncomputable def s17_G6x0 : List StP :=[([w4,w6,w5,w18],[0,1,2,3,4,5,6,7,8,9,10,11,12,26,27,28,29])]
noncomputable def s17_D6 : BTree StP :=(BL s17_G6x0)
set_option maxHeartbeats 0 in theorem s17_C6x0 : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := by decide +kernel
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LL s17_B s17_W s17_I5 s17_C6x0)
theorem s17_L : LowN true s17_R s17_T 7 := lowSearchT s17_B s17_I6 5 (rfl)
def s18_T : Nat := 0x6aa06aa06aa06aa06aa06aa06aa06aa
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,9,13),(3,2,10)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s18_B s8_B s8_L rfl,mkSlice (w:=0) s18_B s12_B s12_L rfl,mkSlice (w:=8) s18_B s9_B s9_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (0,[]))) (RL (1,[])))
def s18_t : Tabs := (3,10,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RL (1,0)) (RL (10,2))) (RL (5,13))) (RN (RL (9,11)) (RL (10,14)))) (RN (RN (RN (RL (3,11)) (RL (10,8))) (RL (7,6))) (RN (RL (9,13)) (RL (9,8))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D4 : BTree StP := BL []
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := levelEmpty
noncomputable def s18_G5x0 : List StP :=[([w4,w6,w5,w18],[1,2,3,4,5,6,7,8,9,10,11,12,13])]
noncomputable def s18_D5 : BTree StP :=(BL s18_G5x0)
set_option maxHeartbeats 0 in theorem s18_C5x0 : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := by decide +kernel
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_C5x0)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchT s18_B s18_I5 5 (rfl)
def s19_T : Nat := 0x2cf02cf02cf02cf02cf02cf02cf02cf0
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[2,1,3]),(0x55555555555555555555555555555555,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s19_B s12_B s12_L rfl,mkSlice (w:=0) s19_B s4_B s4_L rfl,mkSlice (w:=8) s19_B s4_B s4_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (1,[(1,0,1)]))) (RL (1,[]))) (RN (RN (RL (0,[])) (RL (1,[(1,0,1),(0,2,3)]))) (RL (1,[(2,0,1)]))))
def s19_t : Tabs := (6,13,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RL (4,0)) (RL (6,0))) (RN (RL (10,8)) (RL (4,2)))) (RN (RN (RL (4,12)) (RL (10,9))) (RL (13,15)))) (RN (RN (RN (RL (11,15)) (RL (6,2))) (RL (13,12))) (RN (RN (RL (11,3)) (RL (6,14))) (RL (5,0))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0 : List StP :=[([w4,w6,w5,w312],[1,2,3,4,6,7,19])]
noncomputable def s19_D3 : BTree StP :=(BL s19_G3x0)
set_option maxHeartbeats 0 in theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := by decide +kernel
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
noncomputable def s19_G4x0 : List StP :=[([w10,w4,w6,w5,w18],[3,4,6,1,7,5,2,8,9,17,15]),([w26,w4,w6,w5,w18],[3,4,6,5,2,1,9,7,10,11,15,16]),([w4,w12,w6,w5,w18],[3,6,4,1,5,12,8,10,11,7,13,15,16]),([w4,w6,w5,w30,w18],[0,3,6,4,10,7,1,13,5,2,18,14,15])]
noncomputable def s19_D4 : BTree StP :=(BL s19_G4x0)
set_option maxHeartbeats 0 in theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := by decide +kernel
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_C4x0)
noncomputable def s19_G5x0 : List StP :=[([w4,w6,w5,w18],[0,1,2,3,4,5,6,7,14,15,16])]
noncomputable def s19_D5 : BTree StP :=(BL s19_G5x0)
set_option maxHeartbeats 0 in theorem s19_C5x0 : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := by decide +kernel
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_C5x0)
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchT s19_B s19_I5 5 (rfl)
def s20_T : Nat := 0x3c9d8c003c9d8c003c9d8c003c9d8c
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,4,20)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x55555555555555555555555555555555,7,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,4,1,2]),(0xcccccccccccccccccccccccccccccccc,4,[4,2,3,0]),(0x11111111111111111111111111111111,4,[2,3,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1,3,4]),(0x50505050505050505050505050505050,4,[3,4,1]),(0x30303030303030303030303030303030,4,[4,0,3]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1,2,4]),(0x550055005500550055005500550055,4,[4,1,2]),(0xf000f000f000f000f000f000f000f000,4,[4,0,1]),(0xf000f000f000f000f000f000f000f0,4,[0,4,1]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0x55550000555500005555000055550000,4,[1,2,3]),(0xf0f00000f0f00000f0f00000f0f0,4,[0,1,3]),(0xff000000ff000000ff000000ff00,4,[2,0,1]),(0x5050505050505050505050505050505,3,[1,3,4]),(0x5555000055550000555500005555,3,[3,1,2])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s17_B s17_L rfl,mkSlice (w:=4) s20_B s11_B s11_L rfl,mkSlice (w:=1) s20_B s18_B s18_L rfl,mkSlice (w:=0) s20_B s19_B s19_L rfl,mkSliceN (w:=2) s20_B s15_B s15_L rfl,mkSlice (w:=0) s20_B s4_B s4_L rfl,mkSlice (w:=5) s20_B s8_B s8_L rfl,mkSlice (w:=4) s20_B s9_B s9_L rfl,mkSlice (w:=4) s20_B s8_B s8_L rfl,mkSlice (w:=1) s20_B s12_B s12_L rfl,mkSlice (w:=0) s20_B s4_B s4_L rfl,mkSliceN (w:=12) s20_B s1_B s1_L rfl,mkSlice (w:=4) s20_B s4_B s4_L rfl,mkSlice (w:=17) s20_B s9_B s9_L rfl,mkSlice (w:=16) s20_B s9_B s9_L rfl,mkSlice (w:=4) s20_B s10_B s10_L rfl,mkSliceN (w:=8) s20_B s4_B s4_L rfl,mkSlice (w:=0) s20_B s5_B s5_L rfl,mkSlice (w:=0) s20_B s5_B s5_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (14,[(1,0,2)]))) (RL (1,[(2,0,3),(3,1,2)]))) (RN (RN (RL (0,[(3,0,1)])) (RL (8,[(3,1,2)]))) (RL (13,[(2,0,2)])))) (RN (RN (RN (RL (15,[])) (RL (11,[(1,0,1)]))) (RL (13,[(1,0,2)]))) (RN (RN (RL (0,[(1,0,2)])) (RL (10,[(1,0,1),(0,2,3)]))) (RL (3,[(1,1,2)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (11,[(3,0,1)]))) (RL (13,[(2,1,2)]))) (RN (RN (RL (6,[])) (RL (1,[(1,2,3)]))) (RL (0,[(3,2,3),(1,0,4)])))) (RN (RN (RN (RL (1,[(2,2,3)])) (RL (0,[(3,2,3),(2,0,4)]))) (RL (15,[(1,1,2)]))) (RN (RL (1,[(1,0,3)])) (RL (0,[(2,1,2),(1,0,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(2,0,3)])) (RL (1,[(1,1,2),(1,1,3)]))) (RL (1,[(2,0,3),(1,1,2)]))) (RN (RN (RL (1,[(3,1,2)])) (RL (15,[(3,0,2)]))) (RL (1,[(1,0,3),(2,1,2)])))) (RN (RN (RN (RL (10,[])) (RL (0,[(3,0,1),(3,2,3)]))) (RL (15,[(3,1,2)]))) (RN (RN (RL (0,[(1,0,3)])) (RL (8,[(3,0,1),(2,2,3)]))) (RL (3,[(2,1,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (12,[(2,0,1)]))) (RL (3,[(3,1,2)]))) (RN (RN (RL (11,[])) (RL (1,[(1,1,3),(0,2,4)]))) (RL (3,[(0,1,2)])))) (RN (RN (RN (RL (0,[(2,1,2)])) (RL (0,[(0,1,3),(2,0,4)]))) (RL (18,[]))) (RN (RL (4,[])) (RL (0,[(3,0,3),(1,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(0,1,3),(1,2,4)]))) (RL (1,[(2,0,3),(0,1,2)]))) (RN (RN (RL (9,[])) (RL (0,[(3,0,1),(1,0,2)]))) (RL (16,[(2,0,1)])))) (RN (RN (RN (RL (0,[(2,1,3)])) (RL (12,[(1,0,1)]))) (RL (8,[(1,0,1)]))) (RN (RN (RL (1,[(1,1,3)])) (RL (0,[(1,0,2),(2,1,4)]))) (RL (1,[(1,0,3),(3,1,2)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (10,[(1,0,1)]))) (RL (0,[(2,0,3),(2,1,2)]))) (RN (RN (RL (0,[(0,1,3)])) (RL (13,[(1,1,2)]))) (RL (0,[(1,0,2),(3,2,3)])))) (RN (RN (RN (RL (12,[])) (RL (3,[(1,1,2),(0,3,4)]))) (RL (16,[(0,0,2)]))) (RN (RL (17,[])) (RL (0,[(0,1,3),(1,0,4)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (1,[(1,0,3),(1,1,2)]))) (RL (1,[(2,0,3),(1,1,3)]))) (RN (RN (RL (0,[(3,0,3)])) (RL (6,[(1,0,1)]))) (RL (5,[(2,0,1)])))) (RN (RN (RN (RL (16,[])) (RL (6,[(3,1,2)]))) (RL (14,[]))) (RN (RL (0,[(1,2,3)])) (RL (5,[(0,0,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (11,[(3,0,2)]))) (RL (0,[(2,0,3),(0,1,2)]))) (RN (RN (RL (1,[(1,1,2)])) (RL (1,[(2,0,3),(1,1,2),(3,4,5)]))) (RL (9,[(0,1,2)])))) (RN (RN (RN (RL (0,[(3,2,3)])) (RL (16,[(3,0,2)]))) (RL (7,[]))) (RN (RL (8,[(3,0,1)])) (RL (11,[(1,0,2)]))))))))
def s20_t : Tabs := (91,96,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (19,26))) (RL (3,0))) (RN (RN (RL (21,23)) (RL (21,13))) (RL (7,22)))) (RN (RN (RN (RL (21,29)) (RL (20,5))) (RL (15,14))) (RN (RN (RL (12,14)) (RL (10,6))) (RL (7,31))))) (RN (RN (RN (RN (RL (8,24)) (RL (11,13))) (RL (20,16))) (RN (RN (RL (18,22)) (RL (12,6))) (RL (20,30)))) (RN (RN (RN (RL (18,26)) (RL (3,6))) (RL (8,4))) (RN (RN (RL (15,31)) (RL (15,25))) (RL (10,24)))))) (RN (RN (RN (RN (RN (RL (7,6)) (RL (21,22))) (RL (8,13))) (RN (RN (RL (11,27)) (RL (7,4))) (RL (12,28)))) (RN (RN (RN (RL (10,14)) (RL (10,9))) (RL (2,16))) (RN (RN (RL (19,27)) (RL (20,6))) (RL (3,22))))) (RN (RN (RN (RN (RL (8,9)) (RL (7,13))) (RL (8,25))) (RN (RN (RL (2,26)) (RL (18,27))) (RL (12,30)))) (RN (RN (RN (RL (10,26)) (RL (19,31))) (RL (8,16))) (RN (RN (RL (19,23)) (RL (11,28))) (RL (19,17))))))) (RN (RN (RN (RN (RN (RN (RL (2,6)) (RL (8,14))) (RL (20,28))) (RN (RN (RL (8,26)) (RL (21,16))) (RL (7,5)))) (RN (RN (RN (RL (21,17)) (RL (15,29))) (RL (3,9))) (RN (RN (RL (10,0)) (RL (20,17))) (RL (8,28))))) (RN (RN (RN (RN (RL (8,0)) (RL (12,0))) (RL (20,22))) (RN (RN (RL (2,22)) (RL (19,16))) (RL (19,1)))) (RN (RN (RN (RL (20,4)) (RL (18,6))) (RL (12,24))) (RN (RN (RL (12,13)) (RL (11,14))) (RL (18,23)))))) (RN (RN (RN (RN (RN (RL (7,23)) (RL (15,27))) (RL (15,6))) (RN (RN (RL (12,4)) (RL (12,9))) (RL (18,0)))) (RN (RN (RN (RL (18,16)) (RL (15,23))) (RL (2,1))) (RN (RN (RL (2,14)) (RL (11,6))) (RL (21,31))))) (RN (RN (RN (RN (RL (15,13)) (RL (3,17))) (RL (2,4))) (RN (RN (RL (11,9)) (RL (3,5))) (RL (18,24)))) (RN (RN (RN (RL (21,5)) (RL (19,25))) (RL (7,14))) (RN (RN (RL (7,1)) (RL (20,24))) (RL (11,26)))))))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D3 : BTree StP := BL []
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := levelEmpty
noncomputable def s20_G4x0 : List StP :=[([w281,w12,w265,w42,w313],[1,3,49,7,64,24,32,5,89,12]),([w281,w6,w314,w42,w313],[1,2,6,13,37,12,5,89]),([w315,w6,w5,w210,w316],[1,3,37,6,4,12,40,5,89,62,17,100,142]),([w315,w6,w5,w317,w42],[1,3,4,6,87,37,14,9,40,47,68]),([w318,w4,w12,w18,w42],[1,2,3,4,5,7,66,24])]
noncomputable def s20_G4x1 : List StP :=[([w277,w314,w18,w42,w313],[1,2,6,13,37,12,66,5]),([w319,w320,w4,w6,w18],[2,43,3,7,4,5,74,11]),([w281,w321,w322,w6,w42],[1,3,49,5,7,24,38,89]),([w281,w322,w6,w42,w313],[1,38,6,13,2,21,5,89]),([w281,w6,w208,w313,w316],[1,6,38,34,2,64,42,59,128]),([w281,w6,w5,w323,w42],[1,2,3,49,6,7,64,14,71,45,37]),([w75,w6,w5,w317,w42],[33,3,4,6,13,37,14,9,88,47,68]),([w324,w12,w283,w286,w42],[3,37,4,14,1,7,2,71])]
noncomputable def s20_G4x2 : List StP :=[([w325,w322,w6,w18,w313],[2,3,7,6,73,13,1,49,57,89]),([w80,w4,w322,w283,w42],[1,17,2,31,3,23,4,57,56,87]),([w326,w4,w6,w314,w51],[1,3,4,5,7,24,91,89]),([w327,w4,w322,w6,w42],[1,17,2,31,23,3,6,27,57]),([w4,w328,w283,w5,w42],[1,17,23,4,3,85,27,21,62]),([w4,w6,w329,w18,w51],[1,2,6,7,5,27,19,31,44,66,89]),([w6,w5,w286,w330,w316],[1,3,5,13,7,37,34,40,47,58,61,100])]
noncomputable def s20_D4 : BTree StP :=(BN (BN (BL s20_G4x0) (BL s20_G4x1)) (BL s20_G4x2))
set_option maxHeartbeats 0 in theorem s20_C4x0 : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C4x1 : K true s20_T s20_t 3 s20_D3 s20_G4x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C4x2 : K true s20_T s20_t 3 s20_D3 s20_G4x2 = true := by decide +kernel
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LN (LN (LL s20_B s20_W s20_I3 s20_C4x0) (LL s20_B s20_W s20_I3 s20_C4x1)) (LL s20_B s20_W s20_I3 s20_C4x2))
noncomputable def s20_G5x0 : List StP :=[([w331,w6,w314,w265,w18,w42],[6,3,7,5,13,15,2,1,49,89,78,37,38,105]),([w217,w281,w12,w6,w42,w313],[1,3,49,7,64,37,24,40,2,50,45,5,11,12,107]),([w332,w6,w5,w286,w42,w313],[6,89,37,13,49,73,34,1,33,3,71,7,15])]
noncomputable def s20_G5x1 : List StP :=[([w333,w6,w5,w18,w42,w313],[1,6,3,49,7,64,25,20,2,5,12]),([w291,w294,w4,w6,w18,w42],[7,2,66,38,6,27,5,19,31,37,1,4,34,67,105]),([w326,w4,w6,w314,w34,w42],[0,3,4,5,7,2,37,42,34,1,6,89,24,13,9]),([w281,w334,w6,w5,w42,w313],[1,2,6,13,37,12,49,64,45,7,100]),([w294,w4,w6,w18,w269,w42],[7,5,2,66,11,19,31,34,37,1,6,76,38,67,9,152]),([w4,w12,w6,w18,w335,w42],[3,5,7,37,34,1,2,24,19,32,6,11,78,81,142])]
noncomputable def s20_G5x2 : List StP :=[([w336,w4,w6,w18,w42],[1,2,3,4,5,6,7,27,10,17,11,24,126,105]),([w303,w6,w314,w265,w18,w42],[3,6,5,7,19,13,2,1,89,68,37,38,105]),([w337,w4,w6,w18,w42],[1,2,6,7,5,27,10,17,19,11,24,126,152]),([w4,w5,w338,w18,w42,w339],[2,3,6,9,10,4,1,50,41,74,18,15,25]),([w12,w6,w314,w18,w42,w313],[0,6,3,49,7,64,1,37,2,42,5,12,38,34,142])]
noncomputable def s20_G5x3 : List StP :=[([w340,w12,w6,w5,w286,w42],[49,1,37,14,3,7,24,40,71,6,5,89,64,13,34,114]),([w341,w12,w6,w18,w42,w313],[6,37,1,3,49,7,64,40,2,42,50,45,5,12,79,107,146]),([w281,w6,w5,w286,w42,w313],[0,1,37,3,49,24,7,64,73,40,2,6,5,89,114,142]),([w315,w6,w283,w5,w286,w42],[4,89,37,14,87,9,3,1,7,5,85,13,100]),([w4,w322,w6,w302,w342,w42],[3,4,5,6,7,27,89,1,2,12,38,34]),([w12,w6,w343,w18,w42,w313],[6,37,1,2,13,12,3,64,30,29,32,5,89,69,34,101]),([w12,w6,w5,w286,w344,w42],[3,49,14,7,6,65,37,1,40,71,45,89,64,114]),([w345,w6,w5,w18,w42,w313],[1,6,50,49,3,7,64,34,2,42,5,20,12,100]),([w346,w6,w5,w347,w34,w42],[2,49,7,14,13,37,21,1,24,84,34,114]),([w346,w6,w5,w18,w348,w42],[2,49,6,13,14,37,21,1,45,24,114])]
noncomputable def s20_G5x4 : List StP :=[([w349,w4,w6,w350,w18,w42],[1,3,13,7,5,19,34,2,38,32,89,68,81,102]),([w325,w6,w302,w5,w18,w313],[0,2,3,7,6,13,37,72,49,57,45,54,73,105]),([w26,w321,w12,w6,w18,w42],[3,49,51,30,6,20,87,40,2,32,89,101]),([w26,w6,w5,w18,w351,w42],[3,49,6,7,14,20,64,1,30,2,42,32,25,142]),([w320,w4,w352,w6,w5,w18],[0,2,43,3,7,55,4,11,22,6,5,76,34,102]),([w281,w4,w322,w6,w42],[0,1,3,4,5,7,17,6,27,2,10,24,89,119,126]),([w4,w12,w353,w265,w18,w42],[3,4,5,7,2,11,15,41,1,42,32,6,24,13]),([w12,w6,w5,w18,w354,w313],[3,7,49,13,64,34,1,40,2,50,12,37,107,108])]
noncomputable def s20_G5x5 : List StP :=[([w79,w4,w314,w18,w42],[1,2,3,4,5,6,7,10,9,17,24,11,142,102]),([w217,w355,w6,w18,w42,w313],[1,11,3,49,7,64,25,37,28,88,6,5,20,12,107]),([w277,w4,w314,w18,w42],[0,1,2,3,4,5,6,7,8,27,17,24,21,34,126]),([w315,w12,w6,w5,w45,w42],[0,3,4,87,6,14,9,37,1,40,83,57,47,89,142,100]),([w4,w6,w5,w18,w170,w356],[2,50,6,7,12,27,4,15,45,5,84,78,14,101,126]),([w6,w208,w5,w357,w313],[1,6,38,34,2,3,7,49,64,73,59,51,152,139,138])]
noncomputable def s20_G5x6 : List StP :=[([w80,w4,w302,w283,w5,w42],[0,2,3,6,17,31,85,23,4,57,5,56,13,87,101]),([w281,w4,w12,w265,w18,w42],[3,4,5,7,1,24,2,28,32,6,11,142]),([w4,w358,w6,w359,w42],[2,10,23,16,42,38,3,6,27,7,142,102]),([w4,w358,w6,w286,w42],[1,3,4,6,89,10,27,5,7,24,12,14,126,142]),([w6,w360,w361,w18,w42,w313],[1,2,6,8,49,64,7,37,77,3,5,89,12,13,96,101])]
noncomputable def s20_G5x7 : List StP :=[([w349,w358,w6,w18,w42,w313],[1,6,50,3,7,64,21,13,2,59,49,5,12,34,107,139]),([w362,w282,w6,w18,w42,w313],[1,6,21,50,13,11,3,7,64,20,59,49,5,12,100]),([w362,w358,w6,w18,w42,w313],[1,6,21,50,13,3,7,64,2,59,49,5,70,20,12,139]),([w363,w364,w4,w6,w18,w42],[88,6,7,5,12,13,15,2,77,19,62,105,126,172]),([w332,w295,w5,w18,w42,w313],[6,11,37,13,1,50,49,33,7,15,24,64,41,73,34]),([w12,w6,w361,w347,w18,w42],[3,49,64,1,2,24,6,7,37,50,48,89,52,13,94,105]),([w12,w6,w18,w365,w42,w313],[6,13,2,1,12,49,64,50,3,7,89,21,14,37,114])]
noncomputable def s20_G5x8 : List StP :=[([w38,w6,w5,w42,w313],[2,37,42,6,13,53,3,49,7,64,26,20,41,73,5,100]),([w334,w6,w5,w286,w42,w313],[1,6,89,37,13,12,49,64,7,100]),([w149,w4,w12,w265,w18,w42],[0,4,5,1,2,11,24,3,32,6,7,36,62,27,127]),([w315,w324,w12,w6,w286,w42],[0,4,5,1,37,7,87,89,9,40,3,71,6,14,92,114,180]),([w4,w322,w6,w18,w42,w313],[1,2,6,27,10,63,3,49,4,5,89,126]),([w4,w6,w314,w18,w366,w42],[3,4,6,11,12,15,27,17,41,2,28,43,7,101]),([w322,w6,w18,w42,w313],[0,1,2,6,13,37,38,3,49,7,64,11,24,5,142,126])]
noncomputable def s20_G5x9 : List StP :=[([w367,w6,w18,w42,w313],[1,2,6,13,37,38,7,64,11,24,20,5,143,133]),([w17,w4,w12,w6,w269,w42],[3,5,7,76,13,37,2,32,6,89,24,102,119]),([w4,w321,w322,w6,w18,w42],[1,2,4,5,6,24,10,27,3,89]),([w4,w6,w5,w18,w368,w42],[1,6,7,51,21,27,10,16,25,44,43,3,45,46,100]),([w321,w322,w6,w18,w42],[0,1,2,3,49,5,6,7,87,37,38,11,24,142]),([w12,w6,w5,w323,w286,w42],[0,49,14,3,7,6,37,1,40,71,45,89,24,64,13]),([w6,w369,w5,w18,w42,w313],[1,6,8,49,3,7,64,20,2,5,12,34,100])]
noncomputable def s20_G5x10 : List StP :=[([w370,w38,w4,w6,w5,w42],[2,10,42,53,3,41,15,4,6,64,76,13]),([w80,w4,w6,w224,w283,w5],[2,3,13,16,10,23,51,1,57,6,85,101]),([w281,w4,w12,w6,w335,w42],[3,5,7,1,24,2,19,37,32,6,78,34,81,142,102]),([w281,w4,w12,w6,w269,w42],[3,5,7,76,37,1,24,2,32,6,11,102,119]),([w281,w12,w358,w6,w42,w313],[3,49,7,64,1,24,40,2,50,45,5,12,37,142]),([w4,w6,w5,w317,w34,w42],[0,3,4,37,14,7,42,6,13,1,71,45,69,68,34,102])]
noncomputable def s20_G5x11 : List StP :=[([w331,w358,w6,w18,w42,w339],[2,6,3,7,13,37,1,43,49,45,5,15,12,105]),([w331,w5,w25,w18,w42,w339],[2,6,12,3,7,13,37,25,43,49,45,5,15,69,105]),([w325,w4,w322,w6,w18,w42],[0,2,3,6,10,7,13,5,1,4,18,89,12,119,174]),([w371,w4,w12,w265,w18,w42],[4,6,5,2,13,31,7,15,1,33,88,32,3,89,27]),([w4,w12,w207,w18,w42],[3,4,5,6,7,27,2,1,24,31,11,12,32,105,126]),([w4,w6,w5,w36,w317,w42],[1,4,27,37,14,42,10,9,40,3,48,6,7,68,13]),([w6,w372,w5,w18,w373,w42],[33,5,25,13,14,7,51,37,2,72,3,35,146,107,126])]
noncomputable def s20_G5x12 : List StP :=[([w374,w4,w6,w314,w18,w42],[3,4,5,7,24,38,13,34,2]),([w26,w6,w360,w18,w42,w313],[2,6,1,37,13,12,21,40,32,3,49,45,5,89,30,73,100]),([w4,w6,w329,w18,w34,w42],[0,2,7,5,10,13,24,19,1,42,6,89,87,161,152]),([w4,w314,w18,w50,w42],[1,2,3,4,6,7,61,17,80,10,11,24,142,127,174]),([w140,w6,w314,w18,w42,w313],[2,3,49,7,64,11,1,41,38,42,6,5,24,13])]
noncomputable def s20_G5x13 : List StP :=[([w325,w358,w6,w18,w42,w313],[2,6,37,13,3,7,1,49,45,5,12,54,73,107,142]),([w325,w5,w25,w18,w42,w313],[2,6,37,13,3,7,12,1,71,49,45,5,54,73,107]),([w375,w341,w6,w18,w42,w313],[6,3,49,7,64,1,20,40,2,42,50,5,12,37,107,146]),([w38,w75,w6,w5,w42],[2,37,42,3,4,13,5,9,60,7,15,85,41,108]),([w12,w358,w6,w18,w42,w313],[6,3,49,7,64,1,37,40,2,42,50,45,5,12,107,142]),([w6,w376,w314,w18,w42,w313],[0,1,3,49,7,64,38,6,41,29,2,42,5,89,11,34,105]),([w6,w19,w314,w18,w42,w313],[0,1,2,3,49,30,29,6,37,42,5,89,11,69,70,12,101])]
noncomputable def s20_G5x14 : List StP :=[([w377,w4,w6,w18,w317,w42],[3,4,6,30,14,1,2,20,40,42,32,47,89,102]),([w26,w4,w6,w18,w317,w42],[2,3,4,6,30,14,1,20,40,42,32,47,89,37,102]),([w26,w12,w6,w18,w57,w42],[3,4,6,30,14,65,20,40,2,32,89,101]),([w281,w4,w6,w314,w42],[0,1,2,3,4,5,6,7,27,10,17,34,24,126,119]),([w4,w6,w15,w18,w170,w42],[1,2,3,6,27,63,4,14,37,32,7,5,89,21,101]),([w12,w6,w361,w286,w42,w313],[1,49,6,89,34,24,64,37,2,88,3,71,7,5,92,12,180]),([w12,w6,w378,w265,w18,w42],[3,49,5,7,6,13,1,2,89,38,105]),([w12,w6,w265,w18,w42,w313],[6,13,3,49,7,2,1,59,5,89,73,38,95,105,138])]
noncomputable def s20_G5x15 : List StP :=[([w26,w355,w6,w18,w42,w313],[2,6,1,37,13,12,21,20,88,32,3,49,35,5,73,100]),([w17,w321,w292,w6,w5,w42],[2,23,3,7,51,37,1,57,6,45,80,101]),([w320,w6,w5,w18,w313],[2,72,3,7,49,6,34,74,64,21,54,11,13,73,37,101]),([w281,w321,w12,w6,w5,w42],[3,49,5,7,6,1,20,40,2,42,50,37,108]),([w379,w4,w12,w6,w18,w42],[3,4,5,7,34,1,24,2,32,6,11,37,119]),([w0,w4,w322,w6,w18,w42],[2,4,6,10,5,13,7,15,1,33,88,3,89,27]),([w380,w4,w322,w6,w18,w42],[2,88,4,6,15,38,31,13,27,3,89]),([w4,w322,w6,w18,w42],[1,2,3,4,5,6,7,27,10,17,11,24,126,105]),([w4,w314,w381,w18,w42],[1,2,3,4,5,6,7,27,10,17,11,24,126,105]),([w12,w6,w5,w57,w286,w42],[3,4,14,7,6,65,37,1,40,71,45,89,64,107]),([w6,w5,w382,w42],[2,37,23,14,33,3,6,85,12,13,100,101,114])]
noncomputable def s20_G5x16 : List StP :=[([w325,w80,w17,w6,w5,w313],[2,37,3,7,12,1,49,6,45,13,14,73,34,108]),([w4,w12,w265,w286,w42],[3,4,5,6,27,7,1,89,24,12,2,71,142,126,141]),([w4,w6,w383,w5,w18,w42],[2,3,6,5,7,29,25,12,20,21,23]),([w12,w6,w223,w18,w42,w313],[6,13,3,49,7,73,1,2,50,5,89,37,105,169]),([w6,w5,w18,w384,w348,w42],[2,49,6,13,14,37,3,1,45,7,75,24,21])]
noncomputable def s20_G5x17 : List StP :=[([w331,w6,w314,w45,w18],[1,2,3,7,6,5,24,11,15,14,91,23,64,185,142,132]),([w385,w281,w4,w6,w5,w42],[1,3,21,13,24,14,7,38,2,23,4,6,89,73,142,100,114]),([w386,w4,w6,w5,w18,w42],[2,3,5,25,13,16,17,10,9,7,101]),([w326,w6,w314,w18,w42,w313],[1,3,49,7,64,24,38,2,28,6,5,11,34]),([w320,w4,w6,w5,w387,w18],[2,43,3,4,15,74,11,41,7,52,13]),([w4,w358,w6,w388,w42],[1,3,57,6,45,31,27,5,50,7,12,139,102]),([w4,w6,w5,w210,w286,w316],[0,1,3,37,6,7,4,14,40,43,42,45,47,5,13,100,126,142]),([w4,w6,w5,w317,w286,w42],[0,1,3,4,37,14,7,6,40,42,71,45,89,68,13,108]),([w12,w6,w5,w18,w323,w42],[0,3,49,6,7,64,1,20,14,40,2,24,25,37,108])]
noncomputable def s20_G5x18 : List StP :=[([w389,w12,w6,w18,w42,w313],[6,49,73,3,7,13,34,2,88,32,35,5,89,101]),([w17,w6,w314,w18,w42,w313],[2,3,49,7,1,64,11,38,6,5,26,24,13,105,101,169]),([w334,w12,w6,w361,w18,w42],[3,49,6,37,73,13,1,24,2,77,48,66,89]),([w315,w6,w390,w5,w286,w42],[1,4,89,37,85,14,5,7,100]),([w4,w6,w5,w18,w391,w42],[2,50,4,6,7,15,12,27,3,45,84,31,105])]
noncomputable def s20_G5x19 : List StP :=[([w80,w26,w4,w283,w5,w42],[1,3,2,85,63,31,23,20,56,9,4,57,51,37,101]),([w332,w12,w6,w361,w18,w42],[3,49,6,37,73,34,13,44,2,66,89,117]),([w4,w12,w6,w392,w18,w42],[3,5,27,37,1,2,19,34,11,33,32,7,68,101,110,127])]
noncomputable def s20_G5x20 : List StP :=[([w331,w322,w6,w302,w18,w42],[6,2,3,7,5,13,15,37,1,49,89,105]),([w327,w4,w6,w302,w5,w42],[0,2,23,3,6,7,51,13,37,1,57,34]),([w281,w12,w6,w361,w42,w313],[1,49,6,2,34,24,64,37,88,77,50,3,7,5,89,12,114]),([w4,w12,w5,w286,w50,w42],[3,4,14,7,6,37,80,1,40,71,45,89,61,107]),([w4,w322,w292,w6,w18,w42],[2,3,6,5,7,29,37,1,23,89,12,56,13,119]),([w4,w393,w5,w286,w50,w42],[3,4,14,7,6,80,37,1,40,71,45,89,61,107]),([w12,w6,w5,w18,w384,w42],[3,49,6,7,64,1,20,14,40,2,42,25,37,108,114])]
noncomputable def s20_G5x21 : List StP :=[([w331,w394,w6,w5,w18,w42],[1,2,13,3,7,5,37,24,49,6,47,61,14,34,100]),([w385,w4,w6,w5,w286,w316],[1,3,14,37,24,4,13,7,9,40,43,23,6,68,100,142]),([w26,w6,w5,w18,w42,w395],[13,3,5,34,7,51,33,30,2,43,32,83,49,47,37]),([w281,w12,w6,w208,w42,w313],[0,1,6,2,34,12,37,77,42,32,49,7,5,89,64,128]),([w4,w12,w6,w350,w18,w42],[3,5,7,13,37,19,2,34,1,32,89,24,68,81,119]),([w6,w5,w396,w42],[1,3,5,89,37,34,85,14,15,6,12,100,108,184])]
noncomputable def s20_G5x22 : List StP :=[([w315,w12,w283,w5,w286,w42],[0,4,37,14,3,1,5,24,40,71,7,66,85,56,87,9,100,114]),([w304,w322,w6,w302,w18,w42],[3,6,5,7,29,13,2,37,1,89,105]),([w4,w12,w283,w208,w18,w42],[3,56,1,2,5,37,9,63,32,4,66,64,68,90,101,110,127])]
noncomputable def s20_G5x23 : List StP :=[([w397,w4,w6,w359,w42],[2,10,23,16,42,38,3,6,27,7,142,102]),([w398,w12,w6,w18,w42,w313],[6,13,2,1,12,64,37,32,3,49,58,89,68,21,101]),([w399,w320,w4,w6,w5,w18],[2,43,3,7,55,11,4,61,41,22,23,6,5,34]),([w281,w4,w12,w265,w42],[0,3,4,5,7,1,6,27,2,24,31,12,32,89,126,139,142]),([w4,w6,w5,w18,w51,w356],[0,2,43,6,7,27,50,15,31,14,3,4,45,12,101]),([w6,w5,w18,w400,w42,w313],[1,6,37,8,49,3,73,64,2,48,45,7,94,13,14,169])]
noncomputable def s20_G5x24 : List StP :=[([w320,w401,w6,w5,w18],[2,72,55,3,7,4,6,15,34,31,11,13,73,37]),([w281,w12,w6,w402,w5,w42],[3,49,5,7,6,1,20,40,2,42,50,37,108]),([w75,w12,w6,w5,w45,w42],[0,3,4,13,6,9,14,37,2,23,33,88,83,47,142]),([w12,w378,w265,w18,w42],[3,49,5,6,7,27,2,1,24,31,11,12,32,105,126])]
noncomputable def s20_G5x25 : List StP :=[([w320,w4,w6,w314,w18],[2,43,3,7,4,5,6,74,9,31,18,11,13,37]),([w315,w12,w6,w5,w210,w42],[0,3,87,14,6,9,1,37,40,43,83,4,47,89,142,100]),([w4,w12,w265,w18,w42,w313],[6,27,2,1,63,31,32,3,49,4,5,89,126]),([w4,w6,w314,w286,w42],[1,3,4,6,89,10,27,5,7,24,12,34,142,102]),([w12,w6,w208,w18,w313,w316],[0,6,1,3,7,49,13,37,12,2,76,93,68,73,128]),([w12,w265,w18,w42,w313],[0,6,13,2,1,3,49,7,64,12,21,11,24,32,5,105,156,142])]
noncomputable def s20_G5x26 : List StP :=[([w403,w6,w5,w18,w42,w313],[6,1,2,3,49,7,20,73,64,8,50,5,30,37,108]),([w404,w6,w5,w18,w42,w313],[1,6,49,7,25,20,64,73,44,2,3,35,5,21,13,108]),([w26,w6,w5,w18,w405,w313],[3,49,6,30,34,73,2,1,21,42,32,50,37]),([w26,w6,w5,w18,w354,w313],[3,49,13,7,34,73,64,30,1,2,32,50,37]),([w394,w6,w5,w18,w42,w313],[1,2,13,37,12,3,49,7,64,34,6,5,100]),([w4,w322,w6,w18,w42,w316],[1,3,6,17,27,7,4,21,2,5,68,34,126]),([w322,w6,w302,w18,w42,w313],[0,6,13,2,37,3,49,7,1,72,5,89,12,105])]
noncomputable def s20_G5x27 : List StP :=[([w406,w6,w5,w18,w373,w42],[33,5,13,14,25,2,83,7,77,72,3,89,37,186,108]),([w277,w4,w314,w18,w42,w339],[3,6,7,4,13,2,37,74,1,66,5,89,15]),([w26,w6,w5,w18,w373,w42],[3,5,13,14,7,33,2,30,72,32,83,89,24,37,187]),([w281,w4,w6,w5,w407,w316],[1,3,7,5,21,24,4,13,38,2,6,47,78,34,100]),([w4,w322,w328,w6,w18,w42],[1,3,4,5,7,6,38,2,42,21,13,119,126]),([w6,w361,w5,w347,w34,w42],[49,2,3,7,24,6,64,85,73,1,92,70,8,21,34,180]),([w6,w361,w5,w18,w348,w42],[49,6,2,3,13,73,7,75,15,8,1,48,45,30,21,105])]
noncomputable def s20_G5x28 : List StP :=[([w326,w4,w314,w34,w42,w339],[3,4,7,12,61,24,17,43,42,6,5,89,56,110,174]),([w26,w6,w314,w18,w42,w313],[2,6,34,1,3,49,30,40,42,59,32,5,12,37,138]),([w17,w4,w6,w314,w342,w42],[3,4,5,7,1,38,89,13,2,6,24,87,34,102,119]),([w281,w301,w4,w358,w6,w42],[1,3,2,6,27,10,63,49,45,5,126,114]),([w281,w4,w6,w208,w42,w316],[0,1,3,6,17,9,7,42,4,5,78,21,31,102]),([w281,w4,w6,w314,w42,w316],[1,3,6,17,9,7,4,2,42,5,78,21,126]),([w294,w4,w6,w18,w170,w42],[6,27,7,2,66,4,31,14,37,1,5,67,105]),([w4,w358,w6,w18,w42,w316],[1,3,6,21,27,17,7,4,2,45,5,68,126])]
noncomputable def s20_G5x29 : List StP :=[([w408,w6,w5,w18,w42,w313],[6,34,1,2,3,49,30,21,42,32,5,25,12,73,37,101]),([w4,w60,w6,w314,w387,w18],[2,3,1,4,15,74,11,41,7,52,13]),([w4,w6,w314,w18,w51],[0,1,2,3,4,5,6,7,27,16,24,11,21,91,142])]
noncomputable def s20_G5x30 : List StP :=[([w80,w337,w4,w6,w18,w42],[1,2,7,10,63,6,5,23,42,89,64,13,133,126,152]),([w409,w326,w4,w6,w314,w42],[3,4,5,7,24,38,2,28,11,13,34]),([w410,w6,w5,w347,w18,w42],[1,49,3,64,25,7,6,20,30,14,2,75,13]),([w281,w6,w5,w42,w313,w339],[0,2,6,13,37,3,7,1,72,49,45,15,12,73,138]),([w4,w6,w314,w18,w411,w42],[1,2,3,4,6,15,10,9,41,33,42,24,52,12]),([w4,w6,w314,w286,w42,w316],[1,3,6,9,7,12,4,37,42,5,89,68,126,142]),([w4,w6,w5,w18,w412,w42],[1,2,3,4,6,51,10,9,25,33,30,100]),([w346,w223,w5,w18,w42,w313],[40,6,13,21,1,49,73,44,83,7,66,5,89,24,101])]
noncomputable def s20_G5x31 : List StP :=[([w413,w397,w4,w6,w357,w42],[1,3,5,16,17,7,42,6,21,102,107,114]),([w4,w358,w6,w298,w42],[1,60,2,10,3,4,47,6,7,27,142,102])]
noncomputable def s20_G5x32 : List StP :=[([w331,w12,w265,w18,w42],[6,1,2,3,7,5,13,24,11,15,21,12,32,49,126,105,142]),([w80,w149,w4,w322,w6,w42],[0,1,2,10,63,3,6,57,5,48,4,89,13,87,126]),([w80,w4,w6,w390,w5,w42],[1,3,6,89,10,63,57,27,23,4,5,85,13,100,101]),([w4,w6,w314,w414,w18,w42],[1,3,4,15,13,17,9,7,2,101,126]),([w358,w6,w18,w42,w313,w339],[2,6,13,37,3,7,1,72,49,45,15,12,73,105]),([w6,w5,w18,w415,w42,w313],[2,6,13,37,50,3,49,1,44,45,7,15,54,73,100,105]),([w5,w25,w18,w42,w313,w339],[2,6,12,13,37,25,3,7,72,49,45,15,69,73,105])]
noncomputable def s20_G5x33 : List StP :=[([w80,w17,w4,w322,w6,w42],[0,3,1,17,2,31,23,6,42,4,57,7,5,13,87,119]),([w80,w4,w12,w283,w5,w42],[0,3,1,23,56,57,9,20,85,63,2,50,4,37,82,101]),([w6,w5,w18,w416,w42,w313],[2,6,13,3,49,73,24,21,1,44,32,45,7,15,37,169])]
noncomputable def s20_G5x34 : List StP :=[([w80,w281,w4,w322,w6,w42],[0,1,3,17,2,31,6,57,5,42,4,7,89,13,126]),([w80,w4,w292,w283,w5,w42],[2,10,3,23,6,63,5,1,57,85,56,13,14,9,101]),([w303,w12,w265,w18,w42],[3,6,5,7,27,2,1,19,24,11,21,12,32,126,105,142]),([w281,w4,w322,w6,w302,w42],[3,4,5,7,6,13,2,37,1,89,102]),([w4,w417,w6,w5,w18,w42],[1,2,3,5,7,8,13,15,34,29,76,31,102]),([w4,w6,w5,w286,w42,w407],[1,3,13,37,63,7,5,9,40,4,6,47,58,89,64,102]),([w12,w6,w5,w18,w42,w330],[13,3,7,5,34,1,51,40,83,49,47,11,61,37,108,101,114])]
noncomputable def s20_G5x35 : List StP :=[([w26,w75,w6,w5,w45,w42],[3,4,13,9,6,14,2,20,22,23,33,32,83,47,37]),([w4,w12,w6,w18,w418,w42],[3,4,6,7,14,13,1,12,2,21,105,142]),([w6,w314,w378,w265,w18,w42],[3,49,5,7,6,13,2,1,89,90,38,105])]
noncomputable def s20_G5x36 : List StP :=[([w419,w4,w6,w314,w18,w42],[2,3,4,6,7,12,13,15,29,1,43,66,89,11,102]),([w281,w301,w4,w6,w5,w407],[1,2,3,7,5,24,37,19,13,6,47,14,34]),([w281,w394,w4,w6,w5,w42],[1,2,3,4,5,7,24,37,6,13,34]),([w281,w6,w5,w42,w313,w316],[0,1,6,21,13,38,3,7,2,49,45,64,100]),([w420,w4,w6,w5,w18,w42],[4,5,6,7,25,63,21,27,2,3,45,84,105]),([w318,w4,w6,w5,w18,w42],[0,2,3,4,5,7,6,25,11,27,38]),([w4,w6,w314,w286,w42,w339],[3,6,27,7,89,37,4,1,43,5,15,12,102]),([w6,w421,w5,w18,w42,w313],[2,6,13,50,3,49,12,21,1,44,45,7,15,73,37,101,105])]
noncomputable def s20_G5x37 : List StP :=[([w336,w422,w4,w6,w18,w42],[3,4,5,7,6,12,2,1,89,13,37,105,133,142]),([w4,w6,w208,w423,w18,w42],[6,7,66,17,9,2,5,19,22,21,31,37,101]),([w4,w6,w329,w265,w18,w42],[6,7,5,27,19,2,31,38,1,89,37,67,126,101]),([w6,w314,w265,w18,w42,w313],[6,13,2,3,49,7,38,1,59,5,89,74,37,105,101])]
noncomputable def s20_G5x38 : List StP :=[([w404,w6,w5,w18,w384,w42],[1,49,6,25,14,20,7,64,2,3,35,75,21,13]),([w217,w410,w6,w18,w42,w313],[1,11,49,7,6,21,13,12,28,32,3,66,5,64,20,73,143]),([w341,w26,w6,w18,w42,w313],[2,6,1,3,49,7,20,73,64,42,32,50,35,5,37,114]),([w26,w6,w5,w18,w384,w42],[3,49,6,7,14,20,64,1,30,2,42,66,25,37]),([w60,w6,w314,w18,w313],[2,6,13,1,74,21,3,7,49,64,11,73,34,15,12,101,105])]
noncomputable def s20_G5x39 : List StP :=[([w331,w325,w5,w25,w18,w42],[2,6,3,7,37,13,5,51,1,71,45,15,73,107]),([w403,w341,w6,w18,w42,w313],[6,3,49,7,20,73,64,1,2,42,32,50,5,37,114,143]),([w26,w358,w6,w18,w42,w313],[2,6,1,3,49,30,73,64,42,32,50,5,89,70,37,138]),([w332,w223,w5,w18,w42,w313],[1,40,6,50,13,21,49,33,88,83,7,66,89,15,73,53,101]),([w301,w4,w6,w5,w18,w407],[1,2,3,13,10,63,7,5,34,4,57,47,64,14]),([w424,w4,w6,w5,w18,w42],[1,2,3,4,5,13,10,63,9,6,7,100]),([w315,w6,w5,w286,w42,w316],[0,1,37,3,87,4,7,12,9,40,6,5,89,68,142])]
noncomputable def s20_G5x40 : List StP :=[([w17,w4,w328,w6,w5,w42],[23,3,7,21,51,13,1,4,38,2,42,6,45,34]),([w281,w4,w425,w6,w5,w316],[1,3,21,7,38,6,4,5,2,23,42,45,78,13,14,100]),([w281,w4,w328,w6,w5,w42],[1,3,4,5,7,21,38,6,2,42,45,13,126]),([w337,w364,w4,w6,w18,w42],[88,6,7,5,38,13,2,15,31,89,19,133,102,126]),([w4,w358,w6,w269,w42],[1,17,2,9,3,6,5,27,76,7,142,102]),([w4,w6,w15,w18,w269,w42],[1,2,3,5,7,8,11,29,4,6,76,34,102]),([w6,w5,w286,w42,w313,w316],[1,6,37,13,12,3,7,40,49,45,89,64,68,100,142])]
noncomputable def s20_G5x41 : List StP :=[([w331,w217,w6,w18,w316],[1,3,7,5,6,78,13,91,14,24,11,37,45,126,105,133]),([w80,w326,w4,w6,w314,w42],[1,3,17,2,31,6,57,5,42,4,7,89,13,34,9]),([w80,w17,w4,w6,w314,w42],[2,3,10,1,63,6,23,42,4,57,7,5,13,87,34,119]),([w277,w5,w18,w42,w313,w339],[0,2,6,13,37,3,7,72,1,49,45,66,15,74,73]),([w38,w4,w6,w5,w42,w426],[2,42,3,53,10,41,4,26,11,23,6,5,15,13]),([w149,w4,w328,w6,w5,w42],[0,1,4,5,21,27,17,6,3,2,48,45,62,13,87]),([w4,w6,w329,w18,w427,w42],[1,7,5,17,34,11,2,6,89,24,64,41,9,152,126]),([w4,w6,w314,w387,w342,w42],[1,3,4,17,15,34,6,7,2,48,89,11,13,101,142])]
noncomputable def s20_G5x42 : List StP :=[([w331,w326,w6,w314,w18,w42],[1,3,7,5,24,2,37,34,28,43,49,6,11,185]),([w331,w17,w6,w314,w18,w42],[2,3,7,5,15,13,37,1,49,6,26,89,24,105,165,185]),([w281,w4,w6,w314,w42,w339],[3,6,7,13,2,37,4,1,43,5,89,15,12,102]),([w428,w4,w6,w5,w18,w42],[2,50,6,7,5,13,38,15,29,88,3,45,84,31,27,126]),([w304,w322,w6,w18,w42],[1,2,3,6,5,7,29,13,37,24,38,11,126,142]),([w12,w6,w5,w286,w42,w330],[0,3,5,7,13,34,1,51,40,71,49,47,89,61,37,100,108,114])]
noncomputable def s20_G5x43 : List StP :=[([w331,w322,w6,w18,w42],[1,2,6,3,7,5,13,37,38,24,11,15,49,126,142]),([w281,w4,w358,w6,w42,w316],[1,3,7,4,38,6,13,21,2,45,5,78,126]),([w4,w12,w6,w208,w18,w317],[3,4,6,7,14,1,5,2,23,42,61,76,68,93,110]),([w4,w322,w6,w342,w42],[1,17,3,4,5,6,27,89,9,7,2,142,126]),([w321,w322,w6,w302,w18,w42],[3,49,5,7,6,87,2,37,1,89,105]),([w12,w6,w5,w18,w42,w395],[13,3,7,5,34,33,51,2,43,88,83,49,47,37,108,101,114])]
noncomputable def s20_D5 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s20_G5x0) (BL s20_G5x1)) (BN (BL s20_G5x2) (BL s20_G5x3))) (BN (BL s20_G5x4) (BL s20_G5x5))) (BN (BN (BN (BL s20_G5x6) (BL s20_G5x7)) (BL s20_G5x8)) (BN (BN (BL s20_G5x9) (BL s20_G5x10)) (BL s20_G5x11)))) (BN (BN (BN (BN (BL s20_G5x12) (BL s20_G5x13)) (BL s20_G5x14)) (BN (BN (BL s20_G5x15) (BL s20_G5x16)) (BN (BL s20_G5x17) (BL s20_G5x18)))) (BN (BN (BN (BL s20_G5x19) (BL s20_G5x20)) (BN (BL s20_G5x21) (BL s20_G5x22))) (BN (BL s20_G5x23) (BN (BL s20_G5x24) (BL s20_G5x25)))))) (BN (BN (BN (BN (BL s20_G5x26) (BL s20_G5x27)) (BN (BL s20_G5x28) (BL s20_G5x29))) (BN (BN (BL s20_G5x30) (BL s20_G5x31)) (BN (BL s20_G5x32) (BN (BL s20_G5x33) (BL s20_G5x34))))) (BN (BN (BN (BN (BL s20_G5x35) (BL s20_G5x36)) (BL s20_G5x37)) (BN (BL s20_G5x38) (BL s20_G5x39))) (BN (BN (BL s20_G5x40) (BL s20_G5x41)) (BN (BL s20_G5x42) (BL s20_G5x43))))))
set_option maxHeartbeats 0 in theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x1 : K true s20_T s20_t 4 s20_D4 s20_G5x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x2 : K true s20_T s20_t 4 s20_D4 s20_G5x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x3 : K true s20_T s20_t 4 s20_D4 s20_G5x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x4 : K true s20_T s20_t 4 s20_D4 s20_G5x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x5 : K true s20_T s20_t 4 s20_D4 s20_G5x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x6 : K true s20_T s20_t 4 s20_D4 s20_G5x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x7 : K true s20_T s20_t 4 s20_D4 s20_G5x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x8 : K true s20_T s20_t 4 s20_D4 s20_G5x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x9 : K true s20_T s20_t 4 s20_D4 s20_G5x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x10 : K true s20_T s20_t 4 s20_D4 s20_G5x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x11 : K true s20_T s20_t 4 s20_D4 s20_G5x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x12 : K true s20_T s20_t 4 s20_D4 s20_G5x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x13 : K true s20_T s20_t 4 s20_D4 s20_G5x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x14 : K true s20_T s20_t 4 s20_D4 s20_G5x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x15 : K true s20_T s20_t 4 s20_D4 s20_G5x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x16 : K true s20_T s20_t 4 s20_D4 s20_G5x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x17 : K true s20_T s20_t 4 s20_D4 s20_G5x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x18 : K true s20_T s20_t 4 s20_D4 s20_G5x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x19 : K true s20_T s20_t 4 s20_D4 s20_G5x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x20 : K true s20_T s20_t 4 s20_D4 s20_G5x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x21 : K true s20_T s20_t 4 s20_D4 s20_G5x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x22 : K true s20_T s20_t 4 s20_D4 s20_G5x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x23 : K true s20_T s20_t 4 s20_D4 s20_G5x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x24 : K true s20_T s20_t 4 s20_D4 s20_G5x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x25 : K true s20_T s20_t 4 s20_D4 s20_G5x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x26 : K true s20_T s20_t 4 s20_D4 s20_G5x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x27 : K true s20_T s20_t 4 s20_D4 s20_G5x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x28 : K true s20_T s20_t 4 s20_D4 s20_G5x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x29 : K true s20_T s20_t 4 s20_D4 s20_G5x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x30 : K true s20_T s20_t 4 s20_D4 s20_G5x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x31 : K true s20_T s20_t 4 s20_D4 s20_G5x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x32 : K true s20_T s20_t 4 s20_D4 s20_G5x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x33 : K true s20_T s20_t 4 s20_D4 s20_G5x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x34 : K true s20_T s20_t 4 s20_D4 s20_G5x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x35 : K true s20_T s20_t 4 s20_D4 s20_G5x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x36 : K true s20_T s20_t 4 s20_D4 s20_G5x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x37 : K true s20_T s20_t 4 s20_D4 s20_G5x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x38 : K true s20_T s20_t 4 s20_D4 s20_G5x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x39 : K true s20_T s20_t 4 s20_D4 s20_G5x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x40 : K true s20_T s20_t 4 s20_D4 s20_G5x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x41 : K true s20_T s20_t 4 s20_D4 s20_G5x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x42 : K true s20_T s20_t 4 s20_D4 s20_G5x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C5x43 : K true s20_T s20_t 4 s20_D4 s20_G5x43 = true := by decide +kernel
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LN (LN (LN (LN (LN (LN (LL s20_B s20_W s20_I4 s20_C5x0) (LL s20_B s20_W s20_I4 s20_C5x1)) (LN (LL s20_B s20_W s20_I4 s20_C5x2) (LL s20_B s20_W s20_I4 s20_C5x3))) (LN (LL s20_B s20_W s20_I4 s20_C5x4) (LL s20_B s20_W s20_I4 s20_C5x5))) (LN (LN (LN (LL s20_B s20_W s20_I4 s20_C5x6) (LL s20_B s20_W s20_I4 s20_C5x7)) (LL s20_B s20_W s20_I4 s20_C5x8)) (LN (LN (LL s20_B s20_W s20_I4 s20_C5x9) (LL s20_B s20_W s20_I4 s20_C5x10)) (LL s20_B s20_W s20_I4 s20_C5x11)))) (LN (LN (LN (LN (LL s20_B s20_W s20_I4 s20_C5x12) (LL s20_B s20_W s20_I4 s20_C5x13)) (LL s20_B s20_W s20_I4 s20_C5x14)) (LN (LN (LL s20_B s20_W s20_I4 s20_C5x15) (LL s20_B s20_W s20_I4 s20_C5x16)) (LN (LL s20_B s20_W s20_I4 s20_C5x17) (LL s20_B s20_W s20_I4 s20_C5x18)))) (LN (LN (LN (LL s20_B s20_W s20_I4 s20_C5x19) (LL s20_B s20_W s20_I4 s20_C5x20)) (LN (LL s20_B s20_W s20_I4 s20_C5x21) (LL s20_B s20_W s20_I4 s20_C5x22))) (LN (LL s20_B s20_W s20_I4 s20_C5x23) (LN (LL s20_B s20_W s20_I4 s20_C5x24) (LL s20_B s20_W s20_I4 s20_C5x25)))))) (LN (LN (LN (LN (LL s20_B s20_W s20_I4 s20_C5x26) (LL s20_B s20_W s20_I4 s20_C5x27)) (LN (LL s20_B s20_W s20_I4 s20_C5x28) (LL s20_B s20_W s20_I4 s20_C5x29))) (LN (LN (LL s20_B s20_W s20_I4 s20_C5x30) (LL s20_B s20_W s20_I4 s20_C5x31)) (LN (LL s20_B s20_W s20_I4 s20_C5x32) (LN (LL s20_B s20_W s20_I4 s20_C5x33) (LL s20_B s20_W s20_I4 s20_C5x34))))) (LN (LN (LN (LN (LL s20_B s20_W s20_I4 s20_C5x35) (LL s20_B s20_W s20_I4 s20_C5x36)) (LL s20_B s20_W s20_I4 s20_C5x37)) (LN (LL s20_B s20_W s20_I4 s20_C5x38) (LL s20_B s20_W s20_I4 s20_C5x39))) (LN (LN (LL s20_B s20_W s20_I4 s20_C5x40) (LL s20_B s20_W s20_I4 s20_C5x41)) (LN (LL s20_B s20_W s20_I4 s20_C5x42) (LL s20_B s20_W s20_I4 s20_C5x43))))))
noncomputable def s20_G6x0 : List StP :=[([w362,w282,w4,w6,w18,w42],[0,1,3,6,21,7,5,11,50,27,19,20,10,24,12,22,4,110,126,100]),([w260,w4,w12,w6,w5,w18,w42],[3,13,14,7,24,37,12,2,4,6,69,25,73,34,142,100,101,117,119,135]),([w80,w364,w4,w6,w5,w18,w42],[0,2,50,7,12,6,5,31,15,23,42,3,45,19,13,101,105,114,149]),([w326,w4,w6,w314,w18,w42],[0,1,3,4,5,7,24,2,34,10,38,9,28,6,11,174,142,101,126,102]),([w281,w12,w6,w5,w18,w42,w313],[0,3,49,7,64,1,37,24,40,2,50,6,5,12,138,108]),([w4,w12,w6,w223,w18,w42],[0,3,4,5,6,7,27,2,40,37,31,11,10,88,1,50,119,148,105,127]),([w12,w6,w361,w18,w42,w313],[0,6,1,2,49,37,13,7,64,12,11,34,24,73,88,77,50,3,5,117,101,142,126])]
noncomputable def s20_G6x1 : List StP :=[([w325,w4,w6,w5,w18,w50,w42],[2,3,6,10,7,13,14,4,45,5,12,73,108,127,107]),([w80,w149,w4,w6,w302,w5,w42],[0,2,3,57,5,6,10,12,27,1,48,4,45,13,63,9,60,101,140,110,149]),([w289,w2,w4,w6,w208,w18,w42],[6,2,7,5,27,19,10,38,34,17,1,77,46,51,31,82,126,156,101]),([w17,w4,w6,w314,w18,w42],[0,2,3,4,5,7,1,13,10,17,11,27,6,26,24,127,174,101,126,105,119]),([w17,w12,w6,w5,w18,w42,w313],[0,3,49,7,64,13,37,1,40,2,50,6,5,26,24,12,105,154,108,169]),([w4,w12,w6,w18,w269,w42],[0,3,5,7,1,2,37,34,29,24,11,12,10,9,32,6,76,142,181,152,127]),([w4,w6,w5,w18,w384,w42],[1,2,4,6,8,27,31,14,19,11,3,20,37,143,114,119,126]),([w355,w6,w5,w18,w42,w313],[0,1,6,3,49,7,64,25,37,20,13,12,73,2,5,117,108,101,107,143,126]),([w6,w5,w18,w384,w42],[0,1,2,3,49,6,7,8,13,14,64,21,11,20,37,108,143,169,114])]
noncomputable def s20_G6x2 : List StP :=[([w429,w4,w12,w6,w5,w286,w42],[3,4,7,14,37,1,24,13,9,40,6,5,11,25,142,110]),([w80,w17,w4,w6,w302,w5,w42],[0,2,3,23,7,51,37,13,1,4,57,6,45,12,27,53,119,100]),([w17,w4,w6,w5,w388,w42],[0,3,57,11,5,13,10,1,7,50,20,27,12,71,4,6,108,110,100,101]),([w4,w6,w5,w430,w42],[1,3,57,6,89,10,27,5,71,7,20,12,14,108,100]),([w321,w12,w6,w5,w18,w42],[0,3,49,5,6,7,1,37,87,24,20,12,40,2,50,105,119,117,114]),([w346,w6,w5,w347,w18,w42],[0,2,49,1,3,6,7,64,25,14,21,11,30,20,37,33,48,75,13,143,114,108])]
noncomputable def s20_G6x3 : List StP :=[([w331,w282,w6,w5,w18,w42],[1,6,3,7,5,11,14,38,34,24,15,13,2,49,126,128,114]),([w331,w358,w6,w5,w18,w42],[1,6,3,7,5,14,38,24,13,15,2,49,70,20,126,167,129,114]),([w325,w80,w6,w5,w18,w313],[0,2,37,6,3,7,12,64,73,11,20,29,38,1,49,13,54,14,108,101,105,114]),([w385,w4,w12,w6,w5,w286,w42],[0,3,1,37,14,24,7,13,9,40,43,23,71,4,6,11,73,142,100,110]),([w79,w4,w5,w34,w42],[2,10,3,4,14,42,6,9,7,25,5,56,1,108,100]),([w217,w12,w6,w18,w42,w313],[0,1,11,3,49,7,6,37,64,13,12,24,73,40,28,50,45,5,142,117,114,126]),([w431,w4,w6,w5,w18,w42],[0,2,3,4,5,20,27,7,1,10,17,11,50,105,108,127,100,101]),([w332,w12,w6,w5,w18,w42,w313],[0,6,49,37,73,34,3,1,40,2,33,7,15,24,64,25,13,117,100,114]),([w301,w4,w12,w6,w208,w18],[3,4,6,37,1,5,7,27,2,19,24,11,29,12,34,32,68,126,105,110]),([w4,w321,w292,w6,w5,w18,w42],[2,6,5,29,10,9,12,63,1,3,80,27,143,101]),([w4,w12,w6,w208,w18,w42,w313],[0,6,1,2,9,63,37,19,10,42,32,3,4,5,11,64,68,101,126,144]),([w4,w12,w5,w18,w50,w42],[0,3,4,6,7,61,1,37,80,63,20,24,14,10,40,2,50,105,110,107,114,127,108]),([w4,w6,w393,w5,w18,w50,w42],[3,4,6,7,14,13,37,1,2,45,15,110,127,108]),([w4,w393,w5,w18,w50,w42],[0,3,4,6,7,61,1,37,80,63,20,24,14,10,40,2,50,105,110,107,114,127,108]),([w321,w292,w6,w5,w18,w42],[0,2,3,6,5,7,29,37,12,9,11,73,38,1,87,80,108,105,143,101]),([w12,w6,w208,w18,w42,w313],[0,6,1,2,34,3,7,64,37,24,11,12,13,32,49,5,68,105,101,142,156,99]),([w60,w6,w5,w18,w313,w339],[0,2,6,13,3,7,72,73,21,74,49,64,11,20,37,1,15,12,101,105,108])]
noncomputable def s20_G6x4 : List StP :=[([w432,w217,w4,w6,w18,w42],[3,7,5,1,6,21,16,11,17,27,10,15,24,28,50,4,45,126,142,102,107]),([w429,w12,w6,w5,w18,w42,w313],[3,7,1,37,49,13,24,73,40,2,50,57,6,64,14,34,142,107]),([w217,w294,w4,w6,w18,w42],[0,4,5,7,6,31,27,37,66,11,38,1,45,67,114,144,110,133]),([w0,w4,w6,w433,w5,w18,w42],[6,5,29,21,10,13,7,50,20,15,24,30,1,2,33,3,27,100,105,126]),([w2,w4,w6,w18,w269,w42],[0,1,5,2,7,31,34,24,11,19,38,9,51,10,77,6,76,152,146,162]),([w4,w12,w6,w265,w18,w42],[0,3,4,5,6,7,27,2,37,31,11,10,1,38,102,127,105,119,156]),([w4,w6,w3,w433,w5,w18,w42],[6,5,29,21,27,50,3,24,20,37,1,44,2,7,62,100,101]),([w4,w6,w208,w314,w265,w18,w42],[0,3,6,9,7,5,19,38,2,1,4,68,21,13,105,102]),([w295,w6,w5,w18,w42,w313],[0,6,11,37,13,50,3,49,64,7,41,73,20,38,1,5,100,170,101,143]),([w434,w6,w5,w18,w42,w313],[2,6,13,1,3,64,73,21,7,50,41,11,20,37,5,24,108,138,101])]
noncomputable def s20_G6x5 : List StP :=[([w260,w80,w4,w6,w5],[2,10,42,38,3,23,13,16,57,7,6,4,108,101,119]),([w291,w2,w4,w6,w18,w42],[0,1,2,7,6,5,38,27,31,24,19,11,51,20,10,77,4,62,34,143,152,100]),([w303,w6,w5,w265,w18,w42],[0,2,3,6,5,7,27,19,38,11,21,20,1,37,105,108,158,140,156]),([w289,w4,w12,w208,w18,w42],[2,3,6,17,1,5,9,7,37,19,24,11,10,12,13,58,126,142,102,122]),([w289,w6,w5,w18,w42,w313],[2,6,13,37,3,7,64,73,38,11,20,1,5,100,105,108,143,101]),([w419,w4,w6,w5,w18,w42,w339],[0,2,3,6,27,7,4,12,15,29,43,45,11,25,51,37,160,101,107]),([w435,w4,w6,w5,w18,w42],[0,3,4,6,5,1,2,30,10,20,27,17,51,7,11,24,50,126,105,119]),([w38,w4,w6,w5,w34,w42],[0,2,10,3,4,14,42,13,7,85,41,5,56,27,6,26,24,108,102,100]),([w75,w6,w5,w45,w42],[0,2,33,3,37,13,9,4,6,17,85,14,23,47,108,101,119]),([w4,w6,w436,w5,w18,w42],[2,3,4,5,6,7,27,10,50,11,34,1,101,119]),([w4,w6,w5,w286,w42,w313],[1,6,89,10,27,71,4,16,19,20,12,3,49,5,100,180,108]),([w437,w6,w5,w18,w42,w313],[6,1,2,49,64,7,13,37,12,25,11,20,30,73,50,3,5,21,143,117,108,114]),([w292,w6,w5,w18,w42,w313],[2,6,37,3,7,64,73,12,34,11,38,1,5,56,13,100,108,105,143,101]),([w6,w5,w359,w42,w313],[2,37,42,6,13,38,3,57,7,73,64,20,85,23,101,108,138]),([w6,w5,w286,w42,w313],[0,1,6,89,37,13,71,49,3,73,7,64,20,12,5,108,138,180,100])]
noncomputable def s20_G6x6 : List StP :=[([w80,w17,w304,w6,w5,w42],[2,1,23,3,7,51,37,38,6,13,57,20,50,42,27,14,34,107,108,100,119]),([w332,w355,w6,w5,w18,w42,w313],[6,49,1,34,3,25,73,37,20,2,33,7,15,24,64,143,117]),([w315,w4,w6,w5,w286,w42],[1,4,11,10,5,71,27,85,9,14,12,3,6,87,100,180,108]),([w75,w140,w6,w5,w34,w42],[0,2,4,37,3,5,13,42,7,9,85,11,15,41,14,56,27,33,6,24,108,177,100]),([w4,w12,w358,w6,w18,w42],[0,3,4,5,6,7,1,37,27,24,12,10,40,2,50,45,126,110,142]),([w4,w60,w6,w314,w18,w339],[0,3,6,7,27,2,4,15,43,74,5,31,11,37,34,1,58,12,101,102]),([w4,w6,w376,w314,w18,w42],[0,1,3,4,5,7,2,6,27,10,17,41,29,24,89,11,34,126,142,101,102,127,174]),([w4,w6,w19,w314,w18,w42],[0,1,2,3,4,30,5,6,27,10,17,29,24,89,11,69,70,126,101,102,142,127]),([w4,w6,w329,w18,w42],[0,1,2,6,7,5,27,10,17,19,11,24,34,101,102,152,140,126]),([w4,w6,w314,w18,w42],[1,2,3,4,5,6,7,27,10,17,11,24,34,101,142,102,174,127]),([w4,w6,w438,w18,w42],[1,2,3,4,5,6,7,8,9,10,11,12,13,101,119]),([w6,w263,w5,w18,w313],[1,2,6,13,37,38,3,49,7,64,11,24,20,73,15,105,114])]
noncomputable def s20_G6x7 : List StP :=[([w331,w6,w5,w265,w18,w42],[0,2,6,3,7,5,13,38,15,11,21,20,1,49,37,105,108,158,101,156]),([w192,w4,w6,w314,w18,w42],[2,3,4,5,7,10,6,24,9,11,1,26,13,142,156,126,122]),([w26,w4,w12,w6,w45,w18,w42],[0,3,4,6,30,14,1,2,37,40,42,32,45,47,5,11,13,100,127,101,102]),([w315,w12,w6,w5,w18,w42],[0,3,4,5,87,7,1,37,9,24,12,40,83,11,117,100,119,142,101,114]),([w4,w12,w6,w208,w286,w42],[0,3,1,6,5,37,11,27,7,19,24,34,10,12,2,71,4,68,126,142,102]),([w4,w140,w6,w314,w18,w42],[0,2,3,4,5,7,1,6,11,10,17,9,15,41,42,24,13,156,142,101,127,122]),([w4,w6,w314,w5,w18,w342,w42],[1,3,4,5,7,38,34,6,11,24,126,102,101,107])]
noncomputable def s20_G6x8 : List StP :=[([w331,w6,w19,w5,w18,w42,w339],[0,3,2,6,30,13,15,12,37,1,43,49,45,7,5,11,20,101,105,126,100,165]),([w80,w17,w4,w6,w5,w42,w339],[0,2,3,7,37,6,23,12,13,1,4,57,45,5,27,34,53,108,101,110,135]),([w334,w4,w6,w5,w18,w42],[1,2,3,4,6,27,10,63,19,25,11,20,41,16,7,143,117,100,107,108]),([w4,w358,w6,w5,w18,w42,w339],[3,6,7,4,15,12,38,13,1,2,43,5,70,20,102,126,110]),([w12,w6,w5,w18,w286,w42,w313],[0,3,49,7,1,64,37,24,73,40,6,5,11,25,142,100,107,117]),([w6,w5,w347,w34,w42,w313],[0,2,37,49,24,85,6,13,3,73,64,20,1,7,14,34,114,108,138,164]),([w6,w5,w18,w50,w42,w313],[2,6,13,37,3,49,7,73,64,11,20,1,15,105,114]),([w6,w5,w18,w348,w42,w313],[0,2,6,13,37,3,49,24,73,64,11,20,8,41,1,7,75,15,114,105,137,107,108]),([w5,w18,w50,w42,w313],[1,2,6,56,37,38,3,49,7,64,11,24,20,73,61,105,114])]
noncomputable def s20_G6x9 : List StP :=[([w331,w429,w26,w6,w5,w18,w42],[3,1,2,30,13,14,34,11,24,43,22,23,32,50,49,6,7,5,37,101,108]),([w325,w17,w6,w5,w18,w42,w313],[0,2,3,7,13,37,73,12,1,49,6,5,11,54,53,108,101,105,107]),([w325,w4,w358,w6,w18,w42],[0,2,3,6,10,7,5,12,27,16,17,11,1,4,18,102,142,107,148,110,127]),([w325,w4,w5,w25,w18,w42],[0,2,3,6,10,7,5,12,27,25,16,17,11,51,8,1,4,102,168,153,105]),([w389,w26,w6,w5,w18,w42,w313],[0,6,34,49,73,3,7,1,2,42,59,32,5,30,25,117,143]),([w281,w4,w12,w6,w208,w42],[0,3,1,6,5,37,7,2,27,19,24,34,10,12,32,4,11,78,126,110,102,142]),([w304,w6,w302,w5,w18,w42],[0,2,3,6,5,7,29,13,12,37,11,20,38,1,108,105,149]),([w4,w6,w208,w5,w439,w18,w42],[50,6,7,9,38,2,5,15,24,3,19,84,46,21,101,158,102])]
noncomputable def s20_G6x10 : List StP :=[([w192,w17,w6,w5,w42,w313],[0,2,37,3,49,7,6,73,34,26,13,53,64,1,5,24,114,108,138]),([w409,w4,w6,w314,w5,w18,w42],[3,4,5,7,24,38,6,20,2,13,142,153,102,126]),([w281,w6,w5,w42,w313],[0,1,2,6,13,37,38,3,49,7,64,20,24,73,5,114,138,139,100])]
noncomputable def s20_G6x11 : List StP :=[([w331,w12,w6,w5,w18,w42,w440],[0,3,7,1,37,5,13,24,40,2,50,6,47,58,61,64,14,34,108,126,101,105,107]),([w331,w6,w302,w5,w18,w42],[0,2,6,3,7,5,12,13,15,37,11,20,51,38,1,49,108,105,149]),([w291,w4,w12,w6,w18,w42],[0,3,1,2,6,5,7,29,37,27,24,11,10,12,32,4,34,105,126,119,127]),([w4,w12,w441,w6,w5,w18,w42],[3,4,13,7,14,37,1,24,40,23,6,11,25,34,142,100,110,117]),([w346,w6,w5,w18,w442,w42,w313],[2,49,1,21,13,73,7,25,44,57,6,5,11,24,41,143,114]),([w6,w5,w18,w443,w42,w313],[0,1,2,6,37,34,8,49,64,3,73,11,7,143,114,100,105,108])]
noncomputable def s20_G6x12 : List StP :=[([w331,w26,w6,w5,w18,w34,w42],[0,3,5,14,2,30,13,24,1,42,49,6,7,66,11,61,25,37,128,126]),([w325,w4,w5,w357,w34,w42],[2,3,10,5,16,7,12,56,17,27,1,42,4,6,102,108,100,135]),([w325,w4,w5,w18,w50,w42],[2,3,6,10,7,27,14,12,17,11,16,20,1,4,5,108,137,105,107]),([w334,w12,w6,w5,w18,w42,w313],[0,6,49,1,64,37,24,34,3,40,2,7,25,12,100,117]),([w4,w12,w6,w5,w45,w34,w42],[0,3,4,13,14,7,37,42,6,1,2,23,71,45,69,65,34,102,110,142]),([w4,w12,w6,w5,w18,w50,w42],[3,4,6,7,14,13,37,1,2,45,15,110,127,108]),([w4,w12,w6,w5,w210,w286,w42],[0,3,1,37,14,6,7,40,43,42,71,4,45,47,89,13,73,100,142,102,126,139]),([w4,w6,w360,w5,w18,w42,w313],[1,6,8,4,37,27,19,10,2,3,49,45,5,20,12,169,126,100,101]),([w4,w6,w5,w357,w359,w42],[0,2,3,5,12,16,10,7,17,1,42,6,18,108,102,100,101,135]),([w4,w6,w5,w444,w18,w42],[2,3,6,15,16,12,7,10,17,11,20,1,13,108,101,105,135]),([w4,w6,w5,w18,w317,w42],[0,1,3,4,6,37,7,14,24,20,29,12,10,40,2,50,68,13,105,110,100,101]),([w6,w360,w5,w18,w42,w313],[0,1,6,8,49,3,7,64,37,13,12,73,2,45,5,20,108,169,114,100,126,143])]
noncomputable def s20_G6x13 : List StP :=[([w80,w327,w4,w6,w5,w42],[0,1,17,2,10,3,23,6,7,51,34,57,9,20,47,13,108,114,119]),([w445,w4,w6,w302,w18,w42],[0,3,4,6,27,5,2,7,10,12,17,11,15,32,105,119,127,117,144]),([w147,w446,w4,w6,w5,w18,w42],[3,6,9,1,4,8,15,7,11,2,5,18,12,117,126]),([w332,w6,w5,w18,w447,w42,w313],[2,37,49,34,73,1,3,25,41,33,6,7,11,15,24,64,114,108]),([w0,w4,w6,w5,w18,w51,w42],[0,2,6,13,31,50,7,14,1,33,72,3,4,45,24,63,27,73,107,101,105]),([w448,w6,w5,w359,w42],[2,37,23,14,42,38,3,27,7,9,85,6,101,119]),([w315,w6,w5,w286,w42],[0,1,4,11,37,85,5,87,3,7,9,14,12,6,108,119,100,180]),([w4,w6,w3,w5,w18,w51,w42],[2,6,27,14,50,3,31,37,16,1,44,72,4,45,7,63,107,100,101]),([w4,w6,w5,w18,w449,w42],[1,2,3,5,13,7,16,31,50,11,27,37,43,6,26,24,12,108,102,100])]
noncomputable def s20_G6x14 : List StP :=[([w325,w6,w19,w5,w18,w42,w313],[0,3,2,6,30,37,12,73,13,1,49,45,5,11,20,54,100,107,108,101,169]),([w450,w4,w12,w6,w286,w42],[0,3,4,14,1,6,27,7,37,11,24,10,12,40,2,71,45,126,142,102]),([w217,w281,w4,w12,w6,w42],[0,3,4,5,7,1,37,28,6,27,24,79,12,10,40,50,45,11,110,126]),([w341,w6,w18,w42,w313],[0,1,2,6,13,37,38,3,49,7,64,11,24,20,73,5,114,143,133,170,107]),([w451,w4,w12,w6,w18,w42],[3,4,5,6,37,7,1,27,24,20,12,10,40,2,50,79,126,105,108,107]),([w451,w6,w18,w42,w313],[1,2,6,13,37,38,3,49,7,64,11,24,20,73,5,105,114]),([w26,w6,w5,w18,w42,w313,w440],[0,3,1,2,30,64,13,21,34,12,32,50,49,6,5,76,37,101,105,138]),([w332,w6,w5,w18,w34,w42,w313],[2,37,49,13,73,3,25,1,57,6,7,11,15,24,36,85,114,108,143]),([w446,w4,w12,w6,w18,w42],[3,4,5,6,37,7,1,11,27,24,9,12,10,40,28,50,126,110,101,117]),([w4,w12,w6,w5,w45,w36,w42],[0,48,4,1,37,14,27,6,7,9,40,2,42,50,3,57,45,13,142,100,107]),([w4,w12,w265,w18,w42],[0,3,4,5,6,7,27,2,1,24,31,11,12,32,126,142,105,127,102,122]),([w4,w6,w314,w18,w342,w42,w339],[0,3,4,7,12,15,38,34,1,2,43,6,5,89,11,101,142,122,119,140]),([w12,w6,w5,w18,w57,w42],[0,3,4,6,7,64,1,37,65,14,24,20,12,10,40,2,50,105,110,117,108]),([w358,w6,w18,w42,w313],[0,1,2,6,13,37,38,3,49,7,64,11,24,73,5,114,142,170,107,154]),([w6,w5,w25,w18,w42,w313],[0,2,6,13,37,3,49,7,25,73,64,11,8,1,5,169,114,101,105,107])]
noncomputable def s20_G6x15 : List StP :=[([w331,w17,w6,w5,w18,w42,w339],[0,2,3,7,15,13,12,37,1,43,49,6,5,11,53,108,166,101,105,129]),([w331,w6,w223,w5,w18,w42],[2,6,50,3,7,5,13,14,38,11,15,21,1,40,49,37,167,108,157,107,148]),([w331,w6,w119,w5,w18,w42],[1,6,8,5,3,2,14,30,34,7,15,12,21,13,49,11,126,128,108]),([w450,w26,w6,w5,w18,w42,w313],[0,3,49,6,73,7,2,13,30,1,59,32,5,11,20,25,138,170,117,142]),([w452,w6,w5,w18,w42],[1,2,3,6,15,73,7,8,34,37,11,13,105,108,116,101])]
noncomputable def s20_G6x16 : List StP :=[([w26,w12,w6,w18,w42,w313],[0,6,3,49,30,73,13,2,37,1,24,21,11,20,64,12,40,32,5,138,100,105,142]),([w453,w6,w5,w359,w42],[2,23,42,38,14,3,37,6,7,13,57,20,87,140,119]),([w454,w6,w5,w286,w42],[1,4,11,71,14,37,3,6,7,13,5,20,12,87,100,108]),([w4,w6,w314,w18,w34,w42],[0,2,3,4,5,10,7,13,24,11,27,1,42,6,142,101,127,126,140,160,161])]
noncomputable def s20_G6x17 : List StP :=[([w80,w4,w28,w6,w5,w18,w42],[1,7,17,2,6,5,29,20,30,21,23,42,4,13,31,172,126]),([w455,w4,w12,w6,w18,w42],[3,6,4,5,7,27,2,1,37,24,31,11,34,10,12,32,58,105,102,122,119]),([w4,w6,w456,w5,w18,w42],[1,3,4,5,6,7,25,37,9,63,13,10,2,20,126,110,108,101,117]),([w4,w6,w457,w5,w18,w42],[1,3,4,5,6,7,38,34,10,24,27,2,126,105,107,108]),([w4,w6,w3,w360,w5,w18,w42],[4,5,6,37,27,3,24,8,10,1,44,2,45,7,20,100,101]),([w4,w6,w393,w5,w18,w42],[1,3,4,5,6,7,37,27,24,20,12,10,40,2,50,34,126,105,100,107]),([w4,w6,w314,w45,w18,w42],[0,1,2,3,4,6,7,10,17,11,24,47,5,13,142,101,122,174,102,126,140,127]),([w4,w6,w314,w387,w18,w42],[0,1,2,3,4,15,6,7,17,11,10,41,42,24,13,101,174,127,142,122]),([w6,w314,w18,w42,w313],[0,1,2,6,13,37,38,3,49,7,64,11,24,34,5,101,142,105])]
noncomputable def s20_G6x18 : List StP :=[([w331,w80,w17,w6,w5,w42],[2,1,6,37,38,3,7,23,51,13,20,50,42,57,14,34,107,108,128,114]),([w362,w140,w6,w5,w18,w42,w313],[0,3,1,6,7,64,21,50,20,41,2,42,59,49,5,24,12,13,34,105,101]),([w458,w26,w4,w6,w5,w18,w42],[7,13,14,9,1,2,24,30,11,43,22,23,32,50,3,4,6,37,126,101,108,117]),([w332,w4,w6,w5,w18,w447,w42],[2,3,4,10,1,15,25,41,16,11,33,6,7,24,34,114,108]),([w4,w12,w6,w459,w5,w18,w42],[3,4,13,7,14,34,37,15,1,2,24,69,25,110,126,108,117])]
noncomputable def s20_G6x19 : List StP :=[([w325,w147,w401,w6,w5,w18],[0,2,6,37,3,7,34,4,18,15,54,73,11,55,13,1,5,63,108,100,105]),([w192,w332,w6,w5,w18,w42,w313],[2,37,49,6,73,34,3,25,41,1,7,26,15,24,13,114]),([w460,w6,w5,w18,w42],[1,2,3,49,5,6,7,8,37,11,20,12,108,114,105]),([w26,w4,w461,w6,w18,w42],[2,3,4,6,5,37,1,7,27,20,24,31,30,11,12,10,32,50,58,105,102,108]),([w281,w4,w12,w358,w6,w42],[0,3,4,5,7,1,6,27,37,24,12,10,40,2,50,45,126,110])]
noncomputable def s20_G6x20 : List StP :=[([w325,w397,w4,w6,w357,w42],[0,3,7,2,10,5,12,16,6,27,17,1,4,45,18,102,133,135,110]),([w325,w397,w4,w6,w18,w42],[0,2,3,6,10,7,5,12,27,16,17,11,1,4,18,102,133,110,142]),([w325,w451,w4,w6,w18,w42],[2,3,6,10,7,5,12,27,16,17,11,20,1,4,18,108,133,105,107]),([w462,w451,w4,w6,w18,w42],[3,4,5,6,7,1,37,27,24,20,12,10,40,2,50,126,105,110,108]),([w217,w4,w6,w5,w18,w42,w356],[0,50,7,12,6,11,27,15,2,28,3,4,20,30,133,126,110,100,114]),([w463,w12,w6,w5,w18,w42,w313],[49,1,64,37,6,7,41,12,40,2,50,3,45,5,24,36,13,142,114]),([w464,w4,w18,w34,w42,w339],[3,2,4,12,56,66,61,10,7,17,11,8,80,43,71,6,58,24,176,137,160,105]),([w332,w346,w6,w5,w18,w42],[2,49,6,73,13,37,3,7,1,34,64,25,21,11,30,41,44,33,101,114,138]),([w4,w461,w6,w3,w5,w18,w42],[4,5,6,37,27,50,3,24,20,10,1,44,2,7,100,101]),([w4,w322,w6,w18,w42],[0,1,2,3,4,5,6,7,27,10,17,11,24,126,142,127,174,105]),([w4,w60,w6,w5,w387,w18,w339],[0,2,3,6,7,4,15,43,74,11,41,14,1,47,5,12,13]),([w4,w6,w225,w5,w18,w42],[1,2,3,5,13,16,9,25,31,50,15,11,37,7,108,100,102,126,101]),([w4,w6,w5,w18,w443,w42],[1,2,3,4,6,8,9,10,19,16,11,7,143,114,100,102,126]),([w4,w6,w5,w18,w51,w339],[0,2,3,6,27,7,4,43,15,14,10,11,72,20,21,16,91,1,5,12,108,127,105]),([w6,w5,w18,w384,w42,w313],[0,1,2,6,13,8,49,21,73,64,11,20,37,3,14,143,114,105])]
noncomputable def s20_G6x21 : List StP :=[([w349,w4,w358,w6,w18,w42],[0,1,3,6,7,5,50,21,27,19,10,24,12,2,22,4,34,126,110,102,127]),([w325,w4,w5,w18,w34,w339],[2,3,7,5,16,56,10,4,61,12,17,11,27,43,6,24,108,137,102]),([w362,w17,w6,w5,w18,w42,w313],[0,3,7,1,13,64,21,50,2,59,49,6,5,26,24,12,139,101]),([w362,w4,w358,w6,w18,w42],[0,1,3,6,21,7,5,50,27,19,10,24,12,2,22,4,70,20,126,110,102,127]),([w429,w26,w4,w12,w6,w18,w42],[3,30,4,13,14,34,2,11,1,24,37,40,23,32,6,5,142]),([w450,w4,w12,w6,w18,w42],[3,4,5,6,7,27,2,1,37,24,31,11,14,10,12,40,32,45,126,102,142,107]),([w217,w4,w12,w6,w286,w42],[0,3,4,37,14,1,6,7,27,11,24,5,12,10,40,28,45,66,126,142,102]),([w289,w4,w6,w5,w378,w18,w42],[2,6,5,27,10,19,38,17,1,3,45,126,101]),([w4,w6,w390,w5,w18,w42],[0,1,3,4,11,10,27,5,25,63,19,9,41,6,7,100,117,101,105,110])]
noncomputable def s20_G6x22 : List StP :=[([w331,w26,w17,w6,w5,w18,w42],[3,5,7,14,2,13,1,30,43,32,50,49,6,26,11,24,37,128,126]),([w325,w4,w5,w18,w449,w42],[2,3,56,31,7,5,16,12,1,50,17,11,27,43,6,24,108,102]),([w465,w6,w5,w18,w42,w313],[2,6,37,3,49,7,24,64,34,73,11,8,1,5,13,53,100,114,105,145,138]),([w79,w6,w5,w18,w42,w313],[2,6,37,3,49,7,73,34,11,1,5,13,53,108,138,114]),([w79,w5,w18,w42,w313],[1,2,6,37,34,38,3,49,7,24,11,73,5,108,114,105]),([w217,w4,w466,w6,w18,w42],[3,5,50,11,6,21,27,19,10,7,66,14,1,45,105,114,102,110]),([w26,w4,w6,w360,w18,w42],[0,2,3,4,6,51,1,37,7,27,31,24,11,30,5,12,10,40,32,45,102,126]),([w0,w4,w6,w5,w18,w170,w42],[0,2,6,4,13,7,50,63,1,22,33,3,45,5,84,21,27,14,133,105,100]),([w4,w6,w3,w5,w18,w170,w42],[0,2,6,27,4,14,50,3,63,1,44,22,45,7,5,21,133,100,105]),([w4,w314,w5,w18,w34,w42,w339],[3,4,7,12,61,56,17,24,2,43,42,6,5,69,25,163,105,108,153]),([w12,w6,w5,w286,w42,w313],[0,3,49,6,7,73,37,1,13,24,64,20,12,40,71,5,89,138,142,100,114,180])]
noncomputable def s20_G6x23 : List StP :=[([w277,w6,w5,w18,w42,w313],[0,2,6,13,37,3,49,7,25,73,64,20,8,1,5,169,100,101,143]),([w26,w6,w5,w18,w42,w313,w339],[0,6,34,3,2,30,49,12,21,1,72,15,56,73,37,38,105,101]),([w38,w4,w6,w5,w42],[0,2,10,42,53,3,4,6,15,27,7,5,20,41,100,102,108]),([w4,w12,w6,w5,w45,w286,w42],[0,3,4,1,37,14,7,6,40,42,71,57,45,89,13,100,110,102,126,142]),([w4,w12,w6,w5,w18,w317,w42],[0,3,4,6,7,14,37,1,40,42,45,47,13,110,126]),([w4,w322,w6,w302,w5,w18,w42],[3,4,5,7,6,12,38,13,20,1,2,119,126,153]),([w4,w6,w5,w18,w467,w42],[2,3,4,6,7,27,14,12,15,31,11,20,63,1,37,105,108,127,100,101]),([w140,w6,w5,w34,w42,w313],[0,2,37,3,49,13,42,6,34,7,64,73,85,11,41,56,1,5,24,114,108,138]),([w346,w6,w5,w18,w34,w42,w313],[0,2,49,13,37,73,7,25,21,1,3,57,6,5,89,75,24,85,114,100,143]),([w6,w5,w357,w42,w313],[0,1,2,6,13,37,38,3,49,7,20,73,5,114,101,138]),([w6,w5,w18,w354,w313],[0,1,2,3,7,49,13,37,38,34,64,11,73,114,101,170])]
noncomputable def s20_G6x24 : List StP :=[([w331,w6,w468,w5,w18,w42],[1,6,2,3,5,30,14,38,34,24,7,11,15,13,64,21,126,105,128]),([w80,w4,w322,w6,w302,w18,w42],[0,3,2,6,5,7,29,37,12,1,23,4,11,13,119]),([w289,w6,w5,w378,w18,w42],[2,3,6,5,7,27,10,19,38,73,11,20,1,105,108,126,101]),([w26,w4,w6,w5,w18,w42,w469],[3,6,9,1,2,51,63,31,42,32,50,4,30,37,126,128,117]),([w149,w4,w12,w6,w208,w18,w42],[0,1,2,5,37,3,27,19,11,24,32,4,6,7,36,68,10,9,101,102,105,110]),([w149,w4,w461,w6,w5,w18,w42],[1,4,5,25,3,27,37,2,33,6,7,36,82,9,179,126,100,101]),([w4,w6,w224,w283,w5,w18,w42],[0,2,3,13,9,10,25,14,21,1,4,7,73,101,100,105]),([w6,w5,w18,w373,w42],[0,2,33,3,5,13,7,14,25,37,11,15,108,100,165,121,107,184])]
noncomputable def s20_G6x25 : List StP :=[([w385,w4,w12,w6,w5,w18,w42],[0,3,13,14,7,1,37,24,40,43,23,4,6,11,25,73,34,142,100,101,117]),([w217,w4,w6,w314,w18,w42,w339],[0,3,7,4,6,11,15,12,13,38,1,2,28,43,45,5,101,102,126]),([w26,w4,w6,w5,w18,w42,w470],[3,6,9,1,2,63,31,14,30,42,32,4,25,73,37,126,102,117]),([w281,w4,w12,w6,w208,w18,w42],[0,3,1,5,37,7,24,2,19,28,32,4,6,11,78,10,110,126,142,174]),([w4,w6,w5,w359,w42],[2,10,23,16,42,38,3,6,27,7,20,108,100])]
noncomputable def s20_G6x26 : List StP :=[([w331,w471,w6,w5,w18,w42],[2,13,1,3,7,5,37,34,15,50,11,51,49,47,24,101,108,105,126]),([w17,w4,w12,w6,w208,w18,w42],[0,3,5,37,7,19,13,2,1,32,4,6,26,11,24,68,10,127,105,110,119]),([w17,w4,w461,w6,w5,w18,w42],[3,4,5,7,37,1,13,50,2,6,26,24,139,126]),([w332,w4,w355,w6,w5,w18,w42],[3,4,6,1,15,25,9,16,20,37,2,33,7,24,82,117,143]),([w320,w4,w6,w5,w18],[0,2,43,3,7,4,5,6,55,9,31,72,11,13,37,100,102,108]),([w4,w12,w6,w472,w18,w42],[3,4,5,6,37,7,1,11,27,24,34,12,10,40,28,50,126,110,142]),([w4,w473,w6,w5,w18,w42],[1,3,4,5,6,7,8,37,9,12,13,10,2,20,108,126,110]),([w4,w6,w5,w474,w42],[1,2,3,6,5,7,76,8,9,10,11,12,13,14,105,100])]
noncomputable def s20_G6x27 : List StP :=[([w325,w147,w6,w5,w18,w313],[0,2,6,37,3,7,34,49,54,64,73,13,11,1,5,12,100,105,101,108]),([w475,w217,w4,w6,w5,w18,w42],[50,3,12,6,5,11,14,41,2,28,42,4,7,20,133,108,110,114]),([w192,w464,w4,w18,w42,w339],[3,2,4,61,6,7,10,9,12,66,17,11,8,32,58,24,56,102,145,160]),([w476,w4,w6,w5,w18,w42,w339],[3,6,7,4,11,15,12,20,13,38,1,2,43,5,110,126]),([w80,w26,w149,w4,w6,w5,w42],[0,3,57,1,2,51,27,6,9,20,31,33,32,50,48,4,13,37,171,101]),([w80,w471,w4,w6,w5,w42],[2,10,3,1,6,23,13,9,7,51,50,57,20,42,4,108,101]),([w26,w4,w6,w5,w18,w42,w405],[0,3,6,9,1,2,30,51,31,12,42,32,50,4,37,126,102]),([w26,w4,w6,w5,w18,w42,w354],[0,3,13,5,7,34,1,2,51,12,30,21,32,50,4,6,47,37,102,119]),([w26,w4,w6,w5,w18,w42,w477],[3,13,5,9,1,2,63,31,51,32,50,4,6,7,47,37,126,101,102,107,117]),([w17,w4,w6,w5,w359,w42],[0,2,23,3,16,10,7,13,12,5,17,27,1,42,6,108,102,100,135]),([w17,w4,w6,w5,w286,w42],[0,3,4,11,5,10,7,13,1,63,27,14,50,71,6,110,108,100,102]),([w4,w12,w6,w361,w18,w42],[4,5,6,7,37,1,2,27,24,11,34,10,12,88,77,50,126,117,101]),([w4,w6,w5,w18,w411,w42,w339],[0,2,3,6,9,10,4,7,15,41,1,61,12,53,102,108]),([w4,w5,w18,w411,w42,w339],[2,3,6,9,4,61,12,7,1,10,50,17,11,41,24,52,108,145]),([w12,w6,w5,w18,w34,w42,w313],[0,3,49,7,64,13,73,37,24,1,2,42,6,5,69,25,142,114,117,170])]
noncomputable def s20_G6x28 : List StP :=[([w478,w4,w6,w314,w18,w42,w339],[0,3,7,4,15,12,6,38,13,1,2,28,43,5,11,34,119]),([w80,w4,w6,w15,w5,w18,w42],[1,3,17,6,5,7,29,37,2,23,42,4,45,13,172,126]),([w281,w4,w6,w5,w286,w42],[0,1,3,4,37,5,24,7,14,12,10,40,2,6,11,119,100,110,142,114,139]),([w4,w355,w6,w5,w18,w42],[1,3,4,5,6,7,25,37,20,27,63,10,2,126,117,108,101,107]),([w4,w479,w6,w5,w18,w42],[1,3,4,5,6,7,38,10,27,24,9,2,20,126,119,100,101,105,117]),([w12,w6,w5,w347,w18,w42,w313],[0,49,1,64,37,24,3,6,40,2,50,48,45,7,12,13,14,114,138,108,143])]
noncomputable def s20_G6x29 : List StP :=[([w331,w6,w343,w5,w18,w42],[1,6,8,5,3,2,34,30,51,7,15,12,13,11,64,126,165,101]),([w192,w4,w314,w5,w18,w42,w339],[3,7,4,61,6,34,12,38,1,2,5,24,69,25,56,102]),([w80,w4,w6,w480,w5,w18,w42],[2,50,3,12,31,6,5,19,23,42,48,45,7,14,34,101,173]),([w481,w4,w6,w208,w5,w18,w42],[50,3,6,38,9,2,5,19,13,7,24,46,51,37,101,175]),([w452,w6,w5,w18,w42,w313],[1,2,6,37,34,8,73,11,13,72,3,49,15,143,101,105,108]),([w281,w12,w6,w5,w42,w313],[0,3,49,7,6,64,1,37,13,12,20,24,73,40,2,50,5,138,100,108,114,139]),([w149,w4,w6,w5,w286,w42],[1,4,11,10,5,27,3,25,63,9,14,48,6,180,100,108]),([w315,w12,w6,w5,w286,w42],[0,4,5,3,7,87,1,37,9,14,24,12,40,71,6,11,177,119,142,100,114,180]),([w75,w12,w6,w5,w18,w42],[0,3,4,5,13,7,9,33,37,24,86,2,83,69,117,100,119,142,101,114]),([w294,w4,w6,w208,w18,w42],[0,6,7,27,31,5,2,66,19,37,38,34,11,1,4,67,101,144,152]),([w4,w12,w6,w343,w18,w42],[0,3,6,5,37,30,29,1,2,27,24,34,12,10,32,69,89,119,126,101]),([w4,w12,w283,w5,w18,w42],[0,3,4,56,5,1,37,9,25,63,10,24,41,14,40,2,50,110,100,117,101,127]),([w4,w345,w6,w5,w18,w42],[0,1,3,4,5,6,7,50,37,27,34,24,12,10,2,20,126,119,100,101]),([w4,w358,w60,w6,w18,w42],[2,3,6,27,31,1,5,7,16,50,11,24,37,43,4,12,142,148,107,110,114,126]),([w4,w6,w456,w283,w5,w18,w42],[3,4,13,5,9,25,37,14,1,2,7,82,117,100,127,107]),([w401,w12,w6,w5,w18,w42],[3,4,6,7,15,1,37,27,86,20,24,73,40,2,50,138,105,114,108,117,142])]
noncomputable def s20_G6x30 : List StP :=[([w331,w6,w314,w5,w18,w42],[1,6,3,7,5,38,34,24,15,13,2,49,46,51,126,105,101,107,108,132]),([w325,w6,w208,w5,w18,w313],[0,6,2,3,7,12,34,64,38,73,13,11,1,49,51,68,21,101,108,138]),([w217,w4,w12,w6,w18,w42,w313],[1,11,6,37,27,63,4,19,10,40,28,50,3,49,45,5,114,126,110]),([w80,w26,w17,w4,w6,w5,w42],[3,23,51,13,7,2,6,20,1,30,42,32,50,4,57,12,21,27,37,34,102]),([w147,w4,w358,w6,w5,w18,w42],[3,6,1,4,7,15,50,2,42,5,18,70,20,12,110,126,102,114,119]),([w334,w6,w5,w18,w42,w313],[1,2,6,13,37,12,49,64,3,25,11,20,41,73,7,143,117,100,107,108]),([w4,w12,w6,w208,w18,w316],[3,6,7,4,1,37,27,5,68,19,78,24,29,12,34,2,58,38,126,102,110,105]),([w4,w12,w6,w314,w18,w42],[0,3,4,5,6,7,1,37,27,24,34,12,10,2,38,126,122,142,174]),([w4,w60,w6,w314,w18,w42],[0,2,3,6,27,31,1,5,7,24,11,37,34,43,4,12,105,101,142,126,140,122]),([w482,w12,w6,w5,w18,w42],[3,4,6,7,64,1,37,13,12,20,24,73,40,2,50,5,100,105,114,108,117,142]),([w12,w6,w208,w378,w18,w42],[0,6,1,2,3,5,34,7,90,19,24,11,12,13,32,49,68,37,126,142,101,105])]
noncomputable def s20_G6x31 : List StP :=[([w331,w6,w5,w25,w18,w42],[0,2,6,3,7,5,25,13,37,15,14,11,8,1,49,107,165,101,105,114]),([w26,w4,w12,w6,w18,w42,w440],[3,30,5,13,29,37,1,2,11,24,40,32,4,6,47,58,34,101,102,126]),([w410,w6,w5,w18,w42,w313],[0,1,6,34,49,7,25,21,30,73,64,12,13,2,5,117,138,108,100,101,107,143]),([w4,w321,w6,w302,w5,w18,w42],[0,2,4,5,6,27,10,12,63,1,3,45,143,117]),([w4,w6,w314,w5,w18,w34,w42],[3,4,5,7,24,13,1,2,42,6,69,25,142,105,101,110,126,163]),([w321,w6,w302,w5,w18,w42],[0,2,3,49,5,6,7,87,12,37,11,20,38,1,105,108,143,101]),([w12,w6,w5,w18,w42,w313,w339],[0,6,3,7,49,64,13,37,12,1,2,72,45,15,73,38,105,108])]
noncomputable def s20_G6x32 : List StP :=[([w331,w12,w6,w208,w18,w42],[0,6,1,2,3,7,5,37,13,24,11,15,34,12,32,58,64,78,126,142,156,101,125]),([w429,w26,w6,w5,w18,w42,w313],[3,1,2,30,49,13,34,73,11,24,21,32,50,57,6,64,14,37,101,108]),([w451,w4,w6,w18,w42,w339],[0,2,3,6,27,7,4,12,15,10,17,11,20,1,43,5,133,108,105]),([w483,w26,w6,w5,w18,w42,w313],[0,3,49,30,6,2,73,13,21,1,32,50,5,11,20,37,138,169,105]),([w471,w6,w5,w18,w42,w313],[0,2,13,37,1,3,49,7,34,64,50,11,5,24,54,73,101,108,105]),([w446,w4,w60,w6,w5,w18,w42],[3,6,11,27,1,5,50,16,7,9,2,43,4,12,117,126]),([w4,w6,w484,w5,w18,w42,w339],[3,6,2,30,4,12,13,20,10,29,1,43,5,11,15,160,126]),([w4,w6,w314,w5,w387,w18,w42],[1,3,4,15,7,6,38,20,41,2,42,24,13,105,126,107,108])]
noncomputable def s20_G6x33 : List StP :=[([w80,w75,w6,w5,w42],[2,37,33,3,17,23,13,9,57,6,5,25,4,108,101,119]),([w281,w4,w12,w425,w6,w5,w42],[0,3,1,37,7,5,6,12,40,2,23,42,50,4,45,58,64,13,126,139,102,108]),([w2,w4,w6,w18,w170,w42],[0,1,6,27,2,7,4,31,63,14,25,11,20,10,77,5,21,143,133,100]),([w4,w6,w376,w314,w18,w42,w339],[0,3,4,7,12,6,15,13,2,41,29,1,43,5,89,11,37,34,110,127]),([w4,w6,w19,w314,w18,w42,w339],[0,3,30,2,4,6,12,13,15,29,1,43,5,89,11,70,37,127,102,126]),([w4,w6,w5,w353,w265,w18,w42],[0,2,3,4,5,7,38,11,6,15,41,1,13,37,108,174]),([w6,w361,w5,w347,w18,w42],[0,1,49,64,8,2,3,6,7,11,12,20,73,48,84,21,13,143,117,114]),([w6,w5,w18,w365,w42,w313],[0,1,2,6,13,8,49,64,3,11,12,20,73,7,21,14,143,114,100,117])]
noncomputable def s20_G6x34 : List StP :=[([w325,w4,w6,w302,w5,w18,w42],[0,2,3,6,7,13,37,5,4,45,12,14,105,100,108,153]),([w260,w26,w4,w6,w5,w18,w42],[3,13,14,9,2,24,12,31,30,4,6,66,25,73,37,127,102,100,117,119]),([w192,w4,w6,w314,w18,w42,w339],[0,3,7,2,4,15,6,37,34,5,61,24,12,13,53,102,127]),([w192,w4,w314,w18,w42,w339],[3,7,4,61,2,6,9,10,12,24,17,11,1,66,5,56,145,142,102]),([w303,w12,w6,w208,w18,w42],[0,6,1,2,3,5,7,37,27,19,24,11,34,12,32,58,68,10,126,142,156,140]),([w17,w4,w6,w5,w269,w42],[0,2,3,5,7,76,13,1,17,34,11,27,9,6,24,110,108,100,152]),([w147,w320,w4,w6,w5,w18],[0,2,3,6,7,9,18,4,10,15,54,11,55,21,13,1,43,5,105,100,108]),([w281,w4,w6,w5,w42,w316],[0,1,3,6,21,27,17,7,4,10,20,24,2,5,78,102,100,107,119]),([w4,w140,w6,w314,w18,w42,w339],[3,2,4,7,15,6,11,12,41,34,1,43,5,56,13,37,142,102]),([w4,w6,w361,w5,w18,w34,w42],[4,7,5,2,24,13,8,16,1,77,42,3,6,89,25,21,87,180,126,108]),([w4,w6,w5,w18,w34,w42,w316],[3,21,4,7,24,13,37,1,2,42,57,6,5,25,68,137,142,100,105,107]),([w6,w485,w5,w18,w42,w313],[1,2,6,13,49,12,21,30,73,25,64,11,20,3,51,143,117,107,108,138])]
noncomputable def s20_G6x35 : List StP :=[([w486,w26,w6,w5,w18,w42,w313],[0,6,3,30,49,20,1,2,64,42,32,7,5,12,73,37,38,105,101]),([w80,w17,w6,w5,w42,w313],[0,2,37,1,38,6,3,57,7,13,20,64,23,42,49,34,108,114,138,101,107]),([w277,w4,w5,w18,w42,w339],[0,2,3,6,27,7,4,12,15,25,10,17,20,74,8,1,5,160,100,105]),([w389,w6,w5,w18,w42,w313],[0,6,34,1,2,49,3,7,73,25,64,12,21,11,13,50,5,30,37,143,117,107,108]),([w4,w12,w5,w18,w34,w42,w339],[3,4,7,61,24,12,56,37,2,43,42,6,5,25,86,38,102,105,108,153])]
noncomputable def s20_G6x36 : List StP :=[([w331,w6,w360,w5,w18,w42],[1,6,8,5,3,7,37,51,13,15,12,14,2,49,45,20,126,108,165]),([w216,w0,w4,w6,w5,w18,w42],[2,10,6,4,7,13,5,15,1,33,50,3,45,63,27,14,34,149,101]),([w79,w4,w5,w18,w42,w339],[0,2,3,6,7,9,4,12,10,17,11,1,43,5,56,145,108,102,100]),([w80,w17,w321,w6,w5,w42],[0,2,37,1,38,23,3,6,7,51,27,57,20,42,49,13,9,108,114,119]),([w26,w321,w6,w5,w18,w42],[0,3,49,6,5,9,1,2,30,24,21,51,7,11,12,27,32,50,37,105,114,108,117]),([w151,w149,w4,w6,w5,w18,w42],[1,5,16,25,3,21,27,9,63,2,6,7,36,62,101,102,126,100]),([w4,w12,w6,w18,w170,w42],[0,3,6,27,2,1,4,37,63,14,7,11,10,24,32,5,21,105,110,133,127,142]),([w4,w6,w5,w487,w42],[2,10,23,42,38,3,6,27,14,7,57,20,108,100])]
noncomputable def s20_G6x37 : List StP :=[([w331,w6,w5,w18,w50,w42],[2,6,3,7,15,14,13,37,11,20,1,49,107,105]),([w80,w26,w4,w12,w6,w18,w42],[0,3,6,5,30,29,37,1,2,12,21,40,23,42,32,4,45,58,11,13,105,100]),([w326,w4,w6,w314,w18,w42,w339],[0,3,7,4,15,12,34,2,1,28,43,6,5,11,37,127,122,110,174]),([w4,w12,w6,w208,w45,w18],[0,3,4,1,2,6,5,7,14,19,24,11,23,32,76,68,105,110,142,101,102]),([w4,w12,w208,w265,w18,w42],[0,3,6,9,2,5,17,1,7,19,24,11,12,32,4,37,126,142,102,105]),([w4,w322,w6,w302,w18,w42],[0,3,4,5,6,7,27,2,12,10,17,11,1,127,105,119,126,174])]
noncomputable def s20_G6x38 : List StP :=[([w325,w80,w17,w4,w6,w5,w42],[0,2,3,10,7,5,12,6,13,1,23,45,27,14,34,53,108,101,153]),([w488,w4,w6,w5,w42],[1,17,2,10,23,81,3,6,7,27,20,101,105,108]),([w4,w489,w358,w6,w18,w42],[0,1,3,6,17,2,5,27,7,19,11,24,4,68,21,126,110,102,107,114,127,142]),([w4,w6,w5,w18,w34,w42,w490],[0,7,21,51,24,13,25,14,10,1,2,42,3,4,6,46,87,146,114,161]),([w6,w361,w5,w18,w34,w42,w313],[0,49,2,7,24,13,64,8,73,1,77,42,3,6,5,89,25,21,180,143])]
noncomputable def s20_G6x39 : List StP :=[([w331,w6,w5,w357,w42],[1,2,6,3,7,5,13,37,38,14,20,50,49,107,100,101]),([w377,w4,w5,w18,w50,w42],[3,4,6,1,2,30,14,27,20,31,61,24,7,11,12,32,50,37,105,127,107,108,114]),([w217,w332,w6,w5,w18,w42,w313],[0,49,1,3,6,11,64,41,73,25,2,28,33,50,7,15,20,169,170,114]),([w217,w4,w6,w314,w18,w42],[1,3,4,5,11,7,17,6,27,24,2,28,45,126,142,102,101,127]),([w26,w4,w5,w18,w50,w42],[1,3,4,6,2,30,14,80,20,31,61,24,7,11,12,32,50,37,105,127,107,108,114]),([w26,w6,w5,w347,w18,w42,w313],[0,49,1,2,6,3,24,64,20,73,32,50,48,7,21,13,14,37,114,138,143]),([w4,w12,w328,w6,w5,w18,w42],[0,3,4,5,7,6,1,37,12,40,42,45,21,13,38,119,126]),([w4,w12,w6,w208,w18,w42,w316],[0,3,6,1,9,7,12,37,2,42,4,5,68,21,38,10,101,142,102,126,122]),([w6,w468,w5,w18,w42,w313],[1,6,38,34,2,3,64,73,30,7,24,11,13,5,21,101,138,107,108])]
noncomputable def s20_G6x40 : List StP :=[([w331,w362,w140,w6,w5,w18,w42],[3,1,6,7,5,21,50,15,20,41,2,22,42,24,64,51,13,34,105,126]),([w331,w79,w5,w18,w42],[1,2,6,8,5,3,7,14,34,37,12,11,49,100,105]),([w331,w6,w5,w18,w316],[0,1,3,7,6,5,78,13,38,14,24,20,15,37,101,100,132]),([w26,w6,w5,w18,w34,w42,w313],[0,3,49,2,30,73,13,24,64,1,42,6,7,66,5,11,25,37,138,107,108,117]),([w147,w281,w4,w6,w5,w42],[2,3,6,10,9,1,4,7,15,24,50,13,5,18,12,139,100,155,114]),([w332,w6,w361,w5,w18,w42],[0,49,6,34,1,7,2,3,15,25,73,11,41,13,44,21,83,84,143,117,114]),([w4,w12,w6,w314,w18,w42,w316],[0,3,6,7,1,34,4,12,37,42,5,21,38,102,105,126,122]),([w4,w6,w283,w208,w5,w18,w42],[0,3,13,9,5,2,25,19,1,4,7,46,21,101,105,100,127,110,126]),([w4,w6,w15,w208,w18,w42],[0,1,2,3,6,17,9,5,37,7,19,24,11,13,4,68,90,126,101,156,152]),([w4,w6,w5,w350,w18,w42],[0,1,2,3,5,13,7,17,9,19,51,11,21,81,108,110,152,100])]
noncomputable def s20_G6x41 : List StP :=[([w217,w4,w6,w15,w18,w42],[0,1,3,4,5,11,7,17,6,37,27,24,28,45,126,117,127]),([w326,w4,w6,w314,w5,w18,w42],[1,3,4,5,7,24,38,34,2,6,126,102,108]),([w26,w6,w5,w18,w57,w42],[0,3,4,6,9,1,2,14,30,31,24,64,7,11,12,65,32,50,37,105,107,101,108]),([w4,w6,w491,w5,w18,w42],[1,3,6,5,17,9,2,14,7,19,24,11,13,30,21,126,117,100,107,108]),([w4,w6,w5,w392,w18,w42],[0,1,2,3,5,27,34,17,19,11,51,24,7,101,110,100,127,162])]
noncomputable def s20_G6x42 : List StP :=[([w331,w217,w12,w6,w18,w42],[0,1,11,3,7,5,6,37,13,14,24,15,12,40,28,50,49,45,126,142,148,107]),([w80,w294,w4,w6,w5,w18,w42],[0,7,31,25,6,5,29,37,38,1,23,3,4,45,13,67,119,144,101,107]),([w17,w4,w6,w314,w5,w18,w42],[3,4,5,7,1,13,38,2,6,26,24,102,126,107,119]),([w2,w4,w6,w302,w5,w18,w42],[4,6,5,12,7,31,27,20,38,51,1,2,3,35,63,117,144,126]),([w4,w12,w6,w208,w265,w18,w42],[0,3,6,5,7,19,13,2,34,1,4,11,68,21,37,38,105,156,127]),([w4,w6,w208,w314,w18,w42],[1,3,6,17,9,2,5,7,19,24,11,13,4,68,21,126,142,102,101,140,127])]
noncomputable def s20_G6x43 : List StP :=[([w331,w362,w17,w6,w5,w18,w42],[3,7,1,13,5,21,50,15,2,22,6,26,24,64,51,139,126]),([w217,w4,w12,w6,w18,w42,w339],[3,7,4,6,37,15,13,11,12,1,28,43,45,5,38,127,105,110,119]),([w4,w6,w329,w5,w18,w42],[1,6,7,5,17,9,19,30,24,13,2,3,4,46,126,102,101,107,108,152]),([w6,w314,w5,w18,w42,w313],[0,1,6,38,34,3,49,7,64,24,13,2,5,101,105,142,107]),([w6,w5,w18,w42,w395],[0,2,33,13,38,3,7,5,34,37,11,15,24,51,49,47,101,108,117])]
noncomputable def s20_G6x44 : List StP :=[([w409,w17,w4,w6,w5,w42],[2,3,4,5,7,26,17,13,6,10,11,20,27,24,34,108,127,101,102]),([w398,w6,w5,w18,w42,w313],[0,1,2,6,13,8,64,11,12,20,3,49,51,68,21,101,143,108,100,105]),([w4,w6,w208,w5,w357,w42],[0,1,3,6,17,9,2,5,7,13,4,46,21,139,101,110,102,100]),([w4,w6,w492,w5,w18,w42],[1,3,6,5,17,9,2,30,51,19,7,24,11,13,21,101,110,126,100,119]),([w4,w6,w493,w5,w18,w42],[1,3,6,5,17,9,2,7,51,19,24,13,11,30,126,110,100,101,127]),([w4,w6,w494,w5,w18,w42],[1,3,6,5,29,9,17,2,7,41,24,13,11,126,110,102,101]),([w6,w343,w5,w18,w42,w313],[0,1,6,38,34,2,3,64,30,29,7,24,13,5,11,101,169,100,105])]
noncomputable def s20_G6x45 : List StP :=[([w331,w26,w6,w5,w18,w42,w440],[3,1,2,30,5,13,34,51,12,11,32,50,6,7,47,64,14,37,101,126,128]),([w331,w6,w314,w18,w42],[0,1,2,6,3,7,5,13,37,38,24,11,15,34,49,101,142,156,126,132]),([w450,w4,w358,w6,w18,w42],[3,4,5,6,7,1,2,27,24,31,14,11,12,32,50,37,126,142,102,107,110,114]),([w192,w4,w6,w361,w5,w18,w42],[4,5,7,2,6,24,9,8,11,1,77,3,26,25,21,13,108,117,126]),([w80,w4,w6,w314,w18,w42],[0,1,2,3,10,17,6,5,7,29,11,24,23,4,13,142,101,102,126,140,127,122]),([w26,w4,w358,w6,w18,w42],[0,2,3,4,51,6,30,1,27,24,31,11,12,32,50,70,37,126,102]),([w147,w4,w358,w6,w18,w42],[0,2,3,6,10,27,1,4,7,15,50,11,24,5,18,12,142,107,114,127,110,126,155]),([w320,w4,w6,w5,w18,w42],[0,2,3,6,7,9,31,13,37,1,43,4,5,18,11,12,100,105,108]),([w0,w4,w6,w5,w18,w298,w42],[2,4,5,10,34,50,7,24,15,1,33,3,6,11,9,100,108,155,101]),([w4,w12,w6,w5,w18,w42,w354],[0,3,13,7,5,1,37,12,34,40,2,50,4,6,47,58,102,108,101,107,126]),([w4,w12,w6,w5,w18,w42,w407],[0,3,13,7,5,1,37,24,19,40,2,50,4,6,47,58,34,102,101,107,119,126]),([w4,w12,w6,w5,w18,w42,w477],[0,3,13,5,1,37,63,9,40,2,50,4,6,7,47,58,82,126,101,107,108,117]),([w4,w292,w6,w302,w5,w18,w42],[0,2,3,6,5,7,29,37,23,45,12,13,34,119,100]),([w4,w6,w3,w5,w18,w298,w42],[2,4,5,34,37,3,50,24,41,9,1,44,6,7,11,62,100,101]),([w4,w6,w5,w495,w18,w42],[1,2,3,6,5,29,9,17,7,11,41,42,108,102,152,100]),([w4,w6,w5,w18,w366,w42,w339],[0,3,6,11,27,4,7,15,12,38,41,2,28,43,50,14,183,108]),([w4,w6,w5,w18,w411,w42],[1,2,3,4,6,15,10,9,7,50,41,11,42,24,52,12,108,100,102]),([w4,w6,w5,w286,w42,w316],[0,1,3,6,37,27,4,7,63,20,24,10,40,5,89,68,102,100,142,110])]
noncomputable def s20_G6x46 : List StP :=[([w192,w6,w361,w5,w18,w42,w313],[49,2,6,24,64,7,34,8,11,1,77,3,5,26,25,21,13,73,117,143]),([w478,w4,w6,w314,w18,w42],[1,3,4,5,7,17,6,11,27,24,2,28,34,126,142,102,119,127]),([w2,w4,w6,w208,w265,w18,w42],[6,2,7,5,27,19,31,38,34,17,1,77,4,46,62,10,126,101,144,158]),([w4,w12,w6,w302,w5,w18,w42],[3,4,5,7,6,13,37,1,2,45,12,38,119,126,153])]
noncomputable def s20_G6x47 : List StP :=[([w331,w6,w5,w18,w236],[1,2,6,8,5,3,7,14,34,37,15,11,64,100,105]),([w80,w17,w4,w12,w6,w5,w42],[0,3,23,7,13,51,37,57,1,40,2,42,50,4,6,45,12,27,34,119,102]),([w408,w4,w6,w5,w18,w42],[0,3,4,6,5,9,1,2,30,50,31,51,24,7,11,12,13,25,37,126,119,101,102]),([w26,w75,w6,w5,w18,w42],[0,3,4,13,9,5,7,2,33,30,51,31,11,24,63,32,50,37,117,127,177,119]),([w26,w496,w6,w5,w18,w42],[3,4,6,5,9,1,2,30,24,31,51,7,11,12,13,32,50,10,126,177,117]),([w26,w401,w6,w5,w18,w42],[3,4,6,34,1,2,30,15,73,24,31,7,11,13,63,32,50,37,138,127,100]),([w4,w12,w6,w208,w18,w42,w339],[3,6,7,13,37,2,15,12,1,43,4,5,11,64,68,38,34,10,127,102,105])]
noncomputable def s20_G6x48 : List StP :=[([w331,w301,w6,w5,w18],[1,2,6,8,5,3,7,14,34,37,15,11,12,13,64,100,105]),([w331,w6,w5,w18,w497],[2,43,8,23,3,7,5,20,11,14,15,37,100,108]),([w451,w26,w4,w6,w18,w42],[2,3,4,6,5,1,30,20,27,31,24,14,7,11,12,32,50,37,126,105,110]),([w80,w17,w4,w292,w6,w5,w42],[0,2,3,10,23,7,5,1,57,6,45,12,13,14,34,108,100]),([w80,w281,w4,w12,w6,w5,w42],[0,3,57,5,7,1,37,6,12,40,2,42,50,4,45,13,126,119,102]),([w422,w4,w6,w5,w18,w42],[0,2,3,4,5,6,12,7,10,17,11,20,1,13,108,101,105,153]),([w26,w332,w6,w5,w18,w42,w313],[0,6,34,49,2,73,3,1,21,33,7,66,15,24,25,13,37,117,143]),([w26,w4,w6,w314,w18,w42],[0,2,3,4,6,30,5,9,1,24,31,11,12,13,40,32,46,37,126,102]),([w26,w4,w283,w5,w18,w42],[0,1,3,4,56,9,2,25,5,63,31,14,66,24,41,32,37,117,127,110,101,178]),([w147,w4,w6,w314,w18,w42],[2,3,6,10,9,1,4,7,15,24,11,13,5,18,12,105,101,142,122,140]),([w281,w301,w4,w6,w5,w42],[0,1,2,3,6,27,10,63,4,7,20,50,24,5,139,100,114]),([w4,w12,w6,w314,w18,w42,w339],[0,3,6,7,4,15,13,12,37,1,2,43,5,38,34,105,127])]
noncomputable def s20_G6x49 : List StP :=[([w80,w149,w4,w12,w6,w5,w42],[0,3,57,5,27,6,1,37,63,40,2,50,48,4,45,13,10,9,101,143,100]),([w389,w4,w6,w5,w18,w42],[3,4,6,5,9,1,2,7,25,63,31,16,11,13,50,30,37,143,117,107,108,126]),([w147,w4,w6,w5,w18,w490],[6,7,78,9,1,4,10,15,25,51,50,13,14,5,12,101,105,140,100,146]),([w498,w4,w6,w5,w18,w42],[2,3,4,6,51,10,9,1,8,7,11,15,13,30,25,140,127,108,100,107]),([w281,w301,w4,w6,w5,w18,w42],[0,1,2,3,4,7,24,37,12,29,28,6,5,11,139,107,119,100,114,142]),([w4,w6,w223,w5,w18,w42,w313],[2,6,27,50,31,4,38,1,40,3,49,5,89,37,101,143,102,107,127,157]),([w4,w6,w499,w5,w18,w42],[0,2,3,4,6,7,51,27,12,10,17,11,15,20,1,105,108,127,100,101]),([w4,w6,w119,w5,w18,w42,w313],[1,6,9,8,2,31,4,16,3,49,5,11,101,143,100]),([w4,w6,w314,w265,w18,w42],[0,3,4,5,6,7,27,2,38,31,11,34,17,1,37,127,142,156,122,101,174]),([w500,w6,w5,w18,w42],[1,2,3,49,5,6,7,8,13,21,11,20,37,105,100]),([w500,w6,w5,w18,w42,w313],[1,2,6,13,8,21,49,64,11,20,37,3,5,54,73,143,101,105,108]),([w6,w223,w5,w18,w42,w313],[0,2,6,13,50,3,49,7,64,21,11,73,38,1,40,5,37,170,108,101,114,143,157]),([w6,w119,w5,w18,w42,w313],[1,6,34,8,49,3,2,30,73,21,64,7,12,13,5,11,108,138,100,101,143])]
noncomputable def s20_G6x50 : List StP :=[([w377,w451,w4,w6,w18,w42],[3,4,6,5,7,1,2,20,27,24,30,31,14,11,12,32,50,37,126,105,110]),([w80,w149,w4,w292,w6,w5,w42],[0,2,10,3,57,5,6,12,9,1,48,45,63,80,27,14,34,101,140,100]),([w26,w17,w6,w5,w18,w42,w313],[0,3,49,7,2,13,73,1,64,30,32,50,6,5,26,11,24,37,138,105,107,108]),([w149,w4,w6,w5,w265,w18,w42],[0,2,4,5,38,3,27,11,1,6,7,36,62,37,17,9,101,107,127,102,108]),([w4,w6,w5,w18,w34,w42,w356],[0,2,7,15,24,13,10,42,50,3,4,6,89,25,87,161,114,165,107])]
noncomputable def s20_G6x51 : List StP :=[([w331,w429,w12,w6,w5,w18,w42],[3,7,1,37,13,14,24,40,2,43,23,50,49,6,5,34,142,101,107]),([w429,w4,w12,w6,w208,w18],[3,7,4,1,2,23,24,14,5,9,11,19,32,6,58,142,110,101]),([w458,w4,w12,w6,w5,w18,w42],[7,13,14,1,37,24,41,9,40,2,43,23,50,3,4,6,142,100,101,107,117]),([w217,w4,w12,w6,w18,w42,w316],[0,3,7,1,4,6,37,13,12,40,45,5,11,68,29,21,79,38,126,110,142]),([w26,w4,w6,w5,w45,w34,w42],[0,3,4,2,14,13,6,30,20,42,31,1,23,71,66,65,37,34,102]),([w17,w4,w6,w5,w236,w42],[2,3,10,6,9,1,60,4,13,7,27,23,42,108,102,155,100]),([w17,w4,w6,w5,w298,w42],[0,2,3,4,5,7,10,1,60,13,34,27,9,6,24,108,127,119]),([w4,w6,w263,w5,w18,w339],[2,3,6,27,7,4,61,17,15,5,10,11,51,20,1,14,108,127,114])]
noncomputable def s20_G6x52 : List StP :=[([w455,w4,w6,w314,w18,w42],[3,6,9,4,5,1,2,7,24,31,11,12,13,32,37,38,105,126,142,101,102,140,127]),([w394,w4,w6,w5,w18,w42],[0,1,2,3,4,5,13,7,10,24,9,50,12,6,119,100,101,139]),([w0,w4,w6,w302,w5,w18,w42],[0,2,4,6,5,13,10,7,15,50,3,45,12,63,27,86,117,100,143]),([w380,w4,w6,w302,w5,w18,w42],[0,2,4,6,5,12,13,10,63,7,15,50,3,45,27,117,149]),([w371,w4,w6,w5,w265,w18,w42],[0,2,4,6,5,13,7,38,31,17,15,9,50,3,10,101,158]),([w501,w4,w6,w5,w18,w42],[1,2,3,4,5,27,34,10,25,50,11,7,108,101,102,126,159]),([w4,w6,w207,w5,w18,w42],[0,2,3,4,5,6,7,27,38,31,11,20,17,1,37,105,108,127,100,101]),([w4,w6,w302,w5,w18,w42],[0,2,3,4,5,6,7,27,12,10,17,11,20,1,105,108,149,127]),([w4,w6,w5,w378,w265,w18,w42],[2,4,5,6,27,38,31,17,1,3,45,10,126,101]),([w4,w6,w5,w286,w42,w339],[0,3,6,89,27,10,7,4,12,15,20,63,1,43,5,108,102,100]),([w6,w5,w378,w265,w18,w42],[0,2,3,49,5,6,7,27,38,31,11,20,1,90,105,108,126,101])]
noncomputable def s20_G6x53 : List StP :=[([w331,w325,w6,w19,w5,w18,w42],[0,3,2,6,30,37,5,12,51,13,1,45,7,18,11,15,20,73,100,107,165]),([w331,w26,w6,w5,w18,w42,w339],[6,3,34,7,2,15,12,30,1,43,49,5,21,56,37,38,105,101,126]),([w377,w4,w6,w5,w18,w42],[3,4,6,5,1,2,30,20,27,31,24,14,7,11,12,32,50,37,126,105,110]),([w409,w4,w6,w314,w18,w42],[0,2,3,4,5,24,38,7,6,11,10,13,142,101,127,174,122]),([w502,w4,w6,w5,w18,w42],[3,4,6,5,9,1,2,7,25,63,31,14,11,13,50,30,37,126,110,101,105,117]),([w26,w4,w6,w5,w45,w36,w42],[48,4,1,2,14,27,6,9,20,30,31,42,32,50,3,57,13,37,100]),([w26,w503,w6,w5,w18,w42],[3,4,6,5,34,1,2,30,24,31,73,7,11,12,13,32,50,10,126,138]),([w504,w4,w6,w5,w18,w42],[2,3,4,5,13,7,9,1,50,31,11,12,24,37,108,119,127,100,101]),([w147,w4,w6,w5,w357,w42],[2,3,6,10,9,1,4,7,50,13,5,18,12,108,101,102,155,100]),([w147,w4,w6,w5,w18,w354],[2,3,13,10,9,4,7,1,5,15,55,50,11,51,12,14,101,108]),([w505,w4,w6,w5,w18,w42],[2,3,4,5,13,9,10,1,8,11,41,7,25,140,127,105,100,101,126]),([w506,w4,w6,w5,w18,w42],[2,3,4,6,51,10,9,1,30,24,50,7,11,15,13,25,101,119]),([w471,w4,w6,w5,w45,w42],[2,3,10,13,9,4,47,7,1,6,50,20,23,42,108,101]),([w471,w4,w6,w5,w18,w42],[2,3,4,5,13,7,9,10,1,50,11,24,108,101,119]),([w320,w4,w6,w5,w18,w339],[0,2,3,7,6,9,43,4,74,15,31,11,13,37,5,18,12,101,102,108]),([w281,w4,w12,w6,w5,w42,w407],[0,3,7,5,1,37,24,19,13,40,2,50,4,6,47,58,34,102,119,126]),([w281,w4,w12,w6,w5,w42,w440],[0,3,7,5,76,1,37,24,40,2,50,4,6,13,34,102,119,126]),([w4,w6,w302,w5,w18,w42,w313],[0,2,6,27,10,12,4,63,1,72,3,49,45,5,16,143,117,149]),([w4,w6,w5,w265,w18,w42,w313],[0,2,6,27,38,31,4,17,1,3,49,45,5,74,37,16,143,101,158]),([w4,w6,w5,w18,w286,w42,w316],[1,3,37,4,7,24,12,29,40,6,5,11,68,21,142,110,100,101,105]),([w6,w302,w5,w18,w42,w313],[0,2,6,13,3,49,7,12,37,64,11,20,38,1,72,5,73,105,108,143,101,149]),([w6,w5,w265,w18,w42,w313],[0,2,6,13,3,49,7,38,64,21,11,20,1,5,74,73,37,105,108,143,101,138,158])]
noncomputable def s20_G6x54 : List StP :=[([w281,w4,w6,w5,w18,w42,w316],[0,1,3,21,7,4,24,38,29,2,6,5,78,79,105,101,107,119,100,102,174]),([w4,w358,w6,w208,w18,w42],[0,1,2,3,6,17,5,27,7,19,11,24,4,68,21,126,110,102,107,114,127,142]),([w12,w6,w5,w18,w42,w313,w316],[0,6,3,7,1,37,13,12,49,40,45,64,21,38,100,105])]
noncomputable def s20_G6x55 : List StP :=[([w192,w4,w6,w5,w18,w42,w490],[0,7,21,51,6,24,9,25,10,1,2,3,4,26,46,13,145,100,105,114,140]),([w217,w4,w6,w18,w42,w316],[0,1,3,7,4,11,17,6,27,21,68,10,24,2,45,5,133,142]),([w463,w26,w6,w5,w18,w42,w313],[49,1,2,6,7,64,12,20,30,21,73,32,50,3,5,24,36,13,37,108,114]),([w17,w4,w6,w5,w18,w42,w316],[0,3,21,7,4,1,13,38,2,57,6,5,26,24,68,105,101,174,100,102,108]),([w12,w6,w5,w18,w42,w313,w440],[0,3,7,1,37,64,13,24,29,40,2,50,49,6,5,76,12,34,108,138,114]),([w6,w5,w507,w18,w42],[1,2,3,6,64,14,7,8,37,11,20,12,107,105,108])]
noncomputable def s20_G6x56 : List StP :=[([w331,w451,w6,w18,w42],[1,2,6,8,5,3,7,14,13,37,11,15,20,12,49,107,105]),([w331,w358,w6,w18,w42],[0,1,2,6,3,7,5,13,37,38,24,14,11,15,49,107,142,148,167,114,126,129]),([w217,w346,w6,w5,w18,w42,w313],[0,49,1,6,11,13,7,64,73,44,2,28,50,3,66,5,20,30,100,117,108,143,170]),([w471,w4,w12,w6,w5,w18,w42],[3,4,5,7,13,34,37,1,40,2,50,24,119,126,155]),([w471,w4,w434,w6,w5,w18,w42],[2,3,5,13,29,9,7,37,11,41,47,101]),([w4,w6,w314,w18,w342,w42],[0,1,3,4,5,17,7,34,11,24,9,2,6,89,142,101,126,182,122,119,140,127,174]),([w140,w6,w5,w18,w42,w313,w339],[0,2,3,6,7,49,64,11,12,41,34,1,72,15,56,13,73,37,108,138])]
noncomputable def s20_G6x57 : List StP :=[([w331,w6,w5,w359,w42],[0,2,42,38,6,37,3,23,14,7,13,20,57,101,108,100]),([w331,w6,w5,w286,w42],[0,1,6,11,71,5,3,37,7,13,14,15,20,12,49,100,108]),([w341,w6,w5,w18,w42,w313],[0,1,6,38,3,49,7,64,20,13,24,73,2,5,117,170,143,133,100,107]),([w80,w4,w6,w16,w5,w18,w42],[0,2,3,10,6,5,7,19,20,25,38,1,23,4,13,144,101,105]),([w282,w6,w5,w18,w42,w313],[0,1,6,38,34,3,49,7,64,11,24,13,73,2,5,114,138,100,101,105]),([w281,w4,w6,w5,w42,w339],[0,2,3,6,27,7,4,12,15,10,17,20,1,43,5,102,100,153,139]),([w394,w4,w12,w6,w5,w18,w42],[0,3,4,5,7,13,1,37,24,40,2,50,6,34,119,126]),([w4,w322,w6,w5,w18,w42],[1,3,4,5,6,7,17,27,20,24,2,34,126,105,100,108]),([w4,w328,w6,w5,w18,w42],[0,1,3,4,5,6,21,7,17,10,24,20,2,13,105,119,100,101]),([w4,w5,w387,w34,w42,w339],[2,3,4,6,17,61,42,56,10,85,7,11,41,80,24,14,34,108,127,102,145]),([w4,w5,w18,w50,w42,w339],[0,2,3,6,80,7,4,12,61,10,17,11,20,1,43,14,137,105,108]),([w358,w6,w5,w18,w42,w313],[0,1,6,38,3,49,7,64,13,24,73,2,5,70,20,114,170,142,154,101,107]),([w6,w19,w5,w18,w42,w313,w339],[0,3,2,6,30,13,37,49,12,29,1,72,45,11,15,20,73,169,107])]
noncomputable def s20_G6x58 : List StP :=[([w364,w4,w6,w5,w18,w42],[0,2,50,6,7,5,12,13,29,10,15,11,24,20,30,3,101,105,149,126,114]),([w4,w6,w5,w439,w18,w42],[2,50,6,7,5,9,38,15,24,19,30,21,11,13,3,31,101,102,107,108,158,152])]
noncomputable def s20_G6x59 : List StP :=[([w331,w5,w18,w50,w42],[1,2,6,8,61,14,3,7,56,37,11,20,12,49,107,105]),([w362,w4,w6,w5,w45,w34],[3,22,42,4,14,10,23,6,7,25,20,5,19,1,2,57,34,108,119,101,110]),([w217,w4,w6,w18,w42,w490],[1,7,17,6,27,21,11,46,14,10,24,2,3,4,20,144,146,114,102,133]),([w80,w94,w4,w6,w5,w42],[2,10,3,1,6,23,13,9,7,51,38,57,20,42,4,101,108]),([w0,w4,w6,w5,w18,w269,w42],[0,2,5,34,50,7,24,11,15,29,1,33,3,4,6,84,76,9,152,108,100,110]),([w4,w358,w6,w18,w42,w339],[0,2,3,6,27,7,4,12,15,10,17,11,1,43,5,127,110,142,102,126,114,153]),([w4,w6,w3,w5,w18,w269,w42],[0,2,5,34,29,50,3,24,11,41,9,1,44,4,6,7,76,152,100,105]),([w4,w5,w25,w18,w42,w339],[0,2,3,6,12,27,7,4,25,15,10,17,11,8,43,5,69,160,105,102,127])]
noncomputable def s20_G6x60 : List StP :=[([w331,w6,w5,w45,w18,w339],[0,2,43,3,7,6,14,15,11,37,20,38,1,23,47,5,64,166,101,105,100,108,132]),([w291,w0,w4,w6,w5,w18,w42],[0,2,6,5,50,7,13,15,29,17,1,33,3,4,45,24,30,21,27,34,133,100,105]),([w291,w4,w6,w3,w5,w18,w42],[2,6,5,29,27,50,3,17,1,44,4,45,7,24,21,34,133,100,105,126]),([w80,w4,w322,w6,w18,w42],[0,1,2,3,10,17,6,5,7,29,11,24,23,4,13,142,126,127]),([w80,w4,w6,w283,w5,w42],[0,2,10,3,23,13,9,6,25,57,5,20,1,4,101,150,140,107]),([w320,w4,w5,w18,w42],[1,2,43,3,6,9,31,17,74,7,18,11,24,101,105,108]),([w4,w314,w18,w34,w42,w339],[0,3,2,4,12,56,7,61,24,10,17,11,80,43,42,6,66,5,142,137,160]),([w6,w5,w507,w18,w42,w313],[0,1,2,6,8,64,37,11,12,20,29,3,49,57,13,14,143,101,105,100,107,108])]
noncomputable def s20_G6x61 : List StP :=[([w331,w281,w6,w5,w42],[1,2,6,3,7,5,13,37,38,24,14,20,15,49,107,100,139,114]),([w217,w332,w4,w6,w5,w18,w42],[3,4,1,15,6,11,41,16,25,2,28,33,50,7,20,108,110,100,114,126,127]),([w80,w0,w4,w6,w5,w34,w42],[2,10,23,13,7,5,6,27,42,50,3,4,57,25,80,101,107,150]),([w80,w4,w6,w3,w5,w34,w42],[2,37,23,13,3,6,5,42,50,4,57,7,75,25,62,80,27,101,100]),([w17,w6,w5,w18,w42,w313,w339],[0,2,3,7,49,13,12,64,1,72,6,11,15,73,37,53,108,170,101,105]),([w471,w4,w345,w6,w5,w18,w42],[3,4,5,7,13,34,1,50,2,24,37,119,126,155]),([w4,w6,w360,w5,w18,w42,w339],[3,6,7,4,15,12,37,13,1,2,43,45,5,20,38,160,126,100])]
noncomputable def s20_D6 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s20_G6x0) (BL s20_G6x1)) (BN (BL s20_G6x2) (BL s20_G6x3))) (BN (BN (BL s20_G6x4) (BL s20_G6x5)) (BN (BL s20_G6x6) (BL s20_G6x7)))) (BN (BN (BN (BL s20_G6x8) (BL s20_G6x9)) (BN (BL s20_G6x10) (BL s20_G6x11))) (BN (BN (BL s20_G6x12) (BL s20_G6x13)) (BN (BL s20_G6x14) (BL s20_G6x15))))) (BN (BN (BN (BN (BL s20_G6x16) (BL s20_G6x17)) (BN (BL s20_G6x18) (BL s20_G6x19))) (BN (BN (BL s20_G6x20) (BL s20_G6x21)) (BN (BL s20_G6x22) (BL s20_G6x23)))) (BN (BN (BL s20_G6x24) (BN (BL s20_G6x25) (BL s20_G6x26))) (BN (BN (BL s20_G6x27) (BL s20_G6x28)) (BN (BL s20_G6x29) (BL s20_G6x30)))))) (BN (BN (BN (BN (BN (BL s20_G6x31) (BL s20_G6x32)) (BN (BL s20_G6x33) (BL s20_G6x34))) (BN (BN (BL s20_G6x35) (BL s20_G6x36)) (BN (BL s20_G6x37) (BL s20_G6x38)))) (BN (BN (BN (BL s20_G6x39) (BL s20_G6x40)) (BN (BL s20_G6x41) (BL s20_G6x42))) (BN (BN (BL s20_G6x43) (BL s20_G6x44)) (BN (BL s20_G6x45) (BL s20_G6x46))))) (BN (BN (BN (BN (BL s20_G6x47) (BL s20_G6x48)) (BN (BL s20_G6x49) (BL s20_G6x50))) (BN (BL s20_G6x51) (BN (BL s20_G6x52) (BL s20_G6x53)))) (BN (BN (BN (BL s20_G6x54) (BL s20_G6x55)) (BN (BL s20_G6x56) (BL s20_G6x57))) (BN (BN (BL s20_G6x58) (BL s20_G6x59)) (BN (BL s20_G6x60) (BL s20_G6x61)))))))
set_option maxHeartbeats 0 in theorem s20_C6x0 : K true s20_T s20_t 5 s20_D5 s20_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x1 : K true s20_T s20_t 5 s20_D5 s20_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x2 : K true s20_T s20_t 5 s20_D5 s20_G6x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x3 : K true s20_T s20_t 5 s20_D5 s20_G6x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x4 : K true s20_T s20_t 5 s20_D5 s20_G6x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x5 : K true s20_T s20_t 5 s20_D5 s20_G6x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x6 : K true s20_T s20_t 5 s20_D5 s20_G6x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x7 : K true s20_T s20_t 5 s20_D5 s20_G6x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x8 : K true s20_T s20_t 5 s20_D5 s20_G6x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x9 : K true s20_T s20_t 5 s20_D5 s20_G6x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x10 : K true s20_T s20_t 5 s20_D5 s20_G6x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x11 : K true s20_T s20_t 5 s20_D5 s20_G6x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x12 : K true s20_T s20_t 5 s20_D5 s20_G6x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x13 : K true s20_T s20_t 5 s20_D5 s20_G6x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x14 : K true s20_T s20_t 5 s20_D5 s20_G6x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x15 : K true s20_T s20_t 5 s20_D5 s20_G6x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x16 : K true s20_T s20_t 5 s20_D5 s20_G6x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x17 : K true s20_T s20_t 5 s20_D5 s20_G6x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x18 : K true s20_T s20_t 5 s20_D5 s20_G6x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x19 : K true s20_T s20_t 5 s20_D5 s20_G6x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x20 : K true s20_T s20_t 5 s20_D5 s20_G6x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x21 : K true s20_T s20_t 5 s20_D5 s20_G6x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x22 : K true s20_T s20_t 5 s20_D5 s20_G6x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x23 : K true s20_T s20_t 5 s20_D5 s20_G6x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x24 : K true s20_T s20_t 5 s20_D5 s20_G6x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x25 : K true s20_T s20_t 5 s20_D5 s20_G6x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x26 : K true s20_T s20_t 5 s20_D5 s20_G6x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x27 : K true s20_T s20_t 5 s20_D5 s20_G6x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x28 : K true s20_T s20_t 5 s20_D5 s20_G6x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x29 : K true s20_T s20_t 5 s20_D5 s20_G6x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x30 : K true s20_T s20_t 5 s20_D5 s20_G6x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x31 : K true s20_T s20_t 5 s20_D5 s20_G6x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x32 : K true s20_T s20_t 5 s20_D5 s20_G6x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x33 : K true s20_T s20_t 5 s20_D5 s20_G6x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x34 : K true s20_T s20_t 5 s20_D5 s20_G6x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x35 : K true s20_T s20_t 5 s20_D5 s20_G6x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x36 : K true s20_T s20_t 5 s20_D5 s20_G6x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x37 : K true s20_T s20_t 5 s20_D5 s20_G6x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x38 : K true s20_T s20_t 5 s20_D5 s20_G6x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x39 : K true s20_T s20_t 5 s20_D5 s20_G6x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x40 : K true s20_T s20_t 5 s20_D5 s20_G6x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x41 : K true s20_T s20_t 5 s20_D5 s20_G6x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x42 : K true s20_T s20_t 5 s20_D5 s20_G6x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x43 : K true s20_T s20_t 5 s20_D5 s20_G6x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x44 : K true s20_T s20_t 5 s20_D5 s20_G6x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x45 : K true s20_T s20_t 5 s20_D5 s20_G6x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x46 : K true s20_T s20_t 5 s20_D5 s20_G6x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x47 : K true s20_T s20_t 5 s20_D5 s20_G6x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x48 : K true s20_T s20_t 5 s20_D5 s20_G6x48 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x49 : K true s20_T s20_t 5 s20_D5 s20_G6x49 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x50 : K true s20_T s20_t 5 s20_D5 s20_G6x50 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x51 : K true s20_T s20_t 5 s20_D5 s20_G6x51 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x52 : K true s20_T s20_t 5 s20_D5 s20_G6x52 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x53 : K true s20_T s20_t 5 s20_D5 s20_G6x53 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x54 : K true s20_T s20_t 5 s20_D5 s20_G6x54 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x55 : K true s20_T s20_t 5 s20_D5 s20_G6x55 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x56 : K true s20_T s20_t 5 s20_D5 s20_G6x56 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x57 : K true s20_T s20_t 5 s20_D5 s20_G6x57 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x58 : K true s20_T s20_t 5 s20_D5 s20_G6x58 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x59 : K true s20_T s20_t 5 s20_D5 s20_G6x59 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x60 : K true s20_T s20_t 5 s20_D5 s20_G6x60 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C6x61 : K true s20_T s20_t 5 s20_D5 s20_G6x61 = true := by decide +kernel
theorem s20_I6 : LevelNT true s20_T 6 s20_D6 := (LN (LN (LN (LN (LN (LN (LL s20_B s20_W s20_I5 s20_C6x0) (LL s20_B s20_W s20_I5 s20_C6x1)) (LN (LL s20_B s20_W s20_I5 s20_C6x2) (LL s20_B s20_W s20_I5 s20_C6x3))) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x4) (LL s20_B s20_W s20_I5 s20_C6x5)) (LN (LL s20_B s20_W s20_I5 s20_C6x6) (LL s20_B s20_W s20_I5 s20_C6x7)))) (LN (LN (LN (LL s20_B s20_W s20_I5 s20_C6x8) (LL s20_B s20_W s20_I5 s20_C6x9)) (LN (LL s20_B s20_W s20_I5 s20_C6x10) (LL s20_B s20_W s20_I5 s20_C6x11))) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x12) (LL s20_B s20_W s20_I5 s20_C6x13)) (LN (LL s20_B s20_W s20_I5 s20_C6x14) (LL s20_B s20_W s20_I5 s20_C6x15))))) (LN (LN (LN (LN (LL s20_B s20_W s20_I5 s20_C6x16) (LL s20_B s20_W s20_I5 s20_C6x17)) (LN (LL s20_B s20_W s20_I5 s20_C6x18) (LL s20_B s20_W s20_I5 s20_C6x19))) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x20) (LL s20_B s20_W s20_I5 s20_C6x21)) (LN (LL s20_B s20_W s20_I5 s20_C6x22) (LL s20_B s20_W s20_I5 s20_C6x23)))) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x24) (LN (LL s20_B s20_W s20_I5 s20_C6x25) (LL s20_B s20_W s20_I5 s20_C6x26))) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x27) (LL s20_B s20_W s20_I5 s20_C6x28)) (LN (LL s20_B s20_W s20_I5 s20_C6x29) (LL s20_B s20_W s20_I5 s20_C6x30)))))) (LN (LN (LN (LN (LN (LL s20_B s20_W s20_I5 s20_C6x31) (LL s20_B s20_W s20_I5 s20_C6x32)) (LN (LL s20_B s20_W s20_I5 s20_C6x33) (LL s20_B s20_W s20_I5 s20_C6x34))) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x35) (LL s20_B s20_W s20_I5 s20_C6x36)) (LN (LL s20_B s20_W s20_I5 s20_C6x37) (LL s20_B s20_W s20_I5 s20_C6x38)))) (LN (LN (LN (LL s20_B s20_W s20_I5 s20_C6x39) (LL s20_B s20_W s20_I5 s20_C6x40)) (LN (LL s20_B s20_W s20_I5 s20_C6x41) (LL s20_B s20_W s20_I5 s20_C6x42))) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x43) (LL s20_B s20_W s20_I5 s20_C6x44)) (LN (LL s20_B s20_W s20_I5 s20_C6x45) (LL s20_B s20_W s20_I5 s20_C6x46))))) (LN (LN (LN (LN (LL s20_B s20_W s20_I5 s20_C6x47) (LL s20_B s20_W s20_I5 s20_C6x48)) (LN (LL s20_B s20_W s20_I5 s20_C6x49) (LL s20_B s20_W s20_I5 s20_C6x50))) (LN (LL s20_B s20_W s20_I5 s20_C6x51) (LN (LL s20_B s20_W s20_I5 s20_C6x52) (LL s20_B s20_W s20_I5 s20_C6x53)))) (LN (LN (LN (LL s20_B s20_W s20_I5 s20_C6x54) (LL s20_B s20_W s20_I5 s20_C6x55)) (LN (LL s20_B s20_W s20_I5 s20_C6x56) (LL s20_B s20_W s20_I5 s20_C6x57))) (LN (LN (LL s20_B s20_W s20_I5 s20_C6x58) (LL s20_B s20_W s20_I5 s20_C6x59)) (LN (LL s20_B s20_W s20_I5 s20_C6x60) (LL s20_B s20_W s20_I5 s20_C6x61)))))))
noncomputable def s20_G7x0 : List StP :=[([w325,w4,w6,w5,w45,w18,w42],[0,2,3,6,12,10,7,14,17,11,16,20,1,4,47,5,52,13,108,101,102,105,135,100]),([w325,w4,w6,w5,w357,w18,w42],[0,2,3,7,5,12,16,10,11,17,1,4,6,18,102,101,108,135]),([w362,w217,w4,w6,w18,w42],[0,1,3,7,5,11,6,21,50,27,19,10,24,12,28,22,4,20,108,126,105,114,133,110,104]),([w217,w2,w4,w6,w18,w42],[0,1,4,51,6,31,7,11,27,38,24,10,28,3,20,62,114,146,110,111,133,117])]
noncomputable def s20_G7x1 : List StP :=[([w325,w4,w60,w5,w18,w42],[2,3,6,31,27,1,8,5,12,16,7,17,11,20,43,18,108,100,97]),([w325,w4,w6,w5,w18,w34,w42],[0,2,3,10,13,5,7,16,11,27,4,6,18,24,12,56,100,108,102,101,104]),([w362,w17,w4,w6,w5,w18,w42],[0,3,7,5,21,1,13,19,50,10,12,27,2,22,4,6,26,24,110,100,101,105,108,114,127,139,102,126,115]),([w362,w4,w6,w208,w18,w42],[1,3,6,17,9,2,7,5,21,25,19,10,11,20,13,22,46,105,101,108,97]),([w220,w4,w6,w5,w18,w42],[2,50,3,4,5,7,24,6,37,34,11,25,31,17,13,100,108,114]),([w80,w304,w6,w5,w18,w42],[0,1,2,3,6,5,37,7,38,29,24,11,20,23,13,14,108,105,112,100,103]),([w4,w6,w5,w18,w91,w42],[1,2,3,4,5,7,8,13,37,34,11,12,31,6,140,119,114])]
noncomputable def s20_G7x2 : List StP :=[([w432,w4,w6,w5,w18,w42],[0,3,6,7,5,1,21,16,17,27,10,20,15,24,2,50,4,101,102,104,108]),([w192,w4,w6,w5,w18,w42],[2,3,4,5,7,10,6,24,9,25,11,1,26,13,108,100,102]),([w79,w4,w6,w5,w18,w42],[0,2,3,4,5,6,7,10,9,11,1,13,53,100,102,108,104,101]),([w79,w4,w5,w18,w42],[0,1,2,3,4,5,6,7,8,9,10,11,12,100,105,104,114,102]),([w274,w4,w6,w5,w18,w42],[2,3,4,5,6,7,27,10,25,11,20,1,100,102,104,101,105,103]),([w4,w12,w6,w5,w286,w42],[0,3,4,5,6,7,27,37,1,24,20,12,14,10,40,11,25,100,102,119,108,104]),([w4,w227,w6,w5,w18,w42],[2,4,5,6,7,27,41,1,31,38,11,20,37,50,107,102,101,105,103]),([w4,w60,w6,w5,w18,w339],[0,2,3,6,27,7,4,15,43,5,16,74,31,11,20,37,1,12,102,100,108,101]),([w4,w466,w6,w5,w18,w42],[0,3,6,5,21,27,50,19,10,7,14,25,20,1,105,100,107,108,97,103])]
noncomputable def s20_G7x3 : List StP :=[([w331,w217,w6,w5,w18,w42],[0,1,3,7,5,14,38,6,11,24,13,15,2,28,49,20,108,111,99,100]),([w331,w6,w5,w18,w42,w440],[0,1,2,8,3,7,37,13,5,34,15,11,51,12,6,47,19,14,101,108,105,100]),([w192,w4,w6,w5,w34,w42],[2,10,3,4,14,7,6,9,24,13,25,5,27,42,26,108,102,97]),([w409,w4,w6,w5,w18,w42,w339],[0,2,3,7,4,12,15,6,11,10,17,20,43,5,24,13,101,108,102,119,127,107]),([w277,w4,w6,w5,w18,w42],[0,2,3,4,5,6,7,27,10,25,20,8,1,119,100,101,105]),([w4,w140,w6,w5,w34,w42],[0,2,3,4,10,14,13,42,6,9,7,15,56,11,41,27,71,1,24,100,102,108,107]),([w4,w508,w6,w5,w18,w42],[2,3,4,5,6,7,27,10,24,25,11,20,1,108,100,102]),([w4,w6,w459,w5,w18,w42],[0,2,3,4,13,10,9,14,24,7,15,25,11,1,108,101,107,110,97,103,127]),([w4,w6,w208,w5,w265,w18,w42],[0,3,6,9,38,2,5,7,19,13,11,17,1,4,46,21,105,108,102,101,126,158]),([w4,w6,w5,w357,w42],[0,1,2,3,4,5,6,7,27,10,17,20,104,100,101,102]),([w6,w5,w378,w18,w42],[1,2,3,49,5,6,7,8,34,10,11,12,13,101,105,103,108,114,125,97])]
noncomputable def s20_G7x4 : List StP :=[([w509,w4,w6,w5,w18,w42],[0,1,3,7,5,6,11,10,29,27,50,24,12,34,2,4,20,101,119,100]),([w325,w6,w5,w18,w42,w313],[0,2,6,37,3,7,13,12,16,11,20,38,1,49,5,54,101,108,138,105,114]),([w4,w12,w6,w5,w18,w42,w313],[0,6,1,37,4,27,63,19,10,20,24,16,40,2,50,3,49,5,100,117,140,108,114,102,110,119]),([w4,w60,w6,w5,w18,w42,w313],[2,6,27,31,1,8,16,11,20,37,3,4,5,12,72,73,143,101,105,108,116,100]),([w4,w6,w433,w5,w18,w42],[0,1,3,6,5,7,29,8,21,20,27,10,12,2,105,119,100,126,101]),([w12,w6,w5,w18,w42,w313],[0,6,3,49,7,64,1,37,13,12,20,24,73,40,2,50,5,105,100,125,117,101,108,114]),([w60,w6,w5,w18,w42,w313],[0,2,6,13,21,1,8,3,7,73,11,20,37,72,49,5,12,105,108,100,101,143])]
noncomputable def s20_G7x5 : List StP :=[([w486,w4,w6,w5,w18,w42],[0,3,6,1,2,4,5,30,10,20,27,17,7,11,24,50,14,101,102,122,127,105,107,108]),([w451,w4,w6,w18,w42],[0,1,2,3,4,5,6,7,8,27,10,11,20,12,105,107,108,114]),([w26,w4,w6,w5,w18,w42,w339],[0,3,6,9,2,4,30,12,15,31,13,7,11,63,1,43,5,37,38,102,127,122,100,105,110,117,119]),([w147,w4,w6,w5,w18,w42,w339],[0,2,3,6,9,10,7,4,15,13,11,101,105,108,100,140]),([w75,w6,w5,w18,w42],[0,2,33,3,4,5,13,7,25,9,37,11,63,101,119,103,108,114]),([w4,w6,w510,w5,w18,w42],[2,3,4,5,6,7,27,10,50,25,11,20,1,105,101,140,102,127,107,108]),([w4,w6,w5,w18,w40,w42],[1,4,5,7,11,10,8,20,41,12,34,3,6,36,108,144,114,98]),([w401,w6,w5,w18,w42],[0,1,2,3,4,6,7,15,8,34,37,63,11,13,73,101,105,103,108,114,97])]
noncomputable def s20_G7x6 : List StP :=[([w362,w192,w4,w6,w5,w18,w42],[3,7,5,21,6,24,25,10,9,19,20,1,2,22,4,26,13,108,102,101,105,100,114,126]),([w362,w4,w140,w6,w5,w18,w42],[0,3,1,6,5,21,7,19,50,9,20,41,10,12,2,22,42,4,24,13,110,102,101,105,100,108,114,126]),([w94,w4,w6,w5,w18,w42],[0,2,3,4,5,13,7,9,10,1,38,11,50,107,101,108,117,100,103,127]),([w332,w4,w6,w5,w18,w42],[0,2,3,4,6,10,9,1,15,16,25,11,41,13,33,50,7,101,143,100,114,117,103,116,108,127]),([w4,w6,w16,w5,w18,w42],[0,2,3,4,5,6,7,27,10,25,38,11,20,1,144,101,114,100,108,127,103]),([w4,w6,w283,w5,w18,w42],[0,2,3,4,13,10,9,5,25,14,11,41,1,7,101,110,100,121,103,127,105,104]),([w4,w6,w284,w5,w18,w42],[0,2,3,4,6,7,27,10,12,15,16,11,20,38,1,140,108,114,105,100,127]),([w4,w6,w314,w18,w42],[0,1,2,3,4,5,6,7,27,10,17,11,24,34,101,140,122])]
noncomputable def s20_G7x7 : List StP :=[([w331,w80,w6,w5,w18,w42],[0,1,2,6,37,38,3,7,5,24,11,15,20,51,23,19,13,14,108,105,112,100]),([w147,w4,w60,w6,w5,w18],[2,3,6,27,10,4,7,5,15,16,1,8,34,11,21,43,18,105,100,97])]
noncomputable def s20_G7x8 : List StP :=[([w325,w4,w6,w5,w359,w42],[0,2,10,3,6,27,7,5,12,16,17,20,23,42,18,100,101,102,108,104]),([w80,w26,w4,w6,w5,w18,w42],[0,3,1,2,6,5,30,31,63,20,29,51,24,7,11,23,32,50,4,13,37,105,119,102,101,107,126,117,127,113]),([w4,w6,w5,w18,w34,w42,w313],[0,2,10,13,24,4,25,16,19,27,11,1,42,3,49,6,5,108,114,121,102,105,104,127]),([w6,w5,w45,w18,w42,w313],[0,1,2,6,37,38,3,7,49,11,24,20,73,64,76,13,14,108,114,105,125]),([w6,w5,w347,w18,w42,w313],[0,1,2,8,49,64,6,37,3,11,12,20,73,48,7,13,14,114,101,108,117,107,125]),([w6,w5,w18,w34,w42,w313],[0,2,37,3,49,13,24,7,73,64,25,11,1,42,6,5,108,114,164,103,121])]
noncomputable def s20_G7x9 : List StP :=[([w325,w4,w6,w5,w18,w339],[0,2,3,7,6,27,10,4,5,15,16,12,17,11,20,43,18,101,102,97]),([w80,w4,w6,w302,w5,w18,w42],[0,2,3,6,5,7,29,12,10,17,11,20,1,23,4,13,108,105,101,107,100,104,149]),([w80,w4,w6,w5,w42,w440],[0,1,17,2,10,3,7,5,29,13,9,6,20,23,47,108,101,105,97]),([w2,w4,w6,w5,w18,w34,w42],[0,4,7,31,24,13,14,25,5,10,27,1,2,42,3,6,35,114,119,137,121,146,100,105,144,104,127,120])]
noncomputable def s20_G7x10 : List StP :=[([w325,w4,w5,w18,w34,w42],[0,2,3,10,56,5,16,7,24,12,17,25,11,27,1,4,6,108,102,100,104,137]),([w4,w12,w6,w5,w18,w34,w42],[0,3,4,5,7,13,37,24,14,27,10,1,2,42,6,25,69,119,100,102,142,105,110,104]),([w4,w6,w5,w18,w359,w42],[0,2,3,5,24,38,16,10,7,11,15,6,108,100,119,101,107,97,103]),([w4,w6,w5,w18,w286,w42],[0,1,3,4,11,10,8,5,7,14,12,6,108,100,119,114,97,103]),([w60,w6,w511,w5,w18,w42],[2,6,13,3,21,1,5,8,16,7,11,20,37,43,49,63,105,100,108,97]),([w346,w6,w5,w18,w42,w313],[0,2,6,13,49,21,1,73,7,25,64,11,20,30,37,44,50,3,5,101,143,138,114,105,103,108,100])]
noncomputable def s20_G7x11 : List StP :=[([w281,w4,w12,w6,w5,w42],[0,3,4,5,7,6,1,37,27,24,20,12,10,40,2,50,102,100,110,120]),([w2,w4,w60,w6,w5,w18,w42],[6,1,5,7,31,27,25,14,20,10,50,16,2,43,3,4,35,12,101,102,144,146,100,107,119,151]),([w176,w4,w12,w6,w5,w18,w42],[6,1,37,3,4,7,19,13,12,10,9,24,16,40,2,50,5,39,105,100,108,114,110,119,140,142,125]),([w4,w12,w6,w5,w45,w18,w42],[0,3,1,37,4,6,7,14,24,20,12,10,40,2,50,47,5,13,110,105,100,101,107,102,108,117]),([w4,w6,w5,w18,w51,w42],[0,1,2,3,6,27,31,14,8,7,11,16,20,37,43,4,12,105,108,100,143,103,104,97]),([w4,w6,w5,w18,w61,w42],[1,2,3,5,7,16,8,13,31,11,15,27,37,6,108,102,100,114,119])]
noncomputable def s20_G7x12 : List StP :=[([w217,w4,w12,w6,w18,w42],[0,3,4,5,7,1,11,6,37,27,24,12,10,40,28,50,45,110,126,142,102,114,104,148]),([w463,w6,w5,w18,w42,w313],[0,1,2,37,38,49,6,64,7,41,11,24,20,16,3,5,36,13,108,114,117]),([w4,w12,w6,w5,w18,w36,w42],[0,4,5,1,37,7,27,24,41,10,9,14,12,40,2,50,3,48,6,119,100,107,142,101,105,117])]
noncomputable def s20_G7x13 : List StP :=[([w362,w6,w5,w18,w42,w313],[0,1,6,8,3,7,34,21,19,20,12,13,37,2,49,5,59,101,105,108]),([w464,w4,w6,w18,w42,w339],[0,3,6,27,2,10,7,4,12,15,17,11,43,32,58,101,102,122,127,105,110,119]),([w17,w6,w5,w18,w42,w313],[0,2,3,49,7,1,13,37,38,64,11,16,6,5,26,24,114,108,154,101,107,125]),([w75,w4,w6,w5,w18,w34,w42],[2,4,5,10,13,24,25,27,14,11,42,50,3,9,108,114,119,121]),([w4,w346,w6,w5,w18,w42],[2,4,5,6,7,27,1,31,25,11,20,30,37,44,50,3,100,102,101,103,108,114,143]),([w4,w6,w360,w5,w18,w42],[0,1,3,4,5,6,7,8,37,27,12,10,2,45,20,119,108,102,101,107,126,120]),([w321,w6,w5,w18,w42],[0,1,2,3,49,5,6,7,8,9,37,11,12,27,101,119,103,105,114,97])]
noncomputable def s20_G7x14 : List StP :=[([w512,w4,w6,w5,w18,w42],[0,2,3,7,5,10,6,24,38,16,9,11,15,13,1,4,101,102,108]),([w325,w4,w6,w5,w357,w42],[0,2,3,7,10,6,5,12,27,16,17,20,1,4,18,100,101,102]),([w325,w4,w6,w5,w18,w42],[0,2,3,6,10,7,5,12,27,16,17,11,20,1,4,18,100,101,102,108,104]),([w260,w4,w6,w5,w18,w42],[0,2,3,24,38,13,10,14,9,7,16,11,4,6,108,101,119,97,103]),([w513,w4,w6,w5,w18,w42],[3,4,5,7,1,6,11,10,8,27,20,12,2,50,108,100,102,120]),([w147,w4,w5,w18,w42,w339],[2,3,6,9,10,1,8,4,15,12,7,17,11,43,18,105,101,108,97]),([w332,w6,w5,w18,w42,w313],[0,2,6,37,34,49,1,16,3,25,64,11,41,13,33,50,7,15,101,143,114,117,108,103,116]),([w75,w6,w5,w18,w34,w42],[0,2,4,5,37,3,7,13,24,25,14,11,27,33,42,9,108,119,114,121,127]),([w4,w358,w6,w18,w42],[0,1,2,3,4,5,6,7,27,10,17,11,24,107,110,114,104,115]),([w4,w60,w6,w19,w5,w18,w42],[3,1,5,2,6,8,27,31,30,16,51,7,37,43,4,45,11,20,12,105,151,102,107,114,100,101,119]),([w4,w6,w5,w25,w18,w42],[0,2,3,4,5,6,7,27,10,25,11,8,1,119,107,114,102,127,101,105]),([w4,w6,w5,w18,w388,w42],[0,1,3,5,11,10,8,20,29,7,12,4,57,6,108,105,101,140,100,97,98,103])]
noncomputable def s20_G7x15 : List StP :=[([w325,w192,w4,w5,w18,w42],[2,3,7,5,24,10,6,12,16,9,25,17,11,4,26,13,52,108,100,104]),([w362,w4,w6,w5,w18,w34,w42],[0,3,5,21,7,24,13,25,10,19,27,1,2,22,42,4,6,108,102,101,105,100,114,126,127,110,140,104,141]),([w248,w4,w6,w5,w18,w42],[2,3,1,6,5,31,8,9,29,7,11,14,37,4,12,13,100,105,108,97,103]),([w289,w4,w6,w5,w18,w42],[0,2,3,6,5,7,27,10,19,38,14,11,20,17,1,100,108,102,101,107])]
noncomputable def s20_G7x16 : List StP :=[([w26,w4,w12,w6,w18,w42],[0,3,4,51,6,30,27,2,37,1,24,31,11,20,12,10,40,32,102,100,97]),([w147,w161,w6,w5,w18,w42],[2,6,3,37,27,1,4,7,15,34,8,11,31,5,18,12,105,108,100,140,103,116]),([w132,w6,w5,w18,w34,w42],[2,4,5,3,7,37,13,24,25,14,11,31,27,1,42,6,108,119,100,107,103,121]),([w4,w6,w208,w5,w45,w18],[0,1,3,2,4,6,5,7,8,19,14,11,20,38,22,23,46,76,105,108,152,110,143,98]),([w4,w6,w5,w45,w36,w42],[0,1,2,10,17,48,4,27,14,6,9,7,20,3,57,13,108,101,110,107,97]),([w6,w5,w18,w57,w42],[0,1,2,3,4,6,7,8,9,10,14,64,11,12,65,101,110,108,103,97])]
noncomputable def s20_G7x17 : List StP :=[([w325,w147,w4,w6,w5,w18],[0,2,3,6,10,7,9,4,5,18,15,16,54,11,13,55,1,12,100,102,108,101]),([w192,w4,w6,w5,w18,w42,w313],[0,2,10,6,24,9,4,25,19,16,11,1,3,49,5,26,13,100,114,108,147,140]),([w192,w6,w5,w18,w42,w313],[0,2,37,3,49,7,6,24,19,34,25,16,11,1,5,26,13,108,138,114,100,105]),([w107,w60,w6,w5,w18,w42],[2,6,3,13,10,1,5,7,16,8,9,21,11,43,15,12,105,100,108,103]),([w4,w6,w115,w5,w18,w42],[1,2,3,6,27,51,63,31,7,25,16,11,20,4,102,108,97,103]),([w4,w6,w5,w18,w170,w42],[0,1,2,3,6,27,4,63,7,25,14,11,20,22,5,21,105,108,100,143,103,97,104]),([w140,w6,w5,w18,w42,w313],[0,2,3,49,1,6,64,7,38,11,37,34,41,73,42,5,24,13,114,138,108,100,101,105])]
noncomputable def s20_G7x18 : List StP :=[([w429,w6,w5,w18,w42,w313],[0,1,2,8,3,7,13,49,11,37,34,12,16,57,6,19,14,101,108,105]),([w192,w17,w4,w6,w5,w42],[0,2,3,4,5,7,10,6,9,26,13,60,27,1,24,102,104,100]),([w281,w4,w6,w5,w42],[0,1,2,3,4,5,6,7,27,10,17,20,24,100,110,104,114,115]),([w0,w4,w6,w5,w18,w34,w42],[0,2,4,10,13,7,5,24,27,15,14,11,30,8,42,50,3,6,25,114,102,100,137,107,108,121]),([w4,w12,w6,w5,w18,w286,w42],[0,3,4,5,7,1,37,24,14,12,10,40,6,11,25,102,119,100,142,105,107]),([w4,w6,w3,w5,w18,w34,w42],[0,2,4,5,3,13,37,24,14,11,41,31,8,27,42,50,6,7,25,75,100,114,127,102,101]),([w4,w6,w5,w45,w34,w42],[0,2,3,10,42,4,14,13,6,7,25,27,20,1,23,34,108,114,107,119,100,120]),([w4,w6,w5,w18,w78,w42],[2,50,4,5,7,10,25,13,41,63,11,3,6,36,108,114,102,103]),([w4,w6,w5,w18,w50,w42],[0,2,3,4,6,7,27,10,14,15,11,20,1,105,107,108,114,127,101]),([w4,w6,w5,w18,w34,w42],[2,3,4,5,10,7,13,24,25,14,11,27,1,42,6,108,102,121,107,119,103]),([w4,w5,w18,w50,w42],[0,1,2,3,4,6,7,61,8,27,10,11,12,20,14,105,107,108,114]),([w6,w19,w5,w18,w42,w313],[0,1,8,49,3,2,6,30,37,29,13,12,7,64,73,45,5,11,20,114,105,125,101,107]),([w6,w5,w18,w42,w313],[1,2,6,13,37,38,3,49,7,64,11,24,20,73,5,105,114,103,108,101,125,97])]
noncomputable def s20_G7x19 : List StP :=[([w325,w4,w6,w19,w5,w18,w42],[0,3,2,6,5,30,12,10,27,16,51,17,7,1,4,45,18,11,20,102,135,101,105,119,136,114,122]),([w325,w4,w6,w5,w18,w359,w42],[0,2,3,10,5,12,7,16,11,17,6,18,15,24,108,100,102,101,107]),([w429,w4,w6,w208,w5,w18],[0,1,3,7,8,2,23,9,4,5,14,11,19,38,22,6,51,108,110,101,140]),([w450,w26,w4,w6,w5,w18,w42],[0,3,4,6,14,2,30,1,27,31,5,24,11,7,12,32,20,25,126,102,110,105,113]),([w463,w4,w6,w5,w18,w42],[1,2,4,5,7,10,6,17,41,11,24,20,3,36,13,108,114,119,103]),([w26,w147,w4,w6,w5,w18,w42],[0,3,6,9,2,4,1,30,15,24,31,7,11,13,32,50,5,18,12,37,105,102,127,113,101,110,117,119]),([w6,w511,w5,w18,w42],[1,2,3,49,5,6,7,8,9,10,11,13,63,100,105,101,108,114,97,102])]
noncomputable def s20_G7x20 : List StP :=[([w331,w6,w5,w18,w42,w339],[0,2,6,3,7,13,12,15,37,11,20,38,1,43,49,5,101,108,100,105,107,99,132]),([w80,w4,w6,w5,w18,w42,w339],[0,2,3,6,12,10,7,15,29,17,11,20,1,23,4,5,61,13,108,101,105,100,140,127]),([w4,w514,w6,w5,w18,w42],[0,3,6,1,2,5,7,16,8,9,10,15,11,12,13,4,21,38,108,100,102,97,103,104]),([w4,w292,w6,w5,w18,w42],[0,2,3,6,5,7,29,10,12,9,17,11,14,1,56,13,100,108,102,101,107]),([w4,w6,w5,w359,w42],[0,2,10,23,16,42,38,3,6,27,7,20,100,108,101,102,119]),([w4,w6,w5,w286,w42],[0,1,3,4,6,11,10,27,5,71,7,20,12,14,100,108,120])]
noncomputable def s20_G7x21 : List StP :=[([w331,w26,w6,w5,w18,w42],[0,6,3,5,1,2,30,14,34,24,7,15,11,12,21,13,32,50,49,37,100,105,113,126,128,101,107,108,125]),([w331,w147,w6,w5,w18,w42],[0,2,6,1,37,34,3,7,8,15,11,13,49,5,18,12,105,108,116,100,101]),([w429,w4,w12,w6,w5,w18,w42],[0,3,7,4,13,1,37,14,24,9,12,10,40,2,23,50,6,5,110,108,101,100,107,102,105,117,119,142]),([w2,w4,w6,w208,w18,w42],[0,1,6,2,7,5,31,27,38,34,24,19,11,10,3,4,46,62,101,146,118,152,117]),([w293,w4,w6,w5,w18,w42],[2,3,4,5,6,7,27,10,12,11,20,38,1,140,102,108,107]),([w294,w4,w6,w5,w18,w42],[0,4,5,6,7,31,27,37,25,38,20,30,1,3,67,144,100,101,103,108,114]),([w4,w295,w6,w5,w18,w42],[0,3,4,6,11,10,27,5,50,7,15,41,38,20,1,110,100,101,105]),([w4,w60,w6,w5,w18,w42],[2,3,6,27,31,1,5,8,16,7,11,20,37,43,4,12,105,100,108,97,103]),([w4,w434,w6,w5,w18,w42],[0,2,3,6,5,29,27,1,31,7,50,41,11,20,14,37,24,100,108,102,101,107])]
noncomputable def s20_G7x22 : List StP :=[([w217,w4,w6,w5,w18,w42,w339],[0,3,7,4,12,15,6,11,27,17,1,2,28,43,5,20,108,122,101,102,107,114,100,110,127,133]),([w303,w6,w208,w5,w18,w42],[0,1,6,3,38,34,7,5,2,24,19,27,11,46,51,21,105,108,118,100,103]),([w455,w26,w4,w6,w5,w18,w42],[0,3,6,9,4,5,1,2,30,24,31,7,11,12,13,32,50,51,126,102,122,105,110,119,113]),([w26,w4,w6,w5,w18,w42,w440],[0,3,1,2,5,30,13,9,31,63,29,51,7,11,24,32,50,4,6,47,37,119,101,102,105,107,126,110,117,127]),([w471,w4,w6,w5,w18,w42,w440],[0,2,3,7,10,5,13,29,9,1,50,11,4,47,24,108,101,119,100]),([w149,w4,w12,w6,w5,w18,w42],[0,4,5,1,37,3,27,24,9,10,12,40,2,50,6,7,36,110,100,101,102,105,107,108,117]),([w149,w4,w60,w6,w5,w18,w42],[0,2,1,5,3,27,16,25,31,9,11,50,37,43,4,6,7,36,12,101,100,107,119,102])]
noncomputable def s20_G7x23 : List StP :=[([w331,w6,w208,w5,w18,w42],[0,1,6,2,38,34,3,7,5,24,11,15,13,19,46,51,21,105,108,118,100,125]),([w325,w17,w4,w6,w5,w18,w42],[0,2,3,7,5,13,16,10,12,17,11,27,1,4,6,52,53,102,108,100,135,101,127]),([w17,w4,w12,w6,w5,w18,w42],[0,3,4,5,7,13,37,1,63,27,10,40,2,50,6,26,24,110,100,102,105,108,119]),([w17,w4,w60,w6,w5,w18,w42],[0,2,3,5,7,13,16,1,31,50,11,27,37,43,4,6,26,24,12,102,108,100,151,107,114]),([w4,w12,w6,w208,w18,w42],[0,3,6,1,2,5,37,7,27,19,24,11,34,10,12,32,4,68,126,142,102,101,105,156]),([w4,w461,w6,w5,w18,w42],[0,1,3,4,5,6,7,8,37,20,27,12,10,2,105,108,102,101,107,126]),([w4,w6,w208,w5,w18,w42,w339],[0,3,6,9,12,2,7,15,17,19,13,11,1,43,4,5,68,21,101,108,105,102,140,127])]
noncomputable def s20_G7x24 : List StP :=[([w192,w2,w4,w6,w5,w18,w42],[0,4,5,6,24,7,31,25,34,10,51,9,1,2,3,35,26,13,114,102,144,145,146,100,105]),([w281,w4,w12,w6,w5,w18,w42],[0,3,4,5,7,1,37,24,12,10,40,2,50,6,102,110,100,105,108]),([w4,w6,w314,w5,w18,w42,w339],[0,3,6,7,9,4,12,15,17,13,1,2,43,5,101,122,108,153,102,105,127])]
noncomputable def s20_G7x25 : List StP :=[([w26,w6,w5,w18,w42,w313],[0,6,34,3,49,1,2,30,16,21,24,64,7,11,12,13,32,50,5,37,105,138,117,125,113,101,108,114]),([w17,w4,w6,w5,w18,w42,w339],[0,2,3,7,4,13,15,12,10,17,11,27,1,43,6,5,53,127,108,102,101,107,100,110,114,122,153]),([w147,w6,w5,w18,w42,w313],[0,2,6,37,34,1,8,3,49,7,64,11,13,15,12,54,16,105,108,101,143,116])]
noncomputable def s20_G7x26 : List StP :=[([w325,w147,w4,w6,w5,w18,w42],[0,2,3,6,10,9,7,13,11,1,4,5,12,100,108,102,101]),([w26,w4,w6,w3,w5,w18,w42],[4,6,5,9,2,3,24,63,31,51,11,41,13,1,44,32,50,7,37,100,117,102,127]),([w147,w0,w4,w6,w5,w18,w42],[0,2,6,10,4,7,9,15,50,13,24,11,30,1,33,3,5,54,63,101,102,100,107,140,108,155]),([w147,w4,w140,w6,w5,w18,w42],[0,2,3,4,6,10,9,15,1,7,11,50,41,42,5,24,52,12,13,108,100,102,114]),([w147,w4,w6,w3,w5,w18,w42],[0,2,6,9,37,3,4,50,15,24,31,11,41,13,1,44,7,5,54,63,100,101,127,102,107]),([w147,w4,w6,w19,w5,w18,w42],[3,1,4,2,6,8,10,30,15,27,29,7,45,5,18,11,20,12,105,155,100,107,114,119,101,102,127,122]),([w4,w6,w314,w18,w42,w339],[0,3,6,7,27,2,4,12,15,10,17,11,34,1,43,5,101,127,122]),([w6,w5,w18,w42,w313,w440],[0,1,2,8,37,3,7,13,64,34,12,11,29,49,6,5,76,101,108,105])]
noncomputable def s20_G7x27 : List StP :=[([w26,w149,w4,w6,w5,w18,w42],[0,4,5,1,2,3,27,9,11,24,31,51,12,32,50,6,7,36,37,117,110,102,113,100,101,108,127,105]),([w147,w149,w4,w6,w5,w18,w42],[0,2,1,4,3,27,15,10,9,25,11,50,6,7,5,18,36,12,101,108,116,102,110,127]),([w147,w4,w401,w6,w5,w18,w42],[2,6,10,9,1,4,8,15,11,13,3,18,63,16,143,101,105,108,116]),([w4,w6,w19,w5,w18,w42,w339],[0,3,2,6,4,30,12,27,10,15,29,17,7,1,43,45,5,11,20,153,102,108,101,126,114,119,100,127,122]),([w4,w6,w5,w18,w42,w497],[0,2,3,6,24,38,9,7,4,10,11,13,5,101,108,102]),([w4,w6,w5,w18,w42,w339],[0,2,3,6,27,7,4,12,15,10,17,11,20,1,43,5,101,102,108,122,153]),([w4,w6,w5,w18,w42,w515],[0,2,3,4,5,24,38,13,7,9,10,11,1,6,14,101,119,97,98,103])]
noncomputable def s20_G7x28 : List StP :=[([w192,w4,w6,w5,w18,w42,w339],[0,2,3,7,4,6,15,10,9,11,5,24,12,13,53,61,102,108,100]),([w192,w4,w5,w18,w42,w339],[0,2,3,7,4,61,6,9,10,24,12,25,17,11,1,5,56,108,145,100,102]),([w4,w140,w6,w5,w18,w42,w339],[0,2,3,4,6,7,15,9,12,10,11,41,17,1,43,5,56,13,102,108,100,153,101]),([w4,w6,w5,w18,w90,w42],[1,2,3,6,27,10,17,14,7,11,24,20,49,4,101,105,107,97,103])]
noncomputable def s20_G7x29 : List StP :=[([w331,w325,w6,w5,w18,w42],[0,2,6,3,7,37,12,5,13,14,11,20,38,1,18,15,16,100,101,108,105,107]),([w331,w12,w6,w5,w18,w42],[0,6,3,7,5,1,37,13,14,24,15,20,12,40,2,50,49,100,105,99,101,107,108,125]),([w331,w60,w6,w5,w18,w42],[0,2,6,1,13,3,7,21,8,5,14,11,20,37,43,15,12,16,100,105,108]),([w331,w6,w5,w18,w34,w42],[0,2,3,5,7,14,24,13,37,25,11,15,1,42,49,6,108,121,100,131,107]),([w80,w4,w12,w6,w5,w18,w42],[0,3,1,37,6,5,7,29,63,24,20,10,40,2,23,50,4,13,119,105,100,101,107,102,117,104])]
noncomputable def s20_G7x30 : List StP :=[([w331,w6,w5,w45,w18,w42],[0,1,2,6,8,3,7,14,37,11,12,20,49,47,5,13,105,107,100,108,99]),([w429,w80,w4,w6,w5,w42],[0,1,2,3,10,17,6,23,7,13,9,57,11,24,20,4,5,108,101,105]),([w80,w4,w292,w6,w5,w18,w42],[0,2,3,10,6,5,7,29,12,17,11,20,1,23,14,34,108,105,100,101,107,104]),([w26,w17,w4,w6,w5,w18,w42],[0,3,4,5,7,2,13,1,30,51,63,31,11,27,32,50,6,26,24,37,102,110,127,100,105,108,117])]
noncomputable def s20_G7x31 : List StP :=[([w291,w4,w6,w5,w18,w42],[0,1,3,17,6,2,5,27,29,7,11,24,20,4,21,34,105,108,100,126,103,97]),([w80,w4,w6,w5,w18,w42],[0,1,2,3,10,17,6,5,7,29,11,24,20,23,4,13,108,105,112,100,103,104]),([w80,w4,w6,w5,w18,w42,w313],[0,1,2,10,17,6,19,11,24,20,29,3,4,57,5,13,64,143,101,105,112,100,107,108,114]),([w80,w4,w6,w5,w34,w42],[0,2,10,3,23,13,42,6,57,7,25,5,27,20,1,4,56,108,119,150,100,101,104]),([w149,w4,w6,w208,w5,w18,w42],[0,1,2,5,3,27,17,9,19,11,25,4,6,7,46,36,21,101,108,110,118,100,102]),([w4,w6,w472,w5,w18,w42],[0,1,3,4,5,6,7,17,9,11,24,13,2,108,110,101,107]),([w4,w6,w468,w5,w18,w42],[0,1,3,6,5,16,17,9,2,30,7,24,11,15,13,21,102,101,100,105,107,108])]
noncomputable def s20_G7x32 : List StP :=[([w475,w4,w6,w5,w18,w42],[0,2,50,3,6,12,10,5,27,14,11,24,20,41,4,7,100,101,114,117,108,97,103,104]),([w80,w4,w6,w5,w36,w42],[0,1,17,2,10,48,6,57,27,5,7,9,20,23,3,4,65,108,101,119,97]),([w17,w4,w6,w208,w5,w18,w42],[0,3,1,13,2,5,7,17,19,11,27,4,6,26,24,46,21,110,108,100,114,101,105,107,126,127,152]),([w4,w6,w5,w18,w118,w42],[1,2,3,4,5,7,8,20,11,31,9,12,6,102,108,100,101])]
noncomputable def s20_G7x33 : List StP :=[([w4,w140,w6,w208,w5,w18,w42],[0,3,1,6,2,5,17,9,19,7,11,41,42,4,24,46,21,13,108,102,100,114,101,126,152]),([w4,w6,w263,w5,w18,w42],[0,1,2,3,6,27,10,17,5,7,11,24,20,51,4,108,105,114,107,100,97,103]),([w4,w6,w314,w5,w18,w42],[0,1,3,4,5,6,7,17,9,24,13,2,101,122,126,105,107,102,108,140]),([w4,w6,w5,w18,w42,w356],[0,2,50,6,7,12,27,15,10,11,24,20,30,3,4,101,102,114,123,108,98,103])]
noncomputable def s20_G7x34 : List StP :=[([w362,w429,w4,w6,w5,w18],[1,8,3,7,22,4,23,5,9,19,14,10,2,6,57,58,110,101,98]),([w0,w4,w6,w208,w5,w18,w42],[0,6,2,5,50,7,9,15,13,17,24,19,30,11,1,33,3,4,46,21,101,102,108,152,118,110]),([w4,w6,w3,w208,w5,w18,w42],[0,6,9,50,3,2,5,19,24,17,11,41,13,1,44,4,7,46,21,101,102,100,117,152,105,127,118,108,110,156]),([w4,w6,w208,w5,w18,w42,w313],[0,1,6,17,9,2,19,24,11,13,3,4,5,64,68,21,143,101,108,118,100,105,144]),([w4,w6,w343,w5,w18,w42],[0,1,3,6,5,8,29,9,2,30,7,12,13,11,119,101,105,140,100]),([w6,w208,w5,w18,w42,w313],[0,1,6,38,34,2,3,7,64,24,11,13,49,5,68,21,105,108,101,143,99,118])]
noncomputable def s20_G7x35 : List StP :=[([w451,w4,w6,w5,w18,w42],[0,1,3,4,5,6,7,8,20,27,12,2,105,107,108,114,100]),([w80,w2,w4,w6,w5,w18,w42],[0,1,6,5,7,31,38,29,20,24,51,10,2,23,3,4,35,13,101,119,144,100,114,112]),([w80,w4,w321,w6,w5,w18,w42],[0,1,2,10,17,6,5,29,11,24,20,23,3,4,27,143,101,119,112,114]),([w267,w4,w6,w5,w18,w42],[0,1,2,3,6,27,10,17,51,7,29,11,24,20,4,105,107,108,114,100,97,103]),([w282,w4,w6,w5,w18,w42],[0,1,3,4,5,6,7,17,9,11,24,13,2,102,114,100,110,101,105]),([w446,w4,w6,w5,w18,w42],[0,1,3,4,5,6,7,8,9,11,12,13,2,117,110,101,100,105,111]),([w4,w226,w6,w5,w18,w42],[1,2,3,6,27,10,17,51,7,11,24,20,14,49,4,101,105,108,99]),([w4,w12,w6,w5,w18,w42,w440],[0,3,7,5,13,29,1,37,24,9,12,10,40,2,50,4,6,47,119,100,101,105,107,109,117,104,142]),([w4,w434,w6,w5,w18,w42,w440],[0,2,3,1,5,13,31,9,29,7,50,41,11,37,6,47,24,14,108,101,119]),([w4,w6,w15,w5,w18,w42],[0,1,3,4,5,6,7,8,9,37,12,13,2,100,117,101,114]),([w4,w6,w228,w5,w18,w42],[1,2,3,6,27,10,17,5,7,14,11,24,20,4,73,100,105,101,97,103]),([w4,w6,w5,w18,w236,w42],[0,1,2,3,6,10,9,4,8,7,11,5,52,12,108,100,105,101,97,103,104]),([w4,w6,w5,w18,w298,w42],[0,1,2,3,4,5,7,8,10,34,11,9,6,108,119,100,159,101]),([w6,w361,w5,w18,w42,w313],[0,1,6,38,34,49,64,2,7,24,11,13,73,77,3,5,21,117,101,105,114,108,118])]
noncomputable def s20_G7x36 : List StP :=[([w217,w4,w6,w5,w18,w42,w313],[0,1,17,6,11,27,4,19,24,16,2,28,3,49,5,20,114,108,117,111,100,102,110]),([w249,w4,w6,w5,w18,w42],[1,2,3,6,10,9,17,15,7,29,24,11,4,108,100,105,101,97,103,104]),([w4,w28,w6,w5,w18,w42],[0,1,4,5,6,7,8,9,2,30,11,12,21,13,31,117,102,101,108,114,113]),([w4,w203,w6,w5,w18,w42],[1,2,3,6,27,10,17,15,7,11,24,20,49,4,101,105,108,97,103]),([w4,w12,w6,w5,w18,w42,w316],[0,3,6,7,4,1,37,27,63,20,24,29,10,40,5,21,38,102,100,105,110,119]),([w4,w6,w361,w5,w18,w42],[0,1,4,5,6,7,8,9,2,11,12,13,3,21,77,117,101,105,114,118,100,108,103])]
noncomputable def s20_G7x37 : List StP :=[([w216,w4,w6,w5,w18,w42],[0,2,3,10,6,1,4,5,7,8,27,11,20,12,14,34,105,108,143,97,103,127]),([w409,w4,w6,w5,w18,w42],[0,2,3,4,5,24,38,7,6,11,10,20,13,108,119,101,140,100]),([w516,w26,w4,w6,w5,w18,w42],[0,4,6,51,3,34,7,1,2,24,31,27,5,11,12,32,50,30,10,126,102,100,105,110,117,119,144]),([w455,w4,w6,w5,w18,w42],[0,3,6,9,1,2,4,5,8,7,31,11,12,13,51,37,38,105,108,102,97,103,127,122]),([w26,w176,w4,w6,w5,w18,w42],[6,1,2,3,4,34,30,12,21,16,24,19,27,7,11,31,32,50,5,39,37,105,100,114,102,108,127,125,110,119,140]),([w147,w2,w4,w6,w5,w18,w42],[0,6,1,4,7,31,34,25,15,10,27,50,2,3,35,5,18,12,101,105,116,146,100,107,119,144,127,155]),([w147,w401,w6,w5,w18,w42],[0,2,6,37,34,3,1,4,8,15,7,11,13,18,63,16,105,108,101,116,143])]
noncomputable def s20_G7x38 : List StP :=[([w486,w26,w4,w6,w5,w18,w42],[0,3,6,4,30,5,20,1,2,27,31,24,7,11,12,32,14,37,38,126,102,105,110,119]),([w17,w147,w4,w6,w5,w18,w42],[0,2,3,4,7,13,10,1,15,50,11,27,6,5,26,24,52,12,108,127,107,102,114,100,101,105]),([w4,w6,w223,w5,w18,w42],[0,2,3,4,5,6,7,27,50,31,38,11,1,40,37,110,108,102,127,101,157,104]),([w4,w6,w119,w5,w18,w42],[0,1,3,4,6,8,9,5,2,30,31,51,7,12,13,11,102,108,100,101,110])]
noncomputable def s20_G7x39 : List StP :=[([w26,w4,w6,w5,w45,w18,w42],[0,3,1,2,4,6,30,14,20,31,24,7,11,12,32,50,47,5,13,37,105,110,102,101,107,126,117,127,113]),([w26,w4,w6,w5,w18,w34,w42],[0,3,4,2,51,13,30,24,31,14,11,7,5,27,1,42,6,25,37,66,102,127,119,113,105,107,117])]
noncomputable def s20_G7x40 : List StP :=[([w325,w147,w4,w5,w18,w42],[0,2,3,6,10,9,1,8,18,12,7,54,17,11,55,4,5,108,101]),([w26,w4,w6,w5,w18,w42,w313],[0,6,9,1,2,4,24,31,16,19,11,12,13,32,50,3,49,5,37,117,113,108,100,101,102,107,127,110,119]),([w151,w4,w6,w5,w18,w42],[0,1,3,6,5,7,16,8,9,21,15,12,13,31,2,105,100,108,102,114]),([w147,w4,w6,w5,w18,w42,w313],[2,6,10,9,1,8,4,19,11,13,3,49,15,12,54,16,143,101,105,108,116,100]),([w301,w4,w6,w5,w18,w42],[0,1,2,3,6,27,10,63,4,7,25,11,20,29,5,105,100,108,101,97,103]),([w4,w6,w302,w5,w18,w42],[0,2,3,4,5,6,7,27,12,10,17,11,20,1,108,105,127,153,101,149,98]),([w4,w6,w208,w5,w378,w18,w42],[0,1,6,17,9,2,5,19,24,11,13,3,4,46,31,126,101,108,118,105]),([w4,w6,w5,w265,w18,w42],[0,2,3,4,5,6,7,27,38,31,11,20,17,1,37,108,122,102,127,107,101,158]),([w6,w208,w5,w378,w18,w42],[0,1,6,38,34,3,2,5,7,19,24,11,13,49,46,31,105,108,101,126,118])]
noncomputable def s20_G7x41 : List StP :=[([w429,w26,w4,w6,w5,w18,w42],[0,3,1,2,4,30,13,9,14,24,11,31,7,12,23,32,50,6,5,37,110,101,108,100,107,127,102,105,117,119]),([w450,w4,w6,w5,w18,w42],[0,3,4,5,1,2,6,7,8,27,31,14,11,12,50,20,37,108,119,102,97,103,127,110]),([w483,w26,w4,w6,w5,w18,w42],[0,3,4,51,30,6,2,1,27,31,24,11,7,5,12,32,50,20,37,126,102,119,105]),([w26,w4,w6,w5,w18,w36,w42],[0,4,1,2,7,27,14,24,31,9,30,5,11,41,12,32,50,3,48,6,37,117,119,100,101,102,108,127,105,107,113]),([w147,w4,w6,w5,w18,w42],[2,3,6,10,9,1,4,8,15,7,11,13,5,18,12,105,100,108,101,97,103]),([w471,w4,w6,w5,w18,w42],[0,2,3,4,5,13,7,9,10,1,50,11,24,101,119,108,140,155,127]),([w4,w12,w6,w5,w18,w42,w339],[0,3,6,7,4,15,37,27,12,20,63,10,1,2,43,5,38,102,100,105,110,119,122,108,153]),([w4,w60,w6,w5,w18,w42,w339],[0,2,3,6,27,7,31,37,11,20,1,4,5,12,101,105,108,100,140])]
noncomputable def s20_G7x42 : List StP :=[([w325,w4,w6,w208,w5,w18,w42],[0,3,6,2,12,9,7,5,17,13,11,1,18,15,46,51,21,101,108,102,100,122]),([w217,w0,w4,w6,w5,w18,w42],[0,4,5,50,7,6,11,24,13,15,30,27,17,1,2,28,33,3,20,114,102,108,133,111,110]),([w217,w4,w6,w3,w5,w18,w42],[0,4,5,50,3,6,11,27,24,41,17,1,44,2,28,7,20,117,114,100,133,111,108,110,127,148]),([w80,w321,w6,w5,w18,w42],[0,1,2,37,38,3,6,5,7,29,11,24,20,23,49,27,108,105,101,143,112]),([w289,w4,w6,w208,w5,w18,w42],[0,3,6,2,5,7,27,38,19,34,11,17,1,46,51,37,105,102,108,100,101,126,122]),([w517,w4,w6,w5,w18,w42],[1,3,4,5,6,7,8,9,21,12,13,37,2,140,105,108,114]),([w4,w148,w6,w5,w18,w42],[1,2,3,6,27,10,17,5,7,11,15,24,20,51,4,64,101,105,108,97,103]),([w4,w6,w5,w18,w42,w490],[0,1,6,7,21,27,17,51,10,20,24,14,2,3,4,46,144,101,114,97,100,108,103])]
noncomputable def s20_G7x43 : List StP :=[([w331,w362,w6,w5,w18,w42],[0,1,6,8,3,7,21,5,20,13,15,12,37,2,22,19,14,101,105,108]),([w147,w4,w12,w6,w5,w18,w42],[0,3,6,4,7,15,37,9,1,24,13,10,40,2,50,5,18,12,105,100,108,122,110,119,142,155]),([w4,w6,w518,w5,w18,w42],[1,4,5,6,7,8,9,41,2,37,12,13,11,107,117,101,108]),([w4,w6,w5,w45,w18,w42,w339],[0,2,3,6,12,7,4,10,17,11,20,1,43,15,76,13,14,108,101,105,100,140,127,122,153]),([w4,w6,w5,w387,w18,w42,w339],[0,2,3,4,12,6,7,15,11,10,41,17,20,1,43,13,14,101,108,153,110,127,102]),([w4,w6,w5,w18,w42,w519],[1,3,6,11,10,27,17,7,4,14,24,34,5,108,101,110])]
noncomputable def s20_G7x44 : List StP :=[([w331,w17,w6,w5,w18,w42],[0,2,3,7,5,14,1,13,38,37,11,50,15,49,6,26,24,107,108,100,129,101,114,99]),([w325,w217,w4,w6,w5,w18,w42],[0,3,7,5,12,16,6,11,17,27,1,2,28,4,18,20,102,108,110,133,134,114]),([w217,w6,w5,w18,w42,w313],[0,1,38,3,49,7,19,6,11,13,24,16,2,28,5,20,108,117,125,114,111]),([w301,w4,w12,w6,w5,w18,w42],[0,3,6,1,37,4,7,27,63,20,24,29,10,40,2,50,5,100,105,108,122,110,119,142]),([w4,w6,w5,w18,w34,w42,w339],[0,2,3,4,7,13,10,15,11,27,6,5,61,24,12,56,108,127,101,102,100,104,114,119,140,137,160,161]),([w4,w6,w5,w18,w42,w520],[1,2,3,6,27,10,17,51,30,16,11,7,24,20,4,102,101,107,108]),([w4,w5,w18,w34,w42,w339],[0,2,3,4,24,12,56,7,61,10,25,17,11,27,43,42,6,5,108,137,163,104,161]),([w6,w5,w18,w42,w313,w339],[0,2,6,13,3,7,37,12,49,64,11,20,38,1,72,15,73,101,108,105,114,125])]
noncomputable def s20_G7x45 : List StP :=[([w362,w4,w6,w5,w45,w18],[0,1,3,7,8,22,6,5,4,19,20,14,10,2,23,51,110,105,101,140,98]),([w80,w149,w4,w6,w5,w42],[0,1,2,10,17,3,57,5,6,27,9,11,25,20,48,4,13,101,119,112,107,140]),([w4,w6,w5,w18,w42,w316],[0,1,3,6,21,27,17,7,4,10,20,24,29,2,5,68,101,102,122,108,107])]
noncomputable def s20_G7x46 : List StP :=[([w80,w6,w5,w18,w42,w313],[0,1,2,37,38,6,3,7,64,11,24,20,29,49,57,5,13,108,105,101,143,112]),([w4,w6,w5,w45,w42,w440],[0,1,2,3,10,17,13,9,7,47,76,6,20,4,5,108,101,105]),([w4,w6,w5,w18,w269,w42],[0,1,2,3,5,7,8,34,29,11,12,9,4,6,76,108,119,100,162,101,98]),([w4,w6,w5,w18,w42,w354],[0,1,2,3,13,10,17,7,5,9,11,51,4,6,47,101,104,110,100]),([w4,w6,w5,w18,w42,w477],[0,1,2,3,13,10,17,5,9,11,15,24,51,4,6,7,47,101,104,110,124,100,103]),([w4,w6,w5,w18,w42,w521],[0,1,2,3,6,27,10,17,15,7,29,41,11,20,4,101,102,104,105]),([w4,w6,w5,w18,w42,w522],[0,1,2,3,6,27,10,17,51,30,29,34,7,24,4,119,101,100]),([w4,w6,w5,w18,w42,w440],[0,1,2,3,7,8,10,5,13,29,9,11,12,4,6,47,101,119,100])]
noncomputable def s20_G7x47 : List StP :=[([w331,w429,w6,w5,w18,w42],[0,1,2,8,3,7,13,14,11,37,34,12,23,49,6,5,101,108,105]),([w331,w6,w19,w5,w18,w42],[0,1,8,5,3,2,6,30,51,13,37,7,15,12,14,49,45,11,20,107,105,99,100,101,114]),([w458,w4,w6,w5,w18,w42],[0,1,2,7,13,8,14,10,9,11,41,12,23,3,4,6,108,101,117,97,103]),([w80,w17,w4,w6,w5,w42],[0,2,3,10,1,17,23,6,7,51,13,57,20,27,42,4,34,139,104,107,114,102,101,108]),([w80,w0,w4,w6,w5,w18,w42],[0,2,10,6,5,50,7,63,29,15,11,24,20,30,1,23,33,3,4,13,101,114,102,119,112,104]),([w80,w4,w6,w3,w5,w18,w42],[0,2,50,3,6,5,37,29,63,11,24,41,31,20,1,44,23,4,7,13,101,100,114,112,102,105,127]),([w4,w358,w6,w5,w18,w42],[0,1,3,4,5,6,7,17,27,24,2,20,70,110,107,114,102,108,115,101])]
noncomputable def s20_G7x48 : List StP :=[([w331,w192,w6,w5,w18,w42],[0,2,3,7,5,37,6,24,34,25,14,15,11,1,49,26,13,100,108,105]),([w331,w140,w6,w5,w18,w42],[0,2,3,5,1,6,7,11,15,14,50,41,37,34,12,42,49,24,13,100,107,108,130,101,114]),([w325,w80,w4,w6,w5,w18,w42],[0,2,3,10,6,12,7,5,17,11,20,51,1,18,15,13,14,108,101,105,100,104]),([w4,w60,w5,w18,w42,w339],[0,2,3,6,27,31,1,8,43,74,12,7,17,11,20,4,5,105,101,108])]
noncomputable def s20_D7 : BTree StP :=(BN (BN (BN (BN (BN (BN (BL s20_G7x0) (BL s20_G7x1)) (BN (BL s20_G7x2) (BL s20_G7x3))) (BN (BN (BL s20_G7x4) (BL s20_G7x5)) (BN (BL s20_G7x6) (BL s20_G7x7)))) (BN (BN (BL s20_G7x8) (BL s20_G7x9)) (BN (BN (BL s20_G7x10) (BL s20_G7x11)) (BL s20_G7x12)))) (BN (BN (BN (BL s20_G7x13) (BN (BL s20_G7x14) (BL s20_G7x15))) (BN (BL s20_G7x16) (BN (BL s20_G7x17) (BL s20_G7x18)))) (BN (BN (BL s20_G7x19) (BN (BL s20_G7x20) (BL s20_G7x21))) (BN (BL s20_G7x22) (BN (BL s20_G7x23) (BL s20_G7x24)))))) (BN (BN (BN (BN (BL s20_G7x25) (BL s20_G7x26)) (BN (BN (BL s20_G7x27) (BL s20_G7x28)) (BN (BL s20_G7x29) (BL s20_G7x30)))) (BN (BN (BL s20_G7x31) (BL s20_G7x32)) (BN (BN (BL s20_G7x33) (BL s20_G7x34)) (BN (BL s20_G7x35) (BL s20_G7x36))))) (BN (BN (BN (BL s20_G7x37) (BL s20_G7x38)) (BN (BL s20_G7x39) (BN (BL s20_G7x40) (BL s20_G7x41)))) (BN (BN (BL s20_G7x42) (BN (BL s20_G7x43) (BL s20_G7x44))) (BN (BN (BL s20_G7x45) (BL s20_G7x46)) (BN (BL s20_G7x47) (BL s20_G7x48)))))))
set_option maxHeartbeats 0 in theorem s20_C7x0 : K true s20_T s20_t 6 s20_D6 s20_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x1 : K true s20_T s20_t 6 s20_D6 s20_G7x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x2 : K true s20_T s20_t 6 s20_D6 s20_G7x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x3 : K true s20_T s20_t 6 s20_D6 s20_G7x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x4 : K true s20_T s20_t 6 s20_D6 s20_G7x4 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x5 : K true s20_T s20_t 6 s20_D6 s20_G7x5 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x6 : K true s20_T s20_t 6 s20_D6 s20_G7x6 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x7 : K true s20_T s20_t 6 s20_D6 s20_G7x7 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x8 : K true s20_T s20_t 6 s20_D6 s20_G7x8 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x9 : K true s20_T s20_t 6 s20_D6 s20_G7x9 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x10 : K true s20_T s20_t 6 s20_D6 s20_G7x10 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x11 : K true s20_T s20_t 6 s20_D6 s20_G7x11 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x12 : K true s20_T s20_t 6 s20_D6 s20_G7x12 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x13 : K true s20_T s20_t 6 s20_D6 s20_G7x13 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x14 : K true s20_T s20_t 6 s20_D6 s20_G7x14 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x15 : K true s20_T s20_t 6 s20_D6 s20_G7x15 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x16 : K true s20_T s20_t 6 s20_D6 s20_G7x16 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x17 : K true s20_T s20_t 6 s20_D6 s20_G7x17 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x18 : K true s20_T s20_t 6 s20_D6 s20_G7x18 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x19 : K true s20_T s20_t 6 s20_D6 s20_G7x19 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x20 : K true s20_T s20_t 6 s20_D6 s20_G7x20 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x21 : K true s20_T s20_t 6 s20_D6 s20_G7x21 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x22 : K true s20_T s20_t 6 s20_D6 s20_G7x22 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x23 : K true s20_T s20_t 6 s20_D6 s20_G7x23 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x24 : K true s20_T s20_t 6 s20_D6 s20_G7x24 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x25 : K true s20_T s20_t 6 s20_D6 s20_G7x25 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x26 : K true s20_T s20_t 6 s20_D6 s20_G7x26 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x27 : K true s20_T s20_t 6 s20_D6 s20_G7x27 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x28 : K true s20_T s20_t 6 s20_D6 s20_G7x28 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x29 : K true s20_T s20_t 6 s20_D6 s20_G7x29 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x30 : K true s20_T s20_t 6 s20_D6 s20_G7x30 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x31 : K true s20_T s20_t 6 s20_D6 s20_G7x31 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x32 : K true s20_T s20_t 6 s20_D6 s20_G7x32 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x33 : K true s20_T s20_t 6 s20_D6 s20_G7x33 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x34 : K true s20_T s20_t 6 s20_D6 s20_G7x34 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x35 : K true s20_T s20_t 6 s20_D6 s20_G7x35 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x36 : K true s20_T s20_t 6 s20_D6 s20_G7x36 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x37 : K true s20_T s20_t 6 s20_D6 s20_G7x37 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x38 : K true s20_T s20_t 6 s20_D6 s20_G7x38 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x39 : K true s20_T s20_t 6 s20_D6 s20_G7x39 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x40 : K true s20_T s20_t 6 s20_D6 s20_G7x40 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x41 : K true s20_T s20_t 6 s20_D6 s20_G7x41 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x42 : K true s20_T s20_t 6 s20_D6 s20_G7x42 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x43 : K true s20_T s20_t 6 s20_D6 s20_G7x43 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x44 : K true s20_T s20_t 6 s20_D6 s20_G7x44 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x45 : K true s20_T s20_t 6 s20_D6 s20_G7x45 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x46 : K true s20_T s20_t 6 s20_D6 s20_G7x46 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x47 : K true s20_T s20_t 6 s20_D6 s20_G7x47 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C7x48 : K true s20_T s20_t 6 s20_D6 s20_G7x48 = true := by decide +kernel
theorem s20_I7 : LevelNT true s20_T 7 s20_D7 := (LN (LN (LN (LN (LN (LN (LL s20_B s20_W s20_I6 s20_C7x0) (LL s20_B s20_W s20_I6 s20_C7x1)) (LN (LL s20_B s20_W s20_I6 s20_C7x2) (LL s20_B s20_W s20_I6 s20_C7x3))) (LN (LN (LL s20_B s20_W s20_I6 s20_C7x4) (LL s20_B s20_W s20_I6 s20_C7x5)) (LN (LL s20_B s20_W s20_I6 s20_C7x6) (LL s20_B s20_W s20_I6 s20_C7x7)))) (LN (LN (LL s20_B s20_W s20_I6 s20_C7x8) (LL s20_B s20_W s20_I6 s20_C7x9)) (LN (LN (LL s20_B s20_W s20_I6 s20_C7x10) (LL s20_B s20_W s20_I6 s20_C7x11)) (LL s20_B s20_W s20_I6 s20_C7x12)))) (LN (LN (LN (LL s20_B s20_W s20_I6 s20_C7x13) (LN (LL s20_B s20_W s20_I6 s20_C7x14) (LL s20_B s20_W s20_I6 s20_C7x15))) (LN (LL s20_B s20_W s20_I6 s20_C7x16) (LN (LL s20_B s20_W s20_I6 s20_C7x17) (LL s20_B s20_W s20_I6 s20_C7x18)))) (LN (LN (LL s20_B s20_W s20_I6 s20_C7x19) (LN (LL s20_B s20_W s20_I6 s20_C7x20) (LL s20_B s20_W s20_I6 s20_C7x21))) (LN (LL s20_B s20_W s20_I6 s20_C7x22) (LN (LL s20_B s20_W s20_I6 s20_C7x23) (LL s20_B s20_W s20_I6 s20_C7x24)))))) (LN (LN (LN (LN (LL s20_B s20_W s20_I6 s20_C7x25) (LL s20_B s20_W s20_I6 s20_C7x26)) (LN (LN (LL s20_B s20_W s20_I6 s20_C7x27) (LL s20_B s20_W s20_I6 s20_C7x28)) (LN (LL s20_B s20_W s20_I6 s20_C7x29) (LL s20_B s20_W s20_I6 s20_C7x30)))) (LN (LN (LL s20_B s20_W s20_I6 s20_C7x31) (LL s20_B s20_W s20_I6 s20_C7x32)) (LN (LN (LL s20_B s20_W s20_I6 s20_C7x33) (LL s20_B s20_W s20_I6 s20_C7x34)) (LN (LL s20_B s20_W s20_I6 s20_C7x35) (LL s20_B s20_W s20_I6 s20_C7x36))))) (LN (LN (LN (LL s20_B s20_W s20_I6 s20_C7x37) (LL s20_B s20_W s20_I6 s20_C7x38)) (LN (LL s20_B s20_W s20_I6 s20_C7x39) (LN (LL s20_B s20_W s20_I6 s20_C7x40) (LL s20_B s20_W s20_I6 s20_C7x41)))) (LN (LN (LL s20_B s20_W s20_I6 s20_C7x42) (LN (LL s20_B s20_W s20_I6 s20_C7x43) (LL s20_B s20_W s20_I6 s20_C7x44))) (LN (LN (LL s20_B s20_W s20_I6 s20_C7x45) (LL s20_B s20_W s20_I6 s20_C7x46)) (LN (LL s20_B s20_W s20_I6 s20_C7x47) (LL s20_B s20_W s20_I6 s20_C7x48)))))))
noncomputable def s20_G8x0 : List StP :=[([w429,w4,w6,w5,w18,w42],[0,1,2,3,7,8,4,13,11,10,14,9,12,6,5,23,104,101,107,108,109,97,103]),([w192,w4,w6,w5,w18,w42],[0,2,3,4,5,7,10,6,8,9,11,24,25,1,13,26,100,108,102,104,97,98,103]),([w0,w4,w6,w5,w18,w42],[0,2,4,6,10,5,13,7,24,17,9,15,11,30,1,3,33,103,102,101,97,114,98,104]),([w4,w140,w6,w5,w18,w42],[0,2,3,4,5,7,1,6,11,10,17,9,15,41,24,13,42,104,100,102,114,97,98,103]),([w4,w6,w3,w5,w18,w42],[0,2,4,5,6,27,37,3,24,17,11,31,20,41,1,7,44,103,100,101,114,97,117,98,104]),([w4,w6,w19,w5,w18,w42],[0,1,3,4,8,5,7,2,6,27,10,30,29,12,11,20,45,104,98,107,114,97,103])]
noncomputable def s20_G8x1 : List StP :=[([w362,w4,w6,w5,w18,w42],[0,1,3,6,7,8,5,10,9,19,20,21,12,13,2,4,22,101,98,105,106,103,104]),([w17,w4,w6,w5,w18,w42],[0,2,3,4,5,7,1,13,10,17,11,27,6,26,24,104,107,114,115,97,98,103]),([w149,w4,w6,w5,w18,w42],[0,1,2,4,5,25,3,27,11,10,17,9,6,7,36,103,104,101,110,97,98])]
noncomputable def s20_G8x2 : List StP :=[([w325,w4,w6,w5,w18,w42],[0,2,3,6,10,7,5,12,9,16,17,13,11,1,4,18,100,101,102,97,98,103,104]),([w4,w6,w5,w45,w18,w42],[0,1,2,3,4,6,7,8,10,14,11,20,12,5,13,47,104,105,107,114,97,98,103]),([w4,w6,w5,w18,w36,w42],[0,1,2,4,8,5,10,27,7,9,41,14,11,12,3,6,48,103,108,119,101,97,107,98]),([w4,w6,w5,w18,w34,w42],[0,2,3,4,5,10,7,13,24,25,14,11,27,1,42,6,108,104,120,121,103,119,97]),([w4,w6,w5,w18,w42,w313],[0,1,2,6,27,10,17,4,19,11,24,20,16,3,5,49,103,97,101,114,117,98,104]),([w6,w5,w18,w42,w313],[0,1,2,6,13,37,38,3,49,7,19,11,24,20,16,5,125,103,97])]
noncomputable def s20_G8x3 : List StP :=[([w2,w4,w6,w5,w18,w42],[0,1,4,6,5,25,7,34,31,27,17,14,10,2,3,35,103,98,101,114,97,104]),([w176,w4,w6,w5,w18,w42],[0,1,2,6,3,4,13,37,7,38,9,24,19,11,31,16,5,39,103,105,108,114,101,97,98,104]),([w4,w12,w6,w5,w18,w42],[0,3,4,5,6,7,1,37,27,24,20,12,10,2,25,40,100,98,97,103,104]),([w4,w60,w6,w5,w18,w42],[0,2,3,6,27,31,1,5,8,16,7,11,20,37,4,12,43,100,105,108,97,98,103,104,102])]
noncomputable def s20_G8x4 : List StP :=[([w331,w6,w5,w18,w42],[0,1,2,6,8,5,3,7,9,10,14,12,11,13,15,4,97,99]),([w217,w4,w6,w5,w18,w42],[0,1,3,4,5,7,17,6,11,27,24,2,20,28,108,98,110,111,103,104]),([w80,w4,w6,w5,w18,w42],[0,1,2,3,10,17,6,5,7,29,11,24,20,23,4,13,105,104,108,112,98,103,97]),([w26,w4,w6,w5,w18,w42],[0,3,4,6,5,9,1,2,30,24,31,14,7,11,12,13,25,10,32,102,98,113,103,104]),([w147,w4,w6,w5,w18,w42],[0,2,3,6,10,9,1,4,8,15,7,11,13,5,18,12,105,108,116,98,103,104,97]),([w4,w6,w208,w5,w18,w42],[0,1,3,6,17,9,2,5,7,19,24,11,13,4,21,46,108,98,118,103,104,97]),([w4,w6,w5,w18,w42,w339],[0,2,3,6,27,7,4,12,15,10,17,11,20,1,43,5,101,122,123,103,104,98]),([w4,w6,w5,w18,w42,w440],[0,1,2,3,7,8,10,5,13,29,9,11,12,4,6,47,101,119,104,124,108,98,103])]
noncomputable def s20_D8 : BTree StP :=(BN (BN (BN (BN (BL s20_G8x0) (BL s20_G8x1)) (BL ([] : List StP))) (BN (BL s20_G8x2) (BL s20_G8x3))) (BL s20_G8x4))
set_option maxHeartbeats 0 in theorem s20_C8x0 : K true s20_T s20_t 7 s20_D7 s20_G8x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C8x1 : K true s20_T s20_t 7 s20_D7 s20_G8x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C8x2 : K true s20_T s20_t 7 s20_D7 s20_G8x2 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C8x3 : K true s20_T s20_t 7 s20_D7 s20_G8x3 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s20_C8x4 : K true s20_T s20_t 7 s20_D7 s20_G8x4 = true := by decide +kernel
theorem s20_I8 : LevelNT true s20_T 8 s20_D8 := (LN (LN (LN (LN (LL s20_B s20_W s20_I7 s20_C8x0) (LL s20_B s20_W s20_I7 s20_C8x1)) levelEmpty) (LN (LL s20_B s20_W s20_I7 s20_C8x2) (LL s20_B s20_W s20_I7 s20_C8x3))) (LL s20_B s20_W s20_I7 s20_C8x4))
noncomputable def s20_G9x0 : List StP :=[([w4,w6,w5,w18,w42],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,97,98])]
noncomputable def s20_D9 : BTree StP :=(BL s20_G9x0)
set_option maxHeartbeats 0 in theorem s20_C9x0 : K true s20_T s20_t 8 s20_D8 s20_G9x0 = true := by decide +kernel
theorem s20_I9 : LevelNT true s20_T 9 s20_D9 := (LL s20_B s20_W s20_I8 s20_C9x0)
theorem s20_L : LowN true s20_R s20_T 10 := lowSearchT s20_B s20_I9 48 (rfl)
def s21_T : Nat := 0x6e7a2a006e7a2a006e7a2a006e7a2a
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,4,12),(4,2,18)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,7,[0,2,4,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[0,1,3,4]),(0x44444444444444444444444444444444,4,[2,4,3]),(0x50505050505050505050505050505050,4,[1,3,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,4,[0,2,4]),(0xf000f000f000f000f000f000f000f0,4,[4,0,1]),(0xcccc0000cccc0000cccc0000cccc,4,[3,0,2]),(0xf0f00000f0f00000f0f00000f0f00000,4,[0,1,3]),(0xff000000ff000000ff000000ff0000,4,[0,1,2]),(0xff000000ff000000ff000000ff00,4,[0,2,1])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s21_B s17_B s17_L rfl,mkSlice (w:=4) s21_B s17_B s17_L rfl,mkSlice (w:=2) s21_B s4_B s4_L rfl,mkSlice (w:=4) s21_B s4_B s4_L rfl,mkSlice (w:=10) s21_B s9_B s9_L rfl,mkSlice (w:=4) s21_B s4_B s4_L rfl,mkSlice (w:=2) s21_B s4_B s4_L rfl,mkSlice (w:=20) s21_B s9_B s9_L rfl,mkSlice (w:=16) s21_B s2_B s2_L rfl,mkSlice (w:=8) s21_B s2_B s2_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RN (RL (3,[])) (RL (6,[])))) (RN (RN (RL (8,[])) (RL (0,[(3,0,3)]))) (RN (RL (9,[])) (RL (7,[]))))) (RN (RN (RN (RL (1,[])) (RL (1,[(3,2,3)]))) (RN (RL (5,[])) (RL (1,[(1,0,2)])))) (RN (RN (RL (2,[])) (RL (1,[(3,0,3)]))) (RN (RL (0,[(3,2,3)])) (RL (0,[(1,0,2)]))))))
def s21_t : Tabs := (16,35,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (22,30))) (RL (12,29))) (RN (RL (14,15)) (RL (11,27)))) (RN (RN (RL (22,6)) (RL (9,8))) (RN (RL (19,23)) (RL (21,23))))) (RN (RN (RN (RN (RL (5,7)) (RL (5,4))) (RL (18,26))) (RN (RL (13,15)) (RL (11,15)))) (RN (RN (RL (19,27)) (RL (14,30))) (RN (RL (22,23)) (RL (12,20)))))) (RN (RN (RN (RN (RN (RL (3,7)) (RL (3,2))) (RL (21,29))) (RN (RL (18,16)) (RL (13,29)))) (RN (RN (RL (12,4)) (RL (9,0))) (RN (RL (12,28)) (RL (1,16))))) (RN (RN (RN (RL (9,25)) (RL (1,25))) (RN (RL (17,16)) (RL (1,8)))) (RN (RN (RL (12,8)) (RL (14,6))) (RN (RL (18,2)) (RL (17,25))))))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D5 : BTree StP := BL []
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := levelEmpty
noncomputable def s21_G6x0 : List StP :=[([w55,w6,w5,w18,w42],[1,2,3,6,14,8,16,9,19,10,12,11,13,39,38]),([w79,w4,w5,w18,w42],[1,2,3,4,5,6,8,9,10,32,11,24,12,13,38,41,48]),([w451,w4,w6,w18,w42],[1,2,3,4,5,6,7,8,9,10,11,12,13,38,41,48]),([w274,w4,w5,w18,w42],[1,2,3,4,5,6,7,8,10,15,21,11,13,38,41,46,44]),([w4,w6,w5,w523,w42],[1,2,3,6,7,14,10,15,16,8,13,38,39])]
noncomputable def s21_G6x1 : List StP :=[([w524,w4,w6,w5,w18,w42],[2,3,4,32,8,23,33,10,1,11,13,34,35,21,31,38,44,50]),([w517,w4,w6,w18,w42],[1,2,3,4,6,7,10,8,16,9,26,11,12,13,42,48,47,50]),([w4,w346,w5,w18,w42],[1,2,3,4,6,7,10,15,8,14,21,25,11,13,38,50,51,48]),([w4,w6,w518,w18,w42],[1,2,3,4,32,8,23,9,10,19,16,11,12,13,18,42,44,49,41]),([w4,w6,w5,w18,w57,w42],[2,3,4,5,6,7,8,10,11,13,1,38,41,48]),([w6,w5,w18,w57,w42],[1,2,3,4,5,6,7,8,9,10,11,12,13,38,41,48])]
noncomputable def s21_G6x2 : List StP :=[([w4,w6,w5,w18,w116],[1,2,3,4,5,6,8,9,19,10,11,42,39]),([w4,w6,w5,w18,w525],[30,9,20,24,2,8,3,4,5,11,10,38,39]),([w4,w6,w5,w526,w42],[28,15,20,5,2,3,10,6,7,8,13,38,39])]
noncomputable def s21_D6 : BTree StP :=(BN (BN (BL s21_G6x0) (BL s21_G6x1)) (BL s21_G6x2))
set_option maxHeartbeats 0 in theorem s21_C6x0 : K true s21_T s21_t 5 s21_D5 s21_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s21_C6x1 : K true s21_T s21_t 5 s21_D5 s21_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s21_C6x2 : K true s21_T s21_t 5 s21_D5 s21_G6x2 = true := by decide +kernel
theorem s21_I6 : LevelNT true s21_T 6 s21_D6 := (LN (LN (LL s21_B s21_W s21_I5 s21_C6x0) (LL s21_B s21_W s21_I5 s21_C6x1)) (LL s21_B s21_W s21_I5 s21_C6x2))
noncomputable def s21_G7x0 : List StP :=[([w429,w4,w6,w5,w18,w42],[1,2,3,8,9,16,7,11,10,18,12,13,5,19,4,6,20,38,41,42,43]),([w35,w4,w6,w5,w18,w42],[0,2,3,4,8,5,10,6,9,19,21,11,13,1,7,22,42,39,40]),([w149,w4,w6,w5,w18,w42],[0,2,3,4,8,23,7,1,10,15,18,16,11,13,22,21,6,38,39,41,46,42]),([w176,w4,w6,w5,w18,w42],[0,2,3,6,10,19,1,4,9,8,13,11,7,25,26,14,17,12,42,39,47,38,48]),([w27,w4,w6,w5,w18,w42],[2,3,4,5,8,1,6,11,10,19,15,27,13,21,7,28,38,39,40]),([w4,w6,w5,w45,w18,w42],[0,1,2,3,6,16,8,9,10,11,12,13,24,5,4,19,31,38,48,41,39,42,36,37]),([w4,w6,w5,w18,w36,w42],[0,2,3,4,5,10,8,7,21,18,9,11,13,1,28,6,42,39,49,38,44]),([w4,w6,w5,w18,w42,w313],[0,2,3,6,7,8,4,12,10,15,26,25,11,13,1,30,14,38,39,50,51,42])]
noncomputable def s21_G7x1 : List StP :=[([w331,w4,w6,w5,w18,w42],[0,2,3,6,10,7,8,5,12,14,15,13,11,16,1,4,17,38,39,40]),([w80,w4,w6,w5,w18,w42],[1,2,3,10,15,6,4,8,13,23,21,11,24,20,16,19,38,44,45]),([w92,w4,w6,w5,w18,w42],[2,3,6,7,10,1,14,8,16,9,13,29,11,4,12,30,39,42,40]),([w4,w6,w5,w18,w42,w440],[0,1,2,3,8,9,10,4,19,23,18,11,12,13,6,31,16,38,44,50,39])]
noncomputable def s21_D7 : BTree StP :=(BN (BL s21_G7x0) (BL s21_G7x1))
set_option maxHeartbeats 0 in theorem s21_C7x0 : K true s21_T s21_t 6 s21_D6 s21_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s21_C7x1 : K true s21_T s21_t 6 s21_D6 s21_G7x1 = true := by decide +kernel
theorem s21_I7 : LevelNT true s21_T 7 s21_D7 := (LN (LL s21_B s21_W s21_I6 s21_C7x0) (LL s21_B s21_W s21_I6 s21_C7x1))
noncomputable def s21_G8x0 : List StP :=[([w4,w6,w5,w18,w42],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,36,37])]
noncomputable def s21_D8 : BTree StP :=(BL s21_G8x0)
set_option maxHeartbeats 0 in theorem s21_C8x0 : K true s21_T s21_t 7 s21_D7 s21_G8x0 = true := by decide +kernel
theorem s21_I8 : LevelNT true s21_T 8 s21_D8 := (LL s21_B s21_W s21_I7 s21_C8x0)
theorem s21_L : LowN true s21_R s21_T 9 := lowSearchT s21_B s21_I8 48 (rfl)
def s22_T : Nat := 0x9bdff8889bdff8889bdff8889bdff888
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,0,16)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[1,0,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,1,2,4]),(0x44444444444444444444444444444444,4,[2,4,3]),(0x22222222222222222222222222222222,4,[3,4,2]),(0x50505050505050505050505050505050,4,[3,4,1]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[0,3,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[1,2,4]),(0x33003300330033003300330033003300,4,[2,4,0]),(0xf0f00000f0f00000f0f00000f0f00000,4,[3,0,1]),(0xff000000ff000000ff000000ff000000,4,[2,1,0])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s22_B s7_B s7_L rfl,mkSlice (w:=8) s22_B s7_B s7_L rfl,mkSlice (w:=2) s22_B s4_B s4_L rfl,mkSlice (w:=1) s22_B s4_B s4_L rfl,mkSlice (w:=4) s22_B s2_B s2_L rfl,mkSlice (w:=6) s22_B s1_B s1_L rfl,mkSlice (w:=9) s22_B s1_B s1_L rfl,mkSlice (w:=8) s22_B s2_B s2_L rfl,mkSliceN (w:=20) s22_B s4_B s4_L rfl,mkSliceN (w:=24) s22_B s4_B s4_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(3,1,3)]))) (RN (RL (9,[])) (RL (0,[(3,1,3)])))) (RN (RN (RL (2,[])) (RL (6,[]))) (RN (RL (4,[])) (RL (1,[(0,0,3)]))))) (RN (RN (RN (RL (1,[])) (RL (5,[]))) (RN (RL (3,[])) (RL (7,[])))) (RN (RN (RL (8,[])) (RL (0,[(2,0,1)]))) (RN (RL (1,[(2,0,1)])) (RL (0,[(0,0,3)]))))))
def s22_t : Tabs := (16,35,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RN (RN (RL (3,1)) (RL (7,21))) (RL (20,21))) (RN (RL (17,21)) (RL (7,5)))) (RN (RN (RL (12,4)) (RL (24,26))) (RN (RL (13,9)) (RL (7,6))))) (RN (RN (RN (RN (RL (3,2)) (RL (24,8))) (RL (14,6))) (RN (RL (13,5)) (RL (31,29)))) (RN (RN (RL (13,29)) (RL (31,30))) (RN (RL (27,26)) (RL (22,21)))))) (RN (RN (RN (RN (RN (RL (28,30)) (RL (20,4))) (RL (12,29))) (RN (RL (18,26)) (RL (11,9)))) (RN (RN (RL (12,8)) (RL (12,30))) (RN (RL (14,30)) (RL (11,10))))) (RN (RN (RN (RL (28,29)) (RL (23,21))) (RN (RL (14,10)) (RL (17,1)))) (RN (RN (RL (18,2)) (RL (3,0))) (RN (RL (16,0)) (RL (11,26))))))),RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D5 : BTree StP := BL []
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := levelEmpty
noncomputable def s22_G6x0 : List StP :=[([w332,w4,w5,w18,w42],[24,4,1,2,5,6,9,22,28,11,10,38,39]),([w527,w6,w5,w18,w42],[24,2,3,4,5,10,6,18,8,12,9,38,39]),([w63,w4,w6,w18,w42],[1,2,3,4,5,6,7,8,9,10,11,12,38,42,49]),([w4,w6,w5,w18,w528],[33,32,5,6,7,8,17,10,21,9,11,12,39,38])]
noncomputable def s22_G6x1 : List StP :=[([w151,w4,w6,w18,w42],[1,3,4,5,6,7,8,10,9,21,25,11,12,41,49,51,45]),([w177,w4,w6,w5,w42],[1,2,3,5,6,14,28,9,10,17,30,11,12,38,42,50,46]),([w106,w4,w6,w5,w42],[1,2,3,4,5,6,7,8,9,10,11,12,38,42,49]),([w218,w4,w6,w5,w18],[1,2,3,4,5,6,7,8,9,10,11,12,38,42,49]),([w517,w4,w6,w18,w42],[1,3,5,6,7,8,9,21,10,15,25,29,11,12,41,46,48,42]),([w4,w233,w6,w5,w42],[1,3,5,6,14,28,9,10,17,20,30,26,11,12,38,45,44,49]),([w4,w346,w5,w18,w42],[1,2,5,6,7,17,16,9,15,10,11,41,39])]
noncomputable def s22_G6x2 : List StP :=[([w218,w4,w6,w5,w18,w42],[1,2,3,4,5,6,9,10,11,12,7,38,42,49]),([w529,w6,w5,w18,w42],[3,4,5,6,14,20,16,10,21,9,12,38,39]),([w4,w6,w228,w5,w18,w42],[1,3,5,6,9,27,23,10,16,11,12,34,35,7,31,38,45,46])]
noncomputable def s22_D6 : BTree StP :=(BN (BN (BL s22_G6x0) (BL s22_G6x1)) (BL s22_G6x2))
set_option maxHeartbeats 0 in theorem s22_C6x0 : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s22_C6x1 : K true s22_T s22_t 5 s22_D5 s22_G6x1 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s22_C6x2 : K true s22_T s22_t 5 s22_D5 s22_G6x2 = true := by decide +kernel
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LN (LN (LL s22_B s22_W s22_I5 s22_C6x0) (LL s22_B s22_W s22_I5 s22_C6x1)) (LL s22_B s22_W s22_I5 s22_C6x2))
noncomputable def s22_G7x0 : List StP :=[([w325,w4,w6,w5,w18,w42],[3,4,5,6,10,7,2,12,16,9,19,20,11,21,1,14,22,39,41,40]),([w13,w4,w6,w5,w18,w42],[5,6,7,8,9,21,3,11,10,23,12,2,1,17,24,38,42,41,43]),([w0,w4,w6,w5,w18,w42],[5,6,7,8,10,17,1,12,9,27,11,4,24,3,21,38,46,47]),([w176,w4,w6,w5,w18,w42],[0,1,2,5,6,10,3,7,9,28,11,12,29,30,18,14,17,41,39,46,48,38]),([w14,w4,w6,w5,w18,w42],[0,5,6,7,8,17,21,9,10,11,12,4,2,1,3,31,38,49,42,39,41,36,37]),([w4,w60,w6,w5,w18,w42],[0,3,5,6,10,4,1,7,16,9,15,25,26,11,12,14,20,33,41,39,49,51,38]),([w4,w6,w3,w5,w18,w42],[0,5,6,7,16,9,10,1,3,27,23,11,12,14,17,31,21,38,45,46,39]),([w4,w6,w5,w18,w42,w313],[0,1,5,6,9,2,10,17,7,15,28,11,12,3,32,14,41,39,40])]
noncomputable def s22_G7x1 : List StP :=[([w331,w4,w6,w5,w18,w42],[1,2,5,6,9,8,4,11,10,13,14,15,12,16,17,3,7,18,38,39,40]),([w147,w4,w6,w5,w18,w42],[0,3,4,5,6,9,1,14,10,8,12,11,25,26,22,7,20,38,39,44,41,45]),([w92,w4,w6,w5,w18,w42],[0,1,5,6,9,2,3,14,16,10,20,30,29,11,12,7,17,32,38,39,50,41,42]),([w4,w6,w5,w18,w42,w339],[0,3,5,6,10,4,9,20,14,21,8,11,12,1,33,7,38,39,40])]
noncomputable def s22_D7 : BTree StP :=(BN (BL s22_G7x0) (BL s22_G7x1))
set_option maxHeartbeats 0 in theorem s22_C7x0 : K true s22_T s22_t 6 s22_D6 s22_G7x0 = true := by decide +kernel
set_option maxHeartbeats 0 in theorem s22_C7x1 : K true s22_T s22_t 6 s22_D6 s22_G7x1 = true := by decide +kernel
theorem s22_I7 : LevelNT true s22_T 7 s22_D7 := (LN (LL s22_B s22_W s22_I6 s22_C7x0) (LL s22_B s22_W s22_I6 s22_C7x1))
noncomputable def s22_G8x0 : List StP :=[([w4,w6,w5,w18,w42],[0,1,2,3,4,5,6,7,8,9,10,11,12,36,37])]
noncomputable def s22_D8 : BTree StP :=(BL s22_G8x0)
set_option maxHeartbeats 0 in theorem s22_C8x0 : K true s22_T s22_t 7 s22_D7 s22_G8x0 = true := by decide +kernel
theorem s22_I8 : LevelNT true s22_T 8 s22_D8 := (LL s22_B s22_W s22_I7 s22_C8x0)
theorem s22_L : LowN true s22_R s22_T 9 := lowSearchT s22_B s22_I8 48 (rfl)
def s23_T : Nat := 0x6aacc0006aacc0006aacc0006aacc00
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,25,29),(3,2,10),(4,1,17)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,6,[0,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,6,[1,0,2,4]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1,4,3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s23_B s13_B s13_L rfl,mkSlice (w:=8) s23_B s18_B s18_L rfl,mkSlice (w:=16) s23_B s18_B s18_L rfl,mkSlice (w:=5) s23_B s4_B s4_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (3,[]))) (RN (RL (2,[])) (RL (0,[]))))
def s23_t : Tabs := (4,13,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RL (10,2)) (RL (23,22))) (RN (RL (17,16)) (RL (25,27)))) (RN (RN (RL (10,8)) (RL (14,30))) (RL (21,5)))) (RN (RN (RN (RL (21,29)) (RL (26,30))) (RL (25,29))) (RN (RN (RL (11,27)) (RL (25,24))) (RL (15,13))))),RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D6 : BTree StP := BL []
theorem s23_I6 : LevelNT true s23_T 6 s23_D6 := levelEmpty
noncomputable def s23_G7x0 : List StP :=[([w4,w6,w5,w18,w42],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17])]
noncomputable def s23_D7 : BTree StP :=(BL s23_G7x0)
set_option maxHeartbeats 0 in theorem s23_C7x0 : K true s23_T s23_t 6 s23_D6 s23_G7x0 = true := by decide +kernel
theorem s23_I7 : LevelNT true s23_T 7 s23_D7 := (LL s23_B s23_W s23_I6 s23_C7x0)
theorem s23_L : LowN true s23_R s23_T 8 := lowSearchT s23_B s23_I7 48 (rfl)
def stop_T : Nat := 0x50a98badd301030050a98badd301030
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,0,4),(3,5,13),(4,8,24),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1,3,2,5,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,10,[1,0,2,4,5]),(0xffff0000ffff0000ffff0000ffff0000,10,[1,3,0,2,5]),(0xffffffff00000000ffffffff00000000,10,[1,0,3,2,4]),(0x33333333333333333333333333333333,9,[2,4,5,0,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,9,[4,5,3,0,1]),(0xcccccccccccccccccccccccccccccccc,8,[0,3,2,4,5]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,7,[4,5,3,1])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) stop_B s16_B s16_L rfl,mkSlice (w:=8) stop_B s16_B s16_L rfl,mkSlice (w:=16) stop_B s20_B s20_L rfl,mkSlice (w:=32) stop_B s20_B s20_L rfl,mkSlice (w:=0) stop_B s21_B s21_L rfl,mkSliceN (w:=4) stop_B s22_B s22_L rfl,mkSlice (w:=2) stop_B s23_B s23_L rfl,mkSliceN (w:=5) stop_B s7_B s7_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (2,[(3,0,3)]))) (RL (4,[]))) (RN (RN (RL (2,[])) (RL (1,[(3,0,2)]))) (RL (6,[])))) (RN (RN (RN (RL (1,[])) (RL (3,[(3,0,3)]))) (RL (5,[]))) (RN (RN (RL (3,[])) (RL (0,[(3,0,2)]))) (RL (7,[])))))
def stop_t : Tabs := (12,18,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RL (4,0)) (RL (58,62))) (RL (24,8))) (RN (RL (12,13)) (RL (12,8)))) (RN (RN (RL (5,13)) (RL (27,25))) (RN (RL (20,52)) (RL (36,52))))) (RN (RN (RN (RN (RL (4,6)) (RL (31,25))) (RL (39,55))) (RN (RL (51,50)) (RL (36,38)))) (RN (RN (RL (58,50)) (RL (51,55))) (RN (RL (43,11)) (RL (43,41)))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D9 : BTree StP := BL []
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := levelEmpty
noncomputable def stop_G10x0 : List StP :=[([w26,w4,w6,w5,w18,w42,w530],[3,4,5,6,7,8,9,10,11,12,15,16,17,1,2,18,25,26,27,28,29,23,30])]
noncomputable def stop_D10 : BTree StP :=(BL stop_G10x0)
set_option maxHeartbeats 0 in theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := by decide +kernel
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
noncomputable def stop_G11x0 : List StP :=[([w4,w6,w5,w18,w42,w530],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,19,20,21,22,23,24])]
noncomputable def stop_D11 : BTree StP :=(BL stop_G11x0)
set_option maxHeartbeats 0 in theorem stop_C11x0 : K true stop_T stop_t 10 stop_D10 stop_G11x0 = true := by decide +kernel
theorem stop_I11 : LevelNT true stop_T 11 stop_D11 := (LL stop_B stop_W stop_I10 stop_C11x0)
theorem stop_L : LowN true stop_R stop_T 12 := lowSearchT stop_B stop_I11 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (18083473425410551759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 333581206242276261061969560296460644303
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : neg graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨4, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨4, by omega⟩ ⟨6, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨6, by omega⟩ ⟨30, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨4, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨6, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨30, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [12, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [15, 18]⟩], 19⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 14 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127905__k14

theorem PEqualNP.Outside.V_meta_127905__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18083473425410551759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18083473425410551759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127905__k14.Main.upper, PEqualNP.Outside.V_meta_127905__k14.LB.lower⟩
