import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129293__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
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
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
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
abbrev Row := Fin 64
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
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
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
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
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
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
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
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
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
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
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
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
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
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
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
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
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
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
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
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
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
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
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
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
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
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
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
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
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
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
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
    have := congrArg (bit ⟨63, by omega⟩) h_eq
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
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit
theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega
inductive LiveN (T : Sig) : Nat → Nat → Finset Sig → Prop
  | stop (hp : proper T) : LiveN T 0 0 {T}
  | bi {b t : Nat} {U : Finset Sig} {a b0 : Sig} {d : Nat}
      (hd : d < 2) (ha : proper a) (hb : proper b0) (hab : a ≠ b0)
      (hfresh : bin d a b0 ∉ insert a (insert b0 U))
      (tail : LiveN T b t (insert (bin d a b0) U)) :
      LiveN T (b + 1) t (insert a (insert b0 U))
  | un {b t : Nat} {U : Finset Sig} {a : Sig}
      (ha : proper a) (hfresh : neg a ∉ insert a U)
      (tail : LiveN T b t (insert (neg a) U)) :
      LiveN T b (t + 1) (insert a U)
private lemma kept_ins_er (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
private lemma perm_toFinset_eq {α : Type} [DecidableEq α] {l1 l2 : List α} (h : l1.Perm l2) :
    l1.toFinset = l2.toFinset :=
  Finset.ext fun x => by simp [List.mem_toFinset, h.mem_iff]
theorem liveN_proper {T b t S} (h : LiveN T b t S) : ∀ a ∈ S, proper a := by
  induction h with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | bi _ ha hb _ _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a hm => ih a (Finset.mem_insert_of_mem hm)⟩
  | un ha _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, fun a hm => ih a (Finset.mem_insert_of_mem hm)⟩
theorem liveN_size {T b t S} (h : LiveN T b t S) : S.card ≤ b + 1 := by
  induction h with
  | stop _ => simp
  | @bi b t U a b0 d _ _ _ _ hf _ ih =>
    have hu : bin d a b0 ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b0 U)
    have h2 := Finset.card_insert_le (a := b0) (s := U)
    omega
  | @un b t U a _ hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    omega
theorem liveN_row_diff {T b t S} (h : LiveN T b t S) {r s : Row} (diff : bit r T ≠ bit s T) :
    ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h with
  | stop _ => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @bi _ _ U a b0 d _ _ _ _ _ _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b0, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq; exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
  | @un _ _ U a _ _ _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · refine ⟨a, Finset.mem_insert_self .., ?_⟩
      intro aeq; exact hd (by rw [bit_neg, bit_neg, aeq])
    · exact ⟨v, Finset.mem_insert_of_mem hu, hd⟩
theorem liveN_mono_diff {T b S} (h : LiveN T b 0 S) {r s : Row}
    (pos : bit r T = true) (negR : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  generalize ht : (0 : Nat) = t at h
  induction h with
  | stop _ => exact ⟨_, Finset.mem_singleton_self _, pos, negR⟩
  | @bi _ _ U a b0 d hd _ _ _ _ _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih ht
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      have hd2 : d = 0 ∨ d = 1 := by omega
      rcases hd2 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b0, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b0, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
  | un _ _ _ _ => exact absurd ht (Nat.zero_ne_add_one _)
theorem liveN_drop2_impossible {T b t S} (h : LiveN T b t S) (ht1 : t ≤ 1)
    {p0 p1 p2 p3 : Row}
    (h0 : bit p0 T = true) (h1 : bit p1 T = false) (h2 : bit p2 T = true) (h3 : bit p3 T = false)
    (hmono : ∀ v ∈ S, (bit p0 v = true → bit p1 v = true) ∧
                      (bit p1 v = true → bit p2 v = true) ∧
                      (bit p2 v = true → bit p3 v = true)) : False := by
  induction h with
  | stop _ =>
    have hm := (hmono T (Finset.mem_singleton_self _)).1 h0
    rw [h1] at hm; exact Bool.noConfusion hm
  | @bi _ _ U a b0 d hd _ _ _ _ _ ih =>
    apply ih ht1
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hu
    · have ha := hmono a (Finset.mem_insert_self ..)
      have hb := hmono b0 (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
      have hd2 : d = 0 ∨ d = 1 := by omega
      rcases hd2 with rfl | rfl <;>
        refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;>
        simp only [bit_bin, Nat.reduceEqDiff, ite_true, ite_false, Bool.and_eq_true, Bool.or_eq_true] at hp ⊢
      · exact ⟨ha.1 hp.1, hb.1 hp.2⟩
      · exact ⟨ha.2.1 hp.1, hb.2.1 hp.2⟩
      · exact ⟨ha.2.2 hp.1, hb.2.2 hp.2⟩
      · exact hp.imp ha.1 hb.1
      · exact hp.imp ha.2.1 hb.2.1
      · exact hp.imp ha.2.2 hb.2.2
    · exact hmono v (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))
  | @un b t0 U a _ _ tail _ =>
    have ht0 : t0 = 0 := by omega
    subst ht0
    have ha := hmono a (Finset.mem_insert_self ..)
    cases ha1 : bit p1 a with
    | false =>
      obtain ⟨v, hv, hp, hn⟩ := liveN_mono_diff tail h0 h1
      rcases Finset.mem_insert.mp hv with rfl | hu
      · rw [bit_neg, ha1] at hn; exact Bool.noConfusion hn
      · have hm := (hmono v (Finset.mem_insert_of_mem hu)).1 hp
        rw [hn] at hm; exact Bool.noConfusion hm
    | true =>
      have ha2 : bit p2 a = true := ha.2.1 ha1
      obtain ⟨v, hv, hp, hn⟩ := liveN_mono_diff tail h2 h3
      rcases Finset.mem_insert.mp hv with rfl | hu
      · rw [bit_neg, ha2] at hp; exact Bool.noConfusion hp
      · have hm := (hmono v (Finset.mem_insert_of_mem hu)).2.2 hp
        rw [hn] at hm; exact Bool.noConfusion hm
theorem liveN_contraction {R} (f : R → Row) {T : Sig} (nc : ¬Constant (restrictRows f (observe T)))
    {b t : Nat} {S : Finset Sig} (h : LiveN T b t S) (v : List Sig) (hv : v.Nodup) (eqv : v.toFinset = S)
    {roots : List (Wire R)} {p bank} (hp : Reach true roots p bank)
    (hs : supply true bank ((v.map observe).map (restrictRows f))) :
    ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧
      q + mass ((v.map observe).map (restrictRows f)) ≤ p + b := by
  classical
  induction h generalizing v p bank with
  | stop _ =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv
      rw [eqv]; ext x; simp
    have hm : T ∈ v := eq.mem_iff.mp (List.mem_cons_self ..)
    have hmem : restrictRows f (observe T) ∈ (v.map observe).map (restrictRows f) :=
      List.mem_map_of_mem (List.mem_map_of_mem hm)
    have heq_mass : mass ((v.map observe).map (restrictRows f)) = cost (restrictRows f (observe T)) := by
      have pe := (((eq.map observe).map (restrictRows f)).map cost).sum_eq
      unfold mass; rw [← pe]; simp
    refine ⟨p, bank, hp, hs _ hmem, ?_⟩
    rw [heq_mass]; simp only [cost, nc, ite_false]; omega
  | @bi b t U a b0 d hd ha hb hab fresh tail ih =>
    let rest := ((U.erase a).erase b0).toList
    let ka := decide (a ∈ U)
    let kb := decide (b0 ∈ U)
    let mid := kept kb b0 rest
    let tl := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b0 := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b0 ∉ rest := fun h => Finset.notMem_erase b0 (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b0 rest hr br
    have am : a ∉ mid := by
      cases hkb : kb
      · dsimp only [mid, kept]; rw [hkb]; exact ar
      · dsimp only [mid, kept]; rw [hkb]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht_fin : tl.toFinset = U := by
      change (kept ka a (kept kb b0 rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_ins_er a b0 U
    have hf : bin d a b0 ∉ tl := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht_fin ▸ List.mem_toFinset.mpr hz)))
    have perm : (a :: b0 :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq
        (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim Or.inl (fun h => h.elim (fun h => Or.inr (Or.inl h)) (fun hj =>
               if ha' : j = a then Or.inl ha' else if hb' : j = b0 then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    have hsub_ab : supply true bank (((a :: b0 :: rest).map observe).map (restrictRows f)) :=
      fun w hw => hs w (((perm.map observe).map (restrictRows f)).mem_iff.mp hw)
    have ha_av : Available true bank (restrictRows f (observe a)) := hsub_ab _ (by simp)
    have hb_av : Available true bank (restrictRows f (observe b0)) := hsub_ab _ (by simp)
    obtain ⟨r, bank', hr', hz, inc, hle⟩ := extend_comb roots d (Or.inl hd) hp ha_av hb_av
    have hcomb_eq : comb d (restrictRows f (observe a)) (restrictRows f (observe b0)) =
        restrictRows f (observe (bin d a b0)) := by
      rw [obs_bin, restrict_comb]
    rw [hcomb_eq] at hz hle
    have hsub_tl : supply true bank' ((((bin d a b0 :: tl).map observe).map (restrictRows f))) := by
      intro w hw
      simp only [List.map_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hz
      · apply inc
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        apply hsub_ab
        apply List.mem_map_of_mem; apply List.mem_map_of_mem
        rcases mem_kept hy with rfl | hy
        · exact List.mem_cons_self ..
        · rcases mem_kept hy with rfl | hy
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)
    obtain ⟨q, next, hq, hgoal, hqle⟩ := ih (bin d a b0 :: tl) (List.nodup_cons.mpr ⟨hf, nd⟩)
      (by rw [List.toFinset_cons, ht_fin]) hr' hsub_tl
    have hmass_eq : mass ((v.map observe).map (restrictRows f)) =
        cost (restrictRows f (observe a)) + cost (restrictRows f (observe b0)) +
        mass ((rest.map observe).map (restrictRows f)) := by
      have pe := (((perm.map observe).map (restrictRows f)).map cost).sum_eq
      unfold mass; rw [← pe]; simp [Nat.add_assoc]
    have hmass_tl : mass ((rest.map observe).map (restrictRows f)) ≤
        mass ((tl.map observe).map (restrictRows f)) := by
      change mass ((rest.map observe).map (restrictRows f)) ≤
        mass (((kept ka a (kept kb b0 rest)).map observe).map (restrictRows f))
      rw [map_kept, restrict_kept, map_kept, restrict_kept]
      exact (mass_kept _ _ kb).trans (mass_kept _ _ ka)
    rw [List.map_cons, List.map_cons, mass_cons] at hqle
    refine ⟨q, next, hq, hgoal, ?_⟩
    rw [hmass_eq]; omega
  | @un b t U a ha fresh tail ih =>
    let rest := (U.erase a).toList
    let ka := decide (a ∈ U)
    let tl := kept ka a rest
    have er : rest.toFinset = U.erase a := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have nd := kept_nd ka a rest hr ar
    have ht_fin : tl.toFinset = U := by
      change (kept ka a rest).toFinset = U
      rw [kept_fin, er]
      ext j; by_cases hia : a ∈ U
      · simp only [ka, decide_eq_true hia, ite_true, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun h => h.elim (fun e => e ▸ hia) And.right,
               fun hj => if e : j = a then Or.inl e else Or.inr ⟨e, hj⟩⟩
      · simp only [ka, decide_eq_false hia, Bool.false_eq_true, ite_false, Finset.mem_erase]
        exact ⟨And.right, fun hj => ⟨fun e => hia (e ▸ hj), hj⟩⟩
    have hf : neg a ∉ tl := fun hz =>
      fresh (Finset.mem_insert_of_mem (ht_fin ▸ List.mem_toFinset.mpr hz))
    have perm : (a :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨ar, hr⟩) hv
      rw [List.toFinset_cons, er, eqv]
      ext j; simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim Or.inl (fun h => Or.inr h.2),
             fun h => h.elim Or.inl (fun hj => if e : j = a then Or.inl e else Or.inr ⟨e, hj⟩)⟩
    have hsub_a : supply true bank (((a :: rest).map observe).map (restrictRows f)) :=
      fun w hw => hs w (((perm.map observe).map (restrictRows f)).mem_iff.mp hw)
    have ha_av : Available true bank (restrictRows f (observe a)) := hsub_a _ (by simp)
    have hneg_eq : restrictRows f (observe (neg a)) = inv (restrictRows f (observe a)) := by
      funext r; exact bit_neg _ _
    have hneg_av : Available true bank (restrictRows f (observe (neg a))) := by
      rw [hneg_eq]; exact avail_inv rfl ha_av
    have hsub_tl : supply true bank ((((neg a :: tl).map observe).map (restrictRows f))) := by
      intro w hw
      simp only [List.map_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hneg_av
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        apply hsub_a
        apply List.mem_map_of_mem; apply List.mem_map_of_mem
        rcases mem_kept hy with rfl | hy
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hy
    obtain ⟨q, next, hq, hgoal, hqle⟩ := ih (neg a :: tl) (List.nodup_cons.mpr ⟨hf, nd⟩)
      (by rw [List.toFinset_cons, ht_fin]) hp hsub_tl
    have hmass_eq : mass ((v.map observe).map (restrictRows f)) =
        cost (restrictRows f (observe a)) + mass ((rest.map observe).map (restrictRows f)) := by
      have pe := (((perm.map observe).map (restrictRows f)).map cost).sum_eq
      unfold mass; rw [← pe]; simp
    have hcost_neg : cost (restrictRows f (observe (neg a))) = cost (restrictRows f (observe a)) := by
      rw [hneg_eq]; exact cost_inv _
    have hmass_tl : mass ((rest.map observe).map (restrictRows f)) ≤
        mass ((tl.map observe).map (restrictRows f)) := by
      change mass ((rest.map observe).map (restrictRows f)) ≤
        mass (((kept ka a rest).map observe).map (restrictRows f))
      rw [map_kept, restrict_kept]
      exact mass_kept _ _ ka
    rw [List.map_cons, List.map_cons, mass_cons, hcost_neg] at hqle
    refine ⟨q, next, hq, hgoal, ?_⟩
    rw [hmass_eq]; omega
def ImpossibleN (T : Sig) (b t : Nat) (S : Finset Sig) : Prop :=
  ∀ b' t', b' ≤ b → t' ≤ t → ¬LiveN T b' t' S
theorem cutN_sound {R : List Nat} {Tp Traw : Nat} {c : CutV} {b t : Nat} {xs : List Nat}
    (hTp : nrm true (W Traw) = W Tp) (hc : CutP true R Tp c)
    (nd : (xs.map W).Nodup)
    (h : Nat.blt (Nat.add b c.2.2.1) (Nat.add c.2.1 (sumc c.1 xs)) && xs.all (av true c.1 c.2.2.2) = true) :
    ImpossibleN (W Traw) b t (xs.map W).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at h
  obtain ⟨hlt, hav⟩ := h
  have hobs : restrictRows f (observe (W Traw)) = restrictRows f (observe (W Tp)) ∨
              restrictRows f (observe (W Traw)) = inv (restrictRows f (observe (W Tp))) := by
    unfold nrm at hTp
    split at hTp
    · right
      have : W Traw = neg (W Tp) := by rw [← hTp, neg_neg']
      rw [this]; funext r; exact bit_neg _ _
    · left; rw [hTp]
  have ncRaw : ¬Constant (restrictRows f (observe (W Traw))) := by
    rcases hobs with he | he
    · rw [he]; exact nc
    · rw [he]; intro hcon; exact nc (by rw [← inv_inv' (restrictRows f (observe (W Tp)))]; exact inv_constant hcon)
  intro b' t' hb' _ run
  have supp : supply true bank (((xs.map W).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact av_ok dom hP (List.all_eq_true.mp hav y hy)
  obtain ⟨q, next, hq, hhit, hqle⟩ := liveN_contraction f ncRaw run (xs.map W) nd rfl hr supp
  have hhit' : Available true next (restrictRows f (observe (W Tp))) := by
    rcases hobs with he | he
    · rw [← he]; exact hhit
    · rw [he] at hhit; have := avail_inv rfl hhit; rwa [inv_inv'] at this
  have hlo := lo q next hq hhit'
  have hsm : sumc c.1 xs ≤ mass (((xs.map W).map observe).map (restrictRows f)) := by
    simpa only [RF, List.map_map, Function.comp_def] using sumc_ok dom xs
  omega
theorem sepGenN_sound {Traw : Nat} {b t : Nat} {xs : List Nat} {p : Nat × Nat}
    (hp : sepOK Traw p = true)
    (h : xs.all (same true p) = true) :
    ImpossibleN (W Traw) b t (xs.map W).toFinset := by
  simp only [sepOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hp
  obtain ⟨⟨⟨h1, h2⟩, ht1⟩, ht2⟩ := hp
  intro b' t' _ _ run
  have hdiff : bit ⟨p.1, h1⟩ (W Traw) ≠ bit ⟨p.2, h2⟩ (W Traw) := by
    rw [bit_W, bit_W, ht1, ht2]; decide
  obtain ⟨v, hv, hvd⟩ := liveN_row_diff run hdiff
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have hs := List.all_eq_true.mp h x hx
  simp only [same, Bool.cond_true, beq_iff_eq] at hs
  exact hvd ((bit_W ⟨p.1, h1⟩ x).trans (hs.trans (bit_W ⟨p.2, h2⟩ x).symm))
theorem sepMonoN_sound {Traw : Nat} {b : Nat} {xs : List Nat} {p : Nat × Nat}
    (hp : sepOK Traw p = true)
    (h : xs.all (same false p) = true) :
    ImpossibleN (W Traw) b 0 (xs.map W).toFinset := by
  simp only [sepOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hp
  obtain ⟨⟨⟨h1, h2⟩, ht1⟩, ht2⟩ := hp
  intro b' t' _ ht0 run
  have htz : t' = 0 := by omega
  subst htz
  obtain ⟨v, hv, hvp, hvn⟩ := liveN_mono_diff run ((bit_W ⟨p.1, h1⟩ Traw).trans ht1) ((bit_W ⟨p.2, h2⟩ Traw).trans ht2)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have hs := List.all_eq_true.mp h x hx
  simp only [same, Bool.cond_false, Bool.or_eq_true, Bool.not_eq_true'] at hs
  rw [bit_W] at hvp hvn
  rcases hs with hs | hs
  · rw [hvp] at hs; exact Bool.noConfusion hs
  · rw [hvn] at hs; exact Bool.noConfusion hs
def drop2OK (T : Nat) (q : Nat × Nat × Nat × Nat) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 && Nat.blt q.2.2.2 64 &&
  T.testBit q.1 && !(T.testBit q.2.1) && T.testBit q.2.2.1 && !(T.testBit q.2.2.2)
def drop2Wire (q : Nat × Nat × Nat × Nat) (v : Nat) : Bool :=
  (!(v.testBit q.1) || v.testBit q.2.1) &&
  (!(v.testBit q.2.1) || v.testBit q.2.2.1) &&
  (!(v.testBit q.2.2.1) || v.testBit q.2.2.2)
theorem drop2N_sound {Traw : Nat} {b t : Nat} (ht1 : t ≤ 1) {xs : List Nat} {q : Nat × Nat × Nat × Nat}
    (hq : drop2OK Traw q = true)
    (h : xs.all (drop2Wire q) = true) :
    ImpossibleN (W Traw) b t (xs.map W).toFinset := by
  simp only [drop2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, ht0⟩, ht1'⟩, ht2⟩, ht3⟩ := hq
  intro b' t' _ htle run
  apply liveN_drop2_impossible run (by omega)
    ((bit_W ⟨q.1, h0⟩ Traw).trans ht0) ((bit_W ⟨q.2.1, h1⟩ Traw).trans ht1')
    ((bit_W ⟨q.2.2.1, h2⟩ Traw).trans ht2) ((bit_W ⟨q.2.2.2, h3⟩ Traw).trans ht3)
  intro v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have hw := List.all_eq_true.mp h x hx
  simp only [drop2Wire, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hw
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · rw [bit_W] at hp ⊢; exact hw.1.1.resolve_left (by rw [hp]; decide)
  · rw [bit_W] at hp ⊢; exact hw.1.2.resolve_left (by rw [hp]; decide)
  · rw [bit_W] at hp ⊢; exact hw.2.resolve_left (by rw [hp]; decide)
private lemma pull_gateN {T : Sig} {w : List Sig} {z : Sig} {b t cb ct : Nat} {S : Finset Sig}
    (h : LiveN T b t S)
    (hz : represented w z ∨
      (cb = 1 ∧ ct = 0 ∧ ∃ d a b0, d < 2 ∧ a ∈ w ∧ b0 ∈ w ∧ proper a ∧ proper b0 ∧ a ≠ b0 ∧ z = bin d a b0) ∨
      (cb = 0 ∧ ct = 1 ∧ ∃ a, a ∈ w ∧ proper a ∧ z = neg a))
    (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ b' t' S', b' ≤ b + cb ∧ t' ≤ t + ct ∧ LiveN T b' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨b, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      rcases List.mem_append.mp (sub a ha) with ha' | ha'
      · exact ha'
      · rw [List.mem_singleton.mp ha']; exact hw
    · have hp := liveN_proper h z hm
      rcases hz with hr | ⟨rfl, rfl, d, a, b0, hd, ha, hb, pa, pb, hab, rfl⟩ | ⟨rfl, rfl, a, ha, pa, rfl⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · let U := S.erase (bin d a b0)
        have ht : LiveN T b t (insert (bin d a b0) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hmv⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hmv)).resolve_right (fun e => hne (List.mem_singleton.mp e))
        have hf : bin d a b0 ∉ insert a (insert b0 U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨b + 1, t, insert a (insert b0 U), Nat.le_refl _, Nat.le_refl _,
          LiveN.bi hd pa pb hab hf ht,
          fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact ha
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hb
            · exact hu v hv⟩
      · let U := S.erase (neg a)
        have ht : LiveN T b t (insert (neg a) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hmv⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hmv)).resolve_right (fun e => hne (List.mem_singleton.mp e))
        have hf : neg a ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨b, t + 1, insert a U, by omega, by omega,
          LiveN.un pa hf ht,
          fun v hv => by
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact ha
            · exact hu v hv⟩
  · refine ⟨b, t, S, by omega, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun e => hn (List.mem_singleton.mp e))
private lemma get_rep_raw (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun hp => hp.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)
private lemma gate_repN (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨
    (isNot g = false ∧ ∃ d a b0, d < 2 ∧ a ∈ w ∧ b0 ∈ w ∧ proper a ∧ proper b0 ∧ a ≠ b0 ∧ gv w g = bin d a b0) ∨
    (isNot g = true ∧ ∃ a, a ∈ w ∧ proper a ∧ gv w g = neg a) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : represented w ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      ∃ e a b0, e < 2 ∧ a ∈ w ∧ b0 ∈ w ∧ proper a ∧ proper b0 ∧ a ≠ b0 ∧
        (l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one) = bin e a b0 := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext; intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil =>
      left; cases d
      · exact Or.inr (fun hp => hp.2 rfl)
      · exact Or.inr (fun hp => hp.1 rfl)
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep_raw w i)
      | cons j l =>
        cases l with
        | cons _ _ => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          have e : prime d (w.getD i zero) (w.getD j zero) = bin (if d then 1 else 0) (w.getD i zero) (w.getD j zero) := by
            cases d <;> rfl
          rw [e]
          have hbr := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by cases d <;> decide))
            (get_rep_raw w i) (get_rep_raw w j) (fun hh => Bool.noConfusion hh)
          rcases hbr with hr | ⟨e', a, b0, he', ha, hb, pa, pb, hab, eq⟩
          · exact Or.inl hr
          · exact Or.inr ⟨e', a, b0, he'.resolve_right (fun hh => Bool.noConfusion hh.1), ha, hb, pa, pb, hab, eq⟩
  rcases ho with rfl | rfl | rfl
  · rcases prim false with hr | hw
    · exact Or.inl hr
    · exact Or.inr (Or.inl ⟨rfl, hw⟩)
  · rcases prim true with hr | hw
    · exact Or.inl hr
    · exact Or.inr (Or.inl ⟨rfl, hw⟩)
  · cases l with
    | nil => exact Or.inl (Or.inr (fun hp => hp.2 (by simp [gv, neg_laws])))
    | cons i l =>
      rcases operand_cases (get_rep_raw w i) with h0 | h1 | ⟨ham, hap⟩
      · exact Or.inl (Or.inr (fun hp => hp.2 (by unfold gv; simp only [List.map_cons, List.headD_cons]; rw [h0]; exact neg_laws.1)))
      · exact Or.inl (Or.inr (fun hp => hp.1 (by unfold gv; simp only [List.map_cons, List.headD_cons]; rw [h1]; exact neg_laws.2)))
      · exact Or.inr (Or.inr ⟨rfl, w.getD i zero, ham, hap, rfl⟩)
theorem extractN {target : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ b t S, b ≤ gs.countP (fun g => !isNot g) ∧ t ≤ gs.countP isNot ∧ LiveN target b t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, Nat.zero_le _, Nat.zero_le _, LiveN.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨b, t, S, hb, ht, run, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_repN w g (legal g (List.mem_cons_self ..))
    have rep' : represented w (gv w g) ∨
        ((if isNot g then 0 else 1) = 1 ∧ (if isNot g then 1 else 0) = 0 ∧
          ∃ d a b0, d < 2 ∧ a ∈ w ∧ b0 ∈ w ∧ proper a ∧ proper b0 ∧ a ≠ b0 ∧ gv w g = bin d a b0) ∨
        ((if isNot g then 0 else 1) = 0 ∧ (if isNot g then 1 else 0) = 1 ∧
          ∃ a, a ∈ w ∧ proper a ∧ gv w g = neg a) := by
      rcases rep with hr | ⟨hn, hw⟩ | ⟨hn, hw⟩
      · exact Or.inl hr
      · exact Or.inr (Or.inl ⟨by simp [hn], by simp [hn], hw⟩)
      · exact Or.inr (Or.inr ⟨by simp [hn], by simp [hn], hw⟩)
    obtain ⟨b', t', S', hb', ht', run', hS'⟩ := pull_gateN run rep' hs
    refine ⟨b', t', S', ?_, ?_, run', hS'⟩
    · rw [List.countP_cons]; cases hn : isNot g <;> simp [hn] at hb' ⊢ <;> omega
    · rw [List.countP_cons]; cases hn : isNot g <;> simp [hn] at ht' ⊢ <;> omega
def SignedKWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) (pol : Sig → Bool) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = !(pol v) ∧ bit n v = pol v) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
theorem liveN_signedKW {T : Sig} {b t : Nat} {S : Finset Sig}
    (h : LiveN T b t S) (tight : S.card = b + 1) :
    ∃ owns pol, SignedKWOwn S T owns pol := by
  classical
  induction h with
  | stop _ =>
    refine ⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, fun _ => false, ?_, ?_, ?_, ?_⟩
    · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
    · intro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
    · intro v w p n ⟨hv, _, _⟩ ⟨hw, _, _⟩; exact hv.trans hw.symm
    · intro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
  | @bi b0 t0 U a c d hd ha hc hac hfresh tail ih =>
    have li := liveN_size tail
    have hzU : bin d a c ∉ U := fun hm => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hzU] at li
    have haU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert c U)] at tight
      have le2 := Finset.card_insert_le c U; omega
    have hcU : c ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have le1 := Finset.card_insert_le a U; omega
    have hca : a ∉ insert c U := by
      intro h; rcases Finset.mem_insert.mp h with rfl | h; exact hac rfl; exact haU h
    rw [Finset.card_insert_of_notMem hca, Finset.card_insert_of_notMem hcU] at tight
    have eqS : (insert (bin d a c) U).card = b0 + 1 := by
      rw [Finset.card_insert_of_notMem hzU]; omega
    obtain ⟨owns', pol', htot, hval, huniq, hrect⟩ := ih eqS
    let z := bin d a c
    let pz := pol' z
    let pol : Sig → Bool := fun v => if v = a ∨ v = c then pz else pol' v
    have hd2 : d = 0 ∨ d = 1 := by omega
    let pickA : Row → Row → Bool := fun p n =>
      if d = 0 then (if pz then !(bit p a) else !(bit n a))
      else (if pz then bit n a else bit p a)
    let owns : Sig → Row → Row → Prop := fun v p n =>
      if v = a then owns' z p n ∧ pickA p n = true
      else if v = c then owns' z p n ∧ pickA p n = false
      else v ∈ U ∧ owns' v p n
    have hz_bits : ∀ p n, owns' z p n →
        (pickA p n = true → bit p a = !pz ∧ bit n a = pz) ∧
        (pickA p n = false → bit p c = !pz ∧ bit n c = pz) := by
      intro p n ho
      obtain ⟨_, hpz, hnz⟩ := hval z p n ho
      rcases hd2 with rfl | rfl
      · change bit p (bin 0 a c) = !pz at hpz
        change bit n (bin 0 a c) = pz at hnz
        simp only [bit_bin, ite_true] at hpz hnz
        cases hpz_b : pz with
        | false =>
          simp only [hpz_b, Bool.not_false, Bool.and_eq_true, Bool.and_eq_false_iff] at hpz hnz
          simp only [pickA, ite_true, hpz_b, Bool.false_eq_true, ite_false, Bool.not_false, Bool.not_eq_true', Bool.not_eq_false']
          refine ⟨fun hna => ⟨hpz.1, hna⟩, fun hna => ⟨hpz.2, hnz.resolve_left (by simp [hna])⟩⟩
        | true =>
          simp only [hpz_b, Bool.not_true, Bool.and_eq_false_iff, Bool.and_eq_true] at hpz hnz
          simp only [pickA, ite_true, hpz_b, Bool.not_true, Bool.not_eq_true', Bool.not_eq_false']
          refine ⟨fun hpa => ⟨hpa, hnz.1⟩, fun hpa => ⟨hpz.resolve_left (by simp [hpa]), hnz.2⟩⟩
      · change bit p (bin 1 a c) = !pz at hpz
        change bit n (bin 1 a c) = pz at hnz
        simp only [bit_bin, Nat.one_ne_zero, ite_false, ite_true] at hpz hnz
        cases hpz_b : pz with
        | false =>
          simp only [hpz_b, Bool.not_false, Bool.or_eq_true, Bool.or_eq_false_iff] at hpz hnz
          simp only [pickA, Nat.one_ne_zero, ite_false, hpz_b, Bool.false_eq_true, Bool.not_false]
          refine ⟨fun hpa => ⟨hpa, hnz.1⟩, fun hpa => ⟨hpz.resolve_left (by rw [hpa]; exact Bool.false_ne_true), hnz.2⟩⟩
        | true =>
          simp only [hpz_b, Bool.not_true, Bool.or_eq_false_iff, Bool.or_eq_true] at hpz hnz
          simp only [pickA, Nat.one_ne_zero, ite_false, hpz_b, ite_true, Bool.not_true]
          refine ⟨fun hna => ⟨hpz.1, hna⟩, fun hna => ⟨hpz.2, hnz.resolve_left (by rw [hna]; exact Bool.false_ne_true)⟩⟩
    refine ⟨owns, pol, ?_, ?_, ?_, ?_⟩
    · intro p n hp hn
      obtain ⟨v, hv⟩ := htot p n hp hn
      have hvS := (hval v p n hv).1
      rcases Finset.mem_insert.mp hvS with rfl | hvU
      · cases hpa : pickA p n
        · exact ⟨c, by simp only [owns, hac.symm, ite_false, ite_true]; exact ⟨hv, hpa⟩⟩
        · exact ⟨a, by simp only [owns, ite_true]; exact ⟨hv, hpa⟩⟩
      · have hva : v ≠ a := fun e => haU (e ▸ hvU)
        have hvc : v ≠ c := fun e => hcU (e ▸ hvU)
        exact ⟨v, by simp only [owns, hva, hvc, ite_false]; exact ⟨hvU, hv⟩⟩
    · intro v p n ho
      by_cases hva : v = a
      · subst v; simp only [owns, ite_true] at ho
        obtain ⟨hb1, hb2⟩ := (hz_bits p n ho.1).1 ho.2
        exact ⟨Finset.mem_insert_self _ _, by simp only [pol, true_or, ite_true]; exact hb1, by simp only [pol, true_or, ite_true]; exact hb2⟩
      · by_cases hvc : v = c
        · subst v; simp only [owns, hva, ite_false, ite_true] at ho
          obtain ⟨hb1, hb2⟩ := (hz_bits p n ho.1).2 ho.2
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp only [pol, or_true, ite_true]; exact hb1, by simp only [pol, or_true, ite_true]; exact hb2⟩
        · simp only [owns, hva, hvc, ite_false] at ho
          obtain ⟨_, hb1, hb2⟩ := hval v p n ho.2
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ho.1), by simp only [pol, hva, hvc, or_self, ite_false]; exact hb1, by simp only [pol, hva, hvc, or_self, ite_false]; exact hb2⟩
    · intro v w p n hv hw
      by_cases hva : v = a
      · subst v; simp only [owns, ite_true] at hv
        by_cases hwa : w = a
        · exact hwa.symm
        · by_cases hwc : w = c
          · subst w; simp only [owns, hwa, ite_false, ite_true] at hw; rw [hv.2] at hw; exact Bool.noConfusion hw.2
          · simp only [owns, hwa, hwc, ite_false] at hw
            have hzw := huniq z w p n hv.1 hw.2; exact False.elim (hzU (by change z ∈ U; rw [hzw]; exact hw.1))
      · by_cases hvc : v = c
        · subst v; simp only [owns, hva, ite_false, ite_true] at hv
          by_cases hwa : w = a
          · subst w; simp only [owns, ite_true] at hw; rw [hv.2] at hw; exact Bool.noConfusion hw.2
          · by_cases hwc : w = c
            · exact hwc.symm
            · simp only [owns, hwa, hwc, ite_false] at hw
              have hzw := huniq z w p n hv.1 hw.2; exact False.elim (hzU (by change z ∈ U; rw [hzw]; exact hw.1))
        · simp only [owns, hva, hvc, ite_false] at hv
          by_cases hwa : w = a
          · subst w; simp only [owns, ite_true] at hw
            have hvz := huniq v z p n hv.2 hw.1; exact False.elim (hzU (by change z ∈ U; rw [← hvz]; exact hv.1))
          · by_cases hwc : w = c
            · subst w; simp only [owns, hwa, ite_false, ite_true] at hw
              have hvz := huniq v z p n hv.2 hw.1; exact False.elim (hzU (by change z ∈ U; rw [← hvz]; exact hv.1))
            · simp only [owns, hwa, hwc, ite_false] at hw
              exact huniq v w p n hv.2 hw.2
    · intro v p n p' n' h1 h2
      by_cases hva : v = a
      · subst v; simp only [owns, ite_true] at h1 h2 ⊢
        refine ⟨hrect z p n p' n' h1.1 h2.1, ?_⟩
        rcases hd2 with rfl | rfl
        · cases hpz_b : pz <;> [simpa [pickA, hpz_b] using h2.2; simpa [pickA, hpz_b] using h1.2]
        · cases hpz_b : pz <;> [simpa [pickA, hpz_b] using h1.2; simpa [pickA, hpz_b] using h2.2]
      · by_cases hvc : v = c
        · subst v; simp only [owns, hva, ite_false, ite_true] at h1 h2 ⊢
          refine ⟨hrect z p n p' n' h1.1 h2.1, ?_⟩
          rcases hd2 with rfl | rfl
          · cases hpz_b : pz <;> [simpa [pickA, hpz_b] using h2.2; simpa [pickA, hpz_b] using h1.2]
          · cases hpz_b : pz <;> [simpa [pickA, hpz_b] using h1.2; simpa [pickA, hpz_b] using h2.2]
        · simp only [owns, hva, hvc, ite_false] at h1 h2 ⊢
          exact ⟨h1.1, hrect v p n p' n' h1.2 h2.2⟩
  | @un b0 t0 U a ha hfresh tail ih =>
    have li := liveN_size tail
    have hnaU : neg a ∉ U := fun hm => hfresh (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hnaU] at li
    have haU : a ∉ U := by
      intro h; rw [Finset.insert_eq_of_mem h] at tight; omega
    rw [Finset.card_insert_of_notMem haU] at tight
    have eqS : (insert (neg a) U).card = b0 + 1 := by
      rw [Finset.card_insert_of_notMem hnaU]; omega
    obtain ⟨owns', pol', htot, hval, huniq, hrect⟩ := ih eqS
    let pol : Sig → Bool := fun v => if v = a then !(pol' (neg a)) else pol' v
    let owns : Sig → Row → Row → Prop := fun v p n =>
      if v = a then owns' (neg a) p n else v ∈ U ∧ owns' v p n
    refine ⟨owns, pol, ?_, ?_, ?_, ?_⟩
    · intro p n hp hn
      obtain ⟨v, hv⟩ := htot p n hp hn
      rcases Finset.mem_insert.mp (hval v p n hv).1 with rfl | hvU
      · exact ⟨a, by simp only [owns, ite_true]; exact hv⟩
      · have hva : v ≠ a := fun e => haU (e ▸ hvU)
        exact ⟨v, by simp only [owns, hva, ite_false]; exact ⟨hvU, hv⟩⟩
    · intro v p n ho
      by_cases hva : v = a
      · subst v; simp only [owns, ite_true] at ho
        obtain ⟨_, hp1, hn1⟩ := hval (neg a) p n ho
        rw [bit_neg] at hp1 hn1
        simp only [pol, ite_true, Bool.not_not]
        refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
        · cases h : bit p a <;> cases hp2 : pol' (neg a) <;> simp_all
        · cases h : bit n a <;> cases hp2 : pol' (neg a) <;> simp_all
      · simp only [owns, hva, ite_false] at ho
        obtain ⟨_, hp1, hn1⟩ := hval v p n ho.2
        exact ⟨Finset.mem_insert_of_mem ho.1, by simp only [pol, hva, ite_false]; exact hp1, by simp only [pol, hva, ite_false]; exact hn1⟩
    · intro v w p n hv hw
      by_cases hva : v = a
      · subst v; simp only [owns, ite_true] at hv
        by_cases hwa : w = a
        · exact hwa.symm
        · simp only [owns, hwa, ite_false] at hw
          have := huniq (neg a) w p n hv hw.2; exact False.elim (hnaU (this ▸ hw.1))
      · simp only [owns, hva, ite_false] at hv
        by_cases hwa : w = a
        · subst w; simp only [owns, ite_true] at hw
          have := huniq v (neg a) p n hv.2 hw; exact False.elim (hnaU (this ▸ hv.1))
        · simp only [owns, hwa, ite_false] at hw
          exact huniq v w p n hv.2 hw.2
    · intro v p n p' n' h1 h2
      by_cases hva : v = a
      · subst v; simp only [owns, ite_true] at h1 h2 ⊢; exact hrect (neg a) p n p' n' h1 h2
      · simp only [owns, hva, ite_false] at h1 h2 ⊢; exact ⟨h1.1, hrect v p n p' n' h1.2 h2.2⟩
def skwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 && Nat.blt q.2.2.2.1 64 &&
  Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  T.testBit q.1 && !(T.testBit q.2.1) && T.testBit q.2.2.1 && !(T.testBit q.2.2.2.1) &&
  T.testBit q.2.2.2.2.1 && !(T.testBit q.2.2.2.2.2)
def onlyE (l : List Nat) (p n a : Nat) : Bool :=
  l.all (fun x => Nat.beq x a || (Nat.testBit x p == Nat.testBit x n))
def findWE (l : List Nat) (p n : Nat) : Nat :=
  (l.find? (fun x => Nat.testBit x p != Nat.testBit x n)).getD 0
def skwList (l : List Nat) (q : KwD) : Bool :=
  bif Nat.beq q.2.2.2.2.1 q.1 && Nat.beq q.2.2.2.2.2 q.2.1 then
    let a := findWE l q.1 q.2.1
    onlyE l q.1 q.2.1 a && onlyE l q.2.2.1 q.2.2.2.1 a && (Nat.testBit a q.1 != Nat.testBit a q.2.2.1)
  else
    let a := findWE l q.1 q.2.2.2.1
    let b := findWE l q.1 q.2.2.2.2.2
    onlyE l q.1 q.2.2.2.1 a && onlyE l q.2.2.1 q.2.1 a &&
    onlyE l q.1 q.2.2.2.2.2 b && onlyE l q.2.2.2.2.1 q.2.1 b && !(Nat.beq a b)
private lemma findWE_lt {l : List Nat} (hlt : ∀ x ∈ l, x < 2 ^ 64) (p n : Nat) :
    findWE l p n < 2 ^ 64 := by
  unfold findWE
  cases hf : l.find? (fun x => Nat.testBit x p != Nat.testBit x n) with
  | none => decide
  | some x => exact hlt x (List.mem_of_find?_eq_some hf)
private lemma onlyE_own {l : List Nat} {T p n a : Nat} {owns pol}
    (H : SignedKWOwn (l.map W).toFinset (W T) owns pol)
    (hp : p < 64) (hn : n < 64) (tp : T.testBit p = true) (tn : T.testBit n = false)
    (ho : onlyE l p n a = true) :
    owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  obtain ⟨v, hv⟩ := H.1 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.2.1 v ⟨p, hp⟩ ⟨n, hn⟩ hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  have hxa := List.all_eq_true.mp ho x hx
  simp only [Bool.or_eq_true] at hxa
  rcases hxa with heq | hsame
  · rw [Nat.eq_of_beq_eq_true heq] at hv; exact hv
  · rw [beq_iff_eq] at hsame
    rw [bit_W] at h1 h2
    rw [hsame, h2] at h1
    cases hp0 : pol (W x) <;> simp [hp0] at h1
theorem skwN_sound {Traw b t : Nat} {l : List Nat} {q : KwD}
    (nd : (l.map W).Nodup) (hlt : ∀ x ∈ l, x < 2 ^ 64) (hlen : l.length = b + 1)
    (hq : skwOK Traw q = true) (hl : skwList l q = true) :
    ImpossibleN (W Traw) b t (l.map W).toFinset := by
  intro b' t' hb' ht' run
  have hsz := liveN_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map, hlen] at hsz
  have hbeq : b' = b := by omega
  subst hbeq
  have hcard : (l.map W).toFinset.card = b' + 1 := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, hlen]
  obtain ⟨owns, pol, H⟩ := liveN_signedKW run hcard
  simp only [skwOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1, hn1⟩, hp2⟩, hn2⟩, hp3⟩, hn3⟩, tp1⟩, tn1⟩, tp2⟩, tn2⟩, tp3⟩, tn3⟩ := hq
  unfold skwList at hl
  cases hcase : (Nat.beq q.2.2.2.2.1 q.1 && Nat.beq q.2.2.2.2.2 q.2.1)
  · simp only [hcase, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hl
    obtain ⟨⟨⟨⟨ho1, ho2⟩, ho3⟩, ho4⟩, hne⟩ := hl
    let a := findWE l q.1 q.2.2.2.1
    let b0 := findWE l q.1 q.2.2.2.2.2
    have ha1 : owns (W a) ⟨q.1, hp1⟩ ⟨q.2.2.2.1, hn2⟩ := onlyE_own H hp1 hn2 tp1 tn2 ho1
    have ha2 : owns (W a) ⟨q.2.2.1, hp2⟩ ⟨q.2.1, hn1⟩ := onlyE_own H hp2 hn1 tp2 tn1 ho2
    have ha : owns (W a) ⟨q.1, hp1⟩ ⟨q.2.1, hn1⟩ := H.2.2.2 (W a) _ _ _ _ ha1 ha2
    have hb1 : owns (W b0) ⟨q.1, hp1⟩ ⟨q.2.2.2.2.2, hn3⟩ := onlyE_own H hp1 hn3 tp1 tn3 ho3
    have hb2 : owns (W b0) ⟨q.2.2.2.2.1, hp3⟩ ⟨q.2.1, hn1⟩ := onlyE_own H hp3 hn1 tp3 tn1 ho4
    have hb : owns (W b0) ⟨q.1, hp1⟩ ⟨q.2.1, hn1⟩ := H.2.2.2 (W b0) _ _ _ _ hb1 hb2
    have heqW : W a = W b0 := H.2.2.1 (W a) (W b0) _ _ ha hb
    have heqN : a = b0 := W_inj (findWE_lt hlt _ _) (findWE_lt hlt _ _) heqW
    change Nat.beq a b0 = false at hne
    rw [heqN, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  · simp only [hcase, Bool.cond_true, Bool.and_eq_true] at hl
    obtain ⟨⟨ho1, ho2⟩, hdiff⟩ := hl
    let a := findWE l q.1 q.2.1
    have ha1 : owns (W a) ⟨q.1, hp1⟩ ⟨q.2.1, hn1⟩ := onlyE_own H hp1 hn1 tp1 tn1 ho1
    have ha2 : owns (W a) ⟨q.2.2.1, hp2⟩ ⟨q.2.2.2.1, hn2⟩ := onlyE_own H hp2 hn2 tp2 tn2 ho2
    have hb1 := (H.2.1 (W a) _ _ ha1).2.1
    have hb2 := (H.2.1 (W a) _ _ ha2).2.1
    rw [bit_W] at hb1 hb2
    change (Nat.testBit a q.1 != Nat.testBit a q.2.2.1) = true at hdiff
    rw [hb1, hb2] at hdiff
    simp at hdiff
abbrev TabsN := Nat × Nat × Nat × RTree (Nat × Nat) × RTree CutV × RTree (Nat × Nat × Nat × Nat) × RTree KwD
def TabsN.ns (t : TabsN) : Nat := t.1
def TabsN.nc (t : TabsN) : Nat := t.2.1
def TabsN.nd (t : TabsN) : Nat := t.2.2.1
def TabsN.seps (t : TabsN) : RTree (Nat × Nat) := t.2.2.2.1
def TabsN.cuts (t : TabsN) : RTree CutV := t.2.2.2.2.1
def TabsN.drops (t : TabsN) : RTree (Nat × Nat × Nat × Nat) := t.2.2.2.2.2.1
def TabsN.skws (t : TabsN) : RTree KwD := t.2.2.2.2.2.2
abbrev TabsNP (R : List Nat) (Traw Tp : Nat) (t : TabsN) : Prop :=
  t.seps.All (fun q => sepOK Traw q = true) ∧
  t.cuts.All (CutP true R Tp) ∧
  t.drops.All (fun q => drop2OK Traw q = true) ∧
  t.skws.All (fun q => skwOK Traw q = true)
def LevelNN (Traw b t : Nat) (D : BTree StP) : Prop :=
  ∀ h, ∀ p ∈ D.get h, ImpossibleN (W Traw) b t (p.1.map W).toFinset
theorem levelEmptyN {Traw b t : Nat} : LevelNN Traw b t (BL []) := fun _ _ hp => by cases hp
theorem levelNodeN {Traw b t : Nat} {l r : BTree StP}
    (hl : LevelNN Traw b t l) (hr : LevelNN Traw b t r) : LevelNN Traw b t (BN l r) := by
  intro h p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land h 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
def cutEvalN (b : Nat) (xs : List Nat) (c : CutV) : Bool :=
  Nat.blt (Nat.add b c.2.2.1) (Nat.add c.2.1 (sumcF c.1 xs)) && xs.all (avF true c.1 c.2.2.2)
theorem cutEvalN_eq (b : Nat) (xs : List Nat) (c : CutV) :
    cutEvalN b xs c = (Nat.blt (Nat.add b c.2.2.1) (Nat.add c.2.1 (sumc c.1 xs)) && xs.all (av true c.1 c.2.2.2)) := by
  unfold cutEvalN
  rw [sumcF_eq]
  congr 1; congr 1; funext x; exact avF_eq true c.1 c.2.2.2 x
abbrev SHN := Bool × List (Nat × Nat) × List CutV × List (Nat × Nat × Nat × Nat) × List KwD
def splitHintsN (tab : TabsN) : List Nat → SHN
  | [] => (false, [], [], [], [])
  | h :: hs =>
    match splitHintsN tab hs with
    | (u0, ss, cs, ds, ks) =>
      bif Nat.beq h 0 then (true, ss, cs, ds, ks)
      else bif Nat.blt (h - 1) tab.ns then
        match tab.seps.get? (h - 1) with
        | some p => (u0, p :: ss, cs, ds, ks)
        | none => (u0, ss, cs, ds, ks)
      else bif Nat.blt (h - 1 - tab.ns) tab.nc then
        match tab.cuts.get? (h - 1 - tab.ns) with
        | some c => (u0, ss, c :: cs, ds, ks)
        | none => (u0, ss, cs, ds, ks)
      else bif Nat.blt (h - 1 - tab.ns - tab.nc) tab.nd then
        match tab.drops.get? (h - 1 - tab.ns - tab.nc) with
        | some q => (u0, ss, cs, q :: ds, ks)
        | none => (u0, ss, cs, ds, ks)
      else
        match tab.skws.get? (h - 1 - tab.ns - tab.nc - tab.nd) with
        | some q => (u0, ss, cs, ds, q :: ks)
        | none => (u0, ss, cs, ds, ks)
theorem splitHintsN_ok {R : List Nat} {Traw Tp : Nat} {tab : TabsN}
    (htab : TabsNP R Traw Tp tab) (hs : List Nat) :
    (∀ p ∈ (splitHintsN tab hs).2.1, sepOK Traw p = true) ∧
    (∀ c ∈ (splitHintsN tab hs).2.2.1, CutP true R Tp c) ∧
    (∀ q ∈ (splitHintsN tab hs).2.2.2.1, drop2OK Traw q = true) ∧
    (∀ q ∈ (splitHintsN tab hs).2.2.2.2, skwOK Traw q = true) := by
  induction hs with
  | nil => exact ⟨by simp [splitHintsN], by simp [splitHintsN], by simp [splitHintsN], by simp [splitHintsN]⟩
  | cons h hs ih =>
    obtain ⟨ihs, ihc, ihd, ihk⟩ := ih
    unfold splitHintsN
    cases h0 : Nat.beq h 0
    · simp only [Bool.cond_false]
      cases h1 : Nat.blt (h - 1) tab.ns
      · simp only [Bool.cond_false]
        cases h2 : Nat.blt (h - 1 - tab.ns) tab.nc
        · simp only [Bool.cond_false]
          cases h3 : Nat.blt (h - 1 - tab.ns - tab.nc) tab.nd
          · simp only [Bool.cond_false]
            cases hg : tab.skws.get? (h - 1 - tab.ns - tab.nc - tab.nd) with
            | none => exact ⟨ihs, ihc, ihd, ihk⟩
            | some q =>
              refine ⟨ihs, ihc, ihd, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact RTree.get_all htab.2.2.2 hg
              · exact ihk x hx
          · simp only [Bool.cond_true]
            cases hg : tab.drops.get? (h - 1 - tab.ns - tab.nc) with
            | none => exact ⟨ihs, ihc, ihd, ihk⟩
            | some q =>
              refine ⟨ihs, ihc, fun x hx => ?_, ihk⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact RTree.get_all htab.2.2.1 hg
              · exact ihd x hx
        · simp only [Bool.cond_true]
          cases hg : tab.cuts.get? (h - 1 - tab.ns) with
          | none => exact ⟨ihs, ihc, ihd, ihk⟩
          | some c =>
            refine ⟨ihs, fun x hx => ?_, ihd, ihk⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact RTree.get_all htab.2.1 hg
            · exact ihc x hx
      · simp only [Bool.cond_true]
        cases hg : tab.seps.get? (h - 1) with
        | none => exact ⟨ihs, ihc, ihd, ihk⟩
        | some p =>
          refine ⟨fun x hx => ?_, ihc, ihd, ihk⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact RTree.get_all htab.1 hg
          · exact ihs x hx
    · simp only [Bool.cond_true]; exact ⟨ihs, ihc, ihd, ihk⟩
def unKidN (rest : List Nat) (a z : Nat) (ka : Bool) : List Nat :=
  ins z (bif ka then ins a rest else rest)
theorem unKid_fin (rest : List Nat) (a z : Nat) (ka : Bool) :
    ((unKidN rest a z ka).map W).toFinset = (W z :: kept ka (W a) (rest.map W)).toFinset := by
  ext v; cases ka <;> simp [unKidN, kept, mem_ins] <;> aesop
private lemma ins_len (z : Nat) (l : List Nat) : (ins z l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · rw [Bool.cond_false, List.length_cons, ih, List.length_cons]
    · rfl
private lemma sumcF_ins (d x : Nat) (l : List Nat) : sumcF d (ins x l) = Nat.add (cnF d x) (sumcF d l) := by
  induction l with
  | nil => simp [ins, sumcF]
  | cons y ys ih =>
    unfold ins
    cases Nat.ble x y
    · simp only [Bool.cond_false, sumcF, ih, Nat.add_eq]; omega
    · simp only [Bool.cond_true, sumcF]
private lemma kidN_all {P : Nat → Bool} {rest : List Nat} {a b z : Nat} {ka kb : Bool}
    (hr : rest.all P = true) (hz : P z = true)
    (ha : (!ka || P a) = true) (hb : (!kb || P b) = true) :
    (kidN rest a b z ka kb).all P = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  unfold kidN at hx
  rcases mem_ins.mp hx with rfl | hx
  · exact hz
  · cases ka with
    | false =>
      cases kb with
      | false => exact List.all_eq_true.mp hr x hx
      | true =>
        rcases mem_ins.mp hx with rfl | hx
        · simpa using hb
        · exact List.all_eq_true.mp hr x hx
    | true =>
      rcases mem_ins.mp hx with rfl | hx
      · simpa using ha
      · cases kb with
        | false => exact List.all_eq_true.mp hr x hx
        | true =>
          rcases mem_ins.mp hx with rfl | hx
          · simpa using hb
          · exact List.all_eq_true.mp hr x hx
private lemma unKidN_all {P : Nat → Bool} {rest : List Nat} {a z : Nat} {ka : Bool}
    (hr : rest.all P = true) (hz : P z = true) (ha : (!ka || P a) = true) :
    (unKidN rest a z ka).all P = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  unfold unKidN at hx
  rcases mem_ins.mp hx with rfl | hx
  · exact hz
  · cases ka with
    | false => exact List.all_eq_true.mp hr x hx
    | true =>
      rcases mem_ins.mp hx with rfl | hx
      · simpa using ha
      · exact List.all_eq_true.mp hr x hx
private lemma sumcF_kidN (d : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    sumcF d (kidN rest a b z ka kb) =
      Nat.add (sumcF d rest) (Nat.add (cnF d z) (Nat.add (bif ka then cnF d a else 0) (bif kb then cnF d b else 0))) := by
  unfold kidN; cases ka <;> cases kb <;> simp [sumcF_ins] <;> omega
private lemma sumcF_unKidN (d : Nat) (rest : List Nat) (a z : Nat) (ka : Bool) :
    sumcF d (unKidN rest a z ka) =
      Nat.add (sumcF d rest) (Nat.add (cnF d z) (bif ka then cnF d a else 0)) := by
  unfold unKidN; cases ka <;> simp [sumcF_ins] <;> omega
private lemma nb_lt_64 {d a b : Nat} (hd : d = 0 ∨ d = 1) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    nb d a b < 2 ^ 64 := by
  rcases hd with rfl | rfl
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
  · exact Nat.or_lt_two_pow ha hb
private lemma xor_full_lt_64 {a : Nat} (ha : a < 2 ^ 64) : Nat.xor a full < 2 ^ 64 :=
  Nat.xor_lt_two_pow ha (by decide)
private lemma kidN_lt {rest : List Nat} {a b z : Nat} {ka kb : Bool}
    (hr : ∀ x ∈ rest, x < 2 ^ 64) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hz : z < 2 ^ 64) :
    ∀ x ∈ kidN rest a b z ka kb, x < 2 ^ 64 := by
  intro x hx; unfold kidN at hx
  rcases mem_ins.mp hx with rfl | hx
  · exact hz
  · cases ka <;> cases kb
    · exact hr x hx
    · rcases mem_ins.mp hx with rfl | hx; exact hb; exact hr x hx
    · rcases mem_ins.mp hx with rfl | hx; exact ha; exact hr x hx
    · rcases mem_ins.mp hx with rfl | hx; exact ha; rcases mem_ins.mp hx with rfl | hx; exact hb; exact hr x hx
private lemma unKidN_lt {rest : List Nat} {a z : Nat} {ka : Bool}
    (hr : ∀ x ∈ rest, x < 2 ^ 64) (ha : a < 2 ^ 64) (hz : z < 2 ^ 64) :
    ∀ x ∈ unKidN rest a z ka, x < 2 ^ 64 := by
  intro x hx; unfold unKidN at hx
  rcases mem_ins.mp hx with rfl | hx
  · exact hz
  · cases ka
    · exact hr x hx
    · rcases mem_ins.mp hx with rfl | hx; exact ha; exact hr x hx
abbrev DropS := (Nat × Nat × Nat × Nat) × List Nat
abbrev DropP := (Nat × Nat × Nat × Nat) × Bool × Bool
def mkDropsS (s : List Nat) (ds : List (Nat × Nat × Nat × Nat)) : List DropS :=
  ds.filterMap fun q => match bad2 (drop2Wire q) s with | some bs => some (q, bs) | none => none
def mkDropsP (a b : Nat) (dropsS : List DropS) : List DropP :=
  dropsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkDropsZ (z : Nat) (dropsP : List DropP) : List (Bool × Bool) :=
  dropsP.filterMap fun q => bif drop2Wire q.1 z then some q.2 else none
def biStepOKN (bChild t : Nat) (nextB : BTree StP) (u0 : Bool)
    (sepsS : List SepS) (cutsS : List CutS) (dropsS : List DropS) (skws : List KwD)
    (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1
  let b := p.2.1
  let rest := p.2.2
  let uS := Nat.blt 0 t
  let sepsP := mkSepsP a b sepsS
  let dropsP := mkDropsP a b dropsS
  let cutsP := mkCutsPF bChild a b cutsS
  ([0, 1] : List Nat).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ uS z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let dropsZ := mkDropsZ z dropsP
          dropsZ.any (fun q => q.1 && q.2) ||
            let remK := keeps.filter fun kk =>
              !(Nat.blt (Nat.add bChild 1) (Nat.add rest.length (Nat.add 1 (Nat.add (bl kk.1) (bl kk.2)))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)) ||
                dropsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
            remK.isEmpty ||
              let cutsZ := mkCutsZF true z cutsP
              remK.all fun kk =>
                cutsZ.any (fun c => match c with
                  | (kp, ltz, ca, cb, ava, avb, avz) =>
                    avz && (!kk.1 || ava) && (!kk.2 || avb) &&
                    Nat.blt (Nat.add kp (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
                (let kid := kidN rest a b z kk.1 kk.2
                 (Nat.beq (Nat.add bChild 1) (Nat.add rest.length (Nat.add 1 (Nat.add (bl kk.1) (bl kk.2)))) &&
                   !skws.isEmpty && skws.any (skwList kid)) ||
                 (u0 && stK (h6AuxF 0 kid) fun hk => (btreeGetF nextB hk).any (fun q => beqL kid q.1)))
abbrev CutP1 := CutV × Nat × Nat × Bool
def unStepOKN (b tChild : Nat) (nextT : BTree StP) (u0 : Bool)
    (seps : List (Nat × Nat)) (cuts : List CutV) (drops : List (Nat × Nat × Nat × Nat)) (skws : List KwD)
    (s : List Nat) (p : Nat × List Nat) : Bool :=
  let a := p.1
  let rest := p.2
  let uS := Nat.blt 0 tChild
  let sepsP := seps.filter (fun q => rest.all (same uS q))
  let dropsP := bif Nat.ble tChild 1 then drops.filter (fun q => rest.all (drop2Wire q)) else []
  let cutsP : List CutP1 := cuts.filterMap fun c =>
    bif rest.all (avF true c.1 c.2.2.2) then
      some (c, sumcF c.1 rest, cnF c.1 a, avF true c.1 c.2.2.2 a)
    else none
  stK (Nat.xor a full) fun z =>
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      ([true, false] : List Bool).all fun ka =>
        let klen := Nat.add rest.length (Nat.add 1 (bl ka))
        Nat.blt (Nat.add b 1) klen ||
        sepsP.any (fun q => same uS q z && (!ka || same uS q a)) ||
        dropsP.any (fun q => drop2Wire q z && (!ka || drop2Wire q a)) ||
        cutsP.any (fun cp =>
          avF true cp.1.1 cp.1.2.2.2 z && (!ka || cp.2.2.2) &&
          Nat.blt (Nat.add b cp.1.2.2.1)
            (Nat.add cp.1.2.1 (Nat.add cp.2.1 (Nat.add (cnF cp.1.1 z) (bif ka then cp.2.2.1 else 0))))) ||
        (let kid := unKidN rest a z ka
         (Nat.beq (Nat.add b 1) klen && !skws.isEmpty && skws.any (skwList kid)) ||
         (u0 && stK (h6AuxF 0 kid) fun hk => (btreeGetF nextT hk).any (fun q => beqL kid q.1)))
def stOKN (Traw b t : Nat) (nextB nextT : BTree StP) (tab : TabsN) (st : StP) : Bool :=
  asc st.1 && !(mem1 Traw st.1) &&
  match splitHintsN tab st.2 with
  | (u0, seps, cuts, drops, skws) =>
    (Nat.beq b 0 ||
      (pairs st.1).all (biStepOKN (b - 1) t nextB u0
        (mkSepsS (Nat.blt 0 t) st.1 seps)
        (mkCutsSF true (b - 1) st.1 cuts)
        (bif Nat.ble t 1 then mkDropsS st.1 drops else [])
        skws st.1)) &&
    (Nat.beq t 0 || (picks st.1).all (unStepOKN b (t - 1) nextT u0 seps cuts drops skws st.1))
def levelOKN (Traw b t : Nat) (nextB nextT : BTree StP) (tab : TabsN) (D : List StP) : Bool :=
  D.all (stOKN Traw b t nextB nextT tab)
theorem stStepN {R : List Nat} {Traw Tp b t : Nat} {nextB nextT : BTree StP} {tab : TabsN} {st : StP}
    (hTlt : Traw < 2 ^ 64) (hTp : nrm true (W Traw) = W Tp) (htab : TabsNP R Traw Tp tab)
    (hB : b = 0 ∨ LevelNN Traw (b - 1) t nextB)
    (hT : t = 0 ∨ LevelNN Traw b (t - 1) nextT)
    (hok : stOKN Traw b t nextB nextT tab st = true) :
    ImpossibleN (W Traw) b t (st.1.map W).toFinset := by
  classical
  have hsh := splitHintsN_ok htab st.2
  unfold stOKN at hok
  rcases hsp_eq : splitHintsN tab st.2 with ⟨u0, seps, cuts, drops, skws⟩
  rw [hsp_eq] at hok hsh
  obtain ⟨hseps_ok, hcuts_ok, hdrops_ok, hskws_ok⟩ := hsh
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hok
  obtain ⟨⟨hasc, hnoT⟩, hbi, hun⟩ := hok
  obtain ⟨nd, ndW⟩ := asc_nodup hasc
  have hlt := (asc_ok hasc).2
  have hTm : W Traw ∉ st.1.map W := by
    intro hm
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
    have := W_inj (hlt x hx) hTlt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
    rw [this] at hnoT; exact Bool.noConfusion hnoT
  intro b' t' hb' ht' run
  generalize heq : (st.1.map W).toFinset = S at run
  cases run with
  | stop _ =>
    exact hTm (List.mem_toFinset.mp (heq.symm ▸ Finset.mem_singleton_self _))
  | @bi b0 t0 U a c d hd ha hc hac hfresh tail =>
    have hbpos : b ≠ 0 := by omega
    have hbi' : (pairs st.1).all (biStepOKN (b - 1) t nextB u0
        (mkSepsS (Nat.blt 0 t) st.1 seps) (mkCutsSF true (b - 1) st.1 cuts)
        (bif Nat.ble t 1 then mkDropsS st.1 drops else []) skws st.1) = true :=
      hbi.resolve_left (by rw [nbeq hbpos]; exact Bool.false_ne_true)
    have hnextB : LevelNN Traw (b - 1) t nextB := hB.resolve_left hbpos
    have am : a ∈ st.1.map W := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_insert_self _ _)
    have cm : c ∈ st.1.map W := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨xa, hxa, rfl⟩ := List.mem_map.mp am
    obtain ⟨xc, hxc, rfl⟩ := List.mem_map.mp cm
    have hxac : xa ≠ xc := fun e => hac (e ▸ rfl)
    obtain ⟨p, hp, hperm, hord⟩ := pairs_ok hxa hxc hxac
    have hp_ok := List.all_eq_true.mp hbi' p hp
    unfold biStepOKN at hp_ok
    dsimp only at hp_ok
    rw [mkCutsSF_eq, mkCutsPF_eq] at hp_ok
    have hd2 : d = 0 ∨ d = 1 := by omega
    have hdm : d ∈ ([0, 1] : List Nat) := by rcases hd2 with rfl | rfl <;> simp
    have ho_ok := List.all_eq_true.mp hp_ok d hdm
    rw [stK_eq] at ho_ok
    have hbin_eq : W (nb d p.1 p.2.1) = bin d (W xa) (W xc) := by
      rw [W_nb]
      rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rcases hd2 with rfl | rfl <;> exact bin_flip (u := false) (Or.inl (by omega)) _ _
    have hz_prop := liveN_proper tail _ (Finset.mem_insert_self _ _)
    have hnot_mem : mem1 (nb d p.1 p.2.1) st.1 = false := by
      cases hm1 : mem1 (nb d p.1 p.2.1) st.1
      · rfl
      · obtain ⟨y, hy, ey⟩ := List.any_eq_true.mp hm1
        have : bin d (W xa) (W xc) ∈ st.1.map W := by
          rw [← hbin_eq, ← Nat.eq_of_beq_eq_true ey]; exact List.mem_map_of_mem hy
        exact False.elim (hfresh (heq ▸ List.mem_toFinset.mpr this))
    have hnot0 : Nat.beq (nb d p.1 p.2.1) 0 = false := by
      cases h0 : Nat.beq (nb d p.1 p.2.1) 0
      · rfl
      · exact False.elim (hz_prop.1 (by rw [← hbin_eq, Nat.eq_of_beq_eq_true h0]; rfl))
    have hnotf : Nat.beq (nb d p.1 p.2.1) full = false := by
      cases hf : Nat.beq (nb d p.1 p.2.1) full
      · rfl
      · exact False.elim (hz_prop.2 (by rw [← hbin_eq, Nat.eq_of_beq_eq_true hf]; exact W_full))
    simp only [hnot_mem, hnot0, hnotf, Bool.false_or] at ho_ok
    let ka := decide (W p.1 ∈ U)
    let kb := decide (W p.2.1 ∈ U)
    have hkk_m : (ka, kb) ∈ keeps := by cases ka <;> cases kb <;> simp [keeps]
    have hrest_perm : (((st.1.map W).erase (W p.1)).erase (W p.2.1)).Perm (p.2.2.map W) := by
      have e : (W p.1 :: W p.2.1 :: p.2.2.map W).Perm (st.1.map W) := hperm.map W
      have e1 := e.erase (W p.1); rw [List.erase_cons_head] at e1
      have e2 := e1.erase (W p.2.1); rw [List.erase_cons_head] at e2
      exact e2.symm
    have her : (((st.1.map W).toFinset.erase (W p.1)).erase (W p.2.1)) = (U.erase (W p.1)).erase (W p.2.1) := by
      rw [heq]
      rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.elim (fun e => absurd e h2) (fun h3 => h3.elim (fun e => absurd e h1) id)⟩,
               fun ⟨h1, h2, h3⟩ => ⟨h1, h2, Or.inr (Or.inr h3)⟩⟩
      · ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.elim (fun e => absurd e h1) (fun h3 => h3.elim (fun e => absurd e h2) id)⟩,
               fun ⟨h1, h2, h3⟩ => ⟨h1, h2, Or.inr (Or.inr h3)⟩⟩
    have hp_fin : (p.2.2.map W).toFinset = (U.erase (W p.1)).erase (W p.2.1) := by
      rw [← perm_toFinset_eq hrest_perm, erase_fin (ndW.erase _) _, erase_fin ndW _, her]
    have hkid_fin : ((kidN p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).map W).toFinset = insert (bin d (W xa) (W xc)) U := by
      rw [kid_fin]; unfold kidW; rw [List.toFinset_cons, kept_fin, kept_fin, hp_fin, hbin_eq]
      congr 1; exact kept_ins_er (W p.1) (W p.2.1) U
    have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
    have ndp : ((p.1 :: p.2.1 :: p.2.2).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
    have hkw_nd : (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).Nodup := by
      have n1 := kept_nd kb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept kb (W p.2.1) (p.2.2.map W) := by
        cases kb; exact ndp.1.2; simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ n1 n2⟩
      intro hm
      have sub : W (nb d p.1 p.2.1) ∈ (p.1 :: p.2.1 :: p.2.2).map W := by
        rcases mem_kept hm with h | h; · rw [h]; simp
        rcases mem_kept h with h | h; · rw [h]; simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      have : bin d (W xa) (W xc) ∈ st.1.map W := by rw [← hbin_eq]; exact (hperm.map W).mem_iff.mp sub
      exact hfresh (heq ▸ List.mem_toFinset.mpr this)
    have hkid_nd : ((kidN p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).map W).Nodup := by
      apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
      have c1 : ((kidN p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).map W).toFinset.card =
          (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).length := by
        rw [kid_fin, List.toFinset_card_of_nodup hkw_nd]
      rw [List.card_toFinset] at c1; rw [c1, List.length_map]
      unfold kidN kidW; cases ka <;> cases kb <;> simp [kept, ins_len]
    have hkid_len : (kidN p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).length = p.2.2.length + 1 + bl ka + bl kb := by
      unfold kidN; cases ka <;> cases kb <;> simp [bl, ins_len]
    have hkid_lt : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb, x < 2 ^ 64 := by
      have hp1_lt : p.1 < 2 ^ 64 := hlt _ (hperm.mem_iff.mp (List.mem_cons_self ..))
      have hp2_lt : p.2.1 < 2 ^ 64 := hlt _ (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hr_lt : ∀ x ∈ p.2.2, x < 2 ^ 64 := fun x hx => hlt _ (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      exact kidN_lt hr_lt hp1_lt hp2_lt (nb_lt_64 hd2 hp1_lt hp2_lt)
    have sep_kill : ∀ qr ∈ mkSepsZ (Nat.blt 0 t) (nb d p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS (Nat.blt 0 t) st.1 seps)),
        (!ka || qr.1) && (!kb || qr.2) = true → False := by
      intro qr hqr hqok
      simp only [mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
      obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
      cases hbd : bad2 (same (Nat.blt 0 t) q2) st.1 with
      | none => rw [hbd] at hbad; cases hbad
      | some bs' =>
        rw [hbd] at hbad; cases hbad
        cases ha2 : allIn2 p.1 p.2.1 bs with
        | false => rw [ha2, Bool.cond_false] at hall; cases hall
        | true =>
          rw [ha2, Bool.cond_true] at hall; cases hall
          cases hsz' : same (Nat.blt 0 t) q1 (nb d p.1 p.2.1) with
          | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
          | true =>
            rw [hsz', Bool.cond_true] at hsz; cases hsz
            simp only [Bool.and_eq_true] at hqok
            have hrest_s : p.2.2.all (same (Nat.blt 0 t) q1) = true := by
              rw [List.all_eq_true]; intro x hx
              apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
              intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
              · exact hndp.1.2 hx
              · exact hndp.2.1 hx
            have ha_s : (!ka || same (Nat.blt 0 t) q1 p.1) = true := by
              cases hka' : ka
              · rfl
              · rw [hka'] at hqok; simp only [Bool.not_true, Bool.false_or] at hqok ⊢
                exact bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hqok.1)
            have hb_s : (!kb || same (Nat.blt 0 t) q1 p.2.1) = true := by
              cases hkb' : kb
              · rfl
              · rw [hkb'] at hqok; simp only [Bool.not_true, Bool.false_or] at hqok ⊢
                exact bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hqok.2)
            have hall_k := kidN_all hrest_s hsz' ha_s hb_s
            have hsp := hseps_ok q1 hq2
            cases t with
            | zero => exact sepMonoN_sound (b := b - 1) hsp hall_k b0 t' (by omega) ht' (hkid_fin.symm ▸ tail)
            | succ t1 =>
              have hgt : Nat.blt 0 (t1 + 1) = true := Nat.blt_eq.mpr (Nat.zero_lt_succ t1)
              rw [hgt] at hall_k
              exact sepGenN_sound (b := b - 1) (t := t1 + 1) hsp hall_k b0 t' (by omega) ht' (hkid_fin.symm ▸ tail)
    have drop_kill : ∀ qr ∈ mkDropsZ (nb d p.1 p.2.1) (mkDropsP p.1 p.2.1 (bif Nat.ble t 1 then mkDropsS st.1 drops else [])),
        (!ka || qr.1) && (!kb || qr.2) = true → False := by
      intro qr hqr hqok
      cases ht1 : Nat.ble t 1
      · simp [ht1, mkDropsP, mkDropsZ] at hqr
      · simp only [ht1, Bool.cond_true, mkDropsZ, mkDropsP, mkDropsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (drop2Wire q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : drop2Wire q1 (nb d p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              simp only [Bool.and_eq_true] at hqok
              have hrest_d : p.2.2.all (drop2Wire q1) = true := by
                rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
              have ha_d : (!ka || drop2Wire q1 p.1) = true := by
                cases hka' : ka
                · rfl
                · rw [hka'] at hqok; simp only [Bool.not_true, Bool.false_or] at hqok ⊢
                  exact bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hqok.1)
              have hb_d : (!kb || drop2Wire q1 p.2.1) = true := by
                cases hkb' : kb
                · rfl
                · rw [hkb'] at hqok; simp only [Bool.not_true, Bool.false_or] at hqok ⊢
                  exact bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hqok.2)
              exact drop2N_sound (b := b - 1) (Nat.ble_eq.mp ht1) (hdrops_ok q1 hq2)
                (kidN_all hrest_d hsz' ha_d hb_d) b0 t' (by omega) ht' (hkid_fin.symm ▸ tail)
    simp only [Bool.or_eq_true] at ho_ok
    rcases ho_ok with (hsepsAll | (hdropsAll | hrem))
    · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
      simp only [Bool.and_eq_true] at hqok
      exact sep_kill qr hqr (by simp [hqok.1, hqok.2])
    · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hdropsAll
      simp only [Bool.and_eq_true] at hqok
      exact drop_kill qr hqr (by simp [hqok.1, hqok.2])
    · cases hbud : Nat.blt (Nat.add (b - 1) 1) (Nat.add p.2.2.length (Nat.add 1 (Nat.add (bl ka) (bl kb))))
      · cases hseps1 : (mkSepsZ (Nat.blt 0 t) (nb d p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS (Nat.blt 0 t) st.1 seps))).any
            (fun q => (!ka || q.1) && (!kb || q.2))
        · cases hdrops1 : (mkDropsZ (nb d p.1 p.2.1) (mkDropsP p.1 p.2.1 (bif Nat.ble t 1 then mkDropsS st.1 drops else []))).any
              (fun q => (!ka || q.1) && (!kb || q.2))
          · have hmemRem : (ka, kb) ∈ keeps.filter fun kk =>
                !(Nat.blt (Nat.add (b - 1) 1) (Nat.add p.2.2.length (Nat.add 1 (Nat.add (bl kk.1) (bl kk.2)))) ||
                  (mkSepsZ (Nat.blt 0 t) (nb d p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS (Nat.blt 0 t) st.1 seps))).any
                    (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)) ||
                  (mkDropsZ (nb d p.1 p.2.1) (mkDropsP p.1 p.2.1 (bif Nat.ble t 1 then mkDropsS st.1 drops else []))).any
                    (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))) := by
              rw [List.mem_filter]; exact ⟨hkk_m, by simp only [hbud, hseps1, hdrops1, Bool.false_or, Bool.not_false]⟩
            rcases hrem with hempty | hallRem
            · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
            · have hkk_ok := List.all_eq_true.mp hallRem (ka, kb) hmemRem
              rw [mkCutsZF_eq] at hkk_ok
              simp only [Bool.or_eq_true, Bool.and_eq_true] at hkk_ok
              rcases hkk_ok with hcut | (⟨⟨heqlen, _⟩, hskw⟩ | ⟨_, hnext⟩)
              · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
                simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
                obtain ⟨⟨d0, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
                cases hlt0 : Nat.blt (Nat.add (b - 1) pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
                | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
                | true =>
                  rw [hlt0, Bool.cond_true] at hbad
                  cases hbd : bad2 (av true d2 P2) st.1 with
                  | none => rw [hbd] at hbad; cases hbad
                  | some bs' =>
                    rw [hbd] at hbad; cases hbad
                    cases ha2 : allIn2 p.1 p.2.1 bs with
                    | false => rw [ha2, Bool.cond_false] at hall; cases hall
                    | true =>
                      rw [ha2, Bool.cond_true] at hall; cases hall
                      cases hlt1 : Nat.blt (Nat.add (b - 1) pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb d p.1 p.2.1))) with
                      | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hlt1, Bool.cond_true] at hczm
                        cases hav0 : av true d2 P2 (nb d p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                        | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                        | true =>
                          rw [hav0, Bool.cond_true] at hczm; cases hczm
                          simp only [Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hczok
                          have hrest_av : p.2.2.all (av true d2 P2) = true := by
                            rw [List.all_eq_true]; intro x hx
                            apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                            intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                            · exact hndp.1.2 hx
                            · exact hndp.2.1 hx
                          have ha_av : (!ka || av true d2 P2 p.1) = true := by
                            cases hka' : ka
                            · rfl
                            · rw [hka'] at hczok; simp only [Bool.not_true, Bool.false_or] at hczok ⊢
                              exact bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hczok.1.1.2)
                          have hb_av : (!kb || av true d2 P2 p.2.1) = true := by
                            cases hkb' : kb
                            · rfl
                            · rw [hkb'] at hczok; simp only [Bool.not_true, Bool.false_or] at hczok ⊢
                              exact bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hczok.1.2)
                          have hav_all : (kidN p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).all (av true d2 P2) = true :=
                            kidN_all hrest_av hczok.1.1.1 ha_av hb_av
                          have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                            rw [← sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                          have hsum_kid : sumc d2 (kidN p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb) =
                              sumc d2 p.2.2 + cn d2 (nb d p.1 p.2.1) +
                                (bif ka then cn d2 p.1 else 0) + (bif kb then cn d2 p.2.1 else 0) := by
                            rw [← sumcF_eq, sumcF_kidN, sumcF_eq, cnF_eq, cnF_eq, cnF_eq]
                            cases ka <;> cases kb <;> simp only [Bool.cond_true, Bool.cond_false, Nat.add_eq] <;> omega
                          have hblt_ok : Nat.blt (Nat.add (b - 1) pr2) (Nat.add L2 (sumc d2 (kidN p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb))) = true := by
                            rw [Nat.blt_eq, hsum_kid]; simp only [Nat.add_eq]
                            have h2 := hczok.2
                            rw [hsum] at h2
                            rcases hka' : ka with _ | _ <;> rcases hkb' : kb with _ | _ <;>
                              simp only [hka', hkb', Bool.cond_true, Bool.cond_false] at h2 ⊢ <;> omega
                          have hce : (Nat.blt (Nat.add (b - 1) pr2) (Nat.add L2 (sumc d2 (kidN p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb))) &&
                              (kidN p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).all (av true d2 P2)) = true := by
                            rw [hblt_ok, hav_all]; rfl
                          exact cutN_sound (t := t) hTp (hcuts_ok (d2, L2, pr2, P2) hc2) hkid_nd hce b0 t' (by omega) ht' (hkid_fin.symm ▸ tail)
              · obtain ⟨q, hqm, hqok⟩ := List.any_eq_true.mp hskw
                have hlen_eq : (kidN p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).length = (b - 1) + 1 := by
                  have := Nat.eq_of_beq_eq_true heqlen
                  simp only [Nat.add_eq] at this; omega
                exact skwN_sound (t := t) hkid_nd hkid_lt hlen_eq (hskws_ok q hqm) hqok b0 t' (by omega) ht' (hkid_fin.symm ▸ tail)
              · rw [stK_eq, h6AuxF_eq, btreeGetF_eq] at hnext
                obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp hnext
                have hi := hnextB _ q hq
                rw [← beqL_ok eq] at hi
                exact hi b0 t' (by omega) ht' (hkid_fin.symm ▸ tail)
          · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hdrops1
            exact drop_kill qr hqr hqok
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_kill qr hqr hqok
      · have hsz := liveN_size tail
        rw [← hkid_fin, List.toFinset_card_of_nodup hkid_nd, List.length_map, hkid_len] at hsz
        simp only [Nat.blt_eq, Nat.add_eq] at hbud; omega
  | @un b0 t0 U a ha hfresh tail =>
    have htpos : t ≠ 0 := by omega
    have hun' : (picks st.1).all (unStepOKN b (t - 1) nextT u0 seps cuts drops skws st.1) = true :=
      hun.resolve_left (by rw [nbeq htpos]; exact Bool.false_ne_true)
    have hnextT : LevelNN Traw b (t - 1) nextT := hT.resolve_left htpos
    have am : a ∈ st.1.map W := List.mem_toFinset.mp (heq.symm ▸ Finset.mem_insert_self _ _)
    obtain ⟨xa, hxa, rfl⟩ := List.mem_map.mp am
    obtain ⟨pr, hpr_mem, hpr_fst, hperm0⟩ := picks_ok hxa
    have hp_ok := List.all_eq_true.mp hun' pr hpr_mem
    unfold unStepOKN at hp_ok; dsimp only at hp_ok; rw [stK_eq, hpr_fst] at hp_ok
    have hneg_eq : W (Nat.xor xa full) = neg (W xa) := by
      apply bit_ext; intro i; rw [bit_W, bit_neg, bit_W, tb_xor]
      have hf : full.testBit i.val = true := by rw [← bit_W i full, W_full, bit_one]
      rw [hf]; cases xa.testBit i.val <;> rfl
    have hz_prop := liveN_proper tail _ (Finset.mem_insert_self _ _)
    have hnot_mem : mem1 (Nat.xor xa full) st.1 = false := by
      cases hm1 : mem1 (Nat.xor xa full) st.1
      · rfl
      · obtain ⟨y, hy, ey⟩ := List.any_eq_true.mp hm1
        have : neg (W xa) ∈ st.1.map W := by rw [← hneg_eq, ← Nat.eq_of_beq_eq_true ey]; exact List.mem_map_of_mem hy
        exact False.elim (hfresh (heq ▸ List.mem_toFinset.mpr this))
    have hnot0 : Nat.beq (Nat.xor xa full) 0 = false := by
      cases h0 : Nat.beq (Nat.xor xa full) 0
      · rfl
      · exact False.elim (hz_prop.1 (by rw [← hneg_eq, Nat.eq_of_beq_eq_true h0]; rfl))
    have hnotf : Nat.beq (Nat.xor xa full) full = false := by
      cases hf : Nat.beq (Nat.xor xa full) full
      · rfl
      · exact False.elim (hz_prop.2 (by rw [← hneg_eq, Nat.eq_of_beq_eq_true hf]; exact W_full))
    simp only [hnot_mem, hnot0, hnotf, Bool.false_or] at hp_ok
    let ka := decide (W xa ∈ U)
    have hka_m : ka ∈ ([true, false] : List Bool) := by cases ka <;> simp
    have hkid_ok := List.all_eq_true.mp hp_ok ka hka_m
    have hrest_perm : ((st.1.map W).erase (W xa)).Perm (pr.2.map W) := by
      have e : (W xa :: pr.2.map W).Perm (st.1.map W) := hperm0.map W
      have e1 := e.erase (W xa); rw [List.erase_cons_head] at e1; exact e1.symm
    have her : (st.1.map W).toFinset.erase (W xa) = U.erase (W xa) := by
      rw [heq]; ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.elim (fun e => absurd e h1) id⟩, fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
    have hr_fin : (pr.2.map W).toFinset = U.erase (W xa) := by
      rw [← perm_toFinset_eq hrest_perm, erase_fin ndW _, her]
    have hkid_fin : ((unKidN pr.2 xa (Nat.xor xa full) ka).map W).toFinset = insert (neg (W xa)) U := by
      rw [unKid_fin, List.toFinset_cons, kept_fin, hr_fin, hneg_eq]
      congr 1; ext j; by_cases hia : W xa ∈ U
      · simp only [ka, decide_eq_true hia, ite_true, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun h => h.elim (fun e => e ▸ hia) And.right, fun hj => if e : j = W xa then Or.inl e else Or.inr ⟨e, hj⟩⟩
      · simp only [ka, decide_eq_false hia, Bool.false_eq_true, ite_false, Finset.mem_erase]
        exact ⟨And.right, fun hj => ⟨fun e => hia (e ▸ hj), hj⟩⟩
    have ndp : (W xa :: pr.2.map W).Nodup := (hperm0.map W).nodup_iff.mpr ndW
    obtain ⟨hxa_nr, hr_nd⟩ := List.nodup_cons.mp ndp
    have hkw_nd : (W (Nat.xor xa full) :: kept ka (W xa) (pr.2.map W)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ hr_nd hxa_nr⟩
      intro hm
      have sub : W (Nat.xor xa full) ∈ W xa :: pr.2.map W := by
        rcases mem_kept hm with h | h; · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ h
      have : neg (W xa) ∈ st.1.map W := by rw [← hneg_eq]; exact (hperm0.map W).mem_iff.mp sub
      exact hfresh (heq ▸ List.mem_toFinset.mpr this)
    have hkid_nd : ((unKidN pr.2 xa (Nat.xor xa full) ka).map W).Nodup := by
      apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
      have c1 : ((unKidN pr.2 xa (Nat.xor xa full) ka).map W).toFinset.card =
          (W (Nat.xor xa full) :: kept ka (W xa) (pr.2.map W)).length := by
        rw [unKid_fin, List.toFinset_card_of_nodup hkw_nd]
      rw [List.card_toFinset] at c1; rw [c1, List.length_map]
      unfold unKidN; cases ka <;> simp [kept, ins_len]
    have hkid_len : (unKidN pr.2 xa (Nat.xor xa full) ka).length = pr.2.length + 1 + bl ka := by
      unfold unKidN; cases ka <;> simp [bl, ins_len]
    have hkid_lt : ∀ x ∈ unKidN pr.2 xa (Nat.xor xa full) ka, x < 2 ^ 64 := by
      have hxa_lt : xa < 2 ^ 64 := hlt _ hxa
      have hr_lt : ∀ x ∈ pr.2, x < 2 ^ 64 := fun x hx => hlt _ (hperm0.mem_iff.mp (List.mem_cons_of_mem _ hx))
      exact unKidN_lt hr_lt hxa_lt (xor_full_lt_64 hxa_lt)
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hkid_ok
    rcases hkid_ok with (((hbig | hsep) | hdrop) | hcut) | (⟨⟨heqlen, _⟩, hskw⟩ | ⟨_, hnext⟩)
    · have hsz := liveN_size tail
      rw [← hkid_fin, List.toFinset_card_of_nodup hkid_nd, List.length_map, hkid_len] at hsz
      simp only [Nat.blt_eq, Nat.add_eq] at hbig; omega
    · obtain ⟨q, hqf, hqok⟩ := List.any_eq_true.mp hsep
      obtain ⟨hqm, hqr⟩ := List.mem_filter.mp hqf
      simp only [Bool.and_eq_true] at hqok
      have hall := unKidN_all hqr hqok.1 hqok.2
      have hsp := hseps_ok q hqm
      cases ht_eq : t - 1 with
      | zero =>
        rw [ht_eq] at hall
        exact sepMonoN_sound (b := b) hsp hall b' t0 hb' (by omega) (hkid_fin.symm ▸ tail)
      | succ t1 =>
        rw [ht_eq] at hall
        have hgt : Nat.blt 0 (t1 + 1) = true := Nat.blt_eq.mpr (Nat.zero_lt_succ t1)
        rw [hgt] at hall
        exact sepGenN_sound (b := b) (t := t1 + 1) hsp hall b' t0 hb' (by omega) (hkid_fin.symm ▸ tail)
    · cases ht1 : Nat.ble (t - 1) 1
      · simp [ht1] at hdrop
      · simp only [ht1, Bool.cond_true] at hdrop
        obtain ⟨q, hqf, hqok⟩ := List.any_eq_true.mp hdrop
        obtain ⟨hqm, hqr⟩ := List.mem_filter.mp hqf
        simp only [Bool.and_eq_true] at hqok
        have hall := unKidN_all hqr hqok.1 hqok.2
        exact drop2N_sound (b := b) (Nat.ble_eq.mp ht1) (hdrops_ok q hqm) hall b' t0 hb' (by omega) (hkid_fin.symm ▸ tail)
    · obtain ⟨cp, hcpf, hcpok⟩ := List.any_eq_true.mp hcut
      obtain ⟨c, hcm, hceq⟩ := List.mem_filterMap.mp hcpf
      cases hrav : pr.2.all (avF true c.1 c.2.2.2)
      · simp [hrav] at hceq
      · simp only [hrav, Bool.cond_true, Option.some.injEq] at hceq
        subst hceq
        simp only [Bool.and_eq_true] at hcpok
        have hav_all : (unKidN pr.2 xa (Nat.xor xa full) ka).all (avF true c.1 c.2.2.2) = true :=
          unKidN_all hrav hcpok.1.1 hcpok.1.2
        have hce : cutEvalN b (unKidN pr.2 xa (Nat.xor xa full) ka) c = true := by
          unfold cutEvalN
          rw [sumcF_unKidN, Bool.and_eq_true]
          exact ⟨hcpok.2, hav_all⟩
        rw [cutEvalN_eq] at hce
        exact cutN_sound (t := t - 1) hTp (hcuts_ok c hcm) hkid_nd hce b' t0 hb' (by omega) (hkid_fin.symm ▸ tail)
    · obtain ⟨q, hqm, hqok⟩ := List.any_eq_true.mp hskw
      have hlen_eq : (unKidN pr.2 xa (Nat.xor xa full) ka).length = b + 1 := by
        have := Nat.eq_of_beq_eq_true heqlen
        simp only [Nat.add_eq] at this; omega
      exact skwN_sound (t := t - 1) hkid_nd hkid_lt hlen_eq (hskws_ok q hqm) hqok b' t0 hb' (by omega) (hkid_fin.symm ▸ tail)
    · rw [stK_eq, h6AuxF_eq, btreeGetF_eq] at hnext
      obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp hnext
      have hi := hnextT _ q hq
      rw [← beqL_ok eq] at hi
      exact hi b' t0 hb' (by omega) (hkid_fin.symm ▸ tail)
theorem levelLeafN {R : List Nat} {Traw Tp b t : Nat} {nextB nextT : BTree StP} {tab : TabsN} {xs : List StP}
    (hTlt : Traw < 2 ^ 64) (hTp : nrm true (W Traw) = W Tp) (htab : TabsNP R Traw Tp tab)
    (hB : b = 0 ∨ LevelNN Traw (b - 1) t nextB)
    (hT : t = 0 ∨ LevelNN Traw b (t - 1) nextT)
    (h : levelOKN Traw b t nextB nextT tab xs = true) :
    LevelNN Traw b t (BL xs) :=
  fun _ p hp => stStepN hTlt hTp htab hB hT (List.all_eq_true.mp h p hp)
theorem lowSearchN {Traw b t : Nat} {D : BTree StP} (hI : LevelNN Traw b t D)
    (h : Nat) (hok : (D.get h).any (fun p => beqL (([0,1,2,3,4,5] : List Nat).map xN) p.1) = true) :
    ImpossibleN (W Traw) b t (rootsW [0,1,2,3,4,5]).toFinset := by
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hok
  have hi := hI h q hq
  rw [← beqL_ok e] at hi
  simpa only [rootsW, List.map_map, Function.comp_def] using hi
def a0 : Nat := 0xcccccccccccccccc
def a1 : Nat := 0xaaaaaaaaaaaaaaaa
def a2 : Nat := 0xffff0000ffff0000
def a3 : Nat := 0xf0f0f0f0f0f0f0f0
def a4 : Nat := 0xff00ff00ff00ff00
def a5 : Nat := 0xffffffff00000000
def a6 : Nat := 0xffffffffcccccccc
def a7 : Nat := 0x0000000033333333
def a8 : Nat := 0xeeeeeeeeeeeeeeee
def a9 : Nat := 0xf0f0f0f0c0c0c0c0
def b0 : Nat := 0xffffccccffffcccc
def b1 : Nat := 0xff00ff00cc00cc00
def b2 : Nat := 0x50f050f050f050f0
def b3 : Nat := 0xaa00aa00aa00aa00
def b4 : Nat := 0xffffaaaaffffaaaa
def b5 : Nat := 0x55ff55ff55ff55ff
def b6 : Nat := 0xffffffffeeeeeeee
def b7 : Nat := 0x0f0f0f0f3f3f3f3f
def b8 : Nat := 0xffffffffaaaaaaaa
def b9 : Nat := 0xff00ff0000000000
def c0 : Nat := 0x00ff00ff33ff33ff
def c1 : Nat := 0x3333000033330000
def c2 : Nat := 0x2222222222222222
def c3 : Nat := 0xffccffccffccffcc
def c4 : Nat := 0xf000f000c000c000
def c5 : Nat := 0xffccffcccccccccc
def c6 : Nat := 0xccccccccffffffff
def c7 : Nat := 0x8888888888888888
def c8 : Nat := 0xf0f0c0c0f0f0c0c0
def c9 : Nat := 0xcc00cc00cc00cc00
def d0 : Nat := 0xaaaaaaaa00000000
def d1 : Nat := 0xd0d0d0d0d0d0d0d0
def d2 : Nat := 0xff00ff00aa00aa00
def d3 : Nat := 0xcccccccc00000000
def d4 : Nat := 0x0033003333333333
def d5 : Nat := 0xaaaaaaaa88888888
def d6 : Nat := 0xff22ff22ff22ff22
def d7 : Nat := 0x00ff00ff55ff55ff
def d8 : Nat := 0xf0c0f0c0c0c0c0c0
def d9 : Nat := 0x50f050f040c040c0
def e0 : Nat := 0x5000500050005000
def e1 : Nat := 0x0fff0fff3fff3fff
def e2 : Nat := 0xf000f000f000f000
def e3 : Nat := 0xff00ff00ff33ff33
def e4 : Nat := 0x0000000077777777
def e5 : Nat := 0xffffffff88888888
def e6 : Nat := 0xffff0000ffff3333
def e7 : Nat := 0x0000000033ff33ff
def e8 : Nat := 0xffffeeeeffffeeee
def e9 : Nat := 0xffaaffaaeeaaeeaa
def f0 : Nat := 0x5555444455554444
def f1 : Nat := 0x5555555577777777
def f2 : Nat := 0xa0a0a0a0a0a0a0a0
def f3 : Nat := 0xaa00aa0088008800
def f4 : Nat := 0xf0f0a0a0f0f0a0a0
def f5 : Nat := 0xf0f0f0f0e0e0e0e0
def f6 : Nat := 0xffffffffcc00cc00
def f7 : Nat := 0xff33ff22ff33ff22
def f8 : Nat := 0xff55ff44ff55ff44
def f9 : Nat := 0xffff50f0ffff40c0
def j0 : Nat := 0x5500550055005500
def j1 : Nat := 0xaaaaaaaabbbbbbbb
def j2 : Nat := 0xdcccdcccdcccdccc
def j3 : Nat := 0xf0c0f0c0f0c0f0c0
def j4 : Nat := 0xffaaffaaaaaaaaaa
def j5 : Nat := 0x0f3f0f3f3f3f3f3f
def j6 : Nat := 0x0fff0fff0fff0fff
def j7 : Nat := 0x0a0a0a0a0a0a0a0a
def j8 : Nat := 0x5050505050505050
def j9 : Nat := 0xfafafafaeaeaeaea
def k0 : Nat := 0xff33ff00ff33ff00
def k1 : Nat := 0xffffaaaa00000000
def k2 : Nat := 0xfffff0f0ffffc0c0
def k3 : Nat := 0x50f050f070f070f0
def k4 : Nat := 0x5555000055550000
def k5 : Nat := 0x55ff55ff77ff77ff
def k6 : Nat := 0xbbbbaaaabbbbaaaa
def k7 : Nat := 0xf0f0f0f0f0f0c0c0
def k8 : Nat := 0xff00ff0088008800
def k9 : Nat := 0xffffffffffff0000
def m0 : Nat := 0x1111111133333333
def m1 : Nat := 0x3300330033003300
def m2 : Nat := 0x3333222233332222
def m3 : Nat := 0xaa88aa88aa88aa88
def m4 : Nat := 0xcccccccc88888888
def m5 : Nat := 0xeecceecceecceecc
def m6 : Nat := 0xeeeeeeeeaaaaaaaa
def m7 : Nat := 0xffffaa00ffffaa00
def m8 : Nat := 0xffffff00ffffcc00
def m9 : Nat := 0x5000500073337333
def n0 : Nat := 0x55ff55ff44cc44cc
def n1 : Nat := 0xaa00aa00bb33bb33
def n2 : Nat := 0xaaaa8888aaaa8888
def n3 : Nat := 0xaf0faf0fbf3fbf3f
def n4 : Nat := 0xb0b0a0a0b0b0a0a0
def n5 : Nat := 0xcccc8888cccc8888
def n6 : Nat := 0xeeaaeeaaeeaaeeaa
def n7 : Nat := 0xeeeeeeeecccccccc
def n8 : Nat := 0xfaaafaaaeaaaeaaa
def n9 : Nat := 0xff00ff00ee00ee00
def p0 : Nat := 0xff0fff0fff3fff3f
def p1 : Nat := 0xff55ff00ff55ff00
def p2 : Nat := 0xffeeffeeeeeeeeee
def p3 : Nat := 0x00aa00aa00aa00aa
def p4 : Nat := 0x00ff00ff77ff77ff
def p5 : Nat := 0xeeeeeeee00000000
def p6 : Nat := 0xfcfcfcfcfcfcfcfc
def p7 : Nat := 0xff00ff00ff00cc00
def p8 : Nat := 0xffff8888ffff8888
def p9 : Nat := 0xffffffffffffaaaa
def q0 : Nat := 0x0000aaaa0000aaaa
def q1 : Nat := 0x00f000f000f000f0
def q2 : Nat := 0x00ff00ff11ff11ff
def q3 : Nat := 0x1133113311331133
def q4 : Nat := 0xa0a0a0a080808080
def q5 : Nat := 0xaa33aa33bb33bb33
def q6 : Nat := 0xcccc0000ffff0000
def q7 : Nat := 0xee00ee00ee00ee00
def q8 : Nat := 0xf000f000e000e000
def q9 : Nat := 0xf2f2f2f2f2f2f2f2
def r0 : Nat := 0xfa00fa00ea00ea00
def r1 : Nat := 0xfafafafafafafafa
def r2 : Nat := 0xff00aa00ff00aa00
def r3 : Nat := 0xff00f000ff00c000
def r4 : Nat := 0xffaaffaaffaaffaa
def r5 : Nat := 0xffff0000ffff2222
def r6 : Nat := 0xffff2222ffff2222
def r7 : Nat := 0xffffaaaacccc8888
def r8 : Nat := 0x0000000022222222
def r9 : Nat := 0x0000555533337777
def t0 : Nat := 0x11ff11ff11ff11ff
def t1 : Nat := 0x5000500040004000
def t2 : Nat := 0xa000a00080008000
def t3 : Nat := 0xaa88aa8888888888
def t4 : Nat := 0xaaaa0000aaaa0000
def t5 : Nat := 0xafafafafbfbfbfbf
def t6 : Nat := 0xcc00cc00ff33ff33
def t7 : Nat := 0xd0d0c0c0d0d0c0c0
def t8 : Nat := 0xdcccdccccccccccc
def t9 : Nat := 0xdcfcdcfcdcfcdcfc
def u0 : Nat := 0xf0f0e0e0f0f0e0e0
def u1 : Nat := 0xff00ff22ff00ff22
def u2 : Nat := 0xffeeffeeffeeffee
def u3 : Nat := 0xfff0fff0fff0fff0
def u4 : Nat := 0xffff50f0ffff50f0
def u5 : Nat := 0xffffffffaa00aa00
def u6 : Nat := 0xffffffffffffcccc
def u7 : Nat := 0x0000222200002222
def u8 : Nat := 0x0022002222222222
def u9 : Nat := 0x0f0c0f0c0f0c0f0c
def v0 : Nat := 0x0fff0fff1fff1fff
def v1 : Nat := 0x3322332233223322
def v2 : Nat := 0x44cc44cc44cc44cc
def v3 : Nat := 0x50f050f000000000
def v4 : Nat := 0x5544554455445544
def v5 : Nat := 0xa000a000a000a000
def v6 : Nat := 0xaa00aa0000000000
def v7 : Nat := 0xaaaaaaaaaaaa0000
def v8 : Nat := 0xaaffaaffbbffbbff
def v9 : Nat := 0xafffafff8ccc8ccc
def y0 : Nat := 0xcccccccceeeeeeee
def y1 : Nat := 0xcceecceecceeccee
def y2 : Nat := 0xdddd0000dddd0000
def y3 : Nat := 0xddddccccddddcccc
def y4 : Nat := 0xf000f000f000c000
def y5 : Nat := 0xf0c0f0c0e0c0e0c0
def y6 : Nat := 0xf0f0d0d0f0f0d0d0
def y7 : Nat := 0xfaf0faf0eac0eac0
def y8 : Nat := 0xff00ff00ff000000
def y9 : Nat := 0xff00ff00ff00aa00
def z0 : Nat := 0xffccffcceecceecc
def z1 : Nat := 0xffff0022ffff2222
def z2 : Nat := 0xffff50f0ffff0000
def z3 : Nat := 0xffffaaaaffff0000
def z4 : Nat := 0xffffaaaaffff8888
def z5 : Nat := 0xffffff00ffff0000
def z6 : Nat := 0xffffff00ffffaa00
def z7 : Nat := 0xffffffffc000c000
def z8 : Nat := 0x0000000033337777
def z9 : Nat := 0x0000000055ff55ff
def w0 : Nat := 0x0000cccc0000cccc
def w1 : Nat := 0x0000ff220000ff22
def w2 : Nat := 0x0022002200220022
def w3 : Nat := 0x0033003311331133
def w4 : Nat := 0x00aa00aa22aa22aa
def w5 : Nat := 0x050f050f153f153f
def w6 : Nat := 0x05ff05ff15ff15ff
def w7 : Nat := 0x0a0a0a0a2a2a2a2a
def w8 : Nat := 0x0a0a2a2a0a0a2a2a
def w9 : Nat := 0x0aaa0aaa2aaa2aaa
def w10 : Nat := 0x0f000f003f003f00
def w11 : Nat := 0x0f3f0f3f0f3f0f3f
def w12 : Nat := 0x0f3f0f3f1f3f1f3f
def w13 : Nat := 0x0fff0fff0fff3fff
def w14 : Nat := 0x3030303030303030
def w15 : Nat := 0x3232323232323232
def w16 : Nat := 0x3330333033303330
def w17 : Nat := 0x40c040c040c040c0
def w18 : Nat := 0x4444444444444444
def w19 : Nat := 0x5050404050504040
def w20 : Nat := 0x50c050c040c040c0
def w21 : Nat := 0x50c050c050c050c0
def w22 : Nat := 0x50f050f040f040f0
def w23 : Nat := 0x5577557777777777
def w24 : Nat := 0x55cc55cc44cc44cc
def w25 : Nat := 0x55cc55cc55cc55cc
def w26 : Nat := 0x55ff55ff00000000
def w27 : Nat := 0x55ff55ff44ff44ff
def w28 : Nat := 0x5f5f5f5f7f7f7f7f
def w29 : Nat := 0x5fff5fff5fff5fff
def w30 : Nat := 0x5fff5fff7fff7fff
def w31 : Nat := 0x88888888aaaaaaaa
def w32 : Nat := 0x8888aaaa8888aaaa
def w33 : Nat := 0xa0a08080a0a08080
def w34 : Nat := 0xaa00aa00bb00bb00
def w35 : Nat := 0xaaaaaaaa88008800
def w36 : Nat := 0xaaaaaaaaaaaa8888
def w37 : Nat := 0xaf3faf3fbf3fbf3f
def w38 : Nat := 0xafffafffafffafff
def w39 : Nat := 0xccccccccffccffcc
def w40 : Nat := 0xcccceeeecccceeee
def w41 : Nat := 0xccccffeeccccffee
def w42 : Nat := 0xcececececececece
def w43 : Nat := 0xcfcfcfcfffffffff
def w44 : Nat := 0xdcdcccccdcdccccc
def w45 : Nat := 0xdcdcdcdcdcdcdcdc
def w46 : Nat := 0xecececececececec
def w47 : Nat := 0xf000f00080008000
def w48 : Nat := 0xf0a0f0a0f0a0f0a0
def w49 : Nat := 0xf0f08080f0f08080
def w50 : Nat := 0xf0f2f0f2f0f2f0f2
def w51 : Nat := 0xf5f4f5f4f5f4f5f4
def w52 : Nat := 0xfafaeaeafafaeaea
def w53 : Nat := 0xff0aff2aff0aff2a
def w54 : Nat := 0xff50ff40ff50ff40
def w55 : Nat := 0xfffcfffcfffcfffc
def w56 : Nat := 0xffff0f0fffff3f3f
def w57 : Nat := 0xffff40c0ffff40c0
def w58 : Nat := 0xffff4444ffff4444
def w59 : Nat := 0xffffcc00ffffcc00
def w60 : Nat := 0xffffffff44cc44cc
def w61 : Nat := 0xffffffffcccc8888
def h0 : List Nat := [1,3,8,9,11,12,13,15,16,18,22,25,93,213,215,216,241,243,0]
def h1 : List Nat := [1,3,7,8,9,11,12,13,15,16,22,25,93,241,243]
def h2 : List Nat := [1,4,8,9,11,18,24,25,30,33,40,51,93,104,192,213,218,241,243,262,0]
def h3 : List Nat := [1,2,3,4,5,8,9,10,11,15,17,19,25,28,31,32,42,47,48,61]
def h4 : List Nat := [1,2,4,6,8,9,10,11,13,17,18,19,20,25,32,42,65,80,90]
def h5 : List Nat := [1,5,6,8,9,10,18,19,22,30,34,53,57,213,214,216,241,243,0]
def h6 : List Nat := [2,5,7,8,10,11,12,13,15,16,18,25,31,213,214,216,243,246,0]
def h7 : List Nat := [1,2,3,5,9,10,13,14,15,17,23,28,31,32,34,50,68,79]
def h8 : List Nat := [1,7,8,11,13,14,15,18,24,25,31,72,213,215,216,241,243,0]
def h9 : List Nat := [3,4,6,8,9,12,13,14,15,18,22,24,213,215,216,243,247,0]
def h10 : List Nat := [1,6,8,11,13,14,18,24,25,39,51,213,215,216,242,0]
def h11 : List Nat := [1,4,6,7,9,14,20,22,24,30,43,212,215,216,0]
def h12 : List Nat := [2,5,6,7,8,10,11,13,16,25,31,215,224,243,246]
def h13 : List Nat := [1,4,6,7,8,9,10,11,14,15,16,22,60,248]
def h14 : List Nat := [1,4,6,7,8,9,12,15,17,22,32,213,243,244]
def h15 : List Nat := [1,4,6,8,9,10,11,14,18,22,30,43,250,0]
def h16 : List Nat := [1,6,7,8,11,12,13,14,15,24,31,72,241,243]
def h17 : List Nat := [1,6,9,10,11,14,16,18,22,59,213,215,216,0]
def h18 : List Nat := [2,6,7,8,9,22,24,28,29,53,70,215,243,246]
def h19 : List Nat := [3,4,6,7,8,9,12,13,14,15,22,24,243,247]
def h20 : List Nat := [3,6,8,10,11,13,15,18,22,27,30,43,44,0]
def h21 : List Nat := [1,3,6,9,10,11,13,16,18,22,59,60,0]
def h22 : List Nat := [1,4,6,8,9,13,16,25,51,59,60,215,242]
def h23 : List Nat := [1,4,6,8,9,13,18,24,25,51,60,213,242]
def h24 : List Nat := [1,2,3,4,5,6,7,8]
def h25 : List Nat := [5,7,9,10,11,13,27,30,36,42,44,0]
def h26 : List Nat := [6,7,8,9,11,13,20,22,24,213,215,231]
def h27 : List Nat := [3,6,7,10,11,13,17,27,30,32,42]
def h28 : List Nat := [3,6,9,10,11,13,18,27,30,43,44]
def h29 : List Nat := [6,9,10,13,14,15,18,22,30,43,0]
def h30 : List Nat := [1,3,6,7,10,13,16,22]
def h31 : List Nat := [1,5,8,9,11,13,24,0]
def h32 : List Nat := [1,2,3,4,5,6,7]
def h33 : List Nat := [1,4,7,12,14,24,0]
def h34 : List Nat := [4,5,9,11,13]
def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by simp [s0_Z]
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,4,s0_C.map (mkCut true s0_Z),(RN (RN (RL (1,0)) (RL (1,3))) (RN (RL (2,0)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
abbrev s0_L2 {xs} := LL (xs := xs) s0_B s0_W s0_I1
noncomputable def s0_G2x0 : List StP := [([a1,a0],[1,2,3,4])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_o : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (s0_L2 s0_G2x0_o)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0xacacacacacacacac
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ q ∈ s1_Z, SliceN true s1_R s1_T q := by simp [s1_Z]
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,8,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (2,0)) (RL (3,6))) (RN (RL (3,0)) (RL (2,4)))) (RN (RN (RL (2,1)) (RL (5,0))) (RN (RL (2,6)) (RL (5,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
abbrev s1_L2 {xs} := LL (xs := xs) s1_B s1_W s1_I1
noncomputable def s1_G2x0 : List StP := [([a1,a0,a3],h24)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_G2x0_o : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
noncomputable def s1_D2 : BTree StP := (BL s1_G2x0)
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (s1_L2 s1_G2x0_o)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearchT s1_B s1_I2 0 rfl
def s2_T : Nat := 0x7272727272727272
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ q ∈ s2_Z, SliceN true s2_R s2_T q := by simp [s2_Z]
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (4,0))) (RN (RL (4,7)) (RL (4,2)))) (RN (RN (RL (1,2)) (RL (1,3))) (RN (RL (6,3)) (RL (1,7))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
abbrev s2_L2 {xs} := LL (xs := xs) s2_B s2_W s2_I1
noncomputable def s2_G2x0 : List StP := [([a1,a0,a3],h24)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_G2x0_o : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
noncomputable def s2_D2 : BTree StP := (BL s2_G2x0)
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (s2_L2 s2_G2x0_o)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 0 rfl
def s3_T : Nat := 0x5e5e5e5e5e5e5e5e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x3333333333333333,3,[0,2]) := mkSlice (w := 0) s3_B s0_B s0_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0xd8d8d8d8d8d8d8d8
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by simp [s4_Z]
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,7,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (4,5)) (RL (4,1))) (RN (RL (3,0)) (RL (3,5)))) (RN (RN (RL (3,1)) (RL (4,0))) (RL (3,2)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
abbrev s4_L2 {xs} := LL (xs := xs) s4_B s4_W s4_I1
noncomputable def s4_G2x0 : List StP := [([a1,a0,a3],h32)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_G2x0_o : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
noncomputable def s4_D2 : BTree StP := (BL s4_G2x0)
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (s4_L2 s4_G2x0_o)
theorem s4_L : LowN true s4_R s4_T 3 := lowSearchT s4_B s4_I2 0 rfl
def s5_T : Nat := 0x4a4a4a4a4a4a4a4a
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0xcccccccccccccccc,3,[0,2]) := mkSlice (w := 2) s5_B s0_B s0_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x5656565656565656
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x3333333333333333,3,[0,2]) := mkSlice (w := 0) s6_B s0_B s0_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0xf6f6f6f6f6f6f6f6
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x0f0f0f0f0f0f0f0f,3,[0,1]) := mkSlice (w := 0) s7_B s0_B s0_L rfl
theorem s7_L : LowN true s7_R s7_T 4 := lowProjected (k := 3) s7_B s7_slice (by decide)
def s8_T : Nat := 0x6e6e6e6e6e6e6e6e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0xf0f0f0f0f0f0f0f0,3,[0,1]) := mkSlice (w := 4) s8_B s0_B s0_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x5c5c5c5c5c5c5c5c
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ q ∈ s9_Z, SliceN true s9_R s9_T q := by simp [s9_Z]
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,7,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (2,0)) (RL (3,7))) (RN (RL (3,0)) (RL (3,5)))) (RN (RN (RL (2,1)) (RL (2,7))) (RL (4,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
abbrev s9_L2 {xs} := LL (xs := xs) s9_B s9_W s9_I1
noncomputable def s9_G2x0 : List StP := [([a1,a0,a3],h32)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_G2x0_o : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
noncomputable def s9_D2 : BTree StP := (BL s9_G2x0)
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (s9_L2 s9_G2x0_o)
theorem s9_L : LowN true s9_R s9_T 3 := lowSearchT s9_B s9_I2 0 rfl
def s10_T : Nat := 0xe2e2e2e2e2e2e2e2
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by simp [s10_Z]
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,8,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (1,0)) (RL (5,0))) (RN (RL (6,4)) (RL (5,3)))) (RN (RN (RL (1,2)) (RL (1,3))) (RN (RL (1,4)) (RL (6,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D1 : BTree StP := BL []
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := levelEmpty
abbrev s10_L2 {xs} := LL (xs := xs) s10_B s10_W s10_I1
noncomputable def s10_G2x0 : List StP := [([a1,a0,a3],h24)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_G2x0_o : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
noncomputable def s10_D2 : BTree StP := (BL s10_G2x0)
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (s10_L2 s10_G2x0_o)
theorem s10_L : LowN true s10_R s10_T 3 := lowSearchT s10_B s10_I2 0 rfl
def s11_T : Nat := 0xeefaeefaeefaeefa
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x5555555555555555,3,[1,2,3]) := mkSlice (w := 0) s11_B s1_B s1_L rfl
theorem s11_L : LowN true s11_R s11_T 4 := lowProjected (k := 3) s11_B s11_slice (by decide)
def s12_T : Nat := 0x5d085d085d085d08
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0xcccccccccccccccc,3,[0,2,3]) := mkSlice (w := 2) s12_B s2_B s2_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0x44fa44fa44fa44fa
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0xcccccccccccccccc,4,[0,2,3]) := mkSlice (w := 2) s13_B s3_B s3_L rfl
theorem s13_L : LowN true s13_R s13_T 5 := lowProjected (k := 4) s13_B s13_slice (by decide)
def s14_T : Nat := 0xa8f8a8f8a8f8a8f8
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by simp [s14_Z]
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,12,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (13,12)) (RL (4,2))) (RL (4,1))) (RN (RN (RL (3,0)) (RL (4,8))) (RL (3,10)))) (RN (RN (RN (RL (3,1)) (RL (3,9))) (RL (4,0))) (RN (RN (RL (3,2)) (RL (13,1))) (RL (4,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
abbrev s14_L3 {xs} := LL (xs := xs) s14_B s14_W s14_I2
noncomputable def s14_G3x0 : List StP := [([a1,a0,a3,a4],[1,2,3,4,5,6,7,8,9,10,11,12])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_G3x0_o : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
noncomputable def s14_D3 : BTree StP := (BL s14_G3x0)
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (s14_L3 s14_G3x0_o)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 0 rfl
def s15_T : Nat := 0x5702570257025702
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x3333333333333333,3,[0,2,3]) := mkSlice (w := 0) s15_B s2_B s2_L rfl
theorem s15_L : LowN true s15_R s15_T 4 := lowProjected (k := 3) s15_B s15_slice (by decide)
def s16_T : Nat := 0xecf8ecf8ecf8ecf8
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x5555555555555555,3,[1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s16_B s1_B s1_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,17,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RL (10,8)) (RL (13,9))) (RL (4,12))) (RN (RL (3,0)) (RL (6,2)))) (RN (RN (RL (3,1)) (RL (4,2))) (RN (RL (4,1)) (RL (10,2))))) (RN (RN (RN (RL (13,12)) (RL (5,12))) (RN (RL (4,0)) (RL (3,9)))) (RN (RN (RL (3,2)) (RL (14,12))) (RN (RL (5,1)) (RL (4,8)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
abbrev s16_L4 {xs} := LL (xs := xs) s16_B s16_W s16_I3
noncomputable def s16_G4x0 : List StP := [([a1,a0,a3,a4],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_G4x0_o : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
noncomputable def s16_D4 : BTree StP := (BL s16_G4x0)
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (s16_L4 s16_G4x0_o)
theorem s16_L : LowN true s16_R s16_T 5 := lowSearchT s16_B s16_I4 0 rfl
def s17_T : Nat := 0xc0f2c0f2c0f2c0f2
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3]) := phaseSlice (w := 1) (flip := true) s2_B s2_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0xd5f6d5f6d5f6d5f6
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0x3333333333333333,4,[0,2,3]),(0x0f0f0f0f0f0f0f0f,4,[0,1,3]),(0x00ff00ff00ff00ff,4,[0,1,2]),(0xaaaaaaaaaaaaaaaa,3,[1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_Y : ∀ q ∈ s18_Z, SliceN true s18_R s18_T q := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s18_B s3_B s3_L rfl,mkSlice (w := 0) s18_B s6_B s6_L rfl,mkSlice (w := 0) s18_B s7_B s7_L rfl,phaseSlice (w := 1) (flip := true) s2_B s2_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (2,[(2,1,2)]))) (RN (RL (0,[(3,0,1)])) (RL (2,[(2,0,2)])))) (RN (RN (RL (2,[])) (RL (3,[]))) (RL (0,[(1,1,2)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(3,1,2)]))) (RL (0,[(1,0,1)]))) (RN (RN (RL (1,[(1,1,2)])) (RL (2,[(1,0,2)]))) (RL (2,[(1,1,2)])))))
def s18_t : Tabs := (13,42,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (10,9))) (RL (15,11))) (RN (RN (RL (8,0)) (RL (4,9))) (RL (2,9)))) (RN (RN (RN (RL (4,0)) (RL (8,3))) (RL (6,9))) (RN (RL (5,3)) (RL (15,9))))) (RN (RN (RN (RN (RL (1,3)) (RL (10,13))) (RL (1,13))) (RN (RL (8,9)) (RL (5,0)))) (RN (RN (RN (RL (12,13)) (RL (7,11))) (RL (6,13))) (RN (RL (7,13)) (RL (8,11)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (10,3))) (RL (5,13))) (RN (RN (RL (1,9)) (RL (15,3))) (RL (4,13)))) (RN (RN (RN (RL (6,3)) (RL (1,11))) (RL (4,3))) (RN (RL (15,13)) (RL (12,9))))) (RN (RN (RN (RN (RL (2,3)) (RL (10,11))) (RL (7,9))) (RN (RL (2,11)) (RL (8,13)))) (RN (RN (RN (RL (7,3)) (RL (6,11))) (RL (2,13))) (RN (RL (5,9)) (RL (6,0))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s18_D1 : BTree StP := BL []
theorem s18_I1 : LevelNT true s18_T 1 s18_D1 := levelEmpty
abbrev s18_L2 {xs} := LL (xs := xs) s18_B s18_W s18_I1
noncomputable def s18_G2x0 : List StP := [([c2,w51,c3],[1,3,4,10,19,24,25])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_G2x0_o : K true s18_T s18_t 1 s18_D1 s18_G2x0 = true := rfl
noncomputable def s18_D2 : BTree StP := (BL s18_G2x0)
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := (s18_L2 s18_G2x0_o)
abbrev s18_L3 {xs} := LL (xs := xs) s18_B s18_W s18_I2
noncomputable def s18_G3x0 : List StP := [([c2,a1,q9,c3],[2,4,5,6,10,21,47]),([c2,a1,d1,c3],[1,2,3,4,5,6,8,10,20]),([c2,a3,r1,c3],[1,2,3,5,6,10,19,21,22,46]),([j7,c2,a3,c3],[1,2,3,4,5,6,10,18,23,24,43]),([c2,m3,a3,c3],[1,2,4,5,6,8,10,15,20]),([c2,v4,a3,c3],[1,2,3,4,5,10,19,20,22,25,26,0]),([w15,a1,a3,c3],[1,2,3,4,5,6,7,8,10,15,16,19,20]),([a1,w42,a3,c3],[1,2,3,4,5,6,8,9,18,23]),([m3,a0,a3,u2],[1,2,3,4,5,8,10,16,19,26]),([v1,a1,a3,c3],[1,2,3,4,5,6,10,15,16,19,20,46]),([a1,y1,a3,c3],[1,2,3,4,5,6,8,9,10,13,25]),([a1,a0,w50,c3],[1,2,4,5,6,8,9,10,15,19,25]),([a1,a0,w51,c3],[1,3,4,5,8,10,16,19,24,26,0]),([w16,a1,a3,c3],[1,2,3,5,6,8,10,15,16,18,20,25,28]),([j7,m1,a1,p6],[1,2,3,9,10,13,18,24]),([j7,c2,p6,a4],[1,2,3,4,9,10,12,13,18,24,27,31]),([m3,a0,a3,r4],[1,2,3,4,5,8,10,15,16,19]),([a1,a0,0xf3f2f3f2f3f2f3f2,a4],[1,2,3,4,5,6,9,10,11,12,20]),([a1,a0,w50,a4],[1,2,3,4,5,6,9,10,11,12,15,19])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_G3x0_o : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
noncomputable def s18_D3 : BTree StP := (BL s18_G3x0)
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (s18_L3 s18_G3x0_o)
abbrev s18_L4 {xs} := LL (xs := xs) s18_B s18_W s18_I3
noncomputable def s18_G4x0 : List StP := [([c2,a1,a3,c3],[1,2,3,4,5,6,8,10,15,16,18,19,20,43,45,46,0]),([a1,a0,a3,r1,c3],[1,3,5,6,7,8,9,10,15,16,19,20,23,26,43,48,0]),([j7,a1,a0,a3,c3],[1,3,5,7,8,9,10,15,18,23,26,27,43,46,0]),([m3,a1,a0,a3,c3],[1,2,4,5,8,9,10,15,43,45,0]),([a1,a0,a3,c3,u2],[1,3,4,5,6,8,9,10,15,16,19,25,0]),([w2,a1,a0,a3,c3],[1,2,4,5,6,8,9,10,15,25,26,46,0]),([v4,a1,a0,a3,c3],[1,3,4,5,8,9,10,15,16,19,26,43,45,46,0]),([a1,a0,a3,c3,w55],[1,4,5,6,8,10,16,18,20,28,49,50,0]),([u9,a1,a0,a3,c3],[1,4,5,7,8,10,15,18,19,43,46,51]),([m1,a1,a3,p6],[1,2,3,4,5,7,9,10,11,13,18,22,26,43,50,52,0]),([j7,m1,a1,a0,a3],[1,2,3,5,7,8,9,10,15,18,26,27,0]),([m1,a1,a0,a3,r1],[1,2,3,5,6,7,8,9,10,13,15,16,19,26,48]),([c2,a0,a3,r1,a4],[1,2,3,4,5,6,9,10,12,16,19,22,26,30,31,44,48,0]),([w15,a1,a0,a3,a4],[1,2,3,4,5,6,7,8,9,10,12,16,19,31,32,48,0]),([0x00fa00fa00fa00fa,a1,a0,a3,a4],[1,2,3,5,6,8,9,10,11,12,13,14,17,28,29,44]),([a1,a0,w42,a3,a4],[1,2,3,4,5,6,7,8,10,12,18,33,0]),([0x0202020202020202,a1,a0,a3,a4],[1,2,3,4,5,6,10,12,13,15,18,31,48]),([a1,a0,a3,a4,0xff0aff0aff0aff0a],[1,2,3,5,8,10,11,14,17,18,19,27,30,34,44]),([0x000a000a000a000a,a1,a0,a3,a4],[1,2,3,5,8,9,10,12,15,16,17,18,27,30]),([j7,a0,a8,a3,a4],[1,2,3,4,5,6,7,9,10,12,18,23,26,27,33,35]),([j7,c2,a0,a3,a4],[1,2,3,4,5,6,7,9,10,12,18,26,27,31,43,0]),([j7,a1,a0,p6,a4],[1,3,5,7,8,9,10,13,14,15,18,26,27,35,43,0]),([j7,a1,a0,a4,u3],[1,2,3,5,8,10,14,15,16,17,18,26,27,28,45,55]),([a1,a0,a3,r4,c3],[1,3,5,8,9,10,11,15,16,19,37,43,0]),([v1,a1,a0,a3,a4],[1,2,3,4,5,6,8,9,10,11,12,16,19,43,44,0]),([0x0f0a0f0a0f0a0f0a,a1,a0,a3,a4],[1,2,3,5,7,8,10,11,14,15,18,26,27,34]),([a1,a0,y1,a3,a4],[1,2,3,4,5,6,8,9,10,11,12,13,38,39,43,0]),([w2,a1,a0,a3,a4],[1,2,3,4,5,6,8,9,10,11,12,15,39,44,0]),([a1,a0,a3,0xf0faf0faf0faf0fa,a4],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,18,19]),([p3,a1,a0,a3,c3],[1,3,5,8,9,10,11,12,14,15,25,26,40,43,0]),([p3,a1,a0,a3,u3],[1,2,3,5,9,10,11,12,14,16,17,18,26,29,41,44]),([0xa8a8a8a8a8a8a8a8,a1,a0,a3,a4],[1,2,3,4,5,8,9,10,13,14,15,18,33]),([c2,a1,a3,p6,a4],[1,2,3,4,5,8,9,10,12,13,14,15,18,22,31,44,0]),([a1,a0,a3,a4,w55],[1,3,4,5,6,8,10,12,13,15,16,18,28,29,42,50]),([0x00fc00fc00fc00fc,a1,a0,a3,a4],[1,3,4,5,6,8,9,10,13,14,17,18,19,28,29,38,44]),([0x0e0e0e0e0e0e0e0e,a1,a0,a3,a4],[1,2,3,4,5,7,8,10,12,14,15,18,33]),([0x00ee00ee00ee00ee,a1,a0,a3,a4],[1,2,3,4,5,6,8,9,10,11,13,14,17,26]),([c2,a1,a3,a4,c3],[1,2,3,4,5,6,8,10,12,14,15,29,37,39,42,45,46,53]),([m3,a1,a0,a3,a4],[1,2,3,4,5,8,9,10,14,15,39,43,0]),([a1,a0,a3,c3,u3],[1,3,4,5,10,11,12,15,16,18,20,28,39,40,43,49,0]),([u9,a1,a0,a3,a4],[1,3,4,5,7,8,10,12,14,15,18,19,32,43,46,51]),([a1,a0,q9,a4],[1,2,3,4,5,6,8,9,10,12,17,20,29,30,31,36,48]),([c2,a1,a0,q9,a4],[2,4,5,6,8,9,10,12,29,30,31,47,0]),([c2,a1,a0,d1,a4],[1,2,3,4,5,6,8,9,10,12,31,39,48,0]),([a1,a0,a3,a4,d6],[1,2,3,4,5,6,8,9,10,11,14,16,17,19,38]),([a1,a0,a3,q9,a4],[1,2,3,4,5,7,9,10,12,14,15,16,19,29,30,31]),([0xaaa0aaa0aaa0aaa0,a1,a0,a3,a4],[1,2,3,5,6,8,9,10,11,14,15,16,17,18]),([w16,a1,a0,a3,a4],[1,2,3,5,6,8,10,11,12,14,16,18,28,32,38,42,43,49,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_G4x0_o : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
noncomputable def s18_D4 : BTree StP := (BL s18_G4x0)
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (s18_L4 s18_G4x0_o)
abbrev s18_L5 {xs} := LL (xs := xs) s18_B s18_W s18_I4
noncomputable def s18_G5x0 : List StP := [([a1,a0,a3,c3],[1,3,4,5,6,7,8,9,10,15,16,18,19,43,45,46,0]),([m1,a1,a0,a3],[1,2,3,4,5,6,7,8,9,10,11,13,15,16,18,19,26,43,45,52,0]),([a1,a0,a3,r1,a4],[1,2,3,5,6,7,8,9,10,13,14,15,16,17,18,19,26,29,43,44,45,48,53,54,0]),([j7,a1,a0,a3,a4],[1,2,3,5,7,8,9,10,14,15,18,26,27,43,44,45,53,55,0]),([a1,a0,a3,a4,r4],[1,2,3,5,7,8,9,10,11,13,14,15,16,17,18,19,34,36,43,44,45,53,0]),([p3,a1,a0,a3,a4],[1,2,3,5,7,8,9,10,11,12,13,14,17,36,43,44,45,53,0]),([a1,a0,a3,p6,a4],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,43,44,45,50,53,0]),([a1,a0,a8,a3,a4],[1,2,3,4,5,6,8,9,10,12,13,14,15,16,17,18,19,33,36,43,44,45,53,0]),([a1,a0,a3,a4,c3],[1,3,4,5,6,7,8,10,11,12,14,15,17,39,42,43,44,45,46,53,0]),([c2,a1,a0,a3,a4],[1,2,3,4,5,6,8,9,10,12,16,17,18,19,31,36,43,44,45,53,0]),([a1,a0,a3,a4,u3],[1,2,3,4,5,7,10,11,14,15,16,17,18,26,28,29,30,43,44,45,49,53,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_G5x0_o : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := rfl
noncomputable def s18_D5 : BTree StP := (BL s18_G5x0)
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (s18_L5 s18_G5x0_o)
abbrev s18_L6 {xs} := LL (xs := xs) s18_B s18_W s18_I5
noncomputable def s18_G6x0 : List StP := [([a1,a0,a3,a4],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,43,44,45,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_G6x0_o : K true s18_T s18_t 5 s18_D5 s18_G6x0 = true := rfl
noncomputable def s18_D6 : BTree StP := (BL s18_G6x0)
theorem s18_I6 : LevelNT true s18_T 6 s18_D6 := (s18_L6 s18_G6x0_o)
theorem s18_L : LowN true s18_R s18_T 7 := lowSearchT s18_B s18_I6 0 rfl
def s19_T : Nat := 0x40aa40aa40aa40aa
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,1,9)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0xcccccccccccccccc,4,[0,2,3]) := mkSlice (w := 2) s19_B s5_B s5_L rfl
theorem s19_L : LowN true s19_R s19_T 5 := lowProjected (k := 4) s19_B s19_slice (by decide)
def s20_T : Nat := 0x5c6e5c6e5c6e5c6e
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x3333333333333333,4,[0,2,3]),(0xf0f0f0f0f0f0f0f0,4,[0,1,3]),(0x00ff00ff00ff00ff,4,[0,1,2]),(0xff00ff00ff00ff00,3,[0,1,2]),(0xaaaaaaaaaaaaaaaa,3,[1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_Y : ∀ q ∈ s20_Z, SliceN true s20_R s20_T q := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s20_B s5_B s5_L rfl,mkSlice (w := 4) s20_B s6_B s6_L rfl,mkSlice (w := 0) s20_B s8_B s8_L rfl,mkSlice (w := 8) s20_B s9_B s9_L rfl,phaseSlice (w := 1) (flip := true) s4_B s4_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (2,[(2,1,2)]))) (RN (RL (3,[])) (RL (2,[(0,0,2)])))) (RN (RN (RL (2,[])) (RL (1,[(3,1,2)]))) (RL (2,[(0,1,2)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(3,0,1)]))) (RN (RL (0,[(0,1,2)])) (RL (0,[(1,0,1)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (4,[]))) (RL (0,[(3,1,2)])))))
def s20_t : Tabs := (14,42,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (3,8))) (RL (2,8))) (RN (RN (RL (2,7)) (RL (3,15))) (RL (6,8)))) (RN (RN (RN (RL (12,8)) (RL (14,15))) (RL (5,13))) (RN (RL (1,9)) (RL (6,4))))) (RN (RN (RN (RN (RL (5,7)) (RL (10,15))) (RL (5,9))) (RN (RL (1,8)) (RL (6,0)))) (RN (RN (RN (RL (5,4)) (RL (5,15))) (RL (2,9))) (RN (RL (2,4)) (RL (10,9)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (10,0))) (RL (10,8))) (RN (RN (RL (12,4)) (RL (11,9))) (RL (12,0)))) (RN (RN (RN (RL (1,4)) (RL (3,0))) (RL (1,13))) (RN (RL (6,15)) (RL (11,13))))) (RN (RN (RN (RN (RL (6,7)) (RL (2,15))) (RL (11,15))) (RN (RL (12,13)) (RL (5,0)))) (RN (RN (RN (RL (3,7)) (RL (11,7))) (RL (3,9))) (RN (RL (1,7)) (RL (12,15))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
abbrev s20_L3 {xs} := LL (xs := xs) s20_B s20_W s20_I2
noncomputable def s20_G3x0 : List StP := [([m3,a1,a0,j3],[1,2,4,8,13,22,24,26,27]),([a1,j3,0xfcccfcccfcccfccc,c3],[1,2,4,8,9,11,17,23,25,46]),([a1,w46,a3,c3],[1,2,3,4,6,8,9,11,13,17,23,25]),([a1,w45,a3,c3],[1,2,8,9,11,13,15,17,22,23,25,29])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_G3x0_o : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
noncomputable def s20_D3 : BTree StP := (BL s20_G3x0)
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (s20_L3 s20_G3x0_o)
abbrev s20_L4 {xs} := LL (xs := xs) s20_B s20_W s20_I3
noncomputable def s20_G4x0 : List StP := [([a1,a0,j3,c3],[1,2,4,5,8,9,11,13,17,22,23,24,25,46,47,48,49,50,0]),([u9,a1,a0,c3],[1,4,5,8,9,13,16,17,22,23,24,25,26,46,48,50,51]),([m3,a1,a0,a3,c3],[1,2,4,5,6,8,10,11,13,17,24,25,26,28,0]),([v4,a1,a0,a3,c3],[1,3,4,5,6,8,10,13,17,22,24,25,28,47]),([f2,a1,a0,a3,c3],[1,2,5,6,7,8,10,11,13,17,21,23,25,43,46,0]),([a1,a0,j3,a3,c3],[1,2,4,6,8,11,13,17,19,21,23,28,43,46,48]),([j8,a1,a0,a3,c3],[1,2,5,7,8,9,10,11,13,17,22,23,43,52,0]),([m1,f2,a1,a0,a3],[1,2,3,5,6,7,8,10,11,13,15,17,21]),([m1,j8,a1,a0,a3],[1,2,3,5,7,8,9,10,11,13,16,17,19,22,29]),([a1,a0,w46,a3,a4],[1,2,3,4,5,6,7,8,9,11,13,14,21,30,0]),([0x2020202020202020,a1,a0,a3,a4],[1,2,3,4,6,7,8,9,11,13,14,15,16,17,21,52]),([f2,a0,a8,a3,a4],[1,2,3,4,5,6,7,9,10,11,13,21,23,31]),([c2,f2,a0,a3,a4],[1,2,3,4,5,6,7,9,10,11,13,15,17,21,27,32,43]),([f2,a0,a3,a4,r4],[1,2,3,6,7,8,10,11,15,21,33,44]),([p3,f2,a0,a3,a4],[1,2,3,5,6,7,8,10,11,12,14,15,17,26,34,44,55]),([w14,f2,a1,a0,a4],[1,2,5,6,8,9,10,11,13,15,16,17,21,31,43]),([a1,a0,w45,a3,a4],[1,2,4,5,7,8,9,10,11,13,14,15,19,22,29,52,0]),([c2,j8,a0,a3,a4],[1,2,3,4,5,7,9,10,11,13,14,17,19,22,29,44]),([p3,j8,a0,a3,a4],[1,2,3,5,7,8,9,10,11,12,14,16,17,29,34,35,36]),([a1,a0,w48,a4],[1,2,3,5,8,9,11,12,13,16,17,18,19,20,21,22,37,47,54,55]),([v1,a1,a0,a3,a4],[1,2,3,4,5,8,9,10,11,12,13,14,15,19,22,27,38,43,47]),([a1,a0,w48,a3,a4],[1,2,3,6,7,8,11,12,13,15,17,21]),([a1,a0,y1,a3,a4],[1,2,3,4,5,8,9,10,12,13,14,16,39,40,41,43,47]),([a1,a0,0xf050f050f050f050,a3,a4],[1,2,3,7,8,9,10,11,12,13,14,16,17,19,20,21,29]),([0x8a8a8a8a8a8a8a8a,a1,a0,a3,a4],[1,2,3,5,7,8,10,13,15,16,17,21,28,42]),([a1,a0,0xe0e0e0e0e0e0e0e0,a3,a4],[1,2,3,4,6,7,8,11,13,14,15,17,21]),([a1,a0,j3,a4],[1,2,4,5,8,9,11,12,13,14,16,17,18,20,22,40,42,46,47,48,49]),([m3,a1,a0,a3,a4],[1,2,3,4,5,6,8,10,11,13,15,17,27,28,34,40,41,42,43]),([a1,a0,j3,a3,a4],[1,2,3,4,6,8,11,13,14,15,17,19,21,28,43,46,48]),([a1,a0,d1,a4],[1,2,4,5,6,8,9,10,11,13,14,15,16,17,18,20,29,37,40,42,52]),([c2,a1,a0,q9,a4],[2,4,5,6,8,9,10,13,14,15,16,17,27,38,41,52]),([a1,a0,d1,a3,a4],[1,2,3,4,7,8,10,11,13,14,17,19,22,28,29]),([c2,a1,a0,d1,a4],[1,2,4,5,8,9,10,13,14,15,17,27,38,40,42,56]),([0xaa0aaa0aaa0aaa0a,a1,a0,a3,a4],[1,2,3,5,7,8,9,10,13,15,17,20,21,22,42]),([a1,a0,0xccfcccfcccfcccfc,a3,a4],[1,2,3,5,7,8,9,11,13,14,15,21,22,29,40,43,47])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_G4x0_o : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
noncomputable def s20_D4 : BTree StP := (BL s20_G4x0)
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (s20_L4 s20_G4x0_o)
abbrev s20_L5 {xs} := LL (xs := xs) s20_B s20_W s20_I4
noncomputable def s20_G5x0 : List StP := [([a1,a0,a3,c3],[1,2,4,5,6,7,8,9,10,11,13,17,21,22,23,24,25,43,45,46,47,0]),([m1,a1,a0,a3],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,19,21,22,43,45,53,0]),([f2,a1,a0,a3,a4],[1,2,3,5,6,7,8,10,11,13,15,17,18,21,43,44,45,47,54,55,0]),([j8,a1,a0,a3,a4],[1,2,3,5,7,8,9,10,11,13,16,17,18,19,20,21,22,29,43,44,45,47,52,54,0]),([a1,a0,a3,a4,r4],[1,2,3,5,8,10,11,12,13,15,16,18,19,20,21,22,24,35,37,43,44,45,47,54,0]),([p3,a1,a0,a3,a4],[1,2,3,5,8,10,12,13,14,15,16,17,18,20,34,35,37,43,44,45,47,54,0]),([w14,a1,a0,a3,a4],[1,2,3,4,5,7,8,9,10,11,12,13,14,16,17,18,20,21,42,43,44,45,47,54,0]),([a1,a0,a8,a3,a4],[1,2,3,4,5,8,9,10,13,14,16,19,20,21,22,24,31,37,42,43,44,45,47,54,0]),([a1,a0,a3,a4,c3],[1,2,4,5,6,7,8,9,12,13,14,17,18,20,40,41,42,43,44,45,46,47,54,0]),([c2,a1,a0,a3,a4],[1,2,3,4,5,8,9,10,13,14,15,17,18,19,20,21,22,27,29,37,38,43,44,45,47,54,0]),([q1,a1,a0,a3,a4],[1,2,3,4,5,7,8,11,12,13,17,18,20,21,22,43,44,45,47,54,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_G5x0_o : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
noncomputable def s20_D5 : BTree StP := (BL s20_G5x0)
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (s20_L5 s20_G5x0_o)
abbrev s20_L6 {xs} := LL (xs := xs) s20_B s20_W s20_I5
noncomputable def s20_G6x0 : List StP := [([a1,a0,a3,a4],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,43,44,45,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_G6x0_o : K true s20_T s20_t 5 s20_D5 s20_G6x0 = true := rfl
noncomputable def s20_D6 : BTree StP := (BL s20_G6x0)
theorem s20_I6 : LevelNT true s20_T 6 s20_D6 := (s20_L6 s20_G6x0_o)
theorem s20_L : LowN true s20_R s20_T 7 := lowSearchT s20_B s20_I6 0 rfl
def s21_T : Nat := 0xc0e2c0e2c0e2c0e2
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3]) := phaseSlice (w := 1) (flip := true) s2_B s2_L rfl
theorem s21_L : LowN true s21_R s21_T 4 := lowProjected (k := 3) s21_B s21_slice (by decide)
def s22_T : Nat := 0xeac8eac8eac8eac8
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := []
theorem s22_Y : ∀ q ∈ s22_Z, SliceN true s22_R s22_T q := by simp [s22_Z]
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s22_t : Tabs := (0,13,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RL (6,4)) (RL (3,5))) (RN (RL (9,12)) (RL (6,10)))) (RN (RN (RL (3,0)) (RL (6,12))) (RL (3,10)))) (RN (RN (RN (RL (3,1)) (RL (6,0))) (RL (6,2))) (RN (RN (RL (3,2)) (RL (9,1))) (RL (9,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s22_D2 : BTree StP := BL []
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := levelEmpty
abbrev s22_L3 {xs} := LL (xs := xs) s22_B s22_W s22_I2
noncomputable def s22_G3x0 : List StP := [([a1,a0,a3,a4],[1,2,3,4,5,6,7,8,9,10,11,12,13])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_G3x0_o : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := rfl
noncomputable def s22_D3 : BTree StP := (BL s22_G3x0)
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (s22_L3 s22_G3x0_o)
theorem s22_L : LowN true s22_R s22_T 4 := lowSearchT s22_B s22_I3 0 rfl
def s23_T : Nat := 0xff6eff6eff6eff6e
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3]) := mkSlice (w := 4) s23_B s7_B s7_L rfl
theorem s23_L : LowN true s23_R s23_T 5 := lowProjected (k := 4) s23_B s23_slice (by decide)
def s24_T : Nat := 0xdc5cdc5cdc5cdc5c
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,7,15)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x00ff00ff00ff00ff,3,[0,1,2]) := mkSlice (w := 0) s24_B s9_B s9_L rfl
theorem s24_L : LowN true s24_R s24_T 4 := lowProjected (k := 3) s24_B s24_slice (by decide)
def s25_T : Nat := 0xffe2ffe2ffe2ffe2
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x00ff00ff00ff00ff,3,[0,1,2]) := mkSlice (w := 0) s25_B s10_B s10_L rfl
theorem s25_L : LowN true s25_R s25_T 4 := lowProjected (k := 3) s25_B s25_slice (by decide)
def s26_T : Nat := 0xff62ff62ff62ff62
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3]) := mkSlice (w := 4) s26_B s7_B s7_L rfl
theorem s26_L : LowN true s26_R s26_T 5 := lowProjected (k := 4) s26_B s26_slice (by decide)
def s27_T : Nat := 0x62e262e262e262e2
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,7,15)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3]) := mkSlice (w := 4) s27_B s8_B s8_L rfl
theorem s27_L : LowN true s27_R s27_T 5 := lowProjected (k := 4) s27_B s27_slice (by decide)
def s28_T : Nat := 0x50c050c050c050c0
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,4,12)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3]) := mkSlice (w := 4) s28_B s9_B s9_L rfl
theorem s28_L : LowN true s28_R s28_T 4 := lowProjected (k := 3) s28_B s28_slice (by decide)
def s29_T : Nat := 0xeac8ff88eac8ff88
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,18,22),(3,0,8),(4,6,22)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4]) := mkSlice (w := 4) s29_B s16_B s16_L rfl
theorem s29_L : LowN true s29_R s29_T 6 := lowProjected (k := 5) s29_B s29_slice (by decide)
def s30_T : Nat := 0xdc5cff6edc5cff6e
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,1,17)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4]),(0x00ff00ff00ff00ff,7,[0,1,2,4]),(0x3333333333333333,5,[0,2,3,4]),(0x0000ffff0000ffff,5,[0,1,2,3]),(0xffff0000ffff0000,4,[0,1,2,3]),(0x000000ff000000ff,4,[0,1,2]),(0x1111111111111111,3,[2,3,4]),(0x00ff000000ff0000,3,[0,1,2]),(0x0000f0f00000f0f0,4,[0,1,3]),(0x5555555555555555,4,[1,2,3,4]),(0x3030303030303030,4,[0,3,4]),(0x0033003300330033,4,[0,2,4]),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4]),(0xa0a0a0a0a0a0a0a0,3,[1,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_Y : ∀ q ∈ s30_Z, SliceN true s30_R s30_T q := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 4) s30_B s18_B s18_L rfl,mkSlice (w := 0) s30_B s20_B s20_L rfl,mkSlice (w := 0) s30_B s13_B s13_L rfl,mkSlice (w := 0) s30_B s23_B s23_L rfl,mkSlice (w := 16) s30_B s24_B s24_L rfl,mkSlice (w := 0) s30_B s8_B s8_L rfl,mkSlice (w := 0) s30_B s1_B s1_L rfl,mkSlice (w := 16) s30_B s9_B s9_L rfl,mkSlice (w := 4) s30_B s7_B s7_L rfl,mkSlice (w := 0) s30_B s11_B s11_L rfl,mkSlice (w := 4) s30_B s3_B s3_L rfl,mkSlice (w := 0) s30_B s5_B s5_L rfl,phaseSlice (w := 1) (flip := true) s12_B s12_L rfl,phaseSlice (w := 5) (flip := true) s2_B s2_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,0,3),(3,4,1)]))) (RN (RL (1,[(2,0,1),(3,1,3)])) (RL (1,[(2,1,3),(1,4,0)])))) (RN (RN (RL (0,[(1,1,3),(2,0,1)])) (RL (0,[(1,0,3),(0,4,1)]))) (RL (0,[(1,0,1),(1,4,3)])))) (RN (RN (RN (RL (1,[(1,1,3),(0,4,2),(3,1,3)])) (RL (0,[(1,0,3),(3,1,3)]))) (RL (1,[(1,0,3),(2,4,1)]))) (RN (RN (RL (2,[(1,2,3)])) (RL (1,[(3,0,3),(1,1,3)]))) (RL (0,[(3,0,3),(1,4,2)]))))) (RN (RN (RN (RN (RL (1,[(1,1,3),(3,1,3)])) (RL (0,[(0,0,3),(1,0,3)]))) (RL (9,[]))) (RN (RN (RL (0,[(2,0,1),(1,1,3)])) (RL (0,[(3,1,3),(0,0,3)]))) (RL (1,[(3,0,1),(2,0,1)])))) (RN (RN (RN (RL (1,[(1,0,3),(2,4,1),(1,1,3)])) (RL (0,[(1,1,3),(1,0,3)]))) (RL (1,[(2,0,1),(1,0,1)]))) (RN (RN (RL (5,[(0,0,2)])) (RL (1,[(0,1,3),(1,4,0)]))) (RL (1,[(3,0,1),(3,4,2)])))))) (RN (RN (RN (RN (RN (RL (1,[(1,1,3)])) (RL (0,[(0,0,3),(1,4,1)]))) (RN (RL (0,[(0,0,1)])) (RL (1,[(1,0,1)])))) (RN (RN (RL (0,[(0,0,3),(1,4,1),(3,1,3)])) (RL (1,[(2,0,3),(3,0,3)]))) (RL (0,[(2,0,1),(2,4,3)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(1,0,3),(0,0,3)]))) (RL (0,[(1,0,1),(0,0,1)]))) (RN (RN (RL (0,[(3,1,3),(1,4,0)])) (RL (1,[(0,0,1),(1,4,3)]))) (RL (1,[(1,0,1),(3,4,3)]))))) (RN (RN (RN (RN (RL (3,[(0,1,2)])) (RL (1,[(0,0,3),(1,1,3)]))) (RL (0,[(2,0,1),(0,4,3)]))) (RN (RN (RL (8,[])) (RL (0,[(3,0,3),(1,4,2),(3,1,3)]))) (RL (0,[(0,0,1),(1,4,3)])))) (RN (RN (RN (RL (0,[(3,0,3),(1,4,1),(3,1,3)])) (RL (0,[(3,1,3),(3,0,3)]))) (RL (0,[(1,0,3)]))) (RN (RN (RL (0,[(3,1,3),(1,0,1)])) (RL (1,[(0,0,1),(3,4,3)]))) (RL (0,[(3,0,1),(3,4,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(0,0,3)]))) (RN (RL (2,[(3,0,1)])) (RL (0,[(0,0,3),(3,4,1)])))) (RN (RN (RL (0,[(1,1,3),(1,0,1)])) (RL (1,[(2,0,3),(1,4,1)]))) (RL (0,[(1,0,3),(2,4,1)])))) (RN (RN (RN (RL (0,[(1,1,3),(0,0,1)])) (RL (0,[(1,0,3),(1,1,3)]))) (RL (2,[(3,0,1),(1,0,2)]))) (RN (RN (RL (0,[(3,1,3),(3,4,0)])) (RL (0,[(3,0,3),(1,1,3)]))) (RL (1,[(2,0,1),(3,4,3)]))))) (RN (RN (RN (RN (RL (1,[(3,1,3),(1,1,3)])) (RL (0,[(1,1,3),(0,0,3)]))) (RL (0,[(2,0,1),(3,0,1)]))) (RN (RN (RL (0,[(2,0,1),(3,1,3)])) (RL (1,[(3,1,3),(2,0,3)]))) (RL (11,[])))) (RN (RN (RN (RL (0,[(2,0,3),(1,4,1),(1,1,3)])) (RL (1,[(1,0,3),(3,1,3)]))) (RL (0,[(2,0,1),(1,4,3)]))) (RN (RN (RL (1,[(3,1,3),(3,4,0)])) (RL (0,[(0,1,3),(3,4,0)]))) (RL (0,[(3,0,1),(1,4,3)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,3),(2,0,3)]))) (RL (0,[(2,0,1)]))) (RN (RN (RL (0,[(3,1,3),(1,4,2),(1,1,3)])) (RL (0,[(2,0,3),(1,1,3)]))) (RL (0,[(3,0,1),(0,0,1)])))) (RN (RN (RN (RL (1,[(1,1,3),(0,4,0)])) (RL (0,[(2,0,3),(3,0,3)]))) (RL (1,[(1,0,1),(2,0,1)]))) (RN (RN (RL (0,[(3,1,3),(3,0,1)])) (RL (0,[(3,0,1),(0,4,3)]))) (RL (1,[(3,0,1)]))))) (RN (RN (RN (RN (RL (2,[(0,1,3)])) (RL (0,[(0,0,3),(1,1,3)]))) (RL (0,[(2,0,1),(1,4,2)]))) (RN (RN (RL (0,[(2,0,1),(1,4,2),(3,1,3)])) (RL (1,[(3,0,3),(1,4,1)]))) (RL (1,[(3,0,3)])))) (RN (RN (RN (RL (0,[(1,0,1),(1,1,3)])) (RL (1,[(1,0,1),(1,4,3)]))) (RL (0,[(3,0,3)]))) (RN (RN (RL (0,[(3,1,3),(2,0,1)])) (RL (1,[(2,1,3)]))) (RL (0,[(0,0,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(3,0,1),(2,4,3)]))) (RN (RL (1,[(2,0,1),(3,4,2),(3,1,3)])) (RL (0,[(3,0,3),(3,4,1)])))) (RN (RN (RL (0,[(1,0,1),(3,1,3)])) (RL (1,[(2,0,3)]))) (RL (0,[(2,1,3)])))) (RN (RN (RN (RL (0,[(1,1,3),(2,4,0)])) (RL (2,[(3,1,3)]))) (RL (1,[(2,0,1),(2,4,3)]))) (RN (RN (RL (5,[])) (RL (0,[(3,0,3),(3,1,3)]))) (RL (0,[(2,0,1),(3,4,3)]))))) (RN (RN (RN (RN (RL (0,[(3,1,3),(1,1,3)])) (RL (0,[(1,1,3),(2,0,3)]))) (RL (1,[(2,0,1),(3,4,2)]))) (RN (RN (RL (1,[(2,0,1),(1,1,3)])) (RL (0,[(3,1,3),(2,0,3)]))) (RL (10,[])))) (RN (RN (RN (RL (0,[(1,0,3),(2,4,1),(1,1,3)])) (RL (1,[(1,1,3),(1,0,3)]))) (RL (0,[(2,0,1),(3,4,2)]))) (RN (RN (RL (0,[(3,1,3),(1,0,1),(0,0,1)])) (RL (0,[(0,0,1),(0,4,3)]))) (RL (0,[(3,0,1),(1,4,2)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,1,3)])) (RL (0,[(1,0,1),(0,4,3)]))) (RN (RL (0,[(1,0,1)])) (RL (1,[(1,0,1),(2,4,3)])))) (RN (RN (RL (0,[(3,1,3),(1,4,2)])) (RL (1,[(1,1,3),(2,0,3)]))) (RL (0,[(2,0,3),(1,4,1)])))) (RN (RN (RN (RL (0,[(1,1,3),(3,0,1)])) (RL (0,[(2,0,3),(1,0,3)]))) (RL (0,[(1,0,1),(2,0,1)]))) (RN (RN (RL (0,[(3,1,3),(0,0,1)])) (RL (1,[(0,1,3)]))) (RL (0,[(3,0,1)]))))) (RN (RN (RN (RN (RL (5,[(0,1,2)])) (RL (0,[(0,0,3),(3,1,3)]))) (RL (0,[(2,0,1),(2,1,3)]))) (RN (RN (RL (0,[(2,0,1),(1,4,2),(1,1,3)])) (RL (0,[(3,0,3),(1,4,2),(1,1,3)]))) (RL (1,[(1,0,3),(0,4,2)])))) (RN (RN (RN (RL (1,[(3,1,3)])) (RL (1,[(3,1,3),(1,0,3)]))) (RL (0,[(0,0,1),(2,4,3)]))) (RN (RN (RL (1,[(3,1,3),(1,0,1)])) (RL (0,[(0,0,1),(3,0,1)]))) (RL (1,[(3,0,1),(3,4,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(1,1,3)])) (RL (1,[(0,0,3),(1,4,1)]))) (RN (RL (2,[(1,0,2)])) (RL (1,[(2,1,3),(3,4,0)])))) (RN (RN (RL (1,[(1,1,3),(1,0,1)])) (RL (0,[(3,0,3),(0,0,3)]))) (RL (1,[(2,0,1),(1,4,3)])))) (RN (RN (RN (RL (0,[(1,1,3),(0,4,0)])) (RL (1,[(1,0,3),(0,4,2),(3,1,3)]))) (RL (2,[(1,0,2),(3,0,1)]))) (RN (RN (RL (1,[(3,1,3),(1,4,0)])) (RL (1,[(0,0,1)]))) (RL (0,[(1,0,1),(3,4,3)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(1,1,3),(0,0,3)]))) (RL (0,[(3,0,3),(1,4,1)]))) (RN (RN (RL (1,[(2,0,1),(3,4,2),(1,1,3)])) (RL (1,[(2,0,3),(3,1,3)]))) (RL (1,[(1,0,3)])))) (RN (RN (RN (RL (1,[(1,1,3),(2,4,0)])) (RL (0,[(3,1,3),(1,0,3)]))) (RL (0,[(2,1,3),(3,4,0)]))) (RN (RN (RL (1,[(1,0,1),(3,1,3)])) (RL (1,[(0,1,3),(3,4,0)]))) (RL (1,[(3,0,1),(1,4,3)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,1,3),(3,1,3)])) (RL (0,[(0,0,3),(3,0,3)]))) (RL (1,[(2,0,1)]))) (RN (RN (RL (1,[(1,1,3),(2,0,1)])) (RL (0,[(2,0,3),(3,1,3)]))) (RL (0,[(3,0,1),(2,0,1)])))) (RN (RN (RN (RL (7,[])) (RL (0,[(1,1,3),(3,0,3)]))) (RL (0,[(2,0,1),(1,0,1)]))) (RN (RN (RL (3,[(0,0,2)])) (RL (0,[(0,1,3),(1,4,0)]))) (RL (12,[]))))) (RN (RN (RN (RN (RL (1,[(1,1,3),(0,4,2)])) (RL (13,[]))) (RL (1,[(2,0,1),(3,0,1)]))) (RN (RN (RL (0,[(3,1,3),(3,4,2)])) (RL (1,[(1,1,3),(3,0,3)]))) (RL (0,[(0,0,1),(3,4,3)])))) (RN (RN (RN (RL (1,[(1,0,1),(1,1,3)])) (RL (0,[(1,0,1),(2,4,3)]))) (RL (0,[(0,1,3)]))) (RN (RN (RL (1,[(3,1,3),(2,0,1)])) (RL (0,[(2,1,3),(1,4,0)]))) (RL (0,[(2,0,3)])))))))))
def s30_t : Tabs := (198,122,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (9,16))) (RN (RL (31,23)) (RL (18,24)))) (RN (RN (RL (1,17)) (RL (12,24))) (RN (RL (15,25)) (RL (2,23))))) (RN (RN (RN (RL (2,7)) (RL (2,29))) (RN (RL (3,16)) (RL (13,23)))) (RN (RN (RL (8,4)) (RL (22,7))) (RN (RL (2,25)) (RL (22,21)))))) (RN (RN (RN (RN (RL (20,16)) (RL (6,4))) (RN (RL (15,29)) (RL (28,4)))) (RN (RN (RL (13,7)) (RL (19,7))) (RN (RL (3,29)) (RL (9,24))))) (RN (RN (RN (RL (15,7)) (RL (15,21))) (RN (RL (9,7)) (RL (12,7)))) (RN (RN (RL (19,23)) (RL (18,0))) (RL (20,4)))))) (RN (RN (RN (RN (RN (RL (5,7)) (RL (15,24))) (RN (RL (2,17)) (RL (20,24)))) (RN (RN (RL (2,4)) (RL (22,23))) (RN (RL (20,0)) (RL (31,29))))) (RN (RN (RN (RL (14,7)) (RL (11,25))) (RN (RL (11,7)) (RL (5,24)))) (RN (RN (RL (12,4)) (RL (15,23))) (RL (3,25))))) (RN (RN (RN (RN (RL (5,4)) (RL (8,29))) (RN (RL (2,24)) (RL (27,25)))) (RN (RN (RL (2,16)) (RL (19,16))) (RN (RL (6,24)) (RL (18,7))))) (RN (RN (RN (RL (1,16)) (RL (28,21))) (RN (RL (3,0)) (RL (18,21)))) (RN (RN (RL (1,21)) (RL (26,17))) (RL (11,16))))))) (RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (6,21))) (RN (RL (1,25)) (RL (26,16)))) (RN (RN (RL (6,23)) (RL (8,17))) (RN (RL (20,17)) (RL (14,23))))) (RN (RN (RN (RL (8,0)) (RL (6,25))) (RN (RL (10,16)) (RL (5,25)))) (RN (RN (RL (28,24)) (RL (3,23))) (RN (RL (9,21)) (RL (19,29)))))) (RN (RN (RN (RN (RL (1,4)) (RL (5,29))) (RN (RL (6,16)) (RL (5,23)))) (RN (RN (RL (26,24)) (RL (18,17))) (RN (RL (1,29)) (RL (19,21))))) (RN (RN (RN (RL (8,24)) (RL (13,21))) (RN (RL (5,0)) (RL (27,24)))) (RN (RN (RL (5,21)) (RL (27,17))) (RL (9,25)))))) (RN (RN (RN (RN (RN (RL (6,7)) (RL (10,7))) (RN (RL (3,17)) (RL (28,16)))) (RN (RN (RL (1,7)) (RL (19,17))) (RN (RL (1,24)) (RL (5,16))))) (RN (RN (RN (RL (28,29)) (RL (11,17))) (RN (RL (9,17)) (RL (20,23)))) (RN (RN (RL (5,17)) (RL (31,7))) (RL (14,16))))) (RN (RN (RN (RN (RL (3,7)) (RL (20,29))) (RN (RL (10,24)) (RL (1,23)))) (RN (RN (RL (18,16)) (RL (18,23))) (RN (RL (8,25)) (RL (18,25))))) (RN (RN (RN (RL (20,21)) (RL (12,16))) (RN (RL (6,0)) (RL (26,25)))) (RN (RN (RL (8,16)) (RL (3,4))) (RL (12,0)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s30_D2 : BTree StP := BL []
theorem s30_I2 : LevelNT true s30_T 2 s30_D2 := levelEmpty
abbrev s30_L3 {xs} := LL (xs := xs) s30_B s30_W s30_I2
noncomputable def s30_G3x0 : List StP := [([a1,w41,a3,f7],[2,3,4,5,8,9,15,17,20,28,31,51,61]),([c1,a1,c8,f8],[1,2,4,5,17,20,23,34,38,45])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_G3x0_o : K true s30_T s30_t 2 s30_D2 s30_G3x0 = true := rfl
noncomputable def s30_D3 : BTree StP := (BL s30_G3x0)
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := (s30_L3 s30_G3x0_o)
abbrev s30_L4 {xs} := LL (xs := xs) s30_B s30_W s30_I3
noncomputable def s30_G4x0 : List StP := [([a1,a0,c8,w53,b0],[1,2,4,5,8,9,10,11,13,17,23,36,38,39,52,53,54]),([a1,a0,c8,w54,b0],[1,2,4,8,9,10,14,15,17,23,31,32,34,35,39,43,55]),([a1,a0,c8,0xff30ff00ff30ff00,b0],[1,2,4,8,9,10,11,15,17,23,32,34,35,38,39,43,58]),([a1,a0,c8,d6,b0],[1,2,4,5,8,9,10,11,13,17,23,31,38,39,41,43,52]),([a1,a0,c8,f8,b0],[1,4,5,8,10,17,23,31,32,34,36,38,43,57,0]),([a1,a0,0xd0d08080d0d08080,a4,a2],[1,2,8,9,10,13,14,15,17,20,23,32,34,43,85,86]),([a1,a0,d1,0xff2fff00ff2fff00,a2],h4),([a1,a0,f4,d6,a2],[1,2,3,5,8,9,10,13,17,23,28,31,43,47,52,82,83,92]),([a1,a0,f4,0xff30ff20ff30ff20,a2],[1,2,3,8,9,10,13,14,15,17,20,23,30,34,43,86]),([a1,a0,a3,0xff330000ff330000,f7],h3),([k6,a0,d1,a4,a2],[1,2,4,6,8,9,10,11,13,15,18,19,20,25,41,52,65,85]),([f0,a0,a3,d6,a2],[1,2,3,4,5,6,8,9,16,17,18,23,28,31,47,52,92,96]),([a1,a0,t7,a4,0xffffc0c0ffffc0c0],[1,2,4,8,10,11,13,15,17,23,32,34,38,85]),([c1,a1,d1,a4,b0],[1,2,4,6,8,9,10,11,13,17,19,20,23,25,38,39,41,42]),([c1,a1,a3,d6,b0],[1,2,3,4,5,8,9,10,11,17,19,23,25,38,39,41,42,47,48]),([a1,a0,f4,f7,a2],[1,2,3,5,8,9,10,13,15,17,28,31,32,42,43,47,83,92]),([0x0f0f0a0a0f0f0a0a,a1,a0,f7,a2],[2,3,5,8,9,10,15,16,17,28,31,46,51,68,76,113]),([a1,d1,w44,a4,a2],[1,2,4,6,8,9,10,11,13,15,17,18,19,20,23,25,32,34,81]),([c1,f0,a1,c8,a4],[1,2,4,5,10,13,17,20,23,34,38,44,45,0]),([c1,a1,a3,f8,b0],[1,2,3,4,6,8,10,17,20,21,23,25,36,38,46,47,0]),([a1,a0,d1,p1,a2],[1,2,4,6,8,9,10,11,13,17,18,19,20,25,32,34,36,80]),([a1,a0,a3,0xff77ff22ff77ff22,a2],[1,2,3,4,5,8,9,10,11,15,17,18,19,25,28,31,42,47,48,61]),([c1,a1,0xcc00ff22cc00ff22,a0,a3],[1,2,3,4,5,8,9,10,11,16,17,19,23,25,47,48,51,61]),([w1,a1,a0,a3,f7],[2,4,5,8,9,10,15,16,17,19,23,31,47,48,51,61,0]),([c1,a1,a8,c8,a4],[1,2,4,5,9,10,11,13,14,17,20,32,34,35,45,48,49]),([a1,a0,d1,k0,a2],h4),([a1,a0,c8,p1,b0],[1,2,4,8,9,10,11,17,23,31,32,34,35,36,43,60]),([j8,a0,a3,u1,a2],[1,2,3,4,5,7,9,15,18,23,52,54,61,68,69,107]),([a1,w44,c8,a4,b0],[1,2,4,8,9,10,11,15,17,23,31,32,34,35,38,39,43]),([c2,n4,a0,a4,a2],h7),([a1,a0,c8,k0,b0],[1,2,4,8,9,10,11,13,17,23,32,42,43,58,60]),([c2,a0,a3,f8,a2],[1,2,3,4,5,6,8,9,10,16,17,18,23,28,31,32,34,47,96]),([f2,a0,a3,f7,a2],[1,2,3,4,6,7,9,11,15,16,19,30,42,48,61,64]),([j8,a0,a3,f7,a2],[1,2,3,4,5,7,9,15,18,31,42,61,68,69,116])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_G4x0_o : K true s30_T s30_t 3 s30_D3 s30_G4x0 = true := rfl
noncomputable def s30_G4x1 : List StP := [([a1,a0,a3,f7,b0],[1,2,4,5,8,9,10,11,13,15,17,23,25,31,42,60,63]),([a0,a8,a3,f8,b0],[1,3,4,6,8,9,10,17,23,31,32,34,35,36,46,57,73,74]),([c2,a0,a3,f8,b0],[1,4,6,8,9,10,16,17,23,31,32,34,38,41,47,57]),([c1,a1,a0,a3,f8],[1,2,3,4,5,6,8,10,17,20,21,23,25,28,31,32,34,46,47]),([c1,a1,a0,a3,f7],h3),([a1,n4,a0,a4,b0],[1,2,8,9,10,13,14,15,17,23,31,32,34,35,39,43,49]),([a1,a0,a3,p1,p8],[1,2,4,6,8,10,13,17,19,25,31,32,34,36,46,48,59]),([j8,a0,a3,u1,b0],[1,2,4,5,7,9,13,15,23,39,52,54,61,66,67,68]),([c1,a1,a0,d1,k0],[1,2,4,6,8,9,10,11,13,17,19,20,25,32,42,65,80]),([a1,a0,0xf0f000d0f0f000d0,d6,a2],[1,2,4,5,8,9,10,17,18,19,23,25,31,47,48,52,61,79,85,97]),([c1,n4,a0,a8,a4],[1,2,3,5,9,10,13,14,15,17,20,21,28,31,32,34,35,46,68]),([0xafaf8c8cafaf8c8c,a0,a3,a4,e8],[1,3,6,9,10,13,14,15,23,25,31,39,46,52,65,67,69]),([a1,a0,0xf2f2e2e2f2f2e2e2,a4,b0],[1,4,5,8,10,11,14,17,20,23,32,34,38,39,41,43]),([a1,a0,t7,a4,b0],[1,2,4,8,9,10,11,15,17,23,32,34,35,38,39,43,51]),([m2,a1,a3,f7,b0],[2,4,5,8,9,10,11,15,17,19,23,25,31,42,60,63]),([c1,k6,a0,d1,a4],[1,2,4,5,6,8,9,10,11,13,14,15,19,20,25,41,52,65]),([a1,w41,a3,d6,a2],[2,3,4,5,8,9,10,16,17,18,19,20,47,48,61,85,89,90,93,100,102]),([c1,a1,a3,d6,u2],[2,3,4,5,8,9,10,17,19,20,26,28,31,39,47,48,52,61,79,82]),([c1,a1,a0,u0,a4],[1,2,3,8,9,10,11,14,15,17,20,21,23,28,31,32,34,43]),([f0,a0,a3,d6,b0],[1,4,5,6,8,9,13,16,17,23,31,38,39,41,47,52]),([c2,c1,n4,a0,a4],h7),([a1,a0,c8,f8,a2],[1,2,4,5,8,10,13,17,20,23,24,31,32,34,43,47,85,120,0]),([0x0f0f0c0c0f0f0c0c,a1,a0,f8,b0],[1,4,5,8,10,17,20,23,31,36,38,54,57,58,71]),([a1,a0,c8,d6,a2],[1,2,4,5,8,9,10,11,13,17,18,23,31,43,47,48,52,85,92]),([a1,a0,c8,w53,a2],[1,2,4,5,8,9,10,11,13,17,18,23,48,52,54,84,92,122]),([a1,a0,c8,w54,a2],[1,2,4,8,9,10,13,14,15,17,20,23,31,32,34,43,85,86])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_G4x1_o : K true s30_T s30_t 3 s30_D3 s30_G4x1 = true := rfl
noncomputable def s30_D4 : BTree StP := (BN (BL s30_G4x0) (BL s30_G4x1))
theorem s30_I4 : LevelNT true s30_T 4 s30_D4 := (LN (s30_L4 s30_G4x0_o) (s30_L4 s30_G4x1_o))
abbrev s30_L5 {xs} := LL (xs := xs) s30_B s30_W s30_I4
noncomputable def s30_G5x0 : List StP := [([a1,a0,a8,c8,a4,b0],[1,4,5,8,9,10,11,13,14,17,23,31,32,34,35,36,43,49,59,0]),([c2,a1,a0,c8,a4,b0],[1,2,4,5,8,9,10,11,14,17,23,31,32,34,36,38,39,41,43,138,0]),([0x1010101010101010,a1,a0,d1,a4,a2],[1,2,4,5,8,9,10,11,13,15,17,18,20,23,27,32,34,43,61,69,85,197]),([a1,a0,d1,a4,a2,b4],[1,2,5,8,10,13,14,15,17,19,20,24,25,34,36,44,83,85,86,87,88,193,0]),([k4,a1,a0,d1,a4,a2],[1,2,4,5,6,8,9,10,11,13,14,17,18,19,20,24,25,34,36,44,83,85,196,0]),([a1,a0,a3,d6,u2,a2],[2,3,4,5,8,9,10,11,13,17,18,22,26,28,31,40,43,52,61,79,94,95,202,0]),([a1,a0,a3,d6,a2,b4],[2,3,4,5,8,10,13,14,17,19,24,25,28,31,48,52,76,83,87,88,92,201,0]),([k4,a1,a0,a3,d6,a2],[1,2,3,4,5,8,9,10,11,14,17,18,19,24,25,28,31,47,48,76,83,92,194,0]),([a1,a0,d1,d6,a2],[1,2,4,5,8,9,10,11,13,14,17,18,19,22,23,24,25,26,27,29,33,47,48,52,61,69,81,83,94,143,196,201,205,206]),([0x6666666666666666,a1,a3,a4,a2],[1,2,3,5,8,10,13,14,17,20,22,24,25,26,27,28,29,30,31,32,33,34,35,36,47,86,96,97,108,109,111,112,143,228,229]),([a1,a0,0xdddd8888dddd8888,a3,a4,a2],[1,2,3,4,6,8,10,13,14,16,17,19,24,25,28,31,34,44,46,48,56,83,123,231,0]),([0x7777222277772222,a1,a0,a3,a4,a2],[1,2,3,4,5,8,9,10,11,13,14,15,16,17,18,19,24,25,28,31,34,44,47,48,124,234,0]),([0x5555aaaa5555aaaa,a1,a0,a3,a4],[1,2,3,5,8,10,13,14,15,17,18,19,20,21,22,23,25,26,27,28,29,30,31,34,35,52,56,113,143]),([t4,a1,a0,c8,a4,b0],[1,2,4,8,9,10,11,13,15,17,18,23,32,36,38,39,43,51,84,85,90,91,92]),([k4,a1,a0,c8,a4,b0],[1,2,4,5,8,9,10,11,14,16,17,23,24,31,34,35,36,43,44,49,59,138,0]),([w33,a1,a0,c8,a4,a2],[1,2,4,5,8,10,13,14,15,17,23,32,34,48,50,51,86,115,137,274]),([w8,a1,a0,c8,a4,a2],[1,2,4,5,8,9,10,11,13,14,17,18,23,32,34,48,51,84,115,138,0]),([a1,w40,a3,a4,b0],[1,2,3,4,5,8,9,10,11,12,13,14,16,17,20,23,25,26,27,32,35,36,37,38,39,40,126,130,134,149]),([a1,a0,a3,0xff220000ff220000,d6,a2],[1,2,3,4,5,8,9,10,11,17,18,19,22,23,25,26,32,33,47,48,61,79,85,89,90,93]),([a1,a0,a3,d6,a2,0xffffff22ffffff22],[2,4,5,8,9,10,16,17,19,24,28,29,31,32,33,40,47,48,52,61,79,82,83,97,98,99,100]),([c2,a1,a0,f4,a4,a2],[1,2,3,5,8,9,10,13,14,17,23,28,31,32,34,43,47,83,215,232,0]),([c7,a1,a0,f4,a4,a2],[1,2,3,5,8,10,13,14,15,17,23,28,31,32,34,43,46,83,86,134,178]),([a1,a0,t7,y3,a4,a2],[1,2,4,5,8,9,10,11,13,14,17,18,23,24,34,43,44,85,123,135,0]),([u7,j8,a0,a3,a4,b0],[1,2,4,5,7,9,10,13,14,15,23,27,32,39,61,66,67,68,71,126,149,0]),([c2,c1,a1,a3,a4,b0],[1,2,3,4,5,8,9,10,11,13,17,19,23,25,36,38,39,41,42,47,48,132,133,148,151,0]),([0x0000d0d00000d0d0,a1,a0,d1,a4,a2],[1,2,4,8,10,11,13,14,15,17,23,27,29,32,34,61,69,90]),([0x2f2f00002f2f0000,a1,a0,d1,a4,a2],[1,2,4,6,8,9,10,11,13,17,18,19,20,24,25,29,61,89,90,91,193,195,196,0]),([w1,a1,a0,a3,d6,a2],[2,4,5,8,9,10,16,17,18,19,23,33,47,48,61,79,85,89,90,93,97,98,99,100,101,194,195,201,0]),([0x00dd000000dd0000,a1,a0,a3,d6,a2],[1,2,3,4,5,8,9,10,11,17,19,24,25,28,29,31,33,40,47,48,52,61,82,83,101]),([c1,a1,a0,a3,a4,r6],[1,2,3,4,5,8,9,10,11,14,15,16,17,19,24,25,28,31,34,44,47,85,90,91,92,102,104,105]),([c2,a1,a0,a3,p1,a2],[1,2,3,4,5,8,9,10,11,13,17,18,19,25,28,31,32,34,42,47,48,233,235,0]),([c7,a1,a0,a3,p1,a2],[1,2,3,4,5,6,8,10,13,17,19,25,28,31,32,34,42,46,48,120,129,0]),([a1,a0,d1,a4,a2,0xffffd0d0ffffd0d0],[1,2,4,8,10,11,13,17,18,24,27,29,61,69,81,89,91]),([a1,a0,w49,a4,p8],[1,2,5,8,10,12,13,14,15,16,17,23,26,31,32,34,36,37,43,49,59,75,89,119,137,231]),([c2,a1,a0,a3,k0,a2],[1,2,3,4,5,8,9,10,11,13,17,18,19,25,32,42,44,47,48,80,90,160,203,239,0]),([a1,a0,a3,f7,a2,b4],[2,3,4,5,8,10,13,15,16,17,19,25,28,31,32,48,76,83,88,92,98,0]),([a1,a0,a8,a3,k0,a2],[1,2,3,4,5,8,9,10,11,13,17,18,20,21,25,32,44,76,80,90,95,102]),([a1,a0,c8,w52,a4,b0],[1,2,4,5,8,10,11,13,14,17,23,31,32,34,36,39,43,49,50]),([a1,a0,a3,u1,a2],[1,2,3,4,5,8,9,10,11,12,13,14,16,17,18,19,22,23,24,25,26,27,29,33,34,47,48,52,54,61,69,70,84,106,134,143,195,0]),([n2,a1,a0,c8,a4,a2],[1,2,4,5,8,10,13,14,15,17,23,32,43,48,84,85,90,92,137]),([a1,a0,0xd0d00000d0d00000,d1,a4,a2],[1,2,4,6,8,9,10,11,13,14,15,17,19,20,23,25,29,32,33,34,61,81,83,200,0]),([c1,f0,a1,a3,a4,b0],[1,2,3,4,5,6,8,10,13,17,20,21,23,25,36,38,39,42,46,47,133,0]),([a1,a0,y6,a3,a4,b0],[1,2,4,7,8,10,11,15,17,23,27,28,30,32,34,35,37,39,46,61]),([a1,a0,a3,f7,a2],[1,2,3,4,5,8,9,10,11,13,15,16,17,18,19,25,27,28,29,30,31,32,33,42,47,48,61,69,94,98,0]),([a1,a0,a3,f8,a2],[1,2,3,4,5,6,7,8,10,13,17,20,21,23,24,25,27,28,29,30,31,32,33,34,46,47,72,150,242,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_G5x0_o : K true s30_T s30_t 4 s30_D4 s30_G5x0 = true := rfl
noncomputable def s30_G5x1 : List StP := [([a1,n5,a0,f4,a4,a2],[1,2,3,5,8,10,13,14,15,17,23,28,31,32,34,43,46,83,134,267]),([w19,a1,a0,c8,a4,b0],[1,2,4,5,8,9,10,13,14,15,17,23,31,32,34,35,39,43,49,138,141,142,0]),([c2,f0,a0,a3,a4,a2],[1,2,3,4,5,6,8,9,10,16,17,18,23,25,28,31,34,44,47,56,96,109,0]),([c2,k6,a0,a3,a4,a2],[1,2,3,4,8,9,10,11,13,15,16,17,18,19,25,28,31,34,41,44,47,48,50,79,0]),([f0,a1,a0,c8,a4,b0],[1,4,5,8,10,13,14,17,23,31,34,36,38,39,43,44,56,138,0]),([a1,a0,y6,a4,b0],[1,2,4,5,6,8,9,10,11,12,13,14,15,17,23,25,26,27,31,32,34,35,36,37,38,39,40,61,126,134,143]),([a1,a0,u0,a4,a2],[1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,20,21,22,23,24,26,28,29,30,31,32,33,34,43,134,0]),([a1,a0,t7,a4,a2],[1,2,4,5,8,9,10,11,13,14,15,17,18,20,22,23,24,26,29,32,33,34,43,83,84,85,135,136,198,0]),([m2,a1,a0,f4,a4,a2],[1,2,3,5,8,9,10,13,14,15,16,17,28,31,34,43,44,47,83,134,232,267,0]),([a1,0xc0c08080c0c08080,a0,f4,a4,a2],[1,2,3,5,8,10,13,14,15,17,23,28,31,32,34,46,50,83,86,118,134,267]),([c1,a1,a0,c8,a4],[1,2,4,5,8,9,10,11,12,13,14,15,16,17,20,23,26,31,32,34,43,126,130,132,135,137,139,0]),([m2,a1,a0,a3,f7,a2],[2,4,5,8,9,10,11,13,15,16,17,18,19,25,28,31,32,47,48,92,98,124,0]),([0x3030202030302020,a1,a0,f4,a4,a2],[1,2,3,5,8,9,10,13,14,15,16,17,20,23,30,32,34,43,86,232,0]),([c1,a1,a8,a3,a4,b0],[1,2,3,4,5,8,9,10,11,13,17,20,21,23,25,35,36,49,59,76,143,149,159,0]),([0x5555cccc5555cccc,a1,a0,a3,a4,b0],[1,4,6,8,9,10,11,13,14,17,23,25,31,34,36,38,39,44,84,85,90,102]),([a1,n4,a0,a4,a2],[1,2,3,5,8,9,10,12,13,14,15,16,17,20,21,22,23,24,26,28,29,30,31,32,33,34,43,175,242,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_G5x1_o : K true s30_T s30_t 4 s30_D4 s30_G5x1 = true := rfl
noncomputable def s30_G5x2 : List StP := [([a1,a0,u0,a3,a4,b0],[1,2,4,6,7,8,10,11,13,15,17,23,25,30,32,34,35,37,39,64]),([c1,a1,a0,c8,a4,b0],[1,4,5,8,9,10,11,13,16,43,128,138,0]),([c1,a1,a0,d1,a4,a2],[1,2,4,5,6,8,9,10,11,13,17,18,19,20,24,25,85,89,90,91,92,93,195,196,0]),([c1,a1,a0,a3,d6,a2],[1,2,3,4,5,8,9,10,11,17,18,19,24,25,47,48,79,85,89,90,91,92,93,203,204,0]),([a1,a0,y3,a3,a4,b0],[1,4,6,8,9,10,11,13,14,17,23,25,31,34,36,38,39,44,126,151,0]),([a1,a0,d1,a4,a2,r6],[1,2,4,5,8,9,10,11,13,14,15,17,19,24,25,29,33,34,44,47,48,83]),([a1,a0,a3,d6,a2,r6],[2,4,5,8,9,10,11,13,14,17,19,24,25,28,29,31,33,47,48,52,83]),([c1,a1,a0,f4,a4,b4],[1,2,3,5,8,10,13,14,15,16,17,20,21,28,31,34,36,43,44,119,128]),([k4,a1,a0,a3,a4,p8],[1,2,4,5,6,8,10,13,14,16,17,19,24,25,31,34,36,44,46,48,59,303,0]),([f0,a1,a0,a3,f8,b0],[1,3,5,6,8,10,13,17,23,25,31,32,34,36,38,44,46,56,72,127]),([c1,a1,n4,a0,a4],[1,2,3,5,8,9,10,12,13,14,15,16,17,20,21,23,26,28,30,31,32,34,43,178,179,0]),([c1,a1,n4,k6,a0,a4],[1,2,3,5,8,10,13,14,15,16,17,20,21,28,31,34,36,43,44,128]),([m2,a1,a0,a3,a4,b0],[1,2,4,5,8,9,10,11,13,14,15,16,17,23,25,31,34,44,127,128,0]),([f0,a0,a8,a3,a4,b0],[1,3,4,5,6,8,9,10,13,14,17,23,25,31,34,35,36,44,46,49,56,59,126,0]),([a1,a0,u0,a4,b0],[1,2,4,5,8,9,10,11,12,13,14,15,17,23,26,30,31,32,34,35,36,37,38,39,40,43,126,134,0]),([c2,c1,k6,a0,a3,a4],[1,2,3,4,8,9,10,11,13,14,15,16,17,19,25,28,31,34,41,44,47,48,50,79,0]),([a1,a0,y6,a4,a2],[1,2,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,22,23,24,25,26,27,29,31,32,33,34,61,69,81,84,134,143]),([f0,a1,a0,c8,a4,a2],[1,2,4,5,8,10,13,14,17,20,23,24,31,34,43,44,47,56,84,85,137,138,0]),([0x3030000030300000,a1,a0,c8,a4,b0],[1,2,4,5,8,9,10,11,15,16,17,23,32,34,35,37,38,39,43,126,128,138,0]),([m2,a1,a3,a4,b0],[1,2,4,5,8,9,10,11,12,13,15,16,17,19,23,25,26,27,30,31,34,36,37,38,39,40,41,42,44,62,126,130,134,147,148,0]),([c2,f0,a0,a3,a4,b0],[1,4,5,6,8,9,10,14,16,17,23,25,31,34,36,38,39,41,44,47,56,0]),([a1,k6,a0,a3,a4,b0],[1,2,5,8,10,13,14,15,16,17,23,25,31,34,36,41,44,49,59,125,126,148,0]),([c1,a1,a0,a8,a3,k0],[1,2,3,4,5,8,9,10,11,13,17,20,21,25,32,44,76,80,171]),([a1,a0,w49,a4,a2],[1,2,5,8,9,10,12,13,14,15,16,17,20,22,23,24,26,29,31,32,33,34,43,83,84,85,86,115,137,231]),([w19,a1,a0,c8,a4,a2],[1,2,4,5,8,9,10,13,14,15,17,20,23,31,32,34,43,85,86,135,137,138,141,261,0]),([a1,a0,d1,y2,a4,a2],[1,2,4,6,8,9,10,11,13,14,17,19,20,24,25,29,33,34,36,44,56,83])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_G5x2_o : K true s30_T s30_t 4 s30_D4 s30_G5x2 = true := rfl
noncomputable def s30_G5x3 : List StP := [([a1,a0,a3,f8,b0],[1,3,4,5,6,7,8,10,13,17,23,25,27,30,31,32,34,36,37,38,46,57,72,0]),([c1,f0,a1,a0,a3,a4],[1,2,3,4,5,6,8,10,13,14,17,20,21,23,25,28,31,34,44,46,47,56,125,151,152,0]),([c1,k6,a0,a8,a3,a4],[1,2,3,4,5,8,9,10,11,13,14,15,16,17,20,21,25,28,31,34,36,44,128,180,0]),([c1,m2,a1,a0,a3,a4],[1,2,3,4,5,8,9,10,11,13,14,15,16,17,19,25,28,31,34,44,47,48,148,152,0]),([c1,a1,a0,f4,a4],[1,2,3,5,8,9,10,12,13,14,15,16,17,20,21,23,26,28,30,31,32,34,43,89,178,269,270]),([c1,a1,c8,a4,b0],[1,2,4,5,8,9,10,11,12,13,16,17,20,23,26,36,37,38,39,40,41,42,43,126,130,132,134,135,136,0]),([n2,a1,a0,c8,a4,b0],[1,2,4,5,8,10,13,14,15,17,23,32,36,38,39,43,51]),([a1,a0,a3,u1,b0],[1,2,4,5,8,9,10,11,12,13,14,16,17,23,25,26,27,34,35,36,37,38,39,40,41,52,54,61,70,134,143,0]),([a1,a0,c8,w52,a4,a2],[1,2,4,5,8,10,11,13,14,17,18,20,23,31,32,34,43,50,84,85]),([c1,n2,a1,a3,a4,b0],[1,2,3,4,5,6,8,10,13,14,19,23,25,36,38,39,42,46,48,134]),([f2,a0,a3,a4,b0,e8],[1,3,4,6,7,9,10,11,13,14,15,23,25,30,37,38,39,52,64,65,126,148]),([j8,a0,a3,a4,b0,e8],[1,3,4,5,7,9,10,13,14,15,23,27,31,39,46,52,65,66,67,68,126,148,0]),([a1,a0,a3,k0,b0],[1,2,4,5,6,7,8,9,10,11,13,16,17,23,25,27,32,42,44,58,60,76,77,78,131,133,152,160,161,0]),([c2,c1,a1,a0,a3,k0],[1,2,3,4,5,8,9,10,11,13,17,19,25,32,42,44,47,48,80,160,172,0]),([a1,a0,a3,f8,a2,b0],[1,3,4,5,6,8,10,13,17,23,24,25,46,72,85,90,91,92,120,266,0]),([c1,a1,a0,a3,a4,e8],[1,2,3,4,5,8,9,10,11,13,14,15,16,17,20,21,23,25,28,31,34,44,128,0]),([a1,a0,a3,p1,b0],[1,2,4,5,6,7,8,9,10,11,13,17,23,25,27,30,31,32,34,35,36,37,42,60,72,129,295,296,0]),([c1,a1,a0,d1,a4],[1,2,4,5,6,8,9,10,11,13,14,15,17,19,20,23,25,26,27,32,34,61,69,81,143,163,188,189,0]),([c1,a1,a0,a3,d6],[1,2,3,4,5,8,9,10,11,13,14,17,19,23,25,26,27,28,30,31,47,48,52,61,69,79,82,143,168,169,186,190,0]),([a1,a0,y2,a3,d6,a2],[1,2,3,4,5,8,9,10,11,14,17,19,24,25,28,29,31,33,47,48,76,82,83]),([a1,a0,f4,a4,b0],[1,2,5,8,9,10,12,13,14,15,16,17,23,26,30,31,32,34,35,36,37,39,40,43,49,89,137,178,267,268]),([w33,a1,a0,c8,a4,b0],[1,2,4,5,8,10,13,14,15,17,23,32,34,35,37,38,39,50,51,140]),([w8,a1,a0,c8,a4,b0],[1,2,4,5,8,9,10,11,13,14,17,23,32,34,36,37,38,39,51,138,0]),([a1,a0,d1,a4,b0],[1,2,4,5,6,8,9,10,11,13,14,15,17,23,25,26,27,32,34,35,36,38,39,40,51,61,155,165,166,167,0]),([a1,a0,a3,d6,b0],[1,2,4,5,8,9,10,11,13,14,17,23,25,26,27,30,31,38,39,40,41,52,61,76,77,79,143,168,169,0]),([a1,a0,d1,a4,a2,b0],[1,2,4,5,6,8,9,10,11,13,17,18,23,24,25,85,89,90,91,92,198,199,0]),([a1,a0,a3,d6,a2,b0],[1,2,4,5,8,9,10,11,13,17,18,23,24,25,85,87,89,90,91,92,195,201,0]),([c2,a1,a0,c8,a4,a2],[1,2,4,5,8,9,10,11,13,14,17,18,23,31,32,34,43,47,48,84,85,138,198,219,0]),([a1,a0,a8,c8,a4,a2],[1,2,4,5,8,9,10,11,13,14,17,18,20,31,32,34,36,43,84,85,86,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_G5x3_o : K true s30_T s30_t 4 s30_D4 s30_G5x3 = true := rfl
noncomputable def s30_D5 : BTree StP := (BN (BN (BL s30_G5x0) (BL s30_G5x1)) (BN (BL s30_G5x2) (BL s30_G5x3)))
theorem s30_I5 : LevelNT true s30_T 5 s30_D5 := (LN (LN (s30_L5 s30_G5x0_o) (s30_L5 s30_G5x1_o)) (LN (s30_L5 s30_G5x2_o) (s30_L5 s30_G5x3_o)))
abbrev s30_L6 {xs} := LL (xs := xs) s30_B s30_W s30_I5
noncomputable def s30_G6x0 : List StP := [([a1,a0,c8,a4,b0],[1,2,4,5,8,9,10,11,12,13,14,15,17,23,26,31,32,34,35,36,37,38,39,40,43,126,134,137,138,0]),([a1,a0,d1,a4,a2],[1,2,4,5,6,8,9,10,11,13,14,15,17,18,19,20,22,23,24,25,26,27,29,32,33,34,61,69,81,83,84,143,189,193,195,196,0]),([a1,a0,a3,d6,a2],[1,2,3,4,5,8,9,10,11,13,14,17,18,19,22,23,24,25,26,27,28,29,30,31,33,47,48,52,61,69,79,83,94,143,190,194,195,201,0]),([c2,a1,a0,d1,a4,a2],[1,2,4,5,8,9,10,11,13,14,17,18,19,22,23,24,25,26,27,29,32,33,34,47,48,61,69,81,83,84,123,143,189,193,195,196,0]),([c2,a1,a8,a3,a4,a2],[2,3,4,5,8,9,10,11,13,14,17,18,19,20,22,24,25,26,27,28,29,30,31,32,33,34,36,47,48,69,83,84,86,94,103,123,125,192,193,195,197,207,208,209,210,211]),([c2,a1,a0,a3,d6,a2],[2,4,5,8,9,10,11,13,14,17,18,19,22,23,24,25,26,27,28,29,30,31,33,47,48,61,69,79,83,94,143,190,194,195,201,212,0]),([c2,w18,a1,a3,a4,a2],[1,2,3,4,5,8,10,13,14,17,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,36,47,69,84,87,94,96,97,103,108,109,110,125,195,197,202,210,225,226,227,0]),([c2,a1,a0,a3,a4,a2,b4],[2,3,4,5,8,10,13,14,16,17,19,24,25,28,31,34,44,48,83,87,88,89,129,134,193,215,230,0]),([c2,k4,a1,a0,a3,a4,a2],[1,2,3,4,5,8,9,10,11,13,14,17,18,19,24,25,28,31,34,44,47,48,83,129,194,195,217,233,0]),([a1,0xb0b0b0b0b0b0b0b0,a0,a4,a2],[1,2,3,5,6,7,8,9,10,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,125,143,228,240,242,243]),([a1,a0,a3,0xff44ff44ff44ff44,a2],[1,2,3,4,5,6,7,8,10,12,13,14,15,16,17,20,21,25,26,27,28,29,30,31,32,33,34,39,46,47,97,125,143,229,241,242,244]),([t4,a1,a0,a3,a4,b4],[1,2,3,5,8,10,13,14,15,16,17,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,36,44,51,52,61,62,84,89,116,117,129,143,242,257,258,259,0]),([q0,a1,a0,a3,a4,b4],[2,3,5,8,10,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,34,51,61,62,83,88,123,129,134,143,215,250,271,272,273]),([c7,a1,a0,a3,a4,a2,b4],[1,2,3,5,8,10,13,14,15,16,17,19,24,25,28,31,34,44,48,83,86,129,134,191,0]),([q0,k4,a1,a0,a3,a4],[1,2,3,5,8,10,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,34,35,56,61,62,81,82,113,129,143,195,272,286,287,0]),([k4,c7,a1,a0,a3,a4,a2],[1,2,3,4,5,6,8,10,13,14,16,17,19,24,25,28,31,34,44,46,48,56,129,242,302,0]),([c7,a1,a8,a3,a4,a2],[1,2,3,4,5,8,10,13,14,17,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,48,69,84,86,103,111,112,121,125,195,208,242,312,0]),([a1,a0,c8,a4,a2,b0],[1,2,4,5,8,9,10,11,12,13,16,17,18,22,23,24,26,29,33,43,84,85,90,91,92,115,123,126,134,135,137,138,0]),([a1,a0,f4,a4,a2],[1,2,3,5,8,9,10,12,13,14,15,16,17,20,21,22,23,24,26,28,29,30,31,32,33,34,43,83,134,178,215,232,242,266,0]),([a1,0xaaaaeeeeaaaaeeee,a0,a3,a4,a2],[1,2,3,4,5,8,9,10,11,13,14,17,18,20,21,22,24,25,26,27,28,29,30,31,32,33,34,36,123,124,125,134,192,193,217,219,249,252,282,305,314,315,316]),([a1,k6,a0,a3,a4,a2],[1,2,3,5,8,10,12,13,14,15,16,17,19,20,21,25,26,27,28,29,30,31,33,34,36,44,62,84,103,123,124,129,174,175,191,215,219,221,238,240,242,247,250,305,0]),([c1,a1,a3,a4,b0],[1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,19,20,21,23,25,26,27,36,37,38,39,40,41,42,126,128,129,130,131,132,133,134,0]),([n2,a1,a0,a3,a4,b0],[1,2,4,5,6,7,8,10,13,14,15,17,23,25,26,27,32,36,37,38,39,40,46,51,61,126,127,129,134,140,141,142,143,144,145,0]),([u7,a1,a0,a3,a4,b0],[1,2,4,5,8,9,10,11,12,13,14,16,17,23,25,26,27,32,35,36,37,38,39,40,41,51,56,61,126,127,134,142,143,146,0]),([a1,a0,f4,a4,a2,b4],[1,2,3,5,8,10,12,13,14,15,16,17,20,21,22,24,26,28,29,30,31,33,34,36,43,44,62,83,88,123,134,178,215,232,242,0]),([a1,a0,a3,p1,a2],[1,2,3,4,5,6,7,8,9,10,11,13,17,18,19,20,21,24,25,27,28,29,30,31,32,33,34,36,72,129,172,233,235,242,0]),([m2,a1,a0,a3,a4,a2,b4],[2,3,4,5,8,10,13,15,16,17,19,25,28,31,34,44,48,83,88,134,143,221,230,267,283,0]),([m2,a1,a0,a3,a4,a2],[1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,19,25,26,27,28,29,30,31,33,34,44,47,48,62,69,123,124,128,134,143,175,191,193,203,213,218,219,221,223,238,242,0]),([a1,n5,a0,a3,a4,a2,b4],[1,2,3,5,8,10,13,14,15,16,17,19,25,28,31,34,44,48,83,88,125,134,221,267,283,0]),([f0,a1,a0,a3,a4,a2],[1,2,3,4,5,6,7,8,10,13,14,17,20,21,22,23,24,25,26,27,28,29,30,31,33,34,44,46,47,56,62,123,124,134,140,150,191,198,217,219,238,240,242,245,249,252,0]),([0x0000eeee0000eeee,a1,a0,a3,a4,a2],[1,2,3,4,5,8,9,10,11,12,13,14,16,17,20,21,22,24,25,26,27,29,32,33,61,81,123,124,134,143,218,219,220,223,224,242,249,250,252,282,314,320]),([c1,w32,a1,a0,a3,a4],[1,2,3,5,8,10,12,13,14,16,17,19,20,21,23,25,26,27,32,56,61,81,128,129,143,152,173,175,176,177,181]),([a1,a0,a3,k0,a2],[1,2,3,4,5,6,7,8,9,10,11,13,16,17,18,19,20,21,25,27,29,32,33,42,44,65,78,80,90,98,102,129,152,160,171,172,0]),([a1,a0,a3,a4,w58],[1,2,3,5,6,7,8,10,12,13,14,15,17,18,20,23,25,26,27,28,29,30,31,32,33,34,35,39,40,113,114,125,126,128,134,143,242,245,246]),([a1,a0,a3,a4,a2,w58],[1,2,3,4,5,6,7,8,10,12,13,16,17,18,20,21,22,23,24,25,26,27,29,33,46,47,83,123,124,125,126,128,134,140,143,216,219,242,245,246,249,250,251,252]),([a1,a0,a3,a4,a2,e8],[1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31,33,34,44,62,123,124,134,140,219,221,242,281,282,0]),([a1,0xbbbb0000bbbb0000,a0,a3,a4],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,25,26,27,28,29,30,31,32,33,34,84,103,125,126,128,129,247,248]),([a1,a0,y3,a3,a4,a2],[1,2,4,5,6,7,8,9,10,11,13,14,17,18,22,23,24,25,26,27,28,29,30,31,33,34,44,62,83,123,124,126,129,140,143,191,193,198,199,219,220,236,238,242,297,0]),([a1,a0,0xeeeeaaaaeeeeaaaa,a3,a4,a2],[1,2,3,5,8,10,13,14,17,19,20,21,23,25,26,27,28,29,30,31,32,33,34,83,84,88,103,123,124,125,129,192,193,215,238,250,252,256,283,305,306,307]),([c1,a1,a0,a3,a4,b0],[1,4,5,6,7,8,9,10,11,12,13,16,25,26,27,125,126,127,128,129,130,131,132,133,143,152,0]),([n2,a1,a0,a3,a4,a2,b0],[1,2,4,5,6,8,10,13,14,23,24,25,46,84,85,90,91,92,125,134,140,142,261,274,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_G6x0_o : K true s30_T s30_t 5 s30_D5 s30_G6x0 = true := rfl
noncomputable def s30_G6x1 : List StP := [([c1,a1,a0,a8,a3,a4],[1,2,3,4,5,8,9,10,11,13,14,17,20,21,25,26,27,28,30,31,32,34,36,125,128,129,143,152,153,177,182,183,184,185,0]),([c2,c1,a1,a0,a3,a4,a2],[1,2,3,4,5,8,9,10,11,13,17,18,19,24,25,47,48,85,89,90,91,92,93,128,129,143,152,194,195,199,221,223,238,0]),([c1,a1,a0,a3,a4,b4],[1,2,3,5,8,10,12,13,14,15,16,17,19,20,21,25,26,27,28,30,31,34,36,44,62,89,119,125,128,129,143,152,195,269,277,278,279,280,0]),([c1,a1,k6,a0,a3,a4],[1,2,3,5,8,10,12,13,14,15,16,17,19,20,21,25,26,27,28,30,31,34,36,44,62,128,129,143,152,173,174,175,176,177,0]),([a1,a0,a3,a4,a2,r6],[1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,19,22,24,25,26,27,28,29,30,31,33,34,44,47,48,62,69,84,123,124,134,195,213,214,215,216,217,218,219,220,221,222,223,0]),([c2,a1,a0,a3,a4,a2,r6],[2,4,5,8,9,10,11,13,14,16,17,19,24,25,28,29,31,33,34,44,47,48,83,84,134,195,213,222,236,0]),([a1,a0,a3,a4,p8],[1,2,4,5,6,7,8,10,12,13,14,15,16,17,19,23,25,26,27,30,31,32,34,36,46,48,59,69,75,89,125,126,128,134,195,231,303,0]),([a1,a0,a3,a4,a2,p8],[1,2,3,4,5,6,7,8,10,12,13,16,17,19,22,24,25,26,27,29,33,36,46,48,69,83,84,85,86,90,91,92,123,124,125,126,128,134,142,195,215,216,217,223,231,252,283,303,0]),([a1,a0,a3,a4,b0,e8],[1,3,4,5,8,9,10,11,12,13,14,15,16,17,23,25,26,27,30,31,34,35,36,37,38,39,40,41,44,62,126,127,134,140,143,146,0]),([c1,a1,a0,a3,k0],[1,2,3,4,5,6,7,8,9,10,11,13,16,17,19,20,21,25,27,32,42,44,65,78,80,129,152,160,170,171,172,0]),([f0,a1,a0,a3,a4,b0],[1,3,4,5,6,7,8,10,13,14,17,23,25,26,27,30,31,34,36,37,38,39,40,44,46,56,62,126,127,129,134,140,141,142,143,144,150,0]),([0x7777000077770000,a1,a0,a3,a4],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,30,31,32,34,125,126,128,129,234,311]),([f0,a1,a0,a3,a4,a2,b0],[1,3,4,5,6,8,10,13,17,23,24,25,46,84,85,90,91,92,125,127,134,140,142,261,274,0]),([c1,a1,a0,a8,a3,a4,a2],[1,2,3,4,5,8,9,10,11,13,17,18,20,21,25,84,85,89,90,91,92,102,125,129,143,199,219,224,238,242,319,0]),([c2,c1,a1,a0,a3,a4],[1,2,3,4,5,8,9,10,11,13,14,17,19,23,25,26,27,28,30,31,32,34,47,48,69,125,128,129,143,152,163,165,176,183,185,186,187,0]),([u7,a1,a0,a3,a4,a2],[1,2,3,4,5,8,9,10,11,12,13,14,16,17,18,19,22,23,24,25,26,27,29,32,33,47,48,61,69,81,84,90,123,124,134,142,143,195,204,213,223,224,0]),([q0,c1,a1,a0,a3,a4],[1,2,3,5,8,10,12,13,14,16,17,18,19,20,21,23,25,26,27,29,32,61,81,85,90,113,114,125,128,129,143,152,242,289,290,291,292,293,294]),([0x2222aaaa2222aaaa,a1,a0,a3,a4,a2],[1,2,3,5,8,10,13,14,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,83,88,123,124,125,129,192,193,199,215,216,236,250,251,308,309,310]),([n2,a1,a0,a3,a4,a2],[1,2,3,4,5,6,7,8,10,13,14,15,17,19,22,23,24,25,26,27,29,32,33,46,48,61,69,81,84,90,123,124,134,142,143,145,191,195,199,216,217,223,231,240,249,255]),([0xaaaa2222aaaa2222,a1,a0,a3,a4,a2],[1,2,3,4,5,8,9,10,11,13,14,17,19,22,23,24,25,26,27,28,29,30,31,32,33,34,47,48,69,84,123,124,125,134,192,193,213,214,216,217,223,249,308,317,318]),([w32,a1,a0,a3,a4,a2],[1,2,3,5,8,10,12,13,14,16,17,19,20,21,22,23,24,25,26,27,29,32,33,56,61,81,90,102,123,124,129,143,173,181,191,195,199,215,223,224,234,240,250,308]),([c2,a1,a0,y2,a3,a4,a2],[1,2,3,4,5,8,9,10,11,13,14,17,19,24,25,28,29,31,33,34,44,47,48,83,129,195,213,236,237,0]),([a1,a0,0xeeeecccceeeecccc,a3,a4,a2],[1,2,4,5,6,7,8,9,10,11,13,14,15,17,18,25,26,27,29,32,33,36,61,81,83,84,90,103,115,123,124,126,129,142,143,192,195,199,220,223,238,240,254,255,256]),([a1,a0,w40,a3,a4,a2],[1,2,3,4,5,8,9,10,11,12,13,14,16,17,18,20,21,25,26,27,29,32,33,61,81,90,102,123,124,128,134,143,173,192,195,199,218,219,223,224,240,282,285,0]),([a1,a0,a8,a3,a4,b0],[1,3,4,5,8,9,10,11,13,14,17,23,25,26,27,30,31,32,34,35,36,37,49,59,75,125,126,127,129,134,143,144,153,154,155,156,157,158,0]),([c2,a1,a0,a3,a4,b0],[1,2,4,5,8,9,10,11,13,14,17,23,25,26,27,30,31,32,34,36,38,39,40,41,125,126,127,129,134,141,143,155,157,162,163,164,165,0]),([c2,a1,a0,a3,a4,a2,b0],[1,2,4,5,8,9,10,11,13,17,18,23,24,25,84,85,87,89,90,91,92,126,127,129,134,193,195,198,199,219,223,0]),([t4,a1,a0,a3,a4,b0],[1,2,4,5,6,7,8,9,10,11,13,14,15,17,18,23,25,26,27,29,32,33,36,38,39,40,51,61,84,85,90,91,92,115,125,126,127,129,143,242,260,261,262,263,264,265,0]),([a1,a0,a3,a4,b4,b0],[1,2,5,8,10,12,13,14,15,16,17,23,24,25,26,27,30,31,34,36,37,41,44,49,59,62,75,89,119,125,126,127,129,134,195,231,267,269,274,275,276,0]),([q0,a1,a0,a3,a4,b0],[1,2,5,8,10,12,13,14,16,17,18,23,25,26,27,29,32,35,36,38,39,40,51,56,61,84,85,87,90,113,114,115,125,126,127,129,134,143,242,245,260,261,288,289,290,0]),([k4,a1,a0,a3,a4,b0],[1,2,4,5,6,7,8,9,10,11,13,14,16,17,23,24,25,26,27,30,31,34,35,36,37,44,49,59,62,75,125,126,127,129,143,195,274,275,298,299,300,301,0]),([a1,a0,c8,a4,a2],[1,2,4,5,8,9,10,11,12,13,14,15,16,17,18,20,22,23,24,26,29,31,32,33,34,43,84,85,115,126,134,135,137,138,0]),([a1,a0,a8,a3,a4,a2,b0],[1,3,4,5,8,9,10,11,13,17,18,24,25,36,84,85,86,89,90,91,92,129,134,143,192,219,223,238,242,255,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_G6x1_o : K true s30_T s30_t 5 s30_D5 s30_G6x1 = true := rfl
noncomputable def s30_D6 : BTree StP := (BN (BL s30_G6x0) (BL s30_G6x1))
theorem s30_I6 : LevelNT true s30_T 6 s30_D6 := (LN (s30_L6 s30_G6x0_o) (s30_L6 s30_G6x1_o))
abbrev s30_L7 {xs} := LL (xs := xs) s30_B s30_W s30_I6
noncomputable def s30_G7x0 : List StP := [([c2,a1,a0,a3,a4,a2],[1,2,3,4,5,8,9,10,11,13,14,17,18,19,22,23,24,25,26,27,28,29,30,31,32,33,34,47,48,69,83,123,124,125,129,143,191,192,193,194,195,0]),([w18,a1,a0,a3,a4,a2],[1,2,3,4,5,6,7,8,10,12,13,14,15,16,17,20,21,25,26,27,28,29,30,31,32,33,34,36,46,47,84,103,123,124,125,129,143,191,192,240,241,242,0]),([t4,a1,a0,a3,a4,a2],[1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,19,20,21,22,23,24,25,26,27,29,32,33,61,81,84,123,124,125,129,143,195,217,249,250,253,0]),([a1,a0,a3,a4,a2,b4],[1,2,3,5,8,10,12,13,14,15,16,17,19,20,21,22,24,25,26,27,28,29,30,31,33,34,36,44,62,83,88,123,124,125,129,134,215,217,230,242,250,0]),([q0,a1,a0,a3,a4,a2],[1,2,3,5,8,10,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,29,32,33,61,81,83,88,123,124,125,129,134,143,195,215,249,250,284,0]),([k4,a1,a0,a3,a4,a2],[1,2,3,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31,33,34,36,44,62,123,124,125,129,215,217,233,242,249,0]),([c7,a1,a0,a3,a4,a2],[1,2,3,4,5,6,7,8,10,12,13,14,15,16,17,19,22,23,24,25,26,27,28,29,30,31,32,33,34,46,48,69,86,123,124,125,129,191,193,195,240,302,0]),([a1,a0,a8,a3,a4,a2],[1,2,3,4,5,8,9,10,11,13,14,17,18,20,21,25,26,27,28,29,30,31,32,33,34,36,83,84,86,103,123,124,125,129,143,192,193,240,242,319,0]),([w0,a1,a0,a3,a4,a2],[1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,22,24,25,26,27,28,29,30,31,32,33,34,84,102,115,123,124,125,126,129,134,218,220,313,0]),([c1,a1,a0,a3,a4,a2],[1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,18,19,20,21,24,25,26,27,29,33,85,90,91,92,102,123,124,125,126,128,129,152,218,0]),([c1,a1,a0,a3,a4],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,23,25,26,27,28,30,31,32,34,125,126,128,129,152,0]),([a1,0xcccc0000cccc0000,a0,a3,a4,a2],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,23,24,25,26,27,28,29,30,31,32,33,34,83,123,124,125,128,129,218,220,304,0]),([a1,a0,a3,a4,b0],[1,2,4,5,6,7,8,9,10,11,12,13,14,15,17,23,25,26,27,30,31,32,34,35,36,37,38,39,40,125,126,127,128,0]),([a1,a0,a3,a4,a2,b0],[1,2,4,5,6,7,8,9,10,11,12,13,16,17,18,22,23,24,25,26,27,29,33,84,85,90,91,92,115,123,124,125,126,127,128,129,134,220,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_G7x0_o : K true s30_T s30_t 6 s30_D6 s30_G7x0 = true := rfl
noncomputable def s30_D7 : BTree StP := (BL s30_G7x0)
theorem s30_I7 : LevelNT true s30_T 7 s30_D7 := (s30_L7 s30_G7x0_o)
abbrev s30_L8 {xs} := LL (xs := xs) s30_B s30_W s30_I7
noncomputable def s30_G8x0 : List StP := [([a1,a0,a3,a4,a2],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,123,124,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_G8x0_o : K true s30_T s30_t 7 s30_D7 s30_G8x0 = true := rfl
noncomputable def s30_D8 : BTree StP := (BL s30_G8x0)
theorem s30_I8 : LevelNT true s30_T 8 s30_D8 := (s30_L8 s30_G8x0_o)
theorem s30_L : LowN true s30_R s30_T 9 := lowSearchT s30_B s30_I8 0 rfl
def s31_T : Nat := 0xccc0ffe2ccc0ffe2
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4]),(0x5555555555555555,4,[1,2,3,4]),(0x0f0f0f0f0f0f0f0f,4,[0,1,3,4]),(0x0000ffff0000ffff,4,[0,1,2,3]),(0x00ff00ff00ff00ff,4,[0,1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_Y : ∀ q ∈ s31_Z, SliceN true s31_R s31_T q := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s15_B s15_L rfl,mkSlice (w := 0) s31_B s14_B s14_L rfl,mkSlice (w := 0) s31_B s17_B s17_L rfl,mkSlice (w := 0) s31_B s25_B s25_L rfl,mkSlice (w := 0) s31_B s21_B s21_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s31_t : Tabs := (5,38,s31_C.map (mkCut true s31_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (22,2))) (RL (6,0))) (RN (RL (5,0)) (RL (5,17)))) (RN (RN (RN (RL (6,2)) (RL (10,24))) (RL (6,20))) (RN (RL (8,24)) (RL (8,16))))) (RN (RN (RN (RN (RL (1,2)) (RL (6,16))) (RL (26,24))) (RN (RL (10,3)) (RL (5,21)))) (RN (RN (RL (5,4)) (RL (8,4))) (RN (RL (1,17)) (RL (1,25)))))) (RN (RN (RN (RN (RN (RL (6,4)) (RL (22,17))) (RL (8,2))) (RN (RL (8,0)) (RL (22,18)))) (RN (RN (RN (RL (1,4)) (RL (6,28))) (RL (22,20))) (RN (RL (1,16)) (RL (26,18))))) (RN (RN (RN (RN (RL (1,3)) (RL (6,21))) (RL (10,2))) (RN (RL (11,3)) (RL (1,21)))) (RN (RN (RL (7,3)) (RL (12,4))) (RN (RL (5,3)) (RL (7,2))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s31_D3 : BTree StP := BL []
theorem s31_I3 : LevelNT true s31_T 3 s31_D3 := levelEmpty
abbrev s31_L4 {xs} := LL (xs := xs) s31_B s31_W s31_I3
noncomputable def s31_G4x0 : List StP := [([0x0c0c0c0c0c0c0c0c,a1,a0,a4,a2],[1,4,5,10,11,13,14,15,17,20,29,31,32,33,34,35]),([a1,a0,a3,a4,b0],[1,4,5,6,9,10,11,13,14,15,21,23,25,28,29,31,35,36,37,38])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_G4x0_o : K true s31_T s31_t 3 s31_D3 s31_G4x0 = true := rfl
noncomputable def s31_D4 : BTree StP := (BL s31_G4x0)
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := (s31_L4 s31_G4x0_o)
abbrev s31_L5 {xs} := LL (xs := xs) s31_B s31_W s31_I4
noncomputable def s31_G5x0 : List StP := [([a1,a0,a3,a4,a2],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,39,40,41,42,43,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_G5x0_o : K true s31_T s31_t 4 s31_D4 s31_G5x0 = true := rfl
noncomputable def s31_D5 : BTree StP := (BL s31_G5x0)
theorem s31_I5 : LevelNT true s31_T 5 s31_D5 := (s31_L5 s31_G5x0_o)
theorem s31_L : LowN true s31_R s31_T 6 := lowSearchT s31_B s31_I5 0 rfl
def s32_T : Nat := 0xdc50ff62dc50ff62
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4]) := mkSlice (w := 4) s32_B s18_B s18_L rfl
theorem s32_L : LowN true s32_R s32_T 8 := lowProjected (k := 7) s32_B s32_slice (by decide)
def s33_T : Nat := 0x50c062e250c062e2
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,7,15),(4,1,17)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4]) := mkSlice (w := 4) s33_B s20_B s20_L rfl
theorem s33_L : LowN true s33_R s33_T 8 := lowProjected (k := 7) s33_B s33_slice (by decide)
def s34_T : Nat := 0xdccc50c0dccc50c0
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,4,12),(4,2,18)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
def s34_Z : List SliceD := [(0x5555555555555555,4,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0x0000ffff0000ffff,4,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_Y : ∀ q ∈ s34_Z, SliceN true s34_R s34_T q := by
  unfold s34_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s34_B s22_B s22_L rfl,mkSlice (w := 4) s34_B s24_B s24_L rfl,mkSlice (w := 0) s34_B s28_B s28_L rfl,by simp⟩
def s34_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s34_t : Tabs := (3,37,s34_C.map (mkCut true s34_Z),(RN (RN (RN (RN (RN (RN (RL (6,4)) (RL (26,10))) (RL (19,3))) (RN (RL (7,3)) (RL (18,0)))) (RN (RN (RN (RL (7,5)) (RL (18,11))) (RL (6,0))) (RN (RL (6,15)) (RL (28,24))))) (RN (RN (RN (RN (RL (6,5)) (RL (6,13))) (RL (12,8))) (RN (RL (12,4)) (RL (12,0)))) (RN (RN (RL (6,2)) (RL (26,24))) (RN (RL (18,3)) (RL (12,20)))))) (RN (RN (RN (RN (RN (RL (12,13)) (RL (12,15))) (RL (12,29))) (RN (RL (7,2)) (RL (6,10)))) (RN (RN (RL (7,4)) (RL (7,13))) (RN (RL (18,2)) (RL (31,15))))) (RN (RN (RN (RN (RL (14,15)) (RL (6,11))) (RL (18,16))) (RN (RL (7,15)) (RL (12,24)))) (RN (RN (RL (6,3)) (RL (6,20))) (RN (RL (28,29)) (RL (28,20))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_W : TabsP true s34_R s34_T s34_t := ⟨cutsGoodT s34_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s34_D3 : BTree StP := BL []
theorem s34_I3 : LevelNT true s34_T 3 s34_D3 := levelEmpty
abbrev s34_L4 {xs} := LL (xs := xs) s34_B s34_W s34_I3
noncomputable def s34_G4x0 : List StP := [([j0,a0,a3,a4,a2],[1,2,7,11,13,14,18,19,21,23,24,25,28,34,35,36,37]),([w0,a1,a0,a3,a4],[1,2,4,7,8,10,11,12,13,19,26,27])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_G4x0_o : K true s34_T s34_t 3 s34_D3 s34_G4x0 = true := rfl
noncomputable def s34_D4 : BTree StP := (BL s34_G4x0)
theorem s34_I4 : LevelNT true s34_T 4 s34_D4 := (s34_L4 s34_G4x0_o)
abbrev s34_L5 {xs} := LL (xs := xs) s34_B s34_W s34_I4
noncomputable def s34_G5x0 : List StP := [([a1,a0,a3,a4,a2],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,38,39,40,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_G5x0_o : K true s34_T s34_t 4 s34_D4 s34_G5x0 = true := rfl
noncomputable def s34_D5 : BTree StP := (BL s34_G5x0)
theorem s34_I5 : LevelNT true s34_T 5 s34_D5 := (s34_L5 s34_G5x0_o)
theorem s34_L : LowN true s34_R s34_T 6 := lowSearchT s34_B s34_I5 0 rfl
def stop_T : Nat := 0xdccc50c0ffff62e2
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,7,15),(4,0,16),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_slice : SliceN true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5]) := mkSlice (w := 4) stop_B s30_B s30_L rfl
theorem stop_L : LowN true stop_R stop_T 10 := lowProjected (k := 9) stop_B stop_slice (by decide)
def na_Traw : Nat := 0xdccc50c0ffff62e2
theorem na_Tlt : na_Traw < 2 ^ 64 := by decide
theorem na_Tp : nrm true (W na_Traw) = W stop_T := by decide +kernel
def na_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5]),(0xff00ff00ff00ff00,8,[0,1,2,4,5]),(0x0000ffff0000ffff,8,[0,1,2,3,5]),(0x5555555555555555,6,[1,2,3,4,5]),(0x0000333300003333,5,[0,2,3,5]),(0xffffffff00000000,6,[0,1,2,3,4]),(0x00ff00ff00ff00ff,6,[0,1,2,4,5]),(0xffffffffffffffff,10,[0,1,2,3,4,5]),(0xf000f000f000f000,7,[0,1,4,5]),(0x3300330033003300,5,[0,2,4,5]),(0x5500550055005500,5,[1,2,4,5]),(0x000000000000ffff,5,[0,1,2,3]),(0x00000000ff00ff00,5,[0,1,2,4]),(0x0000f0f00000f0f0,7,[0,1,3,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem na_Y : ∀ q ∈ na_Z, SliceN true stop_R stop_T q := by
  unfold na_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 4) stop_B s30_B s30_L rfl,mkSlice (w := 8) stop_B s32_B s32_L rfl,mkSlice (w := 0) stop_B s33_B s33_L rfl,mkSlice (w := 0) stop_B s29_B s29_L rfl,mkSlice (w := 0) stop_B s19_B s19_L rfl,mkSlice (w := 32) stop_B s34_B s34_L rfl,mkSlice (w := 0) stop_B s31_B s31_L rfl,mkSlice (w := 0) stop_B stop_B stop_L rfl,mkSlice (w := 12) stop_B s18_B s18_L rfl,mkSlice (w := 8) stop_B s13_B s13_L rfl,mkSlice (w := 8) stop_B s16_B s16_L rfl,mkSlice (w := 0) stop_B s27_B s27_L rfl,mkSlice (w := 8) stop_B s26_B s26_L rfl,mkSlice (w := 4) stop_B s20_B s20_L rfl,by simp⟩
def na_S : RTree (Nat × Nat) := (RN (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (44,34))) (RL (60,56))) (RN (RN (RL (16,8)) (RL (6,15))) (RL (14,10)))) (RN (RN (RN (RL (16,0)) (RL (39,15))) (RL (58,42))) (RN (RL (7,3)) (RL (38,34))))) (RN (RN (RN (RN (RL (1,3)) (RL (17,49))) (RL (9,11))) (RN (RN (RL (6,12)) (RL (63,61))) (RL (39,47)))) (RN (RN (RN (RL (16,48)) (RL (16,52))) (RL (59,57))) (RN (RL (46,15)) (RL (24,57)))))) (RN (RN (RN (RN (RN (RL (1,2)) (RL (1,53))) (RL (27,43))) (RN (RN (RL (50,34)) (RL (21,61))) (RL (31,15)))) (RN (RN (RN (RL (60,61)) (RL (39,45))) (RL (44,37))) (RN (RL (9,41)) (RL (31,61))))) (RN (RN (RN (RN (RL (44,36)) (RL (44,45))) (RL (6,36))) (RN (RL (20,4)) (RL (17,48)))) (RN (RN (RN (RL (44,40)) (RL (6,3))) (RL (13,15))) (RN (RL (27,15)) (RL (5,37))))))) (RN (RN (RN (RN (RN (RN (RL (6,4)) (RL (50,35))) (RL (46,47))) (RN (RN (RL (60,52)) (RL (7,2))) (RL (5,33)))) (RN (RN (RN (RL (18,3)) (RL (7,45))) (RL (1,8))) (RN (RL (14,12)) (RL (9,45))))) (RN (RN (RN (RN (RL (6,2)) (RL (39,35))) (RL (50,49))) (RN (RL (16,4)) (RL (9,33)))) (RN (RN (RN (RL (1,33)) (RL (24,56))) (RL (9,8))) (RN (RL (27,57)) (RL (38,36)))))) (RN (RN (RN (RN (RN (RL (14,15)) (RL (39,37))) (RL (38,37))) (RN (RN (RL (27,11)) (RL (24,8))) (RL (59,43)))) (RN (RN (RN (RL (19,3)) (RL (6,52))) (RL (1,37))) (RN (RL (51,35)) (RL (13,45))))) (RN (RN (RN (RN (RL (7,15)) (RL (16,2))) (RL (58,56))) (RN (RL (51,49)) (RL (5,36)))) (RN (RN (RN (RL (50,48)) (RL (17,61))) (RL (7,37))) (RN (RL (44,12)) (RL (5,3))))))))
def na_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (8,[(1,1,3)]))) (RN (RL (0,[(1,0,1),(1,5,3)])) (RL (0,[(1,1,3),(0,5,0)])))) (RN (RN (RL (9,[])) (RL (0,[(0,0,4)]))) (RN (RL (2,[(0,0,3),(3,5,2)])) (RL (13,[(1,1,3),(0,4,2)]))))) (RN (RN (RN (RL (0,[(0,0,1),(0,5,2)])) (RL (0,[(0,0,4),(1,0,3)]))) (RN (RL (7,[(0,0,3),(3,6,2),(1,0,4)])) (RL (0,[(1,1,4),(0,5,0)])))) (RN (RN (RL (1,[(3,0,2),(1,0,1)])) (RL (0,[(1,0,4),(0,5,2),(1,1,4)]))) (RN (RL (1,[(3,0,2),(1,0,4)])) (RL (0,[(0,2,4)])))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,3,4)]))) (RN (RL (2,[(0,0,3)])) (RL (0,[(1,1,3),(1,5,4)])))) (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(0,0,4),(1,0,4)]))) (RN (RL (1,[(1,0,4),(1,1,4)])) (RL (13,[(1,1,3),(3,1,3)]))))) (RN (RN (RN (RL (0,[(0,0,1),(1,5,4)])) (RL (2,[(1,1,4)]))) (RN (RL (7,[(0,0,3),(3,6,2),(1,0,5)])) (RL (8,[(3,1,3),(1,1,3)])))) (RN (RN (RL (7,[(0,1,5),(1,6,0)])) (RL (0,[(0,1,2)]))) (RN (RL (1,[(1,1,4)])) (RL (0,[(1,3,4),(0,5,0)]))))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(1,1,4),(3,1,4)]))) (RN (RL (0,[(1,0,1),(1,5,4)])) (RL (0,[(1,1,3),(1,1,4)])))) (RN (RN (RL (0,[(1,1,4)])) (RL (7,[(0,0,5),(1,1,5)]))) (RN (RL (0,[(0,0,2),(1,0,4)])) (RL (0,[(1,1,4),(2,5,0)]))))) (RN (RN (RN (RL (0,[(0,0,1),(1,5,3)])) (RL (13,[(0,0,1),(1,4,3)]))) (RN (RL (7,[(1,0,5),(0,6,3)])) (RL (2,[(1,1,4),(0,5,2)])))) (RN (RN (RL (0,[(1,0,1),(1,0,3)])) (RL (0,[(1,0,4),(0,5,2)]))) (RN (RL (0,[(0,1,4)])) (RL (0,[(0,2,4),(1,5,3)])))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,0,2),(3,0,2)]))) (RN (RL (1,[(1,0,3)])) (RL (0,[(0,1,4),(1,5,3)])))) (RN (RN (RL (2,[(1,0,1)])) (RL (0,[(1,0,4)]))) (RN (RL (1,[(3,0,2),(1,0,4),(1,1,4)])) (RL (0,[(0,2,4),(1,5,0),(1,1,4)]))))) (RN (RN (RN (RL (7,[(1,1,5)])) (RL (0,[(1,0,3),(1,5,4)]))) (RN (RL (2,[(2,0,3)])) (RL (0,[(1,1,4),(0,5,2),(3,1,4)])))) (RN (RN (RL (7,[(0,0,5),(1,6,1)])) (RL (1,[(1,1,3)]))) (RL (8,[(1,1,3),(2,4,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (6,[(1,1,4)]))) (RN (RL (0,[(1,0,1),(0,5,4)])) (RL (0,[(0,1,4),(1,1,3)])))) (RN (RN (RL (0,[(0,0,1),(1,0,1)])) (RL (0,[(0,0,4),(1,5,1)]))) (RN (RL (1,[(3,0,3)])) (RL (0,[(2,0,4),(1,5,1),(1,1,4)]))))) (RN (RN (RN (RL (6,[])) (RL (0,[(1,0,3),(0,5,1)]))) (RN (RL (0,[(0,0,2),(1,5,4)])) (RL (7,[(1,1,5),(2,6,0)])))) (RN (RN (RL (10,[])) (RL (0,[(1,0,4),(0,5,1)]))) (RN (RL (0,[(1,1,3)])) (RL (0,[(0,2,4),(1,5,0)])))))) (RN (RN (RN (RN (RL (1,[(0,0,1)])) (RL (1,[(3,0,2)]))) (RN (RL (0,[(0,0,2),(1,5,1)])) (RL (0,[(0,1,4),(1,5,0)])))) (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(0,0,4),(1,1,4)]))) (RN (RL (0,[(0,0,2),(1,0,4),(1,1,4)])) (RL (2,[(1,1,4),(2,5,3)]))))) (RN (RN (RN (RL (1,[(0,0,1),(1,5,4)])) (RL (0,[(1,0,3),(0,5,4)]))) (RN (RL (0,[(0,0,2),(1,0,3)])) (RL (2,[(1,1,4),(0,5,3)])))) (RN (RN (RL (0,[(1,0,1),(1,1,4)])) (RL (0,[(0,1,2),(1,5,0)]))) (RN (RL (1,[(1,1,4),(0,5,2)])) (RL (0,[(1,3,4),(0,5,1)]))))))) (RN (RN (RN (RN (RN (RL (0,[(0,0,1)])) (RL (0,[(0,0,2),(0,2,4)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(1,1,3),(0,5,4)])))) (RN (RN (RL (0,[(0,0,1),(1,1,4)])) (RL (0,[(0,0,4),(1,5,3)]))) (RN (RL (1,[(1,0,4)])) (RL (0,[(1,1,4),(2,5,3),(3,1,4)]))))) (RN (RN (RN (RL (0,[(0,0,1),(0,5,4)])) (RL (0,[(1,0,3),(1,1,4)]))) (RN (RL (7,[(0,0,3),(1,0,5)])) (RL (8,[(1,1,3),(0,4,0)])))) (RN (RN (RL (11,[])) (RL (2,[(1,0,4),(0,5,3)]))) (RN (RL (0,[(0,0,2),(1,1,4)])) (RL (1,[(1,3,4)])))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(1,0,3)]))) (RN (RL (0,[(0,0,2),(1,5,3)])) (RL (0,[(0,1,4),(1,1,4)])))) (RN (RN (RL (0,[(0,0,2),(1,0,1)])) (RL (0,[(1,0,4),(1,1,4)]))) (RN (RL (12,[])) (RL (0,[(1,1,4),(2,1,4)]))))) (RN (RN (RN (RL (8,[(0,0,1),(1,4,3)])) (RL (2,[(1,0,4)]))) (RN (RL (1,[(3,0,2),(1,0,3)])) (RL (13,[(1,1,3)])))) (RN (RN (RL (0,[(1,0,1),(0,5,2)])) (RL (0,[(0,1,2),(1,5,3)]))) (RL (0,[(1,1,4),(0,5,2)]))))))))
def na_DR : RTree (Nat × Nat × Nat × Nat) := (RN (RN (RN (RN (RN (RL (1,0,16,48)) (RL (44,8,9,11))) (RN (RL (44,4,5,15)) (RL (1,35,39,47)))) (RN (RN (RL (5,37,39,35)) (RL (44,45,39,47))) (RN (RL (44,4,5,37)) (RL (44,12,14,15))))) (RN (RN (RN (RL (6,4,5,37)) (RL (44,45,13,15))) (RN (RL (6,37,7,15)) (RL (44,36,6,15)))) (RN (RN (RL (24,56,60,61)) (RL (20,52,60,61))) (RL (44,12,13,15))))) (RN (RN (RN (RN (RL (1,3,7,15)) (RL (16,48,17,49))) (RN (RL (5,37,39,47)) (RL (44,8,9,47)))) (RN (RN (RL (24,56,60,52)) (RL (20,52,60,56))) (RL (9,8,24,56)))) (RN (RN (RN (RL (16,48,60,61)) (RL (44,37,7,15))) (RN (RL (44,8,9,15)) (RL (44,12,28,61)))) (RN (RN (RL (5,37,39,15)) (RL (6,15,31,61))) (RL (16,48,60,53))))))
def na_KW : RTree KwD := (RN (RN (RN (RN (RN (RN (RL (5,4,44,45,5,4)) (RL (7,56,58,4,60,3))) (RL (1,0,14,15,1,0))) (RN (RL (6,56,26,36,60,2)) (RL (19,4,14,48,20,3)))) (RN (RN (RL (1,0,60,61,1,0)) (RL (59,57,9,11,59,57))) (RN (RL (50,56,9,11,50,56)) (RL (16,48,44,12,16,48))))) (RN (RN (RN (RL (44,36,7,15,44,36)) (RL (51,49,1,3,51,49))) (RN (RL (1,37,44,8,1,37)) (RL (6,57,60,3,27,36)))) (RN (RN (RL (39,37,1,3,39,37)) (RL (6,4,1,3,6,4))) (RN (RL (59,49,1,11,59,49)) (RL (7,15,14,2,7,15)))))) (RN (RN (RN (RN (RL (9,8,44,45,9,8)) (RL (58,56,9,11,58,56))) (RN (RL (14,15,1,33,14,15)) (RL (6,61,60,2,31,36)))) (RN (RN (RL (6,56,58,4,60,2)) (RL (38,56,58,36,60,34))) (RN (RL (50,49,1,2,50,49)) (RL (50,4,14,48,20,34))))) (RN (RN (RN (RL (1,0,46,15,1,0)) (RL (1,0,46,47,1,0))) (RN (RL (38,37,9,11,38,37)) (RL (6,2,9,45,6,2)))) (RN (RN (RL (44,12,1,33,44,12)) (RL (6,12,1,32,6,12))) (RN (RL (7,56,26,37,60,3)) (RL (50,4,6,48,20,34)))))))
def na_t : TabsN := (85,126,29,na_S,na_C.map (mkCut true na_Z),na_DR,na_KW)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem na_W : TabsNP stop_R na_Traw stop_T na_t := ⟨RTree.allB_ok rfl,cutsGoodT na_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def na_E : BTree StP := BL []
abbrev KN b t nB nT := levelOKN na_Traw b t nB nT na_t
abbrev LN2 {b t l r} := @levelNodeN na_Traw b t l r
noncomputable def D0_0 : BTree StP := BL []
theorem I0_0 : LevelNN na_Traw 0 0 D0_0 := levelEmptyN
noncomputable def D1_0 : BTree StP := BL []
theorem I1_0 : LevelNN na_Traw 1 0 D1_0 := levelEmptyN
noncomputable def D2_0 : BTree StP := BL []
theorem I2_0 : LevelNN na_Traw 2 0 D2_0 := levelEmptyN
abbrev L3_0 {xs} := levelLeafN (b := 3) (t := 0) (nextB := D2_0) (nextT := na_E) (xs := xs) na_Tlt na_Tp na_W (Or.inr I2_0) (Or.inl rfl)
noncomputable def g0 : List StP := [([a7,a1,t8,f9],h34),([m9,a1,a0,f9],[1,5,7,8,9,24]),([a7,a1,j2,f9],h34),([0x50c050c073f373f3,a0,a2,b6],[3,9,10,13])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g0o : KN 3 0 D2_0 na_E g0 = true := rfl
noncomputable def D3_0 : BTree StP := (BL g0)
theorem I3_0 : LevelNN na_Traw 3 0 D3_0 := (L3_0 g0o)
abbrev L4_0 {xs} := levelLeafN (b := 4) (t := 0) (nextB := D3_0) (nextT := na_E) (xs := xs) na_Tlt na_Tp na_W (Or.inr I3_0) (Or.inl rfl)
noncomputable def g1 : List StP := [([a7,t1,a1,a0,f9],h31),([a7,e0,a1,a0,f9],h31),([a7,d9,a1,t8,a2],[4,5,7,10,13,24,44,0]),([m9,d9,a1,a0,a2],[1,5,7,8,9,10,24,0]),([a7,d9,a1,j2,a2],[4,5,7,10,13,21,24,0]),([q1,m9,a0,a2,b6],h30),([a7,w21,a0,a2,b6],[1,3,4,9,10,11,13,0]),([a7,b2,j2,a2,b6],[1,3,4,10,13,16,22,44]),([m9,b2,a0,a2,b6],h30)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g1o : KN 4 0 D3_0 na_E g1 = true := rfl
noncomputable def D4_0 : BTree StP := (BL g1)
theorem I4_0 : LevelNN na_Traw 4 0 D4_0 := (L4_0 g1o)
abbrev L5_0 {xs} := levelLeafN (b := 5) (t := 0) (nextB := D4_0) (nextT := na_E) (xs := xs) na_Tlt na_Tp na_W (Or.inr I4_0) (Or.inl rfl)
noncomputable def g2 : List StP := [([a7,e0,b2,a0,a2,b8],[1,8,10,13,16,18,21,22,44,265]),([a7,b5,a0,j3,a2,b6],[4,6,9,10,11,13,18,46,47,0]),([a7,d9,a1,a0,a4,f9],h25),([a7,b2,a1,a0,a4,f9],h25),([a7,b2,a1,a0,a4,z2],[6,7,10,11,13,21,24,27,42,44]),([a7,d9,a0,a8,a4,a2],h27),([a7,b2,a0,a8,b1,a2],h28),([a7,b2,a0,a8,b9,a2],[3,4,9,10,11,13,18,27,30,43,44]),([a7,k3,a0,a8,b1,a2],h28),([a7,w22,a0,a8,a4,a2],h27),([a7,d9,a1,a0,c4,a2],[1,6,9,10,11,13,18,43,44,47,59]),([a7,t1,d9,a1,a0,a2],[1,5,8,9,10,13,18,24,43,44,0]),([a7,e0,d9,a1,a0,a2],[1,5,8,9,10,13,18,24,32,43,0]),([a7,k3,a1,a0,c5,a2],[1,4,5,9,10,11,13,30,43,44,148]),([j6,m9,a0,a3,a2,b6],[1,4,8,10,13,16,22,32,59,0]),([a7,b2,a0,c3,a2,b6],[1,3,4,7,9,10,11,13,44,0]),([a7,w25,a0,a3,a2,b6],[1,3,4,6,7,10,13,15,22,44,0]),([a7,e0,b2,a0,a2,b6],[1,3,6,10,13,16,18,22,44,0]),([a7,k5,a1,a0,d8,a2],[1,4,5,9,10,11,13,18,24,25,32,148]),([a7,b2,a1,j2,a2,a6],[1,4,5,10,13,22,24,44,151,0]),([m9,b2,a1,a0,a2,a6],[1,5,7,8,10,22,24,0]),([e1,m9,a1,a0,a9,a2],[1,4,5,9,25,32,51,59,81])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g2o : KN 5 0 D4_0 na_E g2 = true := rfl
noncomputable def D5_0 : BTree StP := (BL g2)
theorem I5_0 : LevelNN na_Traw 5 0 D5_0 := (L5_0 g2o)
abbrev L6_0 {xs} := levelLeafN (b := 6) (t := 0) (nextB := D5_0) (nextT := na_E) (xs := xs) na_Tlt na_Tp na_W (Or.inr I5_0) (Or.inl rfl)
noncomputable def g3 : List StP := [([a7,b2,a0,a8,a4,a2,a5],[3,6,7,11,13,17,19,27,30,42,44,249,0]),([a7,b2,a0,a4,a2,b8],[1,5,6,7,10,11,13,16,21,22,44,140,262,0]),([a7,e0,b2,a1,a0,a2,a5],[1,8,10,13,18,19,21,22,24,32,43,44,151,270,0]),([a7,n0,a0,a8,a3,a4,a2],[3,6,7,8,10,13,17,22,27,30,42,44,0]),([a7,b5,a0,a3,c3,a2,b6],[1,3,4,6,10,11,13,15,22,44,46,0]),([a7,b5,a0,e2,a3,a2,b6],[6,8,10,13,16,18,22,46,47,59,266]),([a7,w29,a0,e2,a3,a2,b6],[1,8,10,13,16,18,22,47,59,148,266]),([a7,b2,a0,a8,a4,a2,a6],[3,6,7,10,11,17,27,30,42,44,249,0]),([a7,b2,a0,a4,a2,b6],[1,3,6,7,10,11,13,17,22,27,30,36,44,249,0]),([a7,e0,b2,a1,a0,a2,a6],[1,5,8,10,13,18,22,24,43,44,151,0]),([a7,b2,a0,a3,a4,a2,b6],[1,3,7,8,10,13,17,22,27,30,44,266])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g3o : KN 6 0 D5_0 na_E g3 = true := rfl
noncomputable def g4 : List StP := [([a7,d9,a1,a0,a4,a2],[5,6,7,9,10,11,13,30,36,44,148,249,267,0]),([a7,b2,a1,a0,b1,a2],[2,5,6,10,11,13,18,22,30,43,44,150,151,249,0]),([a7,b2,a1,a0,b9,a2],[2,4,5,10,11,13,18,22,27,30,43,44,150,151,262,0]),([a7,k3,a1,a0,b1,a2],[2,5,6,10,11,13,18,22,27,30,43,44,151,249,267,0]),([a7,w22,a1,a0,a4,a2],[2,5,6,10,11,13,22,30,44,148,151,249,267,0]),([a7,d9,a1,a0,a9,a4,a2],[5,7,8,11,13,27,30,31,36,42,44,267,0]),([a7,d9,b2,a1,a0,a4,a2],[5,7,10,13,17,22,27,30,36,42,44,151,267,0]),([a7,v3,b2,a1,a0,a4,a2],[4,6,10,13,16,17,21,22,27,32,36,42,44,139,151,0]),([a7,k3,a1,a0,a3,b1,a2],[2,10,13,18,22,27,30,43,44,151,267]),([a7,b5,a0,a8,a9,a4,a2],[3,6,7,8,9,11,13,27,30,31,32,42,0]),([a7,b5,a0,a8,a3,b1,a2],h20),([a7,b5,a0,a8,a3,b9,a2],[3,4,6,10,11,13,15,18,22,27,30,43,44,0]),([a7,k5,a0,a8,a3,b1,a2],[3,6,8,10,11,13,15,18,22,30,32,43,44,0]),([a7,w27,a0,a8,a3,a4,a2],h20),([a7,b5,a0,a9,j9,a4,a2],[1,5,7,8,9,13,25,27,30,31,44,46,267]),([a7,b5,a1,a0,c4,a9,a2],[1,8,9,11,13,24,25,31,43,47,59,0]),([a7,w30,a1,a0,c4,a9,a2],[1,5,8,9,11,13,24,25,43,51,59,193,0]),([a7,k5,a1,a0,a3,c5,a2],[1,4,5,10,13,22,25,30,43,44,148,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g4o : KN 6 0 D5_0 na_E g4 = true := rfl
noncomputable def D6_0 : BTree StP := (BN (BN (BN (BN (BL g3) (BL g4)) (BL [])) (BL [])) (BL []))
theorem I6_0 : LevelNN na_Traw 6 0 D6_0 := (LN2 (LN2 (LN2 (LN2 (L6_0 g3o) (L6_0 g4o)) levelEmptyN) levelEmptyN) levelEmptyN)
abbrev L7_0 {xs} := levelLeafN (b := 7) (t := 0) (nextB := D6_0) (nextT := na_E) (xs := xs) na_Tlt na_Tp na_W (Or.inr I6_0) (Or.inl rfl)
noncomputable def g5 : List StP := [([a7,b2,a1,a0,a4,a2,a5],[5,6,7,10,11,13,19,21,22,24,32,44,150,262,0]),([a7,b5,a0,a8,a3,a4,a2,a6],[3,6,7,8,10,11,17,22,27,30,42,44,249,0]),([a7,b5,a0,a3,a4,a2,b6],[1,3,6,7,8,10,11,13,15,17,22,27,30,36,44,46,249,0]),([a7,n0,a1,a0,a3,a4,a2],[5,6,7,8,9,10,13,15,32,36,148,249,0]),([a7,b2,a1,a0,a4,a2,a6],[5,6,7,10,11,13,22,30,36,42,44,150,249,0]),([a7,b5,a0,a8,a3,a4,a2,a5],[3,6,7,8,11,13,15,17,19,22,27,30,42,44,249,0]),([a7,b5,a0,a3,a4,a2,b8],[1,4,5,6,7,8,9,10,11,13,15,16,21,138,139,262,0]),([a7,b5,a1,a0,a9,a4,a2],[5,7,8,9,11,13,25,30,31,32,36,44,147,249,0]),([a7,b5,a1,a0,a3,b1,a2],[2,5,6,8,9,10,11,13,15,18,24,43,150,249,0]),([a7,b5,a1,a0,a3,b9,a2],[2,4,5,6,9,10,11,13,15,18,24,27,43,150,262,0]),([a7,k5,a1,a0,a3,b1,a2],[2,5,8,10,11,13,15,18,22,25,30,43,44,151,193,249,0]),([a7,w27,a1,a0,a3,a4,a2],[2,5,6,7,8,9,10,13,15,24,32,148,249,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g5o : KN 7 0 D6_0 na_E g5 = true := rfl
noncomputable def D7_0 : BTree StP := (BL g5)
theorem I7_0 : LevelNN na_Traw 7 0 D7_0 := (L7_0 g5o)
abbrev L8_0 {xs} := levelLeafN (b := 8) (t := 0) (nextB := D7_0) (nextT := na_E) (xs := xs) na_Tlt na_Tp na_W (Or.inr I7_0) (Or.inl rfl)
noncomputable def g6 : List StP := [([a7,b5,a1,a0,a3,a4,a2,a6],[5,6,7,8,9,10,11,13,15,36,42,145,146,249,0]),([a7,b5,a1,a0,a3,a4,a2,a5],[5,6,7,8,9,10,11,13,15,19,21,24,32,145,146,262,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g6o : KN 8 0 D7_0 na_E g6 = true := rfl
noncomputable def D8_0 : BTree StP := (BL g6)
theorem I8_0 : LevelNN na_Traw 8 0 D8_0 := (L8_0 g6o)
noncomputable def D9_0 : BTree StP := BL []
theorem I9_0 : LevelNN na_Traw 9 0 D9_0 := levelEmptyN
noncomputable def D10_0 : BTree StP := BL []
theorem I10_0 : LevelNN na_Traw 10 0 D10_0 := levelEmptyN
noncomputable def D0_1 : BTree StP := BL []
theorem I0_1 : LevelNN na_Traw 0 1 D0_1 := levelEmptyN
noncomputable def D1_1 : BTree StP := BL []
theorem I1_1 : LevelNN na_Traw 1 1 D1_1 := levelEmptyN
noncomputable def D2_1 : BTree StP := BL []
theorem I2_1 : LevelNN na_Traw 2 1 D2_1 := levelEmptyN
abbrev L3_1 {xs} := levelLeafN (b := 3) (t := 1) (nextB := D2_1) (nextT := D3_0) (xs := xs) na_Tlt na_Tp na_W (Or.inr I2_1) (Or.inr I3_0)
noncomputable def g7 : List StP := [([0xaf3faf3f8c0c8c0c,a0,a2,b6],[4,7,9,10,0]),([a1,t8,f9,a6],[1,4,6,9,11,14,0]),([a1,j2,f9,a6],[1,4,6,7,9,11,14,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g7o : KN 3 1 D2_1 D3_0 g7 = true := rfl
noncomputable def D3_1 : BTree StP := (BL g7)
theorem I3_1 : LevelNN na_Traw 3 1 D3_1 := (L3_1 g7o)
abbrev L4_1 {xs} := levelLeafN (b := 4) (t := 1) (nextB := D3_1) (nextT := D4_0) (xs := xs) na_Tlt na_Tp na_W (Or.inr I3_1) (Or.inr I4_0)
noncomputable def g8 : List StP := [([w21,a0,a2,a6,b6],[1,4,9,10,11,14,0]),([b2,j2,a2,a6,b6],[1,4,7,10,14,16,22,0]),([q1,v9,a0,a2,b6],[1,6,9,10,11,16,22,0]),([q5,a0,a3,z1,a5],[1,4,6,7,10,13,15,22,30]),([0xaf3faf3faf3faf3f,a0,a2,a6,b6],[3,4,7,9,10,241,0]),([t1,a1,a0,f9,a6],[1,8,9,11,14,24,0]),([e0,a1,a0,f9,a6],[1,7,8,9,11,14,24,0]),([d9,a1,t8,a2,a6],h33),([d9,a1,j2,a2,a6],h33)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g8o : KN 4 1 D3_1 D4_0 g8 = true := rfl
noncomputable def D4_1 : BTree StP := (BL g8)
theorem I4_1 : LevelNN na_Traw 4 1 D4_1 := (L4_1 g8o)
abbrev L5_1 {xs} := levelLeafN (b := 5) (t := 1) (nextB := D4_1) (nextT := D5_0) (xs := xs) na_Tlt na_Tp na_W (Or.inr I4_1) (Or.inr I5_0)
noncomputable def g9 : List StP := [([b2,a0,c5,a2,a5,b8],[1,5,6,7,9,11,19,30,40,253]),([b2,a0,j2,a2,a5,b8],[1,5,7,9,14,19,22,34,253,264]),([b2,a0,c3,a2,a6,b6],[1,4,7,9,10,11,14,0]),([w25,a0,a3,a2,a6,b6],[1,4,6,7,9,10,14,15,22,0]),([e0,b2,a0,a2,a6,b6],[1,6,9,10,14,16,18,22,0]),([e0,a0,u4,b4,a5],[1,5,8,11,13,16,21,247,248]),([a1,0xaf0f0000bf3f0000,n3,a0,a4,a6],[1,7,9,12,14,15,17,30,32,42]),([e0,b2,a0,a2,b8,a6],[1,8,9,12,14,16,18,22,264,0]),([b5,a0,j3,a2,a6,b6],[1,4,6,9,10,11,18,27,46,0]),([w11,b3,a0,a2,a6,b6],[4,6,7,9,10,11,14,58,248,0]),([a7,b3,a0,j3,a2,b6],[1,3,4,6,9,10,11,13,18,27,58,0]),([d9,a1,a0,a4,f9,a6],[1,7,9,11,12,14,30,39,42,0]),([b2,a1,a0,a4,f9,a6],[7,9,10,11,13,14,30,33,39,42,0]),([q1,w38,a0,a2,a6,b6],[1,4,6,9,10,11,14,16,22,241,0]),([b2,a1,j2,a2,a5,a6],[5,6,7,9,10,19,21,22,24,30,53,247,264]),([j6,v9,a0,a3,a2,b6],[1,8,9,10,11,14,16,22,32,59,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g9o : KN 5 1 D4_1 D5_0 g9 = true := rfl
noncomputable def g10 : List StP := [([0xa000a000b333b333,a1,a0,c4,a9,a2],[1,5,9,18,24,25,43,51,59,241]),([e1,a1,v9,a0,a9,a2],[1,9,13,16,25,32,51,59,81,241,0]),([a7,f3,a1,a0,d8,a2],[1,5,8,9,13,18,20,24,25,27,32,0]),([0x5fff5fff4ccc4ccc,a1,a0,c4,a9,a2],[4,6,9,13,16,18,25,43,51,59])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g10o : KN 5 1 D4_1 D5_0 g10 = true := rfl
noncomputable def g11 : List StP := [([n3,a0,a8,a4,a2,a6],[1,7,9,10,14,15,17,30,32,42]),([b2,a0,a8,c5,a2,a5],[3,4,7,9,10,13,14,15,22,30,254]),([b2,j2,a8,a2,a5],[1,3,7,10,13,14,22,32,34,247,248]),([b2,a0,c5,a2,b4,a5],[1,5,6,7,10,11,13,30,247,253]),([a1,n3,a0,c4,a2,a6],[1,6,12,14,15,18,39,43,44,59]),([b2,a0,c5,p2,a2,a5],[1,3,4,9,10,11,13,14,30,43,253]),([w20,a1,a0,a2,a5],[5,8,9,12,13,14,16,18,148,253,254]),([w20,a1,a0,c5,a2,a5],[1,4,5,6,9,12,13,14,33,45,148,253]),([b2,a1,t9,c5,a2,a5],[1,5,7,9,12,13,14,23,45,53,253]),([k5,a1,a0,d8,a2,a6],[1,4,8,9,12,14,18,25,30,148,0]),([j5,f3,a1,a0,a2,a6],[1,7,8,9,14,20,24,32,148]),([d9,a0,a8,a4,a2,a6],[1,6,7,9,10,14,17,30,33,42,0]),([b2,a0,a8,b1,a2,a6],h29),([b2,a0,a8,b9,a2,a6],[4,9,10,13,14,15,18,22,30,43,0]),([k3,a0,a8,b1,a2,a6],h29),([d9,a1,a0,c4,a2,a6],[1,6,9,12,14,18,43,59,215,0]),([t1,d9,a1,a0,a2,a6],[1,8,9,12,14,18,24,43,0]),([b2,a1,j2,a2,a6],[1,7,8,12,14,21,22,24,151,248,0]),([e0,d9,a1,a0,a2,a6],[1,8,9,10,13,14,18,24,43,0]),([a1,w37,a0,a2,a5],[3,6,7,9,12,13,14,16,148,253,254]),([a1,w37,a0,c5,a2,a5],[1,6,7,9,12,13,14,15,45,148,253]),([u8,q5,a0,a3,a2,a5],[2,4,6,9,10,13,14,15,22,30,37,148,0]),([w9,0x0fff0fff0ccc0ccc,a1,a0,a9,a2],[4,6,7,9,12,14,16,24,25,51]),([k3,a1,a0,c5,a2,a6],[1,6,9,12,14,22,30,43,148,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g11o : KN 5 1 D4_1 D5_0 g11 = true := rfl
noncomputable def g12 : List StP := [([e0,a1,a0,w57,a5],[1,5,8,13,14,16,65,215,248,253]),([b2,a1,a0,a4,z2,a6],[4,6,7,9,10,13,14,16,22,30,42,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g12o : KN 5 1 D4_1 D5_0 g12 = true := rfl
noncomputable def g13 : List StP := [([d4,b3,a0,a3,z1,a5],[1,2,4,6,7,10,11,13,15,22,30,32,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g13o : KN 5 1 D4_1 D5_0 g13 = true := rfl
noncomputable def D5_1 : BTree StP := (BN (BN (BN (BN (BL g9) (BN (BL g10) (BL g11))) (BL [])) (BL g12)) (BL g13))
theorem I5_1 : LevelNN na_Traw 5 1 D5_1 := (LN2 (LN2 (LN2 (LN2 (L5_1 g9o) (LN2 (L5_1 g10o) (L5_1 g11o))) levelEmptyN) (L5_1 g12o)) (L5_1 g13o))
abbrev L6_1 {xs} := levelLeafN (b := 6) (t := 1) (nextB := D5_1) (nextT := D6_0) (xs := xs) na_Tlt na_Tp na_W (Or.inr I5_1) (Or.inr I6_0)
noncomputable def g14 : List StP := [([n0,a0,a8,a3,a4,a2,a6],[1,4,6,7,8,9,10,17,22,30,42,250,0]),([a7,b3,c6,a8,a3,a4,a2],[1,4,6,7,9,20,22,30,32,36,37,42,223,249]),([b2,a0,b9,a2,a5,b8],[1,2,5,6,11,14,18,19,40,247,262,0]),([b2,a0,d2,a2,a5,b8],[1,2,6,11,14,16,18,19,37,247,253,262]),([b2,a0,t9,a4,a2,a5,b8],[1,5,6,7,17,19,23,34,36,56,247,258]),([e0,b2,a0,a2,a5,b8],[1,5,8,14,16,18,19,22,26,50,247,253,0]),([b2,j0,a0,a2,a5,b8],[1,2,5,6,14,15,16,19,22,111,247,262]),([b2,a0,a4,a2,a6,b6],[1,6,7,10,11,14,17,23,30,36,249,0]),([b2,a0,a3,a4,a2,a6,b6],[1,7,8,10,14,17,23,30,36,266,0]),([e0,a1,a0,a2,u4,a5],[1,5,7,8,13,14,16,21,215,247,248,0]),([j6,w38,a0,a3,a2,a6,b6],[1,4,8,9,10,14,16,22,59,60,248,266,0]),([a7,a1,c6,c4,a9,a2],[1,8,9,11,16,18,39,51,194,243]),([a1,a0,c6,a9,e3,a2],[1,6,7,9,11,12,25,27,31,37,78,241]),([a7,a1,c6,c4,a3,a2],[1,2,5,6,8,9,11,12,18,22,24,26,39,241])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g14o : KN 6 1 D5_1 D6_0 g14 = true := rfl
noncomputable def g15 : List StP := [([n1,a0,a8,a3,a4,a2,a6],[1,4,6,7,9,10,17,22,27,30,42,215,250]),([b2,a0,a4,a2,a5,b6],[1,6,7,11,14,17,19,36,37,247,249,253]),([b2,a0,a4,a2,b8,a6],[1,6,7,11,12,14,23,30,36,140,262,0]),([b2,m4,a0,a4,a2,a5,b8],[1,5,7,9,11,14,17,19,21,25,246,249]),([b5,a0,a3,c5,a2,a5,b8],[1,4,5,6,7,8,9,11,15,19,22,30,40,253,0]),([d4,b3,a0,a3,a2,a5,b8],[1,2,6,7,8,9,11,15,19,22,30,40,217,253]),([b5,a0,a3,c3,a2,a6,b6],[1,4,6,7,9,10,11,14,15,22,27,46,0]),([b5,a0,e2,a3,a2,a6,b6],[1,4,6,8,9,10,16,18,22,27,46,59,266,0]),([j6,b3,a0,a3,a2,a6,b6],h13),([w11,a1,a0,a4,a2,a6,b6],[4,8,9,12,14,15,16,17,25,55,58,241,248,0]),([w29,a0,e2,a3,a2,a6,b6],[1,4,8,9,10,14,16,18,22,59,60,148,266,0]),([j6,v5,a0,a3,a2,a6,b6],h13),([q1,j6,a1,a0,a2,a6,b6],[4,9,12,14,15,16,22,25,55,58,248,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g15o : KN 6 1 D5_1 D6_0 g15 = true := rfl
noncomputable def g16 : List StP := [([b2,a0,a4,u4,b4,a5],[1,2,5,10,11,13,16,18,21,247,248,0]),([e1,a1,a0,a2,k2,a6],[1,4,6,8,13,14,15,18,25,39,51,59,80,149,241]),([a7,a1,a0,c4,a2,k2],[1,6,7,8,11,13,24,25,39,51,80,149,213,241]),([a7,n1,a0,a8,a3,a4,a2],[4,6,7,9,10,15,17,22,27,30,37,42,223,249,0]),([b2,a0,a8,a4,a2,a5,a6],[1,3,6,7,9,15,17,19,22,42,45,247,249,0]),([a7,b3,a0,a3,c3,a2,b6],[1,4,6,7,9,10,11,13,15,22,27,37,44,0]),([a7,b3,a0,e2,a3,a2,b6],h21),([e0,b2,a1,a0,a2,a5,a6],[1,5,8,9,10,18,19,22,24,30,43,53,151,247,0]),([a7,a1,a0,j3,a4,a2,b6],[4,5,6,8,9,12,13,16,17,27,31,58,241,0]),([a7,v5,a0,e2,a3,a2,b6],h21),([e1,a1,a0,a2,k2,a5],[1,5,6,8,11,13,14,15,18,25,51,85,241])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g16o : KN 6 1 D5_1 D6_0 g16 = true := rfl
noncomputable def g17 : List StP := [([a7,a1,a0,y7,a4,a2],[1,4,6,7,8,9,13,20,24,25,27,213,241]),([n1,a1,a0,a3,b1,a2],[9,12,15,18,25,27,30,39,148,213,249,250]),([n1,a1,a0,a3,b9,a2],[1,8,9,12,13,18,27,37,40,148,252,258]),([m0,a1,0xddddddddcccccccc,a3,a4,a2],[1,4,7,8,9,13,20,22,25,27,39,243]),([a7,a1,a0,q8,a3,a2],[1,4,6,8,9,12,13,18,22,24,32,44,213,241]),([a7,a1,a0,e2,f5,a2],h23),([a7,a1,a0,q8,f5,a2],h23),([a7,a1,a0,a9,r0,a2],[1,4,6,8,9,12,13,18,24,25,27,31,44,213,241]),([a7,a1,a0,a9,r3,a2],[1,4,6,8,9,12,18,24,25,31,44,78,213,241]),([a7,a1,a0,d8,b1,a2],[1,4,6,8,9,13,20,24,25,31,148,213,241,0]),([e4,a1,a0,w47,a3,a2],[1,2,6,8,11,12,13,18,22,24,32,213,241]),([n0,a1,a0,a3,b1,a2],[9,12,14,15,18,25,27,30,39,148,249,250]),([n0,a1,a0,a3,b9,a2],[1,8,9,12,13,18,27,37,40,148,250,258]),([r9,a1,a0,a9,a4,a2],[1,6,7,8,9,11,20,27,30,31,39,219,243]),([r9,a1,a0,a3,b1,a2],[1,2,6,7,8,11,20,22,30,218,243]),([0x1111111122222222,a1,a0,a3,a4,a2],[2,4,6,7,8,13,15,20,22,26,27,55,213,243]),([0x5555555566666666,a1,a0,a3,a4,a2],[7,8,9,16,19,20,22,25,30,32,55,61,213,243]),([0x000000003fff3fff,a1,a0,c4,a9,a2],[1,4,5,6,13,18,25,51,53,213,241])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g17o : KN 6 1 D5_1 D6_0 g17 = true := rfl
noncomputable def g18 : List StP := [([b5,a0,a8,a9,a4,a2,a6],[1,4,6,7,8,9,10,11,13,17,27,30,31,242,0]),([b7,b3,a0,a8,a4,a2,a6],[1,4,7,9,14,15,20,24,30,32,42,0]),([a7,b3,a0,a8,a9,a4,a2],[1,3,4,6,7,9,13,20,24,27,30,31,32,42,0]),([b5,a0,a8,a3,b1,a2,a6],h15),([c0,b3,a0,a8,a3,a2,a6],[1,4,6,7,8,9,14,15,20,22,24,27]),([a7,b3,a0,a8,a3,b1,a2],[1,3,4,6,7,9,13,20,22,24,27,30,43,44,250,0]),([b5,a0,a8,a3,b9,a2,a6],[1,4,6,9,10,11,14,18,22,43,45,250,0]),([a7,b3,a0,a8,a3,b9,a2],[1,3,4,6,9,13,18,20,22,24,27,29,30,43,44,250,0]),([b2,a0,a8,b9,a2,a5],[1,3,4,10,13,14,15,18,22,36,43,45,247,0]),([e0,b2,a0,a8,a2,a5],[1,3,6,10,13,14,18,22,24,32,43,247,248,0]),([b2,j0,a0,a8,a2,a5],[1,3,6,10,13,14,15,22,36,111,247,248]),([k5,a0,a8,a3,b1,a2,a6],h15),([c0,f3,a0,a8,a3,a2,a6],[1,4,6,7,8,9,14,15,20,22,24,32]),([a7,f3,a0,a8,a3,b1,a2],[1,3,4,6,7,9,13,20,22,24,30,32,43,44,250,0]),([a7,w34,a0,a8,a3,a4,a2],[1,3,4,6,7,9,13,20,22,24,27,30,43,44,0]),([b2,a0,b9,a2,b4,a5],[1,2,5,6,10,11,13,18,40,247,262,0]),([e0,b2,a0,a2,b4,a5],[2,6,7,8,13,16,18,21,32,247,248,0]),([b2,j0,a0,a2,b4,a5],[1,5,6,10,13,16,18,21,33,247,248]),([w5,a1,a0,a4,a2,a6],[1,4,7,8,9,12,13,15,17,25,27,30,241]),([b5,a0,a9,j9,a4,a2,a6],[1,4,7,8,9,10,13,17,25,27,30,31,46,267,0]),([b7,b3,a0,j9,a4,a2,a6],[1,4,7,10,13,14,17,25,30,36,44,215,267]),([a7,b3,a0,a9,j9,a4,a2],[1,5,7,9,10,11,13,17,25,27,30,31,44,0]),([b5,a1,a0,c4,a9,a2,a6],[1,4,8,9,13,16,25,27,43,51,59,0]),([e1,b3,a1,a0,a9,a2,a6],[1,7,8,9,14,15,25,30,51,241,268]),([b7,b3,a1,a0,c4,a2,a6],[1,6,9,14,15,18,20,43,44,59,241,0]),([a7,b3,a1,a0,c4,a9,a2],[1,5,9,13,18,25,27,30,43,44,51,59,241,268,0]),([a1,n3,a0,a4,a2,a6],[6,7,9,12,14,15,24,39,148,223,249,0]),([a1,n3,a0,a9,a4,a2,a6],[1,4,7,12,14,17,30,31,39,42,215,219,267,0]),([a7,b3,y0,a3,a4,a2],[6,7,9,11,17,22,30,32,37,249,269]),([d9,a1,a0,a4,a2,a5],[1,7,12,13,14,16,17,25,33,37,42,247,249,258]),([b2,a1,a0,c5,a2,a5],[1,5,8,12,13,18,19,23,33,40,43,45,63,150,253,263,0]),([w24,a1,a0,a3,a2,a5],[1,7,8,9,12,13,14,37,40,148,255,0]),([w24,a1,a0,a3,c5,a2,a5],[1,5,9,12,13,14,45,53,148,253,0]),([d4,q5,a1,a0,a3,a2,a5],[6,8,9,12,13,14,37,40,45,148,0]),([b2,a1,a0,t9,b9,a2,a5],[1,4,5,12,13,18,23,36,39,43,57,63,247,258,0]),([b2,a1,a0,a4,a2,0xffffffff40c040c0],[7,10,12,13,14,17,37,39,42,57,215,247,248]),([w17,e0,a1,a0,a2,a5],[5,10,11,12,13,14,16,18,53,65,110,248,253,0]),([b2,a1,a0,j2,a2,a5],[1,5,7,8,9,12,14,19,22,32,43,53,65,110,248,263,0]),([b2,a1,a0,0xdcfcdcfccccccccc,a4,a2,a5],[4,5,6,7,9,12,13,14,17,22,36,39,42,50,247,248,258]),([a1,t6,a0,a9,a4,a2],[1,4,6,7,12,13,17,25,27,31,32,37,242]),([a1,t6,a0,a3,b1,a2],[1,4,6,8,9,12,13,18,22,24,44,74,213,230,241]),([v0,a1,a0,a3,a2,a6],[1,4,6,8,9,12,13,14,16,22,32,59,215,241]),([j6,a1,a0,f5,a2,a6],h22),([v0,a1,a0,f5,a2,a6],h22),([b7,a1,a0,r0,a2,a6],[1,4,8,12,13,14,18,24,25,39,44,215,241]),([w6,a1,a0,a9,a2,a6],[1,4,6,8,9,12,13,25,27,30,31,215,241]),([w30,a1,a0,c4,a9,a2,a6],[1,4,8,9,14,16,25,43,51,59,0]),([e1,t2,a1,a0,a9,a2,a6],[1,7,8,9,14,16,25,51,59,193]),([b7,t2,a1,a0,c4,a2,a6],[1,6,9,14,15,39,43,44,51,59,0]),([a7,t2,a1,a0,c4,a9,a2],[1,5,9,13,16,25,43,51,59,193,0]),([e1,a1,a0,a9,n8,a2,a6],[6,8,9,11,13,14,16,25,51,59,215,268]),([b7,a1,a0,c4,n8,a2,a6],[8,9,13,14,24,25,39,43,44,51,215]),([a7,a1,a0,c4,a9,n8,a2],[5,6,8,9,13,14,16,24,25,43,44,51,268]),([w9,e1,a1,a0,a9,a2,a6],[6,7,9,12,13,14,15,16,24,25,51,81,0]),([b7,a1,a0,n8,a4,a2,a6],[4,8,12,13,14,17,24,25,39,43,44,215,241]),([a7,a1,a0,a9,n8,a4,a2],[5,6,8,9,12,13,16,17,24,25,27,31,43,44,241]),([b7,a1,a0,r3,a2,a6],[1,4,8,12,13,14,18,24,25,33,39,44,241]),([b7,a1,0xaf00af00bf00bf00,a0,a4,a2,a6],[6,9,12,14,18,24,30,44,46,215,249]),([k5,a1,a0,a3,c5,a2,a6],[1,4,8,9,12,14,22,25,30,43,148,0]),([d4,f3,a1,a0,a3,a2,a6],[1,7,9,14,16,20,22,25,30,32,40,148]),([a7,f3,a1,a0,a3,c5,a2],[6,8,9,13,20,22,25,30,40,43,44,148,213,0]),([e1,a1,a0,a3,e9,a2,a6],[6,7,8,9,11,12,13,14,15,16,22,25,59,60]),([a7,a1,a0,c4,a3,e9,a2],[2,6,8,9,13,14,16,24,25,43,44,51,60]),([j5,a1,a0,b1,a2,a6],[1,4,8,9,13,14,15,16,20,25,59,148,241,0]),([c0,a1,a0,d8,a2,a6],[1,4,6,8,9,13,14,20,25,30,31,218,241]),([0x00f000f030f030f0,a1,v8,a0,a3,a2,a6],[1,4,8,10,14,15,23,24,40,41,78,148]),([c0,0xa0f0a0f0b0f0b0f0,a1,a0,a3,a2,a6],[4,8,10,13,14,15,23,24,27,39,215,242,267]),([j6,a1,a0,a3,e9,a2,a6],[6,7,8,9,11,12,13,15,16,22,25,59,60]),([a7,a1,a0,e2,a3,e9,a2],[2,6,8,9,11,13,24,43,51,60,241]),([a1,t5,a0,p0,a2,a5],[3,7,8,9,10,13,14,15,16,32,62,243,247])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g18o : KN 6 1 D5_1 D6_0 g18 = true := rfl
noncomputable def g19 : List StP := [([0x0fff0fff7fff7fff,a1,a0,a3,a2,e5],[1,6,7,8,9,11,12,13,14,15,22,24,25,32,241]),([b2,a0,a8,a4,a2,a6],[1,6,7,10,14,17,22,30,32,36,42,248,249,0]),([b5,a0,a8,a3,c5,a2,a5],[3,4,6,7,9,10,11,13,14,15,22,45,254,255,0]),([d4,b3,a0,a8,a3,a2,a5],[1,4,6,7,9,13,14,15,20,22,27,30,241,255]),([c0,v8,a0,a8,a3,a2,a6],[4,6,8,9,13,15,22,30,224,241,256]),([v0,a1,a0,f5,a2,a5],[1,5,6,8,11,13,14,16,25,50,51,215,242]),([b2,a0,a4,a2,b4,a6],[6,7,11,13,18,30,32,39,248,249]),([b5,a0,a3,c5,a2,b4,a5],[1,4,5,7,8,10,11,13,15,25,30,31,247,253,0]),([d4,b3,a0,a3,a2,b4,a5],[1,7,8,10,11,13,15,18,25,31,40,214,253]),([b2,a0,m6,a4,a2,a5],[1,5,7,12,13,14,15,17,21,22,24,25,42,247,248]),([k3,a1,a0,a4,a2,a6],[1,7,9,10,13,14,17,22,25,30,32,42,248,249]),([d9,a1,a0,a4,a2,a6],[7,9,12,14,25,30,33,39,46,148,249,267,0]),([d9,a1,a0,a9,a4,a2,a6],[1,7,8,12,14,17,30,31,39,42,215,267,0]),([b7,a1,n3,a0,a4,a2,a6],[1,4,7,9,14,24,51,148,241,249,251]),([b2,a1,a0,b1,a2,a6],[12,13,14,18,23,25,30,33,39,43,150,151,249,0]),([e0,b2,a1,a0,a2,a6],[1,8,9,12,14,18,22,24,32,43,151,248,0]),([d9,b2,a1,a0,a4,a2,a6],[1,7,12,14,17,22,30,39,42,50,151,267,0]),([b2,j0,a1,a0,a2,a6],[8,9,10,13,14,15,17,22,24,32,40,42,248,249]),([w5,a1,a0,a4,a2,a5],[1,5,7,8,11,12,13,14,15,16,17,25,241]),([a1,n3,a0,a4,a2,a5],[1,6,7,12,13,14,15,16,17,37,42,247,249,258]),([b2,a1,a0,b9,a2,a6],[8,12,13,14,18,23,24,33,39,43,150,151,262,0]),([v3,b2,a1,a0,a4,a2,a6],[1,4,6,7,9,10,13,14,17,22,30,39,42,139,151,0]),([b5,a0,a3,c5,p2,a2,a5],[1,3,4,6,9,10,11,13,14,15,22,30,43,46,253,0]),([d4,b3,a0,a3,p2,a2,a5],[1,3,4,6,7,9,10,11,13,14,15,22,30,43,253]),([b5,a1,a0,d8,a2,a5],[5,8,9,12,13,14,16,18,25,147,215,253,254,0]),([j5,b3,a1,a0,a2,a5],[1,6,7,8,9,13,16,20,27,37,147,241,253,254,0]),([b5,a1,a0,d8,c5,a2,a5],[1,5,8,9,12,13,14,15,25,31,45,147,253,0]),([j5,b3,a1,a0,c5,a2,a5],[1,6,7,9,13,14,15,20,53,147,259,0]),([d4,b3,a1,a0,d8,a2,a5],[5,9,13,14,15,20,25,31,40,45,53,215,253]),([q5,a1,a0,a3,a2,a5],[1,7,8,9,12,13,14,25,37,40,148,255]),([u8,d4,b3,a0,a3,a2,a5],[4,6,7,9,10,11,13,14,15,22,30,32,148,247,0]),([q5,a1,a0,a3,c5,a2,a5],[1,8,9,12,13,14,45,148,215,253]),([b2,a1,a0,a4,a2,w60],[1,7,10,13,14,17,22,24,25,37,42,248,249]),([w12,a1,a0,d2,a2,a5],[1,5,8,11,13,15,16,20,25,27,241,253]),([d7,a1,a0,y5,a2,a5],[1,8,13,15,16,20,25,27,31,34,47,215,241]),([d7,0xaaeeaaeeeeeeeeee,a0,a3,a2,a5],[1,4,13,15,20,22,27,34,36,215,241]),([w12,a1,a0,a4,a2,a5],[1,5,8,11,12,13,15,16,17,25,27,241,253]),([e1,a1,0xafffafffbfffbfff,a0,a9,a2,a6],[1,4,9,14,16,25,51,59,81,148,241,271,0]),([a1,t5,a0,p0,a2,a6],[1,7,9,12,14,15,24,32,44,148,243]),([k3,a1,a0,b1,a2,a6],[12,13,14,18,23,25,30,33,39,43,151,249,267,0]),([k3,a1,a0,a3,b1,a2,a6],[9,10,13,18,23,30,39,43,63,151,267,0]),([b7,a1,a0,r0,a2,a5],[1,5,8,11,12,13,14,18,25,62,215,241]),([w6,a1,a0,a9,a2,a5],[1,5,8,11,12,13,14,16,25,31,57,215,241]),([e1,a1,a0,a9,a2,z7],[1,4,5,8,13,14,25,51,53,57,59,215,241]),([b7,a1,a0,c4,a2,z7],[1,4,5,12,13,14,18,25,53,59,215,241]),([b7,a1,a0,r3,a2,a5],[1,5,8,11,12,13,14,18,25,33,62,241]),([j5,a1,a0,b1,a2,a5],[1,5,11,13,15,20,25,53,85,241,259]),([c0,a1,a0,d8,a2,a5],[1,5,8,11,13,14,15,20,25,31,40,215,241]),([w23,a1,a0,d8,a4,a2,a5],[1,3,9,12,13,14,15,16,17,25,27,31,53,215]),([j5,t3,a1,a0,a4,a2,a5],[1,2,6,7,9,12,13,14,17,45,53,241,259]),([e1,a1,a0,d8,a2,a5],[1,5,8,11,13,14,25,51,57,85,215,241]),([j5,a1,a0,c4,a2,a5],[1,5,11,13,25,51,53,85,215,241,253])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g19o : KN 6 1 D5_1 D6_0 g19 = true := rfl
noncomputable def g20 : List StP := [([a1,c6,a3,a4,e6,b0],[1,4,8,13,18,20,25,31,92,241,243])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g20o : KN 6 1 D5_1 D6_0 g20 = true := rfl
noncomputable def g21 : List StP := [([b2,a1,a0,a4,w57,a5],[7,10,12,13,14,16,17,37,42,64,215,248,258,0]),([b2,a1,a0,a4,z2,a5],[1,2,5,7,9,12,13,14,16,21,25,33,42,247,253,0]),([a7,a1,a0,y4,k7,a2],[1,4,6,8,9,13,18,24,25,44,51,83,213,241]),([w13,a1,a0,k7,a2,a5],[1,5,7,8,11,12,13,14,15,16,25,51,57,241]),([b2,a0,a4,a2,e8,a5],[1,6,10,11,13,18,36,37,247,248]),([b2,a0,a4,a2,a5,p9],[1,2,5,6,10,11,13,16,18,21,247,253,256]),([a7,a1,q6,c6,a9,a4],[1,2,6,7,8,9,11,15,20,31,37,241,243]),([a7,a1,q6,c6,a3,b1],[1,2,5,6,7,8,9,11,15,20,22,26,39,48,241]),([w13,a1,a0,k7,a2,a6],[1,4,6,8,9,13,14,16,25,51,59,83,215,241])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g21o : KN 6 1 D5_1 D6_0 g21 = true := rfl
noncomputable def g22 : List StP := [([a1,c6,a3,e3,a2,e6],[6,7,8,9,11,22,24,26,39,241,243]),([a7,b3,a0,a3,a4,r5],[1,2,6,7,11,17,22,30,32,61,249,269]),([a7,f2,a0,a3,a4,r5],[1,2,4,6,7,8,10,11,16,17,22,239,243,249]),([a7,a1,a0,e2,a3,r5],[2,4,6,8,9,11,16,18,22,32,69,243,269]),([d4,a1,a0,a3,a4,z1,a5],[2,4,6,9,11,12,13,15,17,22,30,32,53,75,215,273,0]),([0x0f3f0f3f0f3f3f3f,a1,a0,a4,a2,a5],[1,5,8,11,12,13,15,17,25,27,85,241,253]),([a1,c6,a9,a4,a2,e6],[1,4,8,11,18,25,30,33,39,241,243]),([a1,c6,a3,b1,a2,e6],[1,2,8,11,18,22,25,30,39,241,243]),([a1,c6,a3,a4,e6,b4],[2,5,6,7,8,11,18,22,24,39,243,249]),([c0,a1,0xcccc00cccccc00cc,a3,a2,a6],[1,4,6,7,9,10,13,15,22,24,26,241,249]),([b2,a1,a0,b9,a2,b0,a5],[1,4,5,6,7,10,13,14,15,18,33,40,43,247]),([b2,a0,a4,a2,b0,a5,b8],[1,5,6,11,14,15,18,19,40,55,247])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g22o : KN 6 1 D5_1 D6_0 g22 = true := rfl
noncomputable def D6_1 : BTree StP := (BN (BN (BN (BN (BN (BN (BL g14) (BL g15)) (BL g16)) (BN (BL g17) (BN (BL g18) (BL g19)))) (BL g20)) (BL g21)) (BL g22))
theorem I6_1 : LevelNN na_Traw 6 1 D6_1 := (LN2 (LN2 (LN2 (LN2 (LN2 (LN2 (L6_1 g14o) (L6_1 g15o)) (L6_1 g16o)) (LN2 (L6_1 g17o) (LN2 (L6_1 g18o) (L6_1 g19o)))) (L6_1 g20o)) (L6_1 g21o)) (L6_1 g22o))
abbrev L7_1 {xs} := levelLeafN (b := 7) (t := 1) (nextB := D6_1) (nextT := D7_0) (xs := xs) na_Tlt na_Tp na_W (Or.inr I6_1) (Or.inr I7_0)
noncomputable def g23 : List StP := [([e4,a1,a0,a3,0xff00ff00ff77ff77,a2],[1,2,7,9,11,12,15,24,25,29,32,101,218,220,243]),([b5,a0,a3,a4,a2,a5,b6],[1,4,6,7,8,11,14,15,17,19,22,36,37,46,247,249,253,0]),([a7,j1,a0,a8,a3,a4,a2],[1,4,6,7,8,9,20,22,24,27,30,36,44,46,93,213,243,0]),([a7,a1,c6,a8,a3,a4,a2],[4,6,7,8,9,15,20,22,30,36,47,48,93,242,243,244,0]),([a7,a1,a0,0xeeeeeeeeffffffff,a3,a4,a2],[1,2,4,6,7,8,9,10,15,17,22,27,30,44,92,243,244]),([b5,a0,a3,a4,a2,b8,a6],[1,4,6,7,8,9,11,12,14,15,27,29,36,138,139,262,0]),([b5,m4,a0,a3,a4,a2,a5,b8],[1,5,7,8,9,11,14,15,17,19,21,22,25,27,34,46,246,249,0]),([b2,a0,a4,a2,a5,b8],[1,5,6,7,11,16,19,23,26,55,56,101,142,258,262,263,0]),([b2,b3,a0,a4,a2,a5,b8],[1,7,9,14,15,16,19,20,22,27,37,213,261,262]),([b2,a1,a0,a4,a2,a5,b8],[2,5,6,7,9,11,12,14,15,16,17,19,21,22,43,55,95,247,248,253,262]),([n0,a1,a0,a3,a4,a2,a6],[1,6,7,8,9,12,15,24,27,39,148,215,249,0]),([a7,b3,a1,a0,c6,a3,a4,a2],[4,7,9,15,20,22,25,32,102,141,226,243,248,269,0]),([n1,a1,a0,a3,a4,a2,a5],[1,7,9,12,15,16,17,19,22,25,27,37,42,213,218,221,249,252,258,0]),([b2,a1,a0,a4,a2,u4,a5],[1,2,5,7,13,14,16,18,21,22,42,95,101,215,247,248,0]),([r9,a1,a0,a3,a4,a2,a6],[1,6,7,8,9,11,20,22,30,39,218,243,245,0]),([a7,a1,a0,a3,a4,a2,r7],[1,6,7,8,9,11,20,22,25,30,32,39,213,243,245]),([a7,j1,a0,a3,a4,a2,b4],[6,7,8,10,11,18,24,25,31,39,44,61,93,213,243,249]),([a7,a1,c6,a3,a4,a2,b4],[5,6,7,8,10,18,24,25,26,31,39,243,249,0]),([a7,a1,a0,a3,e3,a2,b4],[6,7,8,10,18,24,25,26,27,31,32,39,218,243,249]),([a7,0xaaaaaaaa33333333,a1,a0,a3,a4,a2],[1,4,7,9,15,16,20,22,27,40,44,53,70,113,241,243]),([a7,d0,a1,a0,a3,e3,a2],[1,6,7,9,16,22,24,26,27,28,32,53,70,243,244]),([a7,a1,c9,a0,a3,a4,a2,b8],[6,7,8,9,11,13,16,20,22,27,29,44,138,141,241,243]),([d7,0xaaffaaffffffffff,a0,a3,a2,a5,b8],[1,2,4,6,8,11,14,15,16,19,22,29,34,37,137,247,255,262]),([e7,a1,0xcc00cc00ffffffff,a0,a3,a4,a2],[1,5,6,7,9,11,15,16,17,19,21,22,93,226,241,247]),([a7,a1,t6,a0,a3,a4,a2],[1,6,8,9,11,12,17,22,24,49,74,93,226,231,241,243,269]),([a7,d5,a1,c6,a3,a4,a2],[6,7,8,9,12,17,22,24,25,26,39,213,243,249]),([a7,d5,a1,a0,a3,e3,a2],[6,7,8,9,12,16,22,24,25,32,220,243,249]),([a7,a1,a0,a9,a4,a2,k2],[1,8,11,13,18,24,27,31,39,77,104,213,241,243,0]),([a7,a1,c6,a9,a4,a2],[1,8,9,11,18,25,30,33,37,39,51,93,152,241,243,249,0]),([a7,a1,a0,a9,e3,a2],[1,4,7,8,9,11,24,25,27,33,37,39,51,78,93,147,148,149,243,0]),([a7,a1,c6,a3,b1,a2],[1,2,5,8,11,18,20,23,25,30,33,39,93,141,241,249,0]),([a7,a1,c6,a3,b1,a4,a2],[1,2,6,9,11,15,20,22,30,39,141,241,249]),([a7,w31,a1,c6,a3,a4,a2],[5,7,8,9,12,15,17,22,25,26,36,39,243,249]),([a7,a1,a0,c4,a9,a2,a5],[1,8,9,11,18,19,24,25,30,51,57,150,213,215,241,243])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g23o : KN 7 1 D6_1 D7_0 g23 = true := rfl
noncomputable def g24 : List StP := [([b5,a0,a3,b9,a2,a5,b8],[1,2,4,6,8,11,14,15,18,19,22,37,40,247,262,0]),([b5,a0,a3,d2,a2,a5,b8],[1,2,6,11,14,15,16,18,19,22,27,34,37,141,247,253,262,0]),([d7,b3,a0,a3,a2,a5,b8],[1,2,6,11,14,15,16,19,23,34,213,217,262]),([b2,b5,a0,a4,a2,a5,b8],[1,6,7,9,14,15,16,19,20,22,27,37,46,261,262,0]),([j0,b5,a0,a3,a2,a5,b8],[2,6,8,14,15,16,19,22,37,111,225,247,255,262,0]),([b5,a0,a3,a4,a2,a6,b6],[1,4,6,7,8,10,11,14,15,17,23,27,30,36,46,249,0]),([n1,a1,a0,a3,a4,a2,a6],[1,4,7,9,12,15,25,27,30,39,148,213,249,0]),([n0,a1,a0,a3,a4,a2,a5],[1,7,9,12,15,16,17,19,22,25,27,37,42,213,215,249,252,258,0]),([r9,a1,a0,a3,a4,a2,a5],[1,3,6,7,8,11,15,16,20,22,26,28,218,243,245]),([d4,a1,a0,a3,a4,a2,a5,b8],[6,8,12,15,17,19,22,29,34,40,53,213,214,215,218,241,0]),([a7,a1,c9,a0,a3,a4,a2,b6],[4,6,7,8,9,11,13,15,20,22,49,74,230,241,242]),([a7,a1,0xcccccccc33333333,a0,a3,a4,a2],[1,4,6,7,8,9,12,22,57,93,102,236,237,243]),([a7,a1,a0,a3,a4,c3,a2,b6],[4,6,8,9,11,13,15,20,22,27,37,44,74,241,242,243,0]),([j6,a1,a0,a3,a2,a6,b6],[4,6,8,9,14,16,51,55,59,60,148,215,243,0]),([j6,a1,a0,e2,a3,a2,a6,b6],[6,9,11,14,16,51,55,59,60,213,215,242,248,0]),([j6,a1,a0,a3,a4,a2,a6,b6],[6,9,11,12,14,15,16,17,22,55,59,60,213,241,242,243,248,0]),([a7,a1,a0,e2,a3,a4,a2,b6],[5,6,8,9,11,12,13,16,17,22,59,60,241,242,243,249,0]),([a7,a1,a0,c4,a9,a2,a6],[1,4,8,9,18,24,25,51,150,213,241,243])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g24o : KN 7 1 D6_1 D7_0 g24 = true := rfl
noncomputable def g25 : List StP := [([e4,a1,0xaaaaaaaaffffffff,a0,a3,a4,a2],[2,3,4,6,7,8,9,12,15,16,17,19,22,25,27,243,246]),([e4,a1,a0,c6,a3,a4,a2],[1,3,6,7,8,9,11,12,15,17,22,92,220,241,243]),([b5,a0,a8,a3,a4,a2,a5,a6],[1,3,4,6,7,8,9,11,15,17,19,22,34,42,45,247,249,252,0]),([a7,b3,a0,a8,a3,a4,a2,a5],[3,4,6,7,9,15,19,20,22,24,29,42,45,215,221,249,252,0]),([b2,a1,a0,a4,a2,a5,u5],[1,2,5,7,12,15,16,17,19,21,22,25,27,42,95,130,247,248,253,262]),([a7,b3,a0,a3,a4,a2,b8],[1,6,7,9,11,12,13,15,27,29,36,138,139,213,262,0]),([b2,a1,a0,a4,a2,a5,0xffffffff50f050f0],[1,2,5,7,12,16,17,19,21,42,50,57,63,95,101,215,247,248,253,262]),([b2,w26,a1,a0,a4,a2,a5],[1,2,4,5,6,7,9,10,15,16,17,19,21,22,27,42,95,130,247,248,253,262]),([a7,a1,a0,a3,r2,a4,a2],[1,9,11,20,24,25,27,30,32,33,213,245,248]),([e7,a1,0xaaaaaaaabbffbbff,a0,a3,a4,a2],[2,3,7,9,10,14,15,16,17,19,22,25,53,61,213,241,246,247]),([e7,a1,a0,c6,a3,a4,a2],[1,2,5,6,7,11,12,15,17,22,53,92,226,263]),([b7,a1,a0,a4,a2,k2,a6],[1,7,8,11,13,14,24,33,39,51,77,104,213,241,243,0]),([a7,a1,j1,a0,a9,a4,a2],[5,6,7,8,9,12,16,17,19,24,25,27,31,44,61,243,249]),([a7,a1,j1,a0,a3,b1,a2],[6,8,9,12,16,18,19,22,24,25,27,63,93,213,243,249]),([b7,a1,a0,a4,a2,w56,a5],[1,4,8,11,13,18,20,33,37,62,192,228,241,243]),([e1,a1,a0,a9,a2,a5,a6],[1,9,11,16,19,25,30,51,57,85,150,215,241,243]),([b7,a1,a0,c4,a2,a5,a6],[1,8,9,11,18,19,24,30,215,216,241,243])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g25o : KN 7 1 D6_1 D7_0 g25 = true := rfl
noncomputable def g26 : List StP := [([e4,0x88888888ffffffff,a1,a0,a3,a4,a2],[1,2,3,6,7,8,9,11,15,16,17,19,22,220,241,243]),([a7,0x88888888bbbbbbbb,a1,a0,a3,a4,a2],[1,5,6,7,8,9,11,16,17,19,22,25,36,93,220,223,241,243]),([a7,c7,a1,c6,a3,a4,a2],[1,6,7,8,9,11,12,16,17,22,25,26,213,222,241]),([a7,b3,a0,a8,a3,a4,a2,a6],[1,4,6,7,9,20,22,30,42,213,218,219,248,249,0]),([a7,a1,a0,a8,a3,e3,a2],[4,6,7,8,9,12,15,22,27,32,37,102,243]),([a7,b3,a0,a3,a4,a2,b6],[1,4,6,7,10,11,13,15,17,23,27,30,36,56,213,249,0]),([a7,n1,a1,a0,a3,a4,a2],[1,4,7,9,12,15,25,30,39,61,148,226,243,249,0]),([a7,b3,a1,c6,a3,a4,a2],[1,2,7,9,20,22,25,30,37,39,42,152,249,263]),([b2,a1,a0,a4,a2,a5,a6],[1,5,7,12,13,19,23,24,25,30,33,62,95,150,247,248,262,0]),([a7,a1,j1,c9,a0,a3,a4,a2],[1,4,6,7,8,9,20,22,24,25,42,61,74,226,241,243]),([a7,a1,c9,c6,a3,a4,a2],[1,2,4,6,9,20,22,24,39,49,74,226,231,241,243]),([a1,t6,a0,a3,a4,a2,a6],[1,4,8,9,12,17,22,24,25,49,74,213,218,226,230,231,241,0]),([a7,f2,a0,a3,a4,a2,b6],[1,3,4,6,7,8,9,10,11,13,16,17,22,60,243,249]),([a7,a1,a0,e2,a3,a2,b6],[5,6,8,9,11,16,18,51,59,60,215,241,243,0]),([b7,a1,a0,a4,a2,w56,a6],[1,4,8,13,18,20,30,33,39,192,228,241,243]),([a7,a1,a0,c6,a9,a4,a2],[1,4,6,7,8,9,11,12,15,17,31,192,223,241,243,0]),([a7,a1,a0,c6,a3,b1,a2],[1,4,6,8,9,11,12,15,18,195,196,220,241,243]),([b7,a1,a0,a4,a2,k2,a5],[1,5,7,8,11,13,14,33,51,62,213,241,243,0]),([b7,a1,a0,p0,a2,a5,a6],[1,4,7,8,9,11,15,19,30,49,101,149,241,243])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g26o : KN 7 1 D6_1 D7_0 g26 = true := rfl
noncomputable def g27 : List StP := [([f1,a0,a8,a3,a4,a2,a6],[1,4,6,7,8,9,11,13,20,22,24,30,46,93,213,243]),([a7,d5,a0,a8,a3,a4,a2],[1,4,6,7,8,9,20,22,24,30,32,36,46,213,243,248]),([m0,a1,a0,a3,a4,a2,a6],[1,4,6,7,8,9,13,20,22,24,30,213,215,243]),([a7,a1,a0,n7,a3,a4,a2],h14),([a7,a1,a0,a8,a3,b1,a4,a2],[4,5,6,8,9,14,15,20,22,24,30,36,44,218,244,248,256,0]),([a7,a1,a0,a8,a3,b9,a4,a2],[4,5,6,8,9,12,14,17,22,24,29,30,35,36,44,218,243,256,257,0]),([a7,a1,a0,a3,a4,a2,m7],[1,7,11,13,18,25,30,32,33,39,213,245,248]),([a7,d0,a0,a3,a4,a2,b4],[1,2,4,6,7,8,11,13,20,24,31,32,39,40,221,243]),([f1,a0,a3,a4,a2,b4,a6],[1,4,7,8,11,13,20,25,30,31,32,39,46,213,243]),([a7,d5,a0,a3,a4,a2,b4],[1,6,7,8,10,11,13,20,25,30,31,32,39,46,213,243,248]),([d7,d0,a1,a0,a3,a2,a5],h18),([a7,d0,a1,a0,a9,a4,a2],[1,4,5,6,7,9,20,24,28,31,40,53,70,218,221,241,243]),([a7,d0,a1,a0,a3,b1,a2],[1,2,4,6,9,18,20,22,24,28,40,53,70,218,221,241,243]),([b7,d0,a1,a0,a4,a2,a5],[1,4,7,13,15,20,24,28,29,37,53,70,228,241,243]),([c0,d0,a1,a0,a3,a2,a5],h18),([a7,a1,a0,a3,d2,a2],[1,8,9,11,13,15,18,20,25,29,30,39,60,93,174,213,241,243,262]),([f1,a1,a0,a9,a4,a2,a6],[1,7,8,9,13,20,24,25,30,31,46,55,213,215,243]),([a7,d5,a1,a0,a9,a4,a2],[6,7,8,9,12,16,17,24,25,31,32,78,213,243,249]),([f1,a1,a0,a3,b1,a2,a6],[1,8,9,12,13,18,22,24,25,55,213,215,243,249]),([a7,d5,a1,a0,a3,b1,a2],[6,8,9,12,16,18,22,24,25,77,213,218,243,249]),([a7,a1,a0,f5,a4,a2],[1,4,8,9,11,13,18,25,30,33,39,51,60,93,213,242,243,249,0]),([a7,a1,a0,a3,n9,a2],[1,4,8,11,13,18,20,23,25,30,33,39,60,93,213,241,243,249,0]),([a7,a1,a0,c4,a9,a2],[1,4,6,8,9,11,13,18,25,39,51,59,149,150,213,241,243,0]),([a7,a1,a0,a9,b1,a2],[1,4,8,9,11,18,25,30,33,39,51,93,149,213,218,241,243,249]),([a7,a1,a0,y0,a3,a4,a2],[4,6,7,8,9,11,12,15,17,22,32,213,243,269]),([a7,a1,c6,a3,e3,a2],[1,6,7,8,9,11,12,24,37,39,93,141,194,243,0]),([a7,w31,a1,a0,a3,a4,a2],[6,7,8,9,12,16,17,22,25,32,36,93,213,243,249]),([a7,a1,w39,a3,a4,a2],[4,7,8,9,11,12,13,14,15,25,30,39,93,194,243]),([b7,d5,a1,a0,a4,a2,a5],[1,7,8,9,13,15,20,24,25,40,46,93,241,243,247]),([c0,d5,a1,a0,a3,a2,a5],[2,6,7,8,9,12,13,22,24,25,93,215,243,246])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g27o : KN 7 1 D6_1 D7_0 g27 = true := rfl
noncomputable def g28 : List StP := [([0x0000000077ff77ff,a1,a0,a3,a4,a2],[2,3,7,11,16,17,21,23,90,92,93,95,213]),([e4,a1,a0,a3,k8,a2],[1,2,8,11,18,20,23,25,29,30,33,93,213,218,219,241,243,246,0]),([f1,a0,a8,a3,a4,a2,a5],[1,3,6,7,8,13,20,22,32,45,46,93,213,215,243]),([a7,a1,a0,p5,a3,a4,a2],[1,4,6,7,8,9,14,19,20,22,24,32,45,102,104,213,243]),([b2,a1,a0,a4,a2,m7,a5],[1,5,7,13,14,16,18,20,21,25,33,42,126,247,248]),([m0,a0,a3,a4,a2,b4,a5],[1,4,6,7,8,11,13,20,24,31,32,45,113,213,243]),([f1,a0,a3,a4,a2,b4,a5],[1,4,7,8,11,13,20,24,25,26,31,32,46,213,243]),([0x1155115533ff33ff,a1,a0,a3,a4,a2,a5],[1,2,4,6,12,13,15,17,22,24,29,49,53,213,215,244,247]),([e7,d0,a1,a0,a3,a4,a2],[1,2,4,6,7,8,9,13,17,22,24,28,53,70,221,244]),([b7,d0,a1,a0,a4,a2,a6],[1,4,7,9,13,15,20,24,28,32,40,53,70,241,243]),([c0,d0,a1,a0,a3,a2,a6],[1,4,7,9,15,16,22,24,28,32,53,70,229,244]),([0x5555555577ff77ff,a1,a0,a3,a4,a2,f6],[1,2,5,9,13,14,15,16,20,22,53,55,70,215,246,247,249]),([e7,w35,a1,a0,a3,a4,a2],[2,7,9,13,15,20,22,24,53,70,213,244,246,247]),([e7,a1,a0,a3,b1,a2],[1,2,4,11,12,13,18,23,25,30,33,53,93,95,213,241,247]),([b7,d5,a1,a0,a4,a2,a6],[7,8,9,12,13,15,16,17,24,25,32,55,243,249]),([c0,d5,a1,a0,a3,a2,a6],[6,8,9,12,13,16,22,24,25,32,55,215,243,249]),([f1,a1,a0,a9,a4,a2,a5],[1,3,7,8,9,13,15,16,20,25,31,40,46,55,78,213,215,243]),([f1,a1,a0,a3,b1,a2,a5],[1,2,3,8,12,13,15,16,18,22,25,55,213,215,243,246])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g28o : KN 7 1 D6_1 D7_0 g28 = true := rfl
noncomputable def g29 : List StP := [([b7,c7,a1,a0,a4,a2,a6],[1,7,8,9,11,12,13,14,15,17,25,32,222,241]),([a7,c7,a1,a0,a9,a4,a2],[1,7,8,9,11,12,13,15,17,25,27,31,32,213,222,241]),([c0,c7,a1,a0,a3,a2,a6],[1,7,8,9,11,12,13,15,22,25,27,36,241,243]),([a7,c7,a1,a0,a3,b1,a2],[1,8,9,11,12,13,15,18,22,25,27,213,219,222,241]),([b5,a0,a8,a3,a4,a2,a6],[1,4,6,7,8,9,10,13,17,22,27,30,32,42,215,248,249,0]),([a7,b3,a0,a8,a3,a4,a2],[1,4,6,7,9,20,22,27,30,32,102,213,248,249,251,0]),([b2,a0,a8,a4,a2,a5],[1,6,7,13,14,19,23,24,32,33,36,37,101,110,247,248,0]),([b2,b3,a0,a8,a4,a2,a5],[9,13,15,20,22,27,36,37,42,213,247,248]),([b2,a1,a0,a8,a4,a2,a5],[3,4,5,6,7,9,12,13,14,15,22,24,110,247,248]),([a7,a0,a8,a3,a4,a2,b4],[4,6,7,8,11,13,15,20,30,31,32,48,92,213,243,244,245]),([t0,a1,a0,a3,a4,a2,a6],[1,4,7,9,10,13,17,22,25,27,30,49,213,244,248]),([a7,a1,a0,q7,a3,a4,a2],[1,4,6,9,20,22,24,27,30,32,49,213,244,248]),([b7,a1,a0,a8,a4,a2,a6],[7,8,9,13,14,15,20,24,25,30,32,36,242,243,244,0]),([a7,a1,a0,a8,a9,a4,a2],[4,5,6,7,8,9,13,15,20,24,27,30,31,32,36,242,243,244,0]),([c0,a1,a0,a8,a3,a2,a6],[4,6,8,9,13,14,15,20,22,24,30,36,102,217,243,244,256,0]),([c0,a1,a0,a8,a3,b1,a2,a6],[4,6,9,13,15,20,22,24,30,36,213,218,244,256,0]),([a7,a1,a0,a8,a3,b1,a2],[4,5,6,8,9,14,15,18,20,22,24,30,36,44,218,243,244,256,0]),([c0,a1,a0,a8,a3,a4,a2,a6],[4,6,9,12,13,14,17,22,24,27,30,213,215,242,243,244,0]),([q3,a1,a0,a3,a4,a2,a6],[1,4,6,7,8,9,12,13,15,17,22,213,243,244]),([a7,a1,a0,m5,a3,a4,a2],h14),([b2,a1,a0,m5,a4,a2,a5],[1,7,9,12,13,15,22,25,27,37,45,110,248,261]),([a7,v6,a1,a0,a3,a4,a2],[1,2,4,6,7,8,9,16,20,22,27,30,32,35,40,104,243]),([b5,a0,a3,a4,a2,b4,a6],[1,4,7,11,13,18,25,27,30,31,32,39,213,248,249,0]),([a7,b3,a0,a3,a4,a2,b4],[7,10,11,13,15,18,25,27,30,31,32,39,213,248,249]),([b2,a0,a4,a2,b4,a5],[1,5,6,7,11,13,16,26,28,32,101,133,134,247,248,262,0]),([b2,b3,a0,a4,a2,b4,a5],[1,10,13,16,18,20,27,33,37,213,247,248]),([b2,a1,a0,a4,a2,b4,a5],[2,5,6,7,10,11,13,14,16,32,33,133,247,248]),([0x1133113355ff55ff,a1,a0,a3,a4,a2,a5],[1,2,7,12,13,14,17,22,34,45,57,213,248,260]),([b5,a0,m6,a3,a4,a2,a5],[1,8,12,13,15,17,22,24,25,27,34,37,225,247,248,0]),([k5,a1,a0,a3,a4,a2,a6],[1,7,8,9,14,20,22,24,25,27,30,32,42,215,248,249,0]),([a7,f3,a1,a0,a3,a4,a2],[1,2,7,9,16,20,22,25,27,30,32,42,104,248,249]),([b5,a1,a0,a9,a4,a2,a6],[7,9,13,15,25,27,30,39,51,147,213,215,249,0]),([b7,b3,a1,a0,a4,a2,a6],[1,6,7,9,13,27,30,32,39,51,147,243,249,251,0]),([b7,b3,a1,a0,a9,a4,a2,a6],[1,4,7,14,20,30,39,42,51,215,219,241,249,0]),([a7,b3,a1,a0,a9,a4,a2],[4,7,9,13,15,25,27,30,39,42,51,147,213,219,243,249,0]),([b5,a1,a0,a3,b1,a2,a6],[6,9,12,14,15,18,30,39,43,150,213,215,225,249,0]),([c0,b3,a1,a0,a3,a2,a6],[7,9,13,14,15,20,22,25,30,39,54,148,149,213,215,243,249,0]),([a7,b3,a1,a0,a3,b1,a2],[1,4,7,9,13,15,20,25,30,39,43,93,150,213,243,249,0]),([b2,b5,a1,a0,a4,a2,a6],[9,13,15,16,20,22,25,27,30,32,42,46,248,249,0]),([j0,b5,a1,a0,a3,a2,a6],[7,8,9,10,13,17,22,25,27,30,32,40,225,248,249,0]),([b5,a1,a0,a3,b9,a2,a6],[6,8,9,12,14,15,18,39,43,45,150,215,225,262,0]),([a7,b3,a1,a0,a3,b9,a2],[8,9,13,15,18,20,24,25,27,39,43,93,150,213,262,0]),([b2,a1,a0,b9,a2,a5],[1,2,5,8,12,13,19,23,33,40,63,95,150,227,247,258,262,263,0]),([b5,a1,a0,a3,a4,a2,w60],[7,10,13,16,17,22,25,27,37,215,221,225,248,249,0]),([v2,b2,a1,a0,a4,a2,a5],[1,6,7,9,11,12,13,14,15,17,22,37,42,45,110,248,261,0]),([v2,j0,a1,a0,a3,a2,a5],[11,12,13,14,15,22,25,37,45,53,111,248,255]),([w17,b2,a1,a0,a4,a2,a5],[7,10,11,12,13,14,15,16,17,22,37,42,64,109,110,248,258,0]),([b2,a1,a0,t9,a4,a2,a5],[1,5,7,9,12,14,17,19,21,23,25,32,36,42,57,62,64,95,101,246,247,248,0]),([e0,b2,a1,a0,a2,a5],[1,2,5,8,12,13,14,16,19,21,23,32,53,95,150,227,247,248,0]),([v3,b2,a1,a0,a4,a2,a5],[1,4,5,6,7,12,13,14,17,21,22,42,50,62,95,136,247,258,0]),([b2,j0,a1,a0,a2,a5],[2,5,8,12,13,14,16,19,23,32,33,95,111,150,247,248,262,0]),([b7,a1,a0,a4,a2,b4,a6],[7,8,10,12,14,15,18,24,25,39,228,243,249]),([a7,a1,a0,a9,a4,a2,b4],[5,6,7,8,10,13,18,24,25,27,31,32,39,93,243,249]),([c0,a1,a0,a3,a2,b4,a6],[6,7,8,10,13,14,24,25,31,39,215,224,243,249]),([a7,a1,a0,a3,b1,a2,b4],[2,6,7,8,10,14,18,24,25,31,39,44,93,218,243,249]),([a7,a1,a0,a3,a4,a2,0xffffaaaaffffbbbb],[1,6,7,8,9,11,20,22,25,27,30,39,44,213,243,245]),([0x1111111100000000,m0,a1,a0,a3,a4,a2],[1,2,4,6,7,8,9,13,14,15,20,22,24,27,30,32,55,243,0]),([d7,a1,d3,a0,a3,a2,a5],[1,6,7,8,9,11,15,19,22,30,34,53,57,241,243]),([d7,a1,a0,a3,a2,a6],[1,8,11,13,20,23,25,27,29,30,33,39,93,217,241,243,262]),([d7,a1,a0,a3,d2,a2,a6],[1,9,13,15,20,22,25,27,29,30,39,241,262]),([d7,a1,a0,a3,a4,a2,a6],[1,6,9,11,13,15,16,17,22,27,30,213,241,262]),([a7,a1,a0,a3,d2,a4,a2],[1,6,9,11,15,20,22,24,27,30,44,213,241,262]),([d7,a1,m4,a0,a3,a2,a5],[1,7,8,9,12,13,15,22,25,34,93,241,243]),([a7,a1,a0,n6,a3,a4,a2],[2,6,7,8,9,12,14,16,17,22,24,25,32,243,248]),([b7,a1,c9,a0,a4,a2,a6],[1,4,7,9,13,14,15,20,24,25,32,49,74,242,243]),([a7,a1,c9,a0,a9,a4,a2],[1,4,5,7,8,9,13,20,24,25,27,31,32,49,74,242,243,0]),([c0,a1,c9,a0,a3,a2,a6],[1,4,7,9,13,14,15,20,22,24,27,49,213,241,243]),([a7,a1,c9,a0,a3,b1,a2],[1,2,4,6,8,9,13,14,20,22,24,27,44,49,74,231,241,243,0]),([a7,a1,c9,a0,a3,b9,a2],[1,6,8,9,11,13,18,20,22,24,27,63,74,93,141,231,241]),([b7,a1,d3,a0,a4,a2,a5],[1,7,8,9,10,15,17,19,25,30,34,53,57,241,243]),([c0,a1,d3,a0,a3,a2,a5],[1,6,7,8,9,10,15,19,22,30,34,53,57,241,243]),([f1,a1,a0,a3,a4,a2,b6],[3,7,8,9,13,14,16,17,22,25,55,215,243,249,0]),([0x5555555544444444,f1,a1,a0,a3,a4,a2],[1,6,7,8,9,13,14,16,20,22,25,27,30,32,46,55,61,243]),([a7,a1,a0,f5,a3,a4,a2],[1,4,7,8,9,24,39,51,60,213,242,243,0]),([q2,a1,a0,a3,a2,a6],[1,4,8,11,13,20,23,25,27,30,33,39,93,217,241,243,249]),([q2,a1,a0,a3,n9,a2,a6],[1,4,9,13,15,20,22,25,27,30,39,241,249]),([q2,a1,a0,a3,a4,a2,a6],[1,4,6,9,10,13,15,16,17,22,27,30,213,241,249]),([a7,a1,a0,a3,n9,a4,a2],[1,4,6,9,15,20,22,24,27,30,44,213,241,249]),([w28,a1,a0,a9,a4,a2,a6],[1,6,7,8,9,14,20,24,30,33,46,79,215,219,243]),([b7,q4,a1,a0,a4,a2,a6],[1,7,8,9,14,15,16,32,48,51,213,243,249]),([a7,q4,a1,a0,a9,a4,a2],[5,6,7,8,9,13,16,27,48,51,79,219,243,249]),([b7,a1,a0,j9,a4,a2,a6],[7,8,9,11,13,14,16,20,25,30,44,215,241,243,0]),([a7,a1,a0,a9,j9,a4,a2],[5,7,8,9,11,13,16,20,25,27,30,31,44,79,241,243,0]),([e1,a1,a0,a9,a2,a6],[1,4,6,8,9,11,13,14,25,39,51,59,149,150,215,241,243,0]),([e1,a1,a0,c4,a9,a2,a6],[1,4,6,9,13,14,16,25,51,59,150,213,215,241,0]),([b7,a1,a0,c4,a2,a6],[1,4,8,9,11,13,14,18,24,25,39,51,59,147,149,215,241,243,0]),([b7,a1,a0,c4,a9,a2,a6],[1,4,8,9,18,24,39,51,215,219,241,243]),([e1,a1,a0,a9,a4,a2,a6],[1,4,6,9,13,14,16,25,51,59,147,148,213,215,242,0]),([b7,a1,a0,c4,a4,a2,a6],[1,4,12,13,25,27,39,44,51,59,215,242,249,0]),([a7,a1,a0,c4,a9,a4,a2],[1,4,6,8,9,13,24,25,51,59,147,148,213,242,249,0]),([b7,a1,a0,b1,a2,a6],[1,4,8,9,11,13,14,18,25,30,33,39,51,147,149,241,243,249]),([b7,a1,a0,a9,b1,a2,a6],[1,4,7,8,9,24,51,149,215,241,243]),([c0,a1,a0,a9,a2,a6],[1,4,8,9,11,13,14,25,30,33,39,51,147,217,241,243,249]),([c0,a1,a0,a9,b1,a2,a6],[1,4,9,15,16,20,25,30,31,218,241,249]),([b7,a1,a0,b1,a4,a2,a6],[1,4,9,15,20,24,25,30,44,54,241,249]),([c0,a1,a0,a9,a4,a2,a6],[1,4,9,10,13,15,16,17,25,27,30,31,54,213,241,249]),([a7,a1,a0,a9,b1,a4,a2],[1,4,9,15,20,24,25,30,31,44,213,218,241,249]),([w7,b7,a1,a0,a4,a2,a6],[7,8,9,12,13,14,15,16,17,24,32,82,147,243,249]),([w10,b7,a1,a0,a4,a2,a6],[1,6,7,8,9,13,20,27,30,39,44,46,215,243]),([k5,a1,a0,a3,b1,a2,a6],[1,8,9,14,15,20,22,25,30,39,43,151,193,215,249,0]),([c0,f3,a1,a0,a3,a2,a6],[1,9,14,15,20,22,25,30,32,39,149,193,213,215,243,249,0]),([a7,f3,a1,a0,a3,b1,a2],[1,4,9,13,15,20,22,25,30,39,43,63,149,151,193,213,243,249,0]),([c0,a1,a0,a3,e9,a2,a6],[4,6,8,12,13,14,15,23,24,27,39,215,242,249,256]),([a7,a1,a0,a3,b1,e9,a2],[4,6,8,13,15,20,23,24,27,39,63,213,231,242,249,256,0]),([c0,a1,a0,a3,c5,a2,a6],[1,4,6,8,9,12,13,14,22,30,218,241,243,256,0]),([d4,a1,a0,a3,b1,a2,a6],[1,4,6,8,9,13,14,20,22,30,74,213,215,241,0]),([a7,a1,a0,a3,b1,c5,a2],[1,4,6,8,9,20,22,30,44,74,213,218,241,243,256,0]),([w4,c0,a1,a0,a3,a2,a6],[4,12,13,14,15,23,24,25,32,39,215,238,243,249]),([a7,a1,a0,a3,a4,e9,a2],[4,6,8,12,15,17,23,24,39,60,93,213,231,242,249,256,0]),([a7,a1,y0,a3,a4,a2],[4,5,6,8,9,11,13,15,18,20,30,32,39,93,199,269,0]),([a7,w34,a1,a0,a3,a4,a2],[4,7,9,13,15,20,25,30,39,46,148,213,243,249,0]),([a7,a1,a0,c6,a3,e3,a2],[4,6,7,8,9,11,12,15,22,203,220,241,243]),([a7,a1,0xcc00cc00ff00ff00,a0,a3,a4,a2],[1,4,6,8,9,13,20,22,24,49,74,93,226,231,241,243]),([a7,a1,0xaaaaaaaabbaabbaa,a0,a3,a4,a2],[2,6,8,9,12,13,16,18,22,24,25,27,44,243,249]),([a7,a1,a0,w39,a3,a4,a2],[1,4,6,8,9,12,15,18,22,44,83,213,241,243]),([b7,a1,t5,a0,a4,a2,a5],[5,7,8,10,12,13,14,17,25,62,82,192,228,243,247,0]),([b7,a1,a0,w43,a4,a2,a5],[1,2,5,7,8,11,12,13,16,17,49,192,228,241,243]),([b7,a1,a0,p0,a2,a5],[1,4,5,7,8,9,11,13,14,16,19,33,49,51,62,147,228,243,0]),([b7,a1,a0,a9,p0,a2,a5],[1,5,7,8,9,11,13,51,149,150,243]),([b7,a1,a0,b9,a4,a2,a6],[1,8,9,11,13,15,17,24,25,30,35,44,241,262]),([a7,a1,a0,a9,b9,a4,a2],[1,8,9,11,15,17,24,25,30,31,35,44,213,218,241,262]),([a7,a1,a0,a3,a4,j4,a2],[6,8,9,12,15,17,24,29,39,60,93,204,213,231,241,256,262]),([c0,a1,a0,a3,b9,a2,a6],[1,6,8,9,11,13,15,22,24,35,40,218,241,262]),([a7,a1,a0,a3,b9,b1,a2],[1,6,8,9,11,15,20,22,24,30,35,44,213,218,241,262]),([a1,j1,a0,a3,e3,a2,a5],[1,7,8,9,12,15,16,19,22,25,27,32,37,243,258]),([a7,0xaaaaaaaa22222222,a1,a0,a3,a4,a2],[2,6,7,9,14,16,17,22,24,28,32,53,70,243,248]),([d4,a1,0xaabbaabbbbbbbbbb,a0,a3,a4,a2,a5],[1,9,12,14,15,17,19,22,25,27,40,45,53,75,95,221,244,255,273])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g29o : KN 7 1 D6_1 D7_0 g29 = true := rfl
noncomputable def g30 : List StP := [([e4,a1,a0,a8,a3,a4,a2],[5,6,7,8,9,13,15,20,22,24,27,29,30,90,242,243,244]),([e4,a1,a0,a3,a4,a2,b4],[6,7,8,13,20,24,25,26,27,31,32,90,242,243,245]),([p4,a1,a0,a3,a2,e5],[1,2,8,11,13,14,20,23,25,29,30,33,93,99,217,241,243,246]),([p4,a1,a0,a3,k8,a2,e5],[1,2,6,9,11,15,20,22,30,218,241,246]),([p4,a1,a0,a3,a4,a2,e5],[1,2,6,9,11,13,15,17,22,27,30,93,213,241,246]),([e4,a1,a0,a3,k8,a4,a2],[1,6,9,11,15,20,22,24,30,213,218,241,246]),([e4,a1,a0,a3,b9,a4,a2],[1,6,8,9,11,15,17,22,24,30,35,213,218,241,246]),([p4,a1,a0,a3,a2,a5],[1,2,5,8,11,12,13,14,16,23,25,33,34,93,95,215,243]),([p4,c7,a1,a0,a3,a2,e5],[1,2,3,6,7,8,9,11,12,15,16,22,25,27,241,243]),([e4,c7,a1,a0,a3,k8,a2],[1,3,6,8,9,11,12,15,18,22,25,27,213,241,243]),([p4,c7,a1,a0,a3,a2,a5],h1),([d7,c7,a1,a0,a3,a2,a5],h1),([b7,c7,a1,a0,a4,a2,a5],[1,3,7,8,9,11,12,13,15,16,17,25,93,241,243]),([c0,c7,a1,a0,a3,a2,a5],h1),([0x0077007777777777,a1,a0,a3,a4,a2,a5],[1,2,3,6,9,11,13,15,22,40,99,213,241,246]),([b5,a0,a8,a3,b9,a2,a5],[1,3,4,6,10,13,14,15,18,22,36,43,45,215,247,0]),([b2,b5,a0,a8,a4,a2,a5],[6,9,13,15,20,22,27,36,37,42,46,247,248,0]),([j0,b5,a0,a8,a3,a2,a5],[1,6,8,10,13,14,15,22,24,37,102,111,247,248,0]),([t0,a0,a3,a4,a2,b4,a5],[1,4,6,10,13,15,16,18,31,37,49,213,247,248]),([d7,a1,a0,a8,a3,a2,a5],[3,6,7,8,9,12,13,14,15,22,24,34,243,247]),([e7,a1,a0,a8,a3,a4,a2],[4,5,6,7,9,12,13,15,22,30,102,213,247,248]),([b7,a1,a0,a8,a4,a2,a5],[3,7,8,9,12,13,14,15,17,24,25,243,247]),([c0,a1,a0,a8,a3,a2,a5],h19),([q2,a1,a0,a3,a2,a5],[1,2,4,8,11,13,16,20,23,25,27,33,37,93,215,241,243,246]),([q2,a1,a0,a8,a3,a2,a5],h19),([d4,a1,a0,a8,a3,a4,a2,a5],[6,8,12,13,14,15,22,30,102,213,215,241,247,257,0]),([q3,a0,a3,a4,a2,b4,a5],[1,4,6,7,8,11,13,15,20,27,30,31,37,213,214,243]),([0x1133113333333333,a1,a0,a3,a4,a2,a5],[1,4,6,7,8,13,14,20,22,32,45,213,214,215,243]),([b5,a0,a3,b9,a2,b4,a5],[1,2,4,8,10,11,13,15,18,25,31,37,40,247,262,0]),([b2,b5,a0,a4,a2,b4,a5],[1,6,10,13,16,18,20,27,33,37,46,247,248,0]),([j0,b5,a0,a3,a2,b4,a5],[8,10,13,16,18,21,25,31,32,37,225,246,248,0]),([b2,a1,d3,a0,a4,a2,a5],[1,5,7,9,10,14,17,19,21,22,25,30,42,57,110,248,263,0]),([b2,a1,a0,a4,a2,a6],[7,12,13,14,23,24,25,32,33,39,46,150,248,249,0]),([b2,b3,a1,a0,a4,a2,a6],[9,13,15,16,20,22,27,30,32,42,213,248,249]),([r8,a7,b3,a0,a3,a4,a2],[2,6,7,9,11,17,22,30,32,61,102,139,249,269,0]),([b5,a1,a0,a9,a4,a2,a5],[7,12,13,14,15,16,17,25,31,37,213,215,225,247,249,258,0]),([b7,b3,a1,a0,a4,a2,a5],[1,6,9,13,15,16,20,27,37,42,243,247,249,258,0]),([b5,a1,a0,a3,c5,a2,a5],[5,6,8,9,12,13,14,15,19,40,45,95,150,215,225,227,263,0]),([d4,b3,a1,a0,a3,a2,a5],[1,6,9,13,14,15,18,19,20,45,53,95,150,213,214,245,0]),([d4,b3,a1,a0,a3,c5,a2,a5],[1,9,13,14,15,20,22,25,45,53,95,146,215,0]),([d7,a1,a0,a3,a2,b4,a5],h12),([e7,a1,a0,a3,a4,a2,b4],[2,5,7,10,12,15,18,25,31,32,53,213,241,246,247]),([b7,a1,a0,a4,a2,b4,a5],[5,7,8,10,11,12,13,15,18,25,62,228,243,247]),([c0,a1,a0,a3,a2,b4,a5],h12),([d4,a1,a0,a3,a4,a2,b4,a5],[10,11,13,15,20,25,31,45,53,213,214,215,243,245,0]),([m0,a1,a0,a3,a4,a2,b8],[6,7,8,9,13,15,20,22,24,29,30,55,213,215,243,0]),([d7,a1,a0,a3,j4,a2,a5],[2,5,6,8,9,12,13,14,15,16,22,34,215,241,247,262]),([d7,a1,a0,a3,z0,a2,a5],[1,6,8,9,11,12,13,15,22,27,30,37,215,241,243,247,0]),([w3,a1,a0,a3,d2,a2,a5],[1,6,8,13,15,20,22,27,30,34,37,213,214,215,241,253]),([0x00cc00cc44cc44cc,d7,a1,a0,a3,a2,a5],[1,6,7,9,12,13,15,22,27,30,34,93,95,241,243,255,0]),([w3,a1,a0,a3,a4,a2,a5],[1,6,8,11,12,13,15,17,22,27,30,37,213,214,215,241,253]),([e7,a1,a0,n6,a3,a4,a2],[2,5,7,9,12,13,15,16,17,22,25,53,213,241,247]),([c0,a1,a0,a3,a2,f6],[1,2,4,11,14,20,23,25,30,33,93,213,215,224,241,247]),([b7,a1,c9,a0,a4,a2,a5],[1,2,4,5,7,11,12,13,14,20,25,49,147,242,243]),([a7,a1,a0,m6,a3,a4,a2],[2,6,7,8,9,12,14,17,22,24,25,32,39,243,248]),([b7,a1,d3,a0,a4,a2,a6],[1,4,7,9,10,13,15,17,19,29,32,53,57,241,243]),([a7,a1,d3,a0,a9,a4,a2],[1,4,7,9,10,15,17,19,27,29,31,32,53,57,236,241,243]),([c0,a1,d3,a0,a3,a2,a6],[1,4,7,9,10,13,15,19,22,27,29,53,57,241,243]),([a7,a1,d3,a0,a3,b1,a2],[1,4,9,10,15,18,19,22,27,29,44,53,57,236,241,243]),([b7,a1,t5,a0,a4,a2,a6],[1,7,8,12,14,17,24,25,39,82,148,192,228,243,0]),([b7,a1,a0,w43,a4,a2,a6],[1,7,8,9,11,13,17,24,49,152,192,241,243]),([b7,a1,a0,p0,a2,a6],[1,4,7,9,11,13,14,24,33,39,49,51,147,148,149,243,0]),([b7,a1,a0,a9,p0,a2,a6],[1,4,7,9,16,39,51,148,149,241,243]),([c0,a1,v8,a0,a3,a2,a6],[4,9,10,14,15,22,25,30,39,40,41,148,224,238,241,244,249,0]),([c0,a1,a0,0xccffccffffffffff,a3,a2,a6],[1,6,9,11,12,14,15,22,24,141,195,224,238,241,243,244]),([r8,a7,f2,a0,a3,a4,a2],[2,4,6,7,8,9,10,11,16,17,22,46,199,239,243,249,0]),([r8,a7,a1,a0,e2,a3,a2],[2,4,6,8,9,11,16,18,22,32,61,148,199,243,269,0]),([a7,a1,j1,c6,a3,a4,a2],[6,7,8,9,12,17,19,22,24,25,39,47,93,243,249]),([a7,a1,j1,a0,a3,e3,a2],[6,7,8,9,12,16,19,22,24,25,37,239,243,249]),([a1,j1,a0,a3,e3,a2,a6],[1,6,7,8,9,12,14,16,19,22,24,25,27,32,243,249]),([a1,c6,a3,e3,a2,a6],[1,7,11,12,23,25,26,33,37,39,93,141,213,218,243]),([a1,a0,c6,a3,e3,a2,a6],[1,4,6,7,9,11,12,15,22,203,213,241,243,0]),([w28,a1,a0,a9,a4,a2,a5],[1,6,7,8,13,16,20,27,33,37,46,79,213,215,243]),([b7,q4,a1,a0,a4,a2,a5],[1,5,7,8,9,13,14,15,51,68,93,213,243,247]),([b7,a1,a0,j9,a4,a2,a5],[5,7,8,9,12,13,14,16,17,25,215,243,247,0]),([e1,a1,a0,a9,a2,a5],[1,4,5,6,8,9,11,13,14,16,19,25,51,149,150,215,241,247,0]),([e1,a1,a0,c4,a9,a2,a5],[1,5,9,11,13,51,57,85,213,215,241,247,0]),([b7,a1,a0,c4,a2,a5],[1,4,5,8,9,11,13,14,18,19,25,51,62,85,147,149,215,241,247,0]),([b7,a1,a0,c4,a9,a2,a5],[1,5,8,11,12,13,18,51,149,215,241,243]),([e1,a1,a0,a9,a4,a2,a5],[1,5,9,11,13,51,57,85,147,213,241,247]),([b7,a1,a0,c4,a4,a2,a5],[1,5,9,11,13,25,27,51,85,93,215,241,247]),([b7,a1,a0,b9,a4,a2,a5],[1,5,9,11,15,25,40,41,54,241,247]),([w7,b7,a1,a0,a4,a2,a5],[5,6,7,8,9,12,13,14,15,16,17,82,147,243,247]),([w10,b7,a1,a0,a4,a2,a5],[1,6,7,8,9,13,16,20,27,37,46,215,243]),([b7,a1,a0,b1,a2,a5],[1,4,5,8,9,11,13,14,18,25,33,40,51,93,147,149,241,247]),([b7,a1,a0,a9,b1,a2,a5],[1,5,7,8,11,12,13,51,149,215,241,243]),([c0,a1,a0,a9,a2,a5],[1,4,5,8,9,11,13,14,25,33,40,51,62,93,147,215,241,247]),([c0,a1,a0,a9,b1,a2,a5],[1,5,9,11,13,15,20,25,31,40,93,213,241,247]),([b7,a1,a0,b1,a4,a2,a5],[1,5,9,11,13,15,20,25,40,93,241,247]),([c0,a1,a0,a9,a4,a2,a5],[1,5,9,11,13,15,17,25,31,40,54,213,241,247]),([c0,a1,a0,a3,e9,a2,a5],[2,5,6,8,9,11,12,13,14,15,16,22,215,241,247,249]),([c0,a1,a0,a3,c5,a2,a5],[1,6,8,9,11,12,13,14,15,22,45,93,215,241,243,247,0]),([d4,a1,a0,a3,b1,a2,a5],[1,11,13,14,15,20,22,45,53,95,213,214,215,241]),([w4,c0,a1,a0,a3,a2,a5],[2,5,7,9,12,13,14,15,16,22,25,32,81,246,247,249]),([d4,a1,a0,a3,a4,j4,a2,a5],[6,9,12,13,14,15,17,22,34,40,53,95,213,214,215]),([w23,a1,a0,a3,a4,c5,a2,a5],[1,9,12,13,14,15,17,22,25,40,53,75,213,215,243,254,0]),([d4,t3,a1,a0,a3,a4,a2,a5],[1,9,12,13,14,15,17,22,25,45,53,75,95,213,215,241]),([d4,a1,a0,a3,a4,p2,a2,a5],[4,6,9,11,12,13,14,15,17,22,30,53,75,213,215,241,242,0]),([j5,a1,a0,a4,a2,a5],[1,4,5,8,9,11,13,14,16,19,25,33,51,85,147,228,232,241,259,0]),([j5,a1,a0,d8,a4,a2,a5],[1,5,8,9,11,13,51,150,241,258,0]),([j5,a1,a0,a4,c5,a2,a5],[1,9,11,12,13,14,25,75,85,147,215,241,258,0]),([d4,a1,a0,d8,a4,a2,a5],[1,9,11,12,13,14,15,17,25,31,45,53,75,213,215,241,0]),([u8,d4,a1,a0,a3,a4,a2,a5],[4,6,9,12,13,14,15,17,22,30,32,53,75,215,241,242,247,273,0]),([j5,a1,a0,b9,a4,a2,a5],[1,5,9,11,15,25,41,54,85,241,258])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g30o : KN 7 1 D6_1 D7_0 g30 = true := rfl
noncomputable def g31 : List StP := [([a7,a1,a0,a3,a4,e6,b0],[1,4,6,8,12,18,31,77,92,218,241,243,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g31o : KN 7 1 D6_1 D7_0 g31 = true := rfl
noncomputable def g32 : List StP := [([b5,a0,a3,a4,a2,e8,a5],[1,4,6,8,10,13,15,18,31,36,37,46,247,248,0]),([b5,a0,a3,a4,a2,a5,p9],[1,2,4,6,8,10,11,13,15,16,18,27,31,34,37,247,253,256,0]),([z8,a1,a0,a3,a4,a2,b4],[2,6,7,8,10,13,18,24,25,27,31,32,243,246]),([0x0000111133333333,a1,a0,a3,a4,a2,a5],[1,4,6,7,8,9,11,15,19,20,22,30,213,218,243,245]),([a7,a1,a0,a3,a4,a2,k1],[1,4,6,8,9,11,13,16,18,20,28,30,32,33,40,213,241,243]),([a7,a1,a0,a3,a4,a2,0xffffccccffffffff],[1,6,7,8,9,12,15,17,22,24,71,77,213,218,241,243]),([a7,a1,q6,a0,c6,a3,a4],[1,4,6,7,8,9,11,12,15,17,22,240,241,243]),([z8,a1,a0,a3,a4,a2],[1,7,8,9,15,20,22,24,25,26,29,32,93,160,213,241,243,246]),([a7,a1,q6,c6,a3,a4,a6],[1,6,7,8,9,11,12,15,22,141,202,243,0]),([a7,a1,a0,a3,a4,a2,e8],[4,5,6,7,8,11,12,13,14,15,18,31,32,48,243,248]),([a7,a1,q6,c6,a3,a4],[1,5,6,7,9,11,12,15,22,26,39,113,141,202,243]),([d7,a1,a0,a3,a2,z6,a5],[1,2,6,11,13,14,15,16,31,37,213,215,241,246])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g32o : KN 7 1 D6_1 D7_0 g32 = true := rfl
noncomputable def g33 : List StP := [([a7,a1,a0,a3,b1,a2,m8],[1,6,11,13,15,30,31,39,44,78,195,213,241,249]),([a7,a1,a0,a3,a4,a2,m8],[1,6,11,15,20,30,31,39,44,78,195,213,242,249]),([0x5555555555557777,a1,a0,a3,a4,a2,a6],[1,7,8,9,13,20,22,24,25,30,46,56,213,215,243]),([a7,a1,c6,a3,a4,a2,e6],[1,4,6,8,11,16,18,39,93,201,241,243,0]),([a7,a1,a0,a3,e3,a2,e6],[4,6,8,11,18,24,33,39,83,93,241,243,0]),([a7,a1,a0,a3,a4,r5],[4,8,11,18,20,23,25,30,33,39,69,93,240,269,0]),([a7,a1,a0,a3,0xff000000ff003300,a4,a2],[1,6,7,8,9,11,24,30,33,44,78,84,213,243]),([a7,a1,a0,k7,a4,a2],[1,4,8,9,11,13,18,25,27,30,33,39,51,93,213,219,241,243,249,0]),([a7,a1,a0,a3,a4,a2,z4],[1,6,7,8,11,20,25,30,31,32,39,69,213,243,245]),([a7,a1,a0,a9,a4,a2,e6],[1,4,8,11,18,24,25,33,39,77,78,93,241,243,0]),([a7,a1,a0,a3,b1,a2,e6],[1,4,6,8,11,18,24,33,39,77,78,93,241,243,0]),([a7,a1,a0,a3,a4,a2,r5],[2,4,6,8,11,16,18,32,33,39,69,243,249]),([a1,c6,a3,a4,a2,e6],[1,4,5,8,11,15,18,25,26,39,84,113,201,249,0]),([a1,a0,c6,a3,a4,a2,e6],[1,2,4,6,8,9,11,18,33,92,241,243,0]),([a7,a1,a0,a3,a4,a2,0xffff0000ffff3300],[1,6,8,11,18,24,33,39,44,78,213,241,243]),([a7,a1,a0,a3,p7,a4,a2],[1,4,6,9,15,20,22,24,30,44,78,213,241,249]),([0x1111111111113333,a1,a0,a3,a4,a2,a5],[1,4,6,7,8,9,13,20,22,24,29,32,45,213,215,243]),([e7,a1,a0,a3,a4,a2,0xffff0000ffff33ff],[1,4,5,6,12,15,18,22,53,92,218,241,246])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g33o : KN 7 1 D6_1 D7_0 g33 = true := rfl
noncomputable def g34 : List StP := [([b5,a1,a0,a3,b9,a2,b0,a5],[1,5,8,12,13,14,15,18,25,31,43,45,241,247,0]),([d7,a1,a0,a3,a2,b0,a5],h16),([b7,a1,a0,a4,a2,b0,a5],[1,7,8,11,12,13,14,15,18,24,25,72,241,243]),([c0,a1,a0,a3,a2,b0,a5],h16),([a7,a1,a0,a3,a4,a2,z3],[1,6,8,11,18,30,32,33,35,39,69,213,241,243]),([b2,a1,a0,a4,a2,b0,a5],[1,5,7,10,13,14,15,18,19,24,25,32,33,40,42,134,248,262,0]),([b7,a1,a0,a4,a2,b0,a6],[1,4,7,8,12,13,14,15,18,25,32,76,241,243]),([c0,a1,a0,a3,a2,b0,a6],[1,4,6,7,12,13,14,15,16,27,31,76,215,241,243])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g34o : KN 7 1 D6_1 D7_0 g34 = true := rfl
noncomputable def g35 : List StP := [([b5,a0,a3,a4,a2,b0,a5,b8],[1,4,5,6,7,8,11,15,20,27,31,40,55,247,258,0]),([a7,a1,a0,a3,a4,a2,z5],[1,6,8,11,18,24,33,39,44,78,213,241,249]),([a7,w36,a1,a0,a3,a4,a2],[1,2,6,7,8,9,16,20,22,25,30,32,46,69,241,243,248]),([a7,a1,a0,a3,p7,a2],[1,4,8,15,18,20,22,25,30,39,78,93,198,213,241,243,249]),([a7,0xaaaa0000aaaa2222,a1,a0,a3,a4,a2],[2,4,6,7,8,9,10,16,17,22,24,32,69,93,102,104,243,249]),([c0,a1,a0,a3,a2,m8,a6],[1,4,6,13,14,15,16,20,31,39,78,213,215,241,249]),([a7,v7,a1,a0,a3,a4,a2],[1,2,4,6,7,9,16,22,30,32,35,53,69,70,241,243]),([a7,a1,a0,a3,y8,a4,a2],[1,6,9,11,15,22,24,30,35,44,78,213,241,249]),([a7,a1,a0,a3,a4,e6,b4],[6,8,9,10,11,18,22,24,31,39,61,67,93,218,243,249,0]),([a7,a1,a0,a9,a4,a2,b0],[1,4,7,8,12,13,15,18,25,27,31,32,76,213,241,243]),([a7,a1,a0,a3,b1,a2,b0],[1,4,6,7,8,12,13,15,18,27,31,44,76,213,241,243]),([b2,a1,a0,a4,a2,a5,k9],[1,2,5,13,16,18,21,25,28,33,35,42,55,95,247,248,253,262,0]),([c0,a1,a0,a3,a2,0xffff00ffffff33ff,a6],[1,4,6,10,13,15,16,18,22,195,224,241,249,0]),([a1,c6,a3,a4,a2,e6,a6],[1,2,4,8,11,13,18,25,30,33,39,84,93,241,243,0]),([c0,a1,a0,a3,a2,m8,a5],[1,5,6,11,13,14,15,31,40,213,215,241,246]),([e4,a1,a0,a3,a4,a2,0xffff0000ffff7777],[1,6,8,11,15,16,18,22,26,29,92,218,241,243]),([a7,a1,c6,a3,a4,a2,b0],[1,6,8,11,18,30,31,92,226,241,243,0]),([a7,a1,a0,a3,e3,a2,b0],[1,4,6,7,8,12,15,18,31,76,218,220,241,243])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g35o : KN 7 1 D6_1 D7_0 g35 = true := rfl
noncomputable def D7_1 : BTree StP := (BN (BN (BN (BN (BN (BN (BL g23) (BL g24)) (BN (BL g25) (BL g26))) (BN (BN (BL g27) (BL g28)) (BN (BL g29) (BL g30)))) (BL g31)) (BL g32)) (BN (BN (BL g33) (BL g34)) (BL g35)))
theorem I7_1 : LevelNN na_Traw 7 1 D7_1 := (LN2 (LN2 (LN2 (LN2 (LN2 (LN2 (L7_1 g23o) (L7_1 g24o)) (LN2 (L7_1 g25o) (L7_1 g26o))) (LN2 (LN2 (L7_1 g27o) (L7_1 g28o)) (LN2 (L7_1 g29o) (L7_1 g30o)))) (L7_1 g31o)) (L7_1 g32o)) (LN2 (LN2 (L7_1 g33o) (L7_1 g34o)) (L7_1 g35o)))
abbrev L8_1 {xs} := levelLeafN (b := 8) (t := 1) (nextB := D7_1) (nextT := D8_0) (xs := xs) na_Tlt na_Tp na_W (Or.inr I7_1) (Or.inr I8_0)
noncomputable def g36 : List StP := [([a7,d0,a1,a0,a3,a4,a2,a5],[1,2,4,6,7,8,9,20,22,24,28,29,39,40,53,70,218,221,243,257]),([a7,a1,c6,a3,a4,a2],[1,5,6,8,9,11,12,15,18,26,30,39,93,113,141,152,0]),([a7,a1,a0,a3,e3,a2],[1,4,6,7,9,11,12,16,24,32,78,93,102,150,203,220,0]),([f1,a1,a0,a3,a4,a2,a5,a6],[7,8,9,20,22,24,25,30,46,93,213,215,243,262,0]),([a7,d5,a1,a0,a3,a4,a2,a5],[1,6,7,8,9,12,16,17,22,24,25,30,93,168,213,218,221,243,262]),([a7,a1,a0,a9,a4,a2,a5],h2),([a7,a1,a0,a3,b1,a2,a5],[1,4,8,9,11,15,18,20,24,25,30,40,93,149,195,213,218,241,243,262,0]),([e4,a1,a0,a3,a4,a2,e5],[1,6,8,9,11,18,20,24,26,29,90,92,93,98,213,218,241,243,246,0]),([e4,a1,a0,a3,a4,a2,a5],[1,8,9,11,18,20,24,25,26,34,90,92,93,98,213,218,241,243,246,0]),([z9,a1,a0,a3,a4,a2,a5],[1,5,9,11,15,16,18,20,25,26,27,34,53,54,90,93,95,127,213,215,241,247]),([b5,a0,a3,a4,a2,a5,b8],[1,2,6,7,9,11,15,16,19,20,27,37,55,136,137,141,213,247,261,262,0]),([b5,b3,a0,a3,a4,a2,a5,b8],[1,6,7,9,14,16,19,20,27,37,136,141,213,261,262,0]),([b5,a1,a0,a3,a4,a2,a5,b8],[2,5,6,7,8,9,14,15,16,19,20,21,22,25,27,43,55,95,141,215,247,248,253,262,0]),([a7,d0,a1,a0,a3,a4,a2,a6],[1,4,6,7,9,20,22,24,28,40,53,70,213,218,221,243,244,0]),([d7,a1,a0,a3,a2,a5,b8],[2,6,8,9,11,15,16,20,34,37,93,137,176,177,217,229,243,247,258,0]),([d7,a1,a0,a3,d2,a2,a5,b8],[2,6,9,14,15,16,19,20,22,27,29,34,37,213,218,241,247,258,262,0]),([d7,a1,a0,a3,a4,a2,a5,b8],[2,6,9,12,14,15,17,21,22,29,34,93,95,213,218,241,247,258,262,0]),([e7,a1,a0,a3,a4,a2,f6],[1,2,4,6,7,9,11,12,30,53,92,93,150,213,215,247,0]),([e7,a1,a0,a3,a4,a2,a5],[4,5,6,7,9,11,12,40,73,92,93,150,213,215,247,0]),([a7,d5,a1,a0,a3,a4,a2,a6],[6,7,8,9,12,16,17,22,24,25,93,213,218,219,243,249,0]),([a7,a1,a0,a9,a4,a2,a6],[1,4,8,9,11,18,25,30,33,39,51,93,192,213,218,219,241,243,249,0]),([a7,a1,a0,a3,b1,a2,a6],[1,4,8,9,11,15,18,20,25,30,39,93,149,195,213,218,241,243,249,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g36o : KN 8 1 D7_1 D8_0 g36 = true := rfl
noncomputable def g37 : List StP := [([a7,c7,a1,a0,a3,a4,a2,a5],[1,7,8,9,11,12,15,16,17,19,22,25,36,92,93,213,218,221,241,243]),([a7,a1,a0,a8,a3,a4,a2,a5],[4,6,7,8,9,15,19,20,22,24,29,30,36,45,93,102,213,218,221,243,257,0]),([b5,a1,a0,a3,a4,a2,a5,a6],[5,6,7,9,12,13,15,19,30,45,95,145,146,213,215,225,248,262,263,0]),([a7,b3,a1,a0,a3,a4,a2,a5],[1,4,7,9,15,19,20,25,30,45,62,93,145,146,213,218,243,248,262,0]),([a7,a1,a0,a3,a4,a2,b4,a5],[7,8,10,11,12,15,18,24,25,28,30,31,62,93,213,218,221,243,262,0]),([a7,a1,a0,a3,a4,a2,b8],[6,8,9,11,12,15,16,18,29,39,48,60,92,93,138,173,213,215,243,262,0]),([a7,a1,c9,a0,a3,a4,a2,a5],[1,4,6,7,8,9,11,15,19,20,22,24,49,92,141,146,218,221,241,243,244,0]),([a7,a1,d3,a0,a3,a4,a2,a6],[1,4,7,9,10,15,17,19,22,29,53,57,218,221,236,241,243,0]),([a7,a1,j1,a0,a3,a4,a2],[1,4,6,8,9,12,15,18,19,30,39,92,93,148,200,213,239,243,249,0]),([b7,a1,a0,a4,a2,a5,a6],[1,4,8,9,11,18,24,25,30,33,40,51,93,104,192,241,243,262,0]),([b7,a1,a0,a9,a4,a2,a5,a6],[1,7,8,9,11,19,24,30,51,104,215,241,243,0]),([a7,a1,a0,a3,b9,a4,a2,a5],[1,6,9,11,15,22,24,39,40,41,73,213,218,221,241,262]),([c0,a1,a0,a3,a2,a5,a6],[1,4,7,8,11,20,23,24,25,30,33,62,93,146,149,195,215,241,243,262,0]),([c0,a1,a0,a3,b1,a2,a5,a6],[1,6,9,11,15,20,22,24,30,40,93,218,241,262,0]),([c0,a1,a0,a3,a4,a2,a5,a6],[1,6,9,11,15,17,22,24,30,40,93,95,213,218,241,262,0]),([a7,a1,a0,a3,b1,a4,a2,a5],[1,6,9,11,15,19,20,22,24,30,146,213,221,241,262,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g37o : KN 8 1 D7_1 D8_0 g37 = true := rfl
noncomputable def g38 : List StP := [([e4,c7,a1,a0,a3,a4,a2,e5],[1,2,3,6,7,8,9,11,12,16,17,22,25,213,218,241,243,0]),([e4,c7,a1,a0,a3,a4,a2,a5],[1,2,3,6,7,8,11,12,15,16,17,19,22,25,90,93,213,218,241]),([a7,c7,a1,a0,a3,a4,a2,a6],[1,7,8,9,11,12,15,17,22,25,213,218,219,222,241,243,0]),([a7,a1,a0,a8,a3,a4,a2,a6],[4,6,7,8,9,15,20,22,24,30,36,93,213,218,219,242,243,244,0]),([b5,a1,a0,a3,a4,a2,a5,u5],[1,2,5,7,9,15,16,19,20,21,22,25,27,42,95,129,213,215,247,248,253,262,0]),([z9,b3,a1,a0,a3,a4,a2,a5],[9,15,16,19,20,27,37,42,90,95,127,213,247,253,260,262]),([a7,b3,a1,a0,a3,a4,a2,a6],[1,4,7,9,15,20,25,30,39,93,145,146,213,218,243,249,0]),([w26,b5,a1,a0,a3,a4,a2,a5],[1,4,7,8,9,15,16,19,20,22,25,27,37,42,95,129,261,262,0]),([a7,a1,a0,a3,a4,a2,b4,a6],[6,7,8,11,12,18,24,25,31,39,93,162,213,218,219,243,249,0]),([e7,a1,c9,a0,a3,a4,a2,f6],[1,4,5,6,7,9,16,20,21,22,49,95,213,241,247]),([e7,a1,c9,a0,a3,a4,a2,a5],[4,5,7,9,11,15,16,19,20,21,22,49,93,95,213,241,247]),([a7,a1,c9,a0,a3,a4,a2,a6],[1,4,6,8,9,20,22,24,49,74,213,218,219,231,241,243,269,0]),([a7,a1,d3,a0,a3,a4,a2,a5],[1,6,7,8,9,10,15,17,19,22,30,34,53,57,218,221,236,241,243]),([a7,a1,a0,a3,a4,a2,b6],[4,8,11,18,20,23,25,30,33,39,60,92,93,213,215,243,249,0]),([a7,a1,a0,a3,b1,a4,a2,a6],[1,4,6,9,15,20,22,24,30,93,213,218,219,241,249,0]),([a7,a1,a0,c6,a3,a4,a2],[1,4,6,8,9,11,12,15,18,102,113,141,152,162,213,240,243,0]),([a7,a1,a0,a3,b9,a4,a2,a6],[1,6,8,9,11,12,15,17,22,24,30,35,213,218,219,241,262,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g38o : KN 8 1 D7_1 D8_0 g38 = true := rfl
noncomputable def g39 : List StP := [([b5,a1,a0,a3,a4,a2,m7,a5],[5,7,13,14,16,20,21,25,33,42,122,213,215,247,248,0]),([a7,d0,a1,a0,a3,a4,a2],[1,4,6,9,13,15,18,20,24,28,32,40,53,92,102,113,171,221,243,244,249,0]),([f1,a1,a0,a3,a4,a2,a6],[1,8,9,13,15,18,20,25,30,32,39,46,55,93,190,213,215,249,269,0]),([a7,d5,a1,a0,a3,a4,a2],[1,6,8,9,13,15,18,20,30,32,39,46,92,93,102,190,191,213,243,249,269,0]),([a7,a1,a0,a9,a4,a2],[1,4,8,9,11,13,16,18,24,25,27,33,51,93,104,147,192,213,0]),([a7,a1,a0,a3,b1,a2],[1,4,6,8,9,11,15,16,18,20,30,93,146,149,195,213,218,0]),([0x0000000033003300,a7,a1,a0,a3,a4,a2],[4,6,7,8,11,12,13,30,39,46,84,93,102,150,213,243,0]),([a7,a1,j1,a0,a3,a4,a2,a6],[1,6,7,8,9,12,16,17,19,22,24,25,93,190,213,219,243,249,0]),([a7,a1,a0,c6,a3,a4,a2,a5],[4,6,7,8,9,11,15,19,92,141,152,162,236,243]),([e4,a1,a0,a3,a4,a2],[1,2,6,8,9,11,12,13,18,24,29,32,90,92,93,98,99,213,0]),([m0,a1,a0,a3,a4,a2,a5],[1,8,9,13,15,18,19,20,25,32,34,45,68,90,113,167,213,215,243,257,269,0]),([e7,a1,a0,a3,a4,a2],[1,4,5,6,7,9,11,12,13,16,92,93,150,213,0]),([a7,a1,a0,c6,a3,a4,a2,a6],[1,4,6,7,8,9,11,12,15,17,152,162,241,243,0]),([f1,a1,a0,a3,a4,a2,a5],[3,8,9,13,15,16,18,20,25,26,32,46,55,90,93,190,213,246,269,0]),([a7,a1,j1,a0,a3,a4,a2,a5],[6,7,8,9,12,16,17,19,22,24,25,30,46,93,168,213,221,243,262,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g39o : KN 8 1 D7_1 D8_0 g39 = true := rfl
noncomputable def g40 : List StP := [([a7,c7,a1,a0,a3,a4,a2],[1,6,7,8,9,11,12,32,92,102,105,213,222,243,0]),([a7,a1,a0,a8,a3,a4,a2],[4,6,8,9,12,13,15,18,30,32,92,93,102,115,213,222,243,248,0]),([b5,a1,d3,a0,a3,a4,a2,a5],[5,7,9,10,13,17,19,21,22,25,27,30,57,87,215,221,225,248,263,0]),([b5,a1,a0,a3,a4,a2,a6],[6,7,9,13,15,20,27,30,32,39,145,146,213,215,225,248,249,0]),([b5,b3,a1,a0,a3,a4,a2,a6],[6,9,13,16,20,27,30,32,42,145,213,215,248,249,0]),([a7,b3,a1,a0,a3,a4,a2],[1,4,6,7,9,13,15,20,27,30,32,39,92,93,145,146,213,248,249,0]),([b2,a1,a0,a4,a2,a5],[2,5,12,13,14,16,19,23,25,32,33,46,90,109,134,155,227,0]),([b2,b3,a1,a0,a4,a2,a5],[2,6,13,16,19,20,23,27,32,33,37,95,109,111,227,247,248,262,0]),([a7,a1,a0,a3,a4,a2,b4],[6,7,8,11,13,20,30,32,39,92,93,102,161,162,213,243,248,249,0]),([m0,a1,a0,n7,a3,a4,a2,a5],[1,4,6,7,8,9,12,13,15,17,22,29,45,213,243,257,0]),([m0,d0,a1,a0,a3,a4,a2,a5],[4,6,9,13,17,24,28,29,53,90,167,213,215,243,257]),([a7,a1,c9,a0,a3,a4,a2],[1,4,6,7,8,9,13,20,24,92,150,226,269,0]),([b7,a1,a0,a4,a2,a6],[1,4,8,9,11,13,14,16,18,24,25,33,51,93,104,147,192,0]),([b7,a1,a0,a9,a4,a2,a6],[1,4,8,9,11,13,14,16,18,30,51,104,147,192,213,215,242,243,0]),([c0,a1,a0,a3,a2,a6],[1,4,8,9,11,13,14,15,16,20,30,93,146,149,195,215,0]),([c0,a1,a0,a3,b1,a2,a6],[1,4,9,11,13,14,15,20,25,30,39,146,149,195,213,218,241,249,0]),([c0,a1,a0,a3,a4,a2,a6],[1,4,9,11,13,14,15,20,25,30,39,93,146,149,195,213,218,241,249,0]),([c0,a1,a0,a3,b1,a4,a2,a6],[1,4,6,9,13,15,16,20,22,30,54,213,218,241,249]),([a7,a1,a0,a3,b1,a4,a2],[1,4,6,8,9,11,20,24,39,93,102,146,149,195,213,218,241,249,0]),([a7,a1,a0,a3,b9,a4,a2],[1,4,6,8,9,11,12,16,24,41,63,92,102,113,150,218,241,262,0]),([a7,a1,c6,a3,a4,a2,a5],[1,6,7,8,9,11,16,20,26,30,62,93,113,152,236,262]),([a7,a1,a0,a3,e3,a2,a5],[1,4,6,7,8,9,11,12,24,30,62,93,102,141,150,203,218,243,0]),([a7,a1,a0,a3,a4,a2,0xffffffff33333333],[4,7,8,9,15,20,24,25,30,92,93,102,205,236,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g40o : KN 8 1 D7_1 D8_0 g40 = true := rfl
noncomputable def g41 : List StP := [([e4,c7,a1,a0,a3,a4,a2],[1,2,3,7,8,9,12,25,90,92,98,102,213,0]),([b5,a0,a8,a3,a4,a2,a5],[1,6,7,9,13,15,19,20,24,27,37,102,107,109,213,215,247,248,0]),([b5,b3,a0,a8,a3,a4,a2,a5],[1,6,9,13,20,24,27,37,42,109,213,215,247,248,0]),([b5,a1,a0,a8,a3,a4,a2,a5],[3,5,7,8,9,13,15,20,22,24,25,27,107,215,247,248,0]),([t0,a1,a0,a3,a4,a2,a5],[1,2,9,12,13,14,15,16,19,34,49,95,107,117,213,247,248,257,0]),([t0,a1,a0,a8,a3,a4,a2,a5],[3,4,6,7,8,9,13,15,20,22,24,27,49,107,215,247,248]),([q3,a1,a0,a3,a4,a2,a5],[1,8,9,13,15,18,19,20,25,27,34,45,123,213,214,215,243,248,257,0]),([q3,a1,a0,m5,a3,a4,a2,a5],[1,4,6,7,8,9,12,13,15,17,22,27,30,213,243,248]),([b5,a1,a0,m5,a3,a4,a2,a5],[1,7,9,12,13,15,22,25,27,37,45,107,213,215,248,261,0]),([q3,b3,a1,a0,a3,a4,a2,a5],[6,9,13,20,27,37,42,45,123,213,214,215,248,261]),([b5,a0,a3,a4,a2,b4,a5],[2,6,7,11,13,15,16,27,28,32,37,122,124,131,132,213,225,248,262,0]),([b5,b3,a0,a3,a4,a2,b4,a5],[1,6,10,13,16,20,27,37,131,135,213,247,248,0]),([b5,a1,a0,a3,a4,a2,b4,a5],[2,5,7,8,10,13,15,16,25,27,31,32,124,132,215,247,248,0]),([b5,a1,a0,a3,b9,a2,a5],[6,8,9,12,13,14,15,19,37,40,95,153,215,225,227,247,262,263,0]),([v2,b5,a1,a0,a3,a4,a2,a5],[7,11,12,13,15,20,22,25,27,37,42,45,90,107,248,261,0]),([b2,b5,a1,a0,a4,a2,a5],[2,13,16,19,20,23,25,27,32,33,37,42,46,95,109,111,134,247,248,262,0]),([j0,b5,a1,a0,a3,a2,a5],[6,8,9,12,13,14,15,16,19,37,95,111,156,225,248,262,0]),([d7,a1,a0,a3,a2,a5],[1,6,8,9,11,13,15,16,20,34,37,93,95,137,176,177,215,0]),([d7,a1,a0,a3,d2,a2,a5],[1,9,11,13,16,20,25,27,33,34,37,93,95,174,213,215,241,247,0]),([d7,a1,a0,a3,a4,a2,a5],[1,2,11,13,16,20,23,25,33,34,37,60,93,95,137,213,215,241,247,0]),([e7,a1,c9,a0,a3,a4,a2],[1,4,5,12,13,20,21,22,25,49,92,95,102,148,213,247,0]),([a7,a1,d3,a0,a3,a4,a2],[1,6,7,9,11,12,19,29,30,32,53,92,102,113,189,236,243,0]),([f1,d5,a1,a0,a3,a4,a2,a6],[6,7,8,9,12,13,16,17,22,24,25,55,213,215,243,249]),([r8,a7,a1,a0,a3,a4,a2],[4,8,11,18,20,23,25,30,33,39,93,104,146,239,240,269,0]),([a7,a1,c6,a3,a4,a2,a6],[1,6,8,9,11,12,15,18,30,39,93,113,141,152,213,249,0]),([a7,a1,a0,a3,e3,a2,a6],[1,4,6,7,8,9,11,12,15,24,39,93,149,150,203,218,243,0]),([b7,a1,a0,a4,a2,a5],[1,4,5,8,9,11,13,14,16,18,25,33,51,93,104,147,192,0]),([b7,a1,a0,a9,a4,a2,a5],[1,4,8,9,11,13,14,16,18,19,37,51,104,147,192,213,215,241,247,0]),([c0,a1,a0,a3,a2,a5],[4,5,6,8,9,11,13,14,15,20,40,93,95,146,149,195,215,0]),([c0,a1,a0,a3,b1,a2,a5],[4,5,9,11,13,14,15,20,25,40,93,95,149,213,215,241,247,0]),([c0,a1,a0,a3,a4,a2,a5],[1,2,4,5,11,13,20,23,25,33,40,63,93,95,146,213,215,241,247]),([d4,a1,a0,a3,a4,a2,a5],[1,4,6,8,9,11,12,13,14,15,19,45,150,213,214,215,232,241,257,0]),([d4,a1,a0,a3,a4,c5,a2,a5],[1,6,9,11,12,13,14,15,22,45,75,146,213,215,241,0]),([d4,a1,a0,a3,b9,a4,a2,a5],[1,8,11,12,14,15,22,41,45,54,95,213,214,215,241,257,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g41o : KN 8 1 D7_1 D8_0 g41 = true := rfl
noncomputable def g42 : List StP := [([b5,a1,a0,a3,a4,a2,b0,a5],[5,7,10,13,14,15,18,19,25,31,32,45,92,122,213,225,248,262,0]),([a7,a1,a0,a3,a4,a2,b0,a6],[1,4,6,8,12,18,31,76,92,93,213,218,219,241,243,0]),([b5,a1,a0,a3,a4,a2,a5,k9],[2,13,16,18,25,28,33,35,37,55,95,213,215,225,247,248,253,262,0]),([a7,a1,a0,a3,a4,a2,e6,a5],[1,4,6,8,11,18,30,33,40,84,92,93,113,218,234,241,243]),([a7,a1,a0,a3,a4,a2,e6],[1,4,6,8,11,15,16,18,22,30,69,78,84,102,197,241,243,249,0]),([a7,a1,a0,a3,a4,a2,b0],[1,4,6,8,13,18,20,30,32,76,92,102,184,213,243,248,0]),([a7,a1,a0,a3,a4,a2,b0,a5],[1,6,8,11,15,18,19,24,31,92,162,213,218,221,241,243]),([a7,a1,a0,a3,a4,a2,e6,a6],[1,4,6,8,11,18,30,33,39,84,92,93,218,234,241,243,0]),([0x5555777755557777,a1,a0,a3,a4,a2,a5],[3,7,8,13,16,19,20,25,26,27,71,90,92,182,213,215,241]),([a7,a1,a0,a3,a4,a2,u6],[1,4,8,15,18,20,25,30,31,39,78,93,197,213,241,243,249,0]),([a7,a1,a0,a3,a4,a2,k9],[1,4,8,18,25,33,35,39,59,62,78,92,93,197,213,241,243,262,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g42o : KN 8 1 D7_1 D8_0 g42 = true := rfl
noncomputable def D8_1 : BTree StP := (BN (BN (BN (BN (BN (BL g36) (BN (BL g37) (BL g38))) (BN (BL g39) (BN (BL g40) (BL g41)))) (BL [])) (BL [])) (BL g42))
theorem I8_1 : LevelNN na_Traw 8 1 D8_1 := (LN2 (LN2 (LN2 (LN2 (LN2 (L8_1 g36o) (LN2 (L8_1 g37o) (L8_1 g38o))) (LN2 (L8_1 g39o) (LN2 (L8_1 g40o) (L8_1 g41o)))) levelEmptyN) levelEmptyN) (L8_1 g42o))
abbrev L9_1 {xs} := levelLeafN (b := 9) (t := 1) (nextB := D8_1) (nextT := D9_0) (xs := xs) na_Tlt na_Tp na_W (Or.inr I8_1) (Or.inr I9_0)
noncomputable def g43 : List StP := [([a7,a1,a0,a3,a4,a2,a5],[1,4,6,8,9,11,12,15,16,18,19,93,104,146,162,213,218,235,0]),([a7,a1,a0,a3,a4,a2],[1,4,6,8,9,11,12,13,15,16,18,24,27,104,146,162,213,0]),([a7,a1,a0,a3,a4,a2,a6],[1,4,6,8,9,11,12,15,16,18,24,93,104,146,162,213,218,0]),([b5,a1,a0,a3,a4,a2,a5],[6,7,9,13,15,16,19,20,27,37,87,90,121,122,213,215,225,0]),([b5,b3,a1,a0,a3,a4,a2,a5],[6,9,13,15,16,19,20,27,37,87,90,95,121,213,215,248,262,0]),([a7,a1,a0,a3,a4,a2,a5,a6],[1,4,8,9,11,15,18,20,24,25,30,40,93,104,162,213,218,241,243,262,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g43o : KN 9 1 D8_1 D9_0 g43 = true := rfl
noncomputable def D9_1 : BTree StP := (BL g43)
theorem I9_1 : LevelNN na_Traw 9 1 D9_1 := (L9_1 g43o)
noncomputable def D10_1 : BTree StP := BL []
theorem I10_1 : LevelNN na_Traw 10 1 D10_1 := levelEmptyN
noncomputable def D0_2 : BTree StP := BL []
theorem I0_2 : LevelNN na_Traw 0 2 D0_2 := levelEmptyN
noncomputable def D1_2 : BTree StP := BL []
theorem I1_2 : LevelNN na_Traw 1 2 D1_2 := levelEmptyN
noncomputable def D2_2 : BTree StP := BL []
theorem I2_2 : LevelNN na_Traw 2 2 D2_2 := levelEmptyN
noncomputable def D3_2 : BTree StP := BL []
theorem I3_2 : LevelNN na_Traw 3 2 D3_2 := levelEmptyN
noncomputable def D4_2 : BTree StP := BL []
theorem I4_2 : LevelNN na_Traw 4 2 D4_2 := levelEmptyN
abbrev L5_2 {xs} := levelLeafN (b := 5) (t := 2) (nextB := D4_2) (nextT := D5_1) (xs := xs) na_Tlt na_Tp na_W (Or.inr I4_2) (Or.inr I5_1)
noncomputable def g44 : List StP := [([b3,a0,j3,a2,a6,b6],[1,4,6,9,10,11,14,18,213,215,0]),([f3,a1,a0,d8,a2,a6],[1,8,9,14,18,20,24,25,212,215,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g44o : KN 5 2 D4_2 D5_1 g44 = true := rfl
noncomputable def D5_2 : BTree StP := (BL g44)
theorem I5_2 : LevelNN na_Traw 5 2 D5_2 := (L5_2 g44o)
abbrev L6_2 {xs} := levelLeafN (b := 6) (t := 2) (nextB := D5_2) (nextT := D6_1) (xs := xs) na_Tlt na_Tp na_W (Or.inr I5_2) (Or.inr I6_1)
noncomputable def g45 : List StP := [([b3,a0,a3,c5,a2,a5,b8],[1,6,7,8,9,11,15,19,22,30,40,213,215,216,253,0]),([b3,a0,a3,c3,a2,a6,b6],[1,4,6,7,9,10,11,14,15,22,213,215,216,217,0]),([b3,a0,e2,a3,a2,a6,b6],h17),([a1,a0,j3,a4,a2,a6,b6],[4,6,8,9,12,14,16,17,31,55,213,218,241,0]),([v5,a0,e2,a3,a2,a6,b6],h17),([a1,a0,c4,a2,k2,a5],[1,5,6,7,8,11,13,14,16,25,51,213,215,241,0]),([a1,a0,c4,a2,k2,a6],[1,6,7,8,11,13,14,24,25,39,51,149,213,215,241,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g45o : KN 6 2 D5_2 D6_1 g45 = true := rfl
noncomputable def g46 : List StP := [([a1,a0,a3,y9,a2,k1],[1,8,11,13,16,18,20,25,27,33,37,213,216,218,243])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g46o : KN 6 2 D5_2 D6_1 g46 = true := rfl
noncomputable def g47 : List StP := [([a1,a0,w47,a3,a2,e5],[1,6,8,9,11,12,13,14,18,22,24,25,213,214,216,241,0]),([b3,a0,a8,a3,c5,a2,a5],[4,6,7,9,13,14,15,20,22,30,213,215,216,241,254,0]),([a1,a0,q8,f5,a2,a5],[1,6,8,11,13,14,16,18,25,47,50,51,213,215,216,242,0]),([a1,a0,0xf0e0f0e0e0e0e0e0,a4,a2,a5],[1,8,12,13,15,16,17,25,27,31,47,213,216,218,242,247]),([b3,a0,a3,c5,a2,b4,a5],[1,7,8,10,11,13,15,25,30,31,213,215,216,247,253,0]),([a1,a0,y7,a4,a2,a5],[1,7,8,11,13,14,15,16,20,25,37,213,215,217,241,0]),([b3,a0,a3,c5,p2,a2,a5],[1,4,6,9,10,11,13,14,15,22,30,43,213,215,216,253,0]),([b3,a1,a0,d8,a2,a5],[8,9,13,16,18,20,25,27,37,147,213,215,241,253,254,0]),([b3,a1,a0,d8,c5,a2,a5],[1,9,13,14,15,20,25,31,53,147,213,215,259,0]),([a1,a0,a9,a4,a2,r7],[1,7,8,9,11,13,16,20,25,27,30,31,212,218,228,243,0]),([a1,a0,a3,b1,a2,r7],[1,8,9,11,13,18,22,25,30,213,214,216,224,243,245,0]),([a1,a0,y5,d2,a2,a5],[1,8,11,13,15,16,20,25,27,31,47,213,215,241,253,0]),([a1,a0,y5,a4,a2,a5],[1,8,11,12,13,15,16,17,25,27,31,47,213,218,241,253,0]),([a1,c9,a0,d8,a2,a5],[1,5,11,13,14,16,18,20,25,53,213,215,232,241]),([a1,a0,a9,r0,a2,a5],[1,5,8,11,12,13,14,16,18,25,31,57,213,215,241,0]),([a1,a0,c4,a9,a2,z7],[1,5,11,13,14,18,25,51,53,57,59,213,215,241,0]),([a1,a0,a9,r3,a2,a5],[1,5,8,11,12,13,14,18,25,33,40,213,215,217,241,0]),([a1,a0,d8,b1,a2,a5],[1,5,11,13,15,16,20,25,31,53,213,215,241,259,0]),([t3,a1,a0,d8,a4,a2,a5],[1,9,12,13,14,15,17,25,31,45,53,213,218,241,259,0]),([a1,a0,c4,d8,a2,a5],[1,5,11,13,16,51,53,57,213,215,241,253,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g47o : KN 6 2 D5_2 D6_1 g47 = true := rfl
noncomputable def g48 : List StP := [([b3,a0,a8,a9,a4,a2,a6],[1,4,6,7,9,14,20,30,31,212,215,217,242,0]),([b3,a0,a8,a3,b1,a2,a6],h11),([b3,a0,a8,a3,b9,a2,a6],[1,4,6,9,14,18,20,22,24,29,30,43,213,215,216,0]),([f3,a0,a8,a3,b1,a2,a6],h11),([a1,a0,y7,a4,a2,a6],[1,7,8,11,13,14,15,20,25,30,39,213,215,217,241,0]),([b3,a0,a9,j9,a4,a2,a6],[1,7,9,10,11,13,14,17,25,30,31,212,215,217,0]),([b3,a1,a0,c4,a9,a2,a6],[1,9,14,18,25,30,43,51,59,212,215,241,0]),([a1,c9,a0,a3,e9,a2,a6],h26),([a1,c9,a0,a3,j4,a2,a6],h26),([a1,a0,q8,a3,a2,a6],[1,6,8,9,11,12,13,14,18,22,24,213,215,216,241,0]),([a1,a0,e2,f5,a2,a6],h10),([a1,a0,q8,f5,a2,a6],h10),([a1,a0,a9,r0,a2,a6],[1,6,8,9,11,12,13,14,18,24,25,31,213,215,241,0]),([t2,a1,a0,c4,a9,a2,a6],[1,9,14,16,25,43,51,59,212,215,0]),([a1,a0,c4,a9,n8,a2,a6],[6,8,9,13,14,16,24,25,43,51,213,215,0]),([a1,a0,a9,n8,a4,a2,a6],[6,8,9,12,13,14,16,17,24,25,31,43,213,218,241,0]),([a1,a0,a9,r3,a2,a6],[1,8,11,12,13,14,18,25,30,33,39,213,215,217,241,0]),([f3,a1,a0,a3,c5,a2,a6],[1,8,9,14,20,22,25,30,40,43,212,215,216,0]),([a1,a0,c4,a3,e9,a2,a6],[6,8,9,13,14,16,24,25,43,51,213,215,216,0]),([a1,a0,d8,b1,a2,a6],[1,8,9,11,13,14,15,20,24,25,31,213,215,241,0]),([a1,a0,e2,a3,e9,a2,a6],[4,6,8,9,13,14,16,24,43,51,213,215,216,241,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g48o : KN 6 2 D5_2 D6_1 g48 = true := rfl
noncomputable def g49 : List StP := [([a1,a0,y4,k7,a2,a5],[1,5,8,11,13,14,16,18,25,51,57,213,234,241,0]),([a1,a0,y4,k7,a2,a6],[1,6,8,9,11,13,14,18,24,25,51,213,234,241,0]),([a1,a0,a3,d2,a2,k1],[1,8,11,13,16,18,25,27,33,37,213,214,216,224,243,244]),([a1,a0,a9,a4,a2,k1],[1,8,11,13,16,18,20,25,27,33,37,213,218,228,243]),([a1,a0,a3,b1,a2,k1],[1,5,8,11,13,18,20,25,33,40,213,214,216,224,243,244])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g49o : KN 6 2 D5_2 D6_1 g49 = true := rfl
noncomputable def g50 : List StP := [([a1,a0,0xf0f0f0c0f0f0c0c0,a4,a2,a5],[1,5,8,11,12,13,14,15,16,18,25,31,213,215,217,233,241]),([a1,a0,0xf0c0f0c0f0c0c0c0,a4,a2,a5],[1,5,8,11,12,13,15,17,25,27,31,85,213,218,241,253,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g50o : KN 6 2 D5_2 D6_1 g50 = true := rfl
noncomputable def D6_2 : BTree StP := (BN (BN (BN (BN (BL g45) (BN (BL g46) (BN (BL g47) (BL g48)))) (BL [])) (BL g49)) (BL g50))
theorem I6_2 : LevelNN na_Traw 6 2 D6_2 := (LN2 (LN2 (LN2 (LN2 (L6_2 g45o) (LN2 (L6_2 g46o) (LN2 (L6_2 g47o) (L6_2 g48o)))) levelEmptyN) (L6_2 g49o)) (L6_2 g50o))
abbrev L7_2 {xs} := levelLeafN (b := 7) (t := 2) (nextB := D6_2) (nextT := D7_1) (xs := xs) na_Tlt na_Tp na_W (Or.inr I6_2) (Or.inr I7_1)
noncomputable def g51 : List StP := [([a0,a8,a3,r2,a4,a2,a5],[1,4,6,10,11,13,15,20,22,27,36,37,213,216,218,245,247]),([b3,a0,a3,b9,a2,a5,b8],[1,2,6,8,11,14,15,18,19,22,40,213,215,216,247,262,0]),([b3,a0,a3,d2,a2,a5,b8],[1,2,6,11,14,15,16,18,19,23,34,37,213,215,221,253,262,0]),([b3,a0,a3,a4,a2,a6,b6],[1,4,6,7,10,11,14,15,17,23,30,36,215,217,219,249,0]),([a1,a0,a3,a4,c5,a2,a5,b8],[6,11,14,15,17,19,22,29,30,53,213,216,218,241,243,247,258,0]),([a1,c9,a0,a3,a4,a2,a6,b6],[4,6,7,9,11,14,15,20,22,49,55,74,213,215,216,217,241,242,0]),([f2,a0,a3,a4,a2,a6,b6],[1,6,7,8,10,11,14,15,17,22,48,215,217,219,243,249,0]),([a1,a0,a3,a4,c3,a2,a6,b6],[4,6,8,9,11,14,15,20,22,55,74,213,216,218,241,242,243,0]),([a1,a0,e2,a3,a2,a6,b6],[4,6,8,9,14,16,18,51,55,59,213,215,216,241,243,0]),([a1,a0,e2,a3,a4,a2,a6,b6],[4,6,9,12,14,16,17,22,55,59,213,216,218,241,242,243,249,0]),([a1,a0,a3,a4,a2,r7,a5],[1,3,6,7,8,9,11,16,20,22,25,28,32,92,213,214,216,217,243,245,0]),([a1,a0,a9,a4,a2,k2,a5],[1,8,11,13,14,16,18,31,33,37,62,213,215,217,241,243,0]),([b3,a0,a3,a4,a2,a5,b6],[1,4,6,7,11,14,15,17,19,22,36,37,213,215,216,217,247,249,253,0]),([b3,a0,a3,a4,a2,b8,a6],[1,6,7,9,11,12,14,15,29,36,138,139,213,215,216,217,262,0]),([b3,m4,a0,a3,a4,a2,a5,b8],[1,7,9,11,14,15,17,19,21,22,25,34,213,215,216,217,246,249,0]),([a1,a0,a3,a4,a2,0xffffeeeeffffaaaa,a5],[2,7,8,12,13,15,16,18,25,31,32,34,213,214,216,217,243,246]),([a1,a0,a3,r2,a4,a2,a6],[1,9,11,13,20,24,25,27,30,33,212,216,218,245,248,0]),([a1,c9,a0,a3,a4,a2,b8,a6],[6,7,9,11,14,16,20,22,29,55,138,213,215,216,217,241,243,0]),([b3,a0,a8,a3,a4,a2,a5,a6],[1,4,6,7,9,15,19,20,22,24,29,42,45,213,215,216,217,247,249,0]),([a1,a0,a3,a4,a2,r7,a6],[1,6,7,8,9,11,20,22,25,30,39,212,215,216,217,243,245,0]),([a1,a0,a9,a4,a2,k2,a6],[1,8,11,13,14,18,30,31,39,104,212,215,217,241,243,0]),([a1,a0,c4,a9,a2,a5,a6],[1,8,9,11,18,19,24,25,30,51,57,213,215,241,243,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g51o : KN 7 2 D6_2 D7_1 g51 = true := rfl
noncomputable def g52 : List StP := [([d5,a0,a8,a3,a4,a2,a5],[1,3,4,6,7,8,13,20,22,29,32,45,46,93,213,216,218,243,247,0]),([a1,a0,p5,a3,a4,a2,a6],[1,4,6,7,8,9,13,19,20,22,24,45,102,104,213,216,218,243,0]),([a1,a0,a3,a4,a2,m7,a6],[1,7,11,13,14,18,25,30,33,39,212,215,216,217,245,248,0]),([d5,a0,a3,a4,a2,b4,a5],[1,2,8,10,11,12,13,15,18,24,25,31,213,214,216,217,243,246,0]),([d0,a1,a0,a3,d2,a2,a5],[2,6,8,9,18,22,24,28,29,53,70,213,214,216,243,246,0]),([a1,a0,0xeeaaeeaacc00cc00,a3,a4,a2,a5],[1,2,7,13,15,20,22,24,25,29,49,53,92,213,215,216,217,243,244,247,0]),([d0,a1,a0,a3,a4,a2,f6],[1,2,4,6,7,9,13,17,22,24,28,53,70,213,214,216,217,243,244,0]),([d0,a1,a0,a9,a4,a2,a5],[1,4,6,7,13,20,24,28,29,31,37,53,70,213,218,241,243,244,0]),([d0,a1,a0,a3,b1,a2,a5],[6,9,13,18,22,24,28,29,40,53,70,213,214,216,243,246,0]),([w35,a1,a0,a3,a4,a2,f6],[2,7,9,13,15,20,22,24,53,55,70,212,215,216,217,244,246,247,249,0]),([d5,a1,a0,a9,a4,a2,a5],[1,6,7,8,9,13,20,24,25,31,40,46,93,213,218,241,243,247,0]),([d5,a1,a0,a3,b1,a2,a5],[2,6,8,9,12,13,18,22,24,25,93,213,214,216,243,246,0]),([a0,a8,a3,a4,a2,m7,a5],[1,4,6,7,11,13,15,20,31,36,37,213,215,216,217,245,247]),([d5,a0,a8,a3,a4,a2,a6],[1,4,6,7,8,9,13,20,22,24,30,36,46,93,212,216,218,243,248,0]),([a1,a0,n7,a3,a4,a2,a6],[1,4,6,7,8,9,12,13,15,17,22,212,215,216,217,243,244,0]),([a1,a0,a3,b9,a2,m7,a5],[1,5,7,8,11,13,14,15,18,25,31,40,213,215,216,245,246]),([a0,n7,a3,a4,a2,b4,a5],[1,4,6,7,8,11,13,15,20,24,31,32,45,113,213,216,218,243,247,0]),([d0,a0,a3,a4,a2,b4,a6],[1,4,6,7,8,11,13,20,24,31,32,39,40,213,216,218,243,0]),([d5,a0,a3,a4,a2,b4,a6],[1,6,7,8,10,11,13,20,25,30,31,32,39,46,216,218,243,248,0]),([d0,a1,a0,a9,a4,a2,a6],[1,4,6,7,9,13,20,24,28,31,40,53,70,213,218,241,243,0]),([d0,a1,a0,a3,b1,a2,a6],[1,4,6,9,13,18,22,24,28,40,53,70,213,215,216,243,244,0]),([d5,a1,a0,a9,a4,a2,a6],[6,7,8,9,12,13,16,17,24,25,31,55,212,215,217,243,249,0]),([d5,a1,a0,a3,b1,a2,a6],[6,8,9,12,13,16,18,22,24,25,55,212,215,216,243,249,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g52o : KN 7 2 D6_2 D7_1 g52 = true := rfl
noncomputable def g53 : List StP := [([a1,a0,a3,a4,a2,0xffffffff88008800],[2,3,7,11,13,16,17,21,23,90,92,93,95,214,217,219,0]),([a1,a0,a8,a3,a4,a2,e5],[7,8,9,13,14,15,20,22,24,25,30,90,213,216,218,242,243,244,0]),([a1,a0,a3,a4,a2,b4,e5],[6,7,8,14,20,24,25,26,31,32,90,213,216,218,242,243,245,0]),([a1,a0,a3,k8,a2,e5],[1,2,8,11,13,14,18,20,23,25,29,30,33,93,215,219,241,243,246,0]),([a1,a0,a3,k8,a4,a2,e5],[1,2,6,9,11,15,20,22,30,93,212,216,218,241,246,0]),([a1,a0,a3,b9,a4,a2,e5],[1,8,9,11,13,15,17,22,24,25,30,35,213,216,218,241,246,0]),([a1,a0,a3,k8,a2,a5],[1,2,5,8,11,12,13,14,16,18,23,25,33,34,93,95,213,215,221,243,0]),([c7,a1,a0,a3,k8,a2,e5],[1,2,3,6,8,9,11,12,16,18,22,25,212,215,216,241,243,0]),([c7,a1,a0,a3,k8,a2,a5],h0),([c7,a1,a0,a3,d2,a2,a5],h0),([c7,a1,a0,a9,a4,a2,a5],[1,3,7,8,9,11,12,13,15,16,17,25,31,93,213,215,217,241,243,0]),([c7,a1,a0,a3,b1,a2,a5],h0),([a1,a0,a3,a4,0xff88ff8888888888,a2,a5],[1,6,9,12,13,15,16,22,34,40,93,99,213,216,218,241,246,0]),([b3,a0,a8,a3,b9,a2,a5],[1,6,13,14,15,18,20,22,34,36,43,45,213,215,216,247,0]),([a0,q7,a3,a4,a2,b4,a5],[1,4,6,10,11,13,16,18,31,32,37,213,214,216,217,247,248,0]),([a1,a0,a8,a3,d2,a2,a5],[3,8,9,12,13,14,15,18,22,24,25,213,215,216,243,247,0]),([a1,a0,a8,a3,a4,a2,f6],[4,6,7,9,12,13,14,15,22,30,102,213,215,216,217,247,248,0]),([a1,a0,a8,a9,a4,a2,a5],[3,4,6,7,8,9,12,13,14,15,17,24,31,213,215,217,243,247,0]),([a1,a0,a8,a3,b1,a2,a5],h9),([a1,a0,p5,a3,a4,a2,b6],[3,4,6,7,8,9,10,13,17,19,22,24,27,50,213,215,216,217,243,247]),([a1,a0,f5,a4,a2,a5],[1,4,8,9,11,13,14,16,18,25,33,47,51,93,213,218,221,242,247,0]),([a1,a0,a3,n9,a2,a5],[1,2,4,8,11,12,13,14,16,18,23,25,33,37,93,95,213,215,221,243,0]),([a1,a0,a8,f5,a4,a2,a5],[3,4,6,7,8,9,12,13,14,15,17,24,31,213,215,216,217,243,247]),([a1,a0,a8,a3,n9,a2,a5],h9),([a1,a0,a8,a3,a4,c5,a2,a5],[4,6,8,12,13,14,15,22,30,102,213,216,218,243,257,259,0]),([a1,a0,a3,a4,p2,a2,a5],[5,6,8,9,11,12,13,15,17,22,27,40,43,47,93,213,216,218,247,256,0]),([a0,m5,a3,a4,a2,b4,a5],[1,4,6,7,8,11,13,15,20,27,30,31,47,88,213,216,218,243,247,0]),([a1,a0,0xeecceecccccccccc,a3,a4,a2,a5],[1,4,6,7,8,9,13,14,15,20,22,32,45,92,213,216,218,243,247,0]),([b3,a0,a3,b9,a2,b4,a5],[1,2,8,10,11,13,15,18,25,31,40,213,215,216,247,262,0]),([b3,a1,a0,a9,a4,a2,a5],[1,9,13,15,16,20,25,27,31,37,42,213,215,217,243,247,249,258,0]),([b3,a1,a0,a3,j4,a2,a5],[2,5,6,7,8,9,13,15,16,20,22,25,27,213,216,227,247,262]),([b3,a1,a0,a3,c5,a2,a5],[1,9,13,14,18,19,20,25,33,40,43,45,53,95,146,148,213,215,221,245,253,263,0]),([a1,a0,a3,d2,a2,b4,a5],h6),([a0,n6,a3,a4,a2,b4,a5],[2,4,6,7,8,11,12,13,15,16,18,31,37,88,213,214,216,217,243,247]),([a1,a0,a3,a4,a2,b4,f6],[2,5,7,10,11,12,13,15,16,18,25,31,32,53,213,215,216,217,241,243,247,0]),([a1,a0,a9,a4,a2,b4,a5],[5,7,8,10,11,12,13,15,18,25,31,62,213,215,217,243,247,0]),([a1,a0,a3,b1,a2,b4,a5],h6),([a1,a0,a3,a4,c5,a2,b4,a5],[6,11,13,15,20,31,45,53,213,216,218,241,243,245,247,258,0]),([a1,a0,n7,a3,a4,a2,b8],[7,8,9,13,14,20,22,24,25,27,29,30,55,213,216,218,243,0]),([d0,a1,a0,a3,d2,a2,b8],[2,6,8,9,18,20,22,24,25,27,28,29,37,50,55,213,229,243]),([a1,a0,a3,d2,j4,a2,a5],[2,5,6,8,9,13,15,16,20,22,27,34,43,213,215,216,241,247,262,0]),([a1,a0,a3,d2,z0,a2,a5],[1,8,9,11,13,15,20,22,27,40,47,95,213,215,216,241,243,247,0]),([a1,a0,a3,a4,z0,a2,a5],[1,8,9,11,12,13,15,17,22,27,40,47,95,213,216,218,241,243,247,0]),([a1,a0,n6,a3,a4,a2,f6],[2,5,7,9,12,13,14,15,16,17,22,25,53,213,215,216,217,241,243,247,0]),([a1,a0,0xeeaaeeaaaaaaaaaa,a3,a4,a2,a5],[5,7,8,9,12,13,14,15,16,17,22,25,213,214,216,217,243,247]),([a1,a0,a3,b1,a2,f6],[1,2,4,11,12,13,14,18,23,25,30,33,53,93,95,215,219,241,247,0]),([a1,c9,a0,a9,a4,a2,a5],[1,4,5,7,11,12,13,14,15,20,25,31,49,147,213,215,217,242,243,0]),([a1,c9,a0,a3,j4,a2,a5],[2,5,6,7,11,13,15,16,20,22,34,53,213,215,216,247,0]),([a1,c9,a0,a3,c5,a2,a5],[1,7,11,13,14,15,20,22,53,75,213,215,232,241,247,0]),([a1,a0,m6,a3,a4,a2,a6],[6,7,8,9,12,13,14,17,22,24,25,39,213,215,216,217,243,248,0]),([a1,d3,a0,a9,a4,a2,a6],[1,4,7,9,10,13,15,17,19,29,31,53,57,213,215,217,241,243,0]),([a1,d3,a0,a3,b1,a2,a6],[1,4,9,10,13,15,18,19,22,29,53,57,213,215,216,241,243,0]),([q4,a1,a0,a9,a4,a2,a5],[1,5,6,7,8,9,13,14,15,51,68,79,93,213,215,217,243,247,0]),([a1,a0,a9,j9,a4,a2,a5],[5,7,8,9,12,13,14,16,17,31,70,79,213,215,217,243,247,0]),([a1,a0,c4,a9,a2,a5],[1,4,5,6,8,9,11,13,14,16,18,19,25,51,85,149,213,215,241,247,0]),([a1,a0,c4,a9,a4,a2,a5],[1,5,9,11,13,51,57,85,93,147,213,218,241,247,0]),([a1,a0,a9,b9,a4,a2,a5],[1,5,9,11,15,25,31,40,41,54,213,218,241,247,0]),([a1,a0,a9,b1,a2,a5],[1,4,5,8,9,11,13,14,18,25,33,40,51,93,149,213,215,241,247,0]),([a1,a0,a9,b1,a4,a2,a5],[1,5,9,11,13,15,20,25,31,40,93,213,218,241,247,0]),([a1,a0,a3,b1,e9,a2,a5],[2,4,5,6,9,13,14,15,16,20,22,43,53,213,215,216,241,246,247,249,0]),([a1,a0,a3,b1,c5,a2,a5],[1,9,11,13,14,15,20,22,53,85,93,95,213,215,216,241,243,247,0]),([a1,a0,a3,a4,e9,a2,a5],[2,4,5,6,8,9,12,13,15,16,17,22,27,43,93,213,216,218,241,246,247,249]),([a1,a0,a3,a4,j4,c5,a2,a5],[6,9,12,13,14,15,17,22,34,40,53,95,213,216,218,241,258,262,0]),([t3,a1,a0,a3,a4,c5,a2,a5],[1,9,12,13,14,15,17,22,25,45,53,75,95,213,216,218,241,243,254,0]),([a1,a0,a3,a4,c5,p2,a2,a5],[4,6,12,13,14,15,17,22,53,213,216,218,241,242,247,254,256,258,0]),([a1,a0,d8,a4,a2,a5],[1,4,5,8,9,11,13,14,16,19,25,33,51,150,213,218,241,259,0]),([a1,a0,d8,a4,c5,a2,a5],[1,9,11,12,13,14,15,25,31,75,85,147,213,218,241,258,0]),([a1,a0,d8,b9,a4,a2,a5],[1,4,5,9,11,15,25,31,40,41,54,213,218,257,258,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g53o : KN 7 2 D6_2 D7_1 g53 = true := rfl
noncomputable def g54 : List StP := [([c7,a1,a8,a3,a4,a2,a6],[7,8,9,13,15,16,20,22,24,25,30,36,213,218,222,242,243]),([c7,a1,a0,a9,a4,a2,a6],[1,7,8,9,11,12,13,15,17,25,31,36,212,215,217,241,243,0]),([c7,a1,a0,a3,b1,a2,a6],[1,8,9,11,12,13,15,18,22,25,36,212,215,216,241,243,0]),([b3,a0,a8,a3,a4,a2,a6],[1,4,6,9,14,20,22,24,30,32,102,212,215,216,217,248,249,0]),([a0,a8,a3,a4,a2,b4,a6],[4,6,7,8,11,13,15,20,30,31,32,48,92,213,216,218,243,244,245,0]),([d0,a1,a0,a3,a4,a2,b6],[3,4,6,7,8,9,13,17,22,24,27,28,50,213,215,216,217,243,247]),([a1,m4,a8,a3,a4,a2,a5],[2,3,7,8,13,15,20,22,24,25,26,27,34,37,213,216,218,243]),([a1,a0,p5,a3,a4,a2,b8],[2,6,7,8,9,12,13,17,19,22,24,25,27,29,50,213,214,216,217,243,247]),([a1,a0,q7,a3,a4,a2,a6],[1,4,6,9,13,20,22,24,27,30,49,212,215,216,217,244,248,0]),([a1,a0,a8,a9,a4,a2,a6],[4,6,7,8,9,13,14,15,20,24,30,31,36,213,218,242,243,244,0]),([a1,a0,a8,a3,b1,a2,a6],[4,6,8,9,13,14,15,18,20,22,24,30,36,213,215,216,243,244,256,0]),([a1,a0,a8,a3,b1,a4,a2,a6],[4,6,9,13,20,22,24,30,36,213,216,218,243,244,248,256,0]),([a1,a0,a8,a3,b9,a4,a2,a6],[4,6,8,9,12,13,14,17,22,24,29,30,35,36,213,216,218,243,256,257,0]),([a1,a0,m5,a3,a4,a2,a6],[1,4,6,7,8,9,12,13,15,17,22,27,212,215,216,217,243,244,0]),([v6,a1,a0,a3,a4,a2,a6],[1,4,6,7,8,9,13,16,20,22,30,35,40,104,213,216,218,243,0]),([b3,a0,a3,a4,a2,b4,a6],[1,10,11,14,18,25,30,31,39,215,216,217,248,249,0]),([a1,a0,0xeecceeccaa00aa00,a3,a4,a2,a5],[1,5,7,12,14,17,19,22,25,27,32,34,45,53,86,213,214,216,217,248,260,0]),([b3,a0,m6,a3,a4,a2,a5],[1,7,13,14,15,20,22,24,25,34,37,42,213,214,216,217,247,248,0]),([f3,a1,a0,a3,a4,a2,a6],[1,7,9,14,16,20,22,25,30,42,104,212,215,216,217,248,249,0]),([b3,a1,a0,a9,a4,a2,a6],[7,9,13,15,25,27,30,39,51,147,212,215,217,243,249,0]),([b3,a1,a0,a3,b1,a2,a6],[7,9,13,14,15,20,25,30,39,43,93,150,212,215,216,243,249,0]),([b3,a1,a0,a3,b9,a2,a6],[1,8,9,14,15,18,20,25,39,43,45,93,150,213,215,216,262,0]),([a1,n5,a3,a4,a2,e8,a5],[2,3,7,8,11,13,15,16,20,25,26,27,31,37,213,216,218,243]),([a0,m6,a3,a4,a2,b4,a5],[7,8,11,12,13,15,18,24,25,26,29,31,88,213,214,216,217,243,247]),([a1,a0,a9,a4,a2,b4,a6],[6,7,8,10,13,14,18,24,25,31,39,213,215,217,243,249,0]),([a1,a0,a3,b1,a2,b4,a6],[6,7,8,10,13,14,18,24,25,31,39,213,215,216,243,249,0]),([a1,d3,a0,a3,d2,a2,a5],h5),([a1,a0,a3,d2,a2,a6],[1,8,9,11,13,14,15,18,20,25,29,30,39,93,174,213,215,216,241,243,262,0]),([a1,a0,a3,d2,a4,a2,a6],[1,9,13,15,20,22,25,27,29,30,39,212,216,218,241,262,0]),([a1,m4,a0,a3,d2,a2,a5],[1,8,9,12,13,15,18,22,25,34,93,213,215,216,241,243,0]),([a1,a0,n6,a3,a4,a2,a6],[6,7,8,9,12,13,14,16,17,22,24,25,213,215,216,217,243,248,0]),([a1,c9,a0,a9,a4,a2,a6],[1,4,7,9,13,14,20,24,25,31,49,74,213,215,217,242,243,0]),([a1,c9,a0,a3,b1,a2,a6],[1,4,6,7,9,13,14,20,22,24,49,74,213,215,216,241,243,0]),([a1,c9,a0,a3,b9,a2,a6],[1,6,8,9,11,13,14,18,20,22,24,74,93,213,215,216,241,0]),([a1,d3,a0,a9,a4,a2,a5],[1,5,6,7,8,9,10,17,19,30,31,34,53,57,213,215,217,241,243,0]),([a1,d3,a0,a3,b1,a2,a5],h5),([d5,a1,a0,a3,a4,a2,b6],[7,8,9,12,13,17,22,24,25,27,55,213,215,216,217,243,249,0]),([a1,a0,f5,a4,a2,a6],[1,4,8,9,11,13,14,18,25,30,33,39,51,93,218,219,242,243,249,0]),([a1,a0,f5,a3,a4,a2,a6],[1,4,7,9,13,30,39,51,60,215,217,219,242,243,0]),([a1,a0,a3,n9,a2,a6],[1,4,8,11,13,14,18,20,23,25,30,33,39,93,215,219,241,243,249,0]),([a1,a0,a3,n9,a4,a2,a6],[1,4,9,13,15,20,22,25,27,30,39,212,216,218,241,249,0]),([q4,a1,a0,a9,a4,a2,a6],[1,6,7,8,9,14,16,48,51,79,212,215,217,243,249,0]),([a1,a0,a9,j9,a4,a2,a6],[4,7,8,9,13,14,16,20,25,30,31,79,213,218,241,243,0]),([a1,a0,c4,a9,a2,a6],[1,4,6,8,9,11,13,14,18,25,39,51,59,149,213,215,241,243,0]),([a1,a0,c4,a9,a4,a2,a6],[1,4,6,9,13,14,24,25,51,59,147,213,218,242,249,0]),([a1,a0,a9,b1,a2,a6],[1,4,8,9,11,13,14,18,25,30,33,39,51,93,149,213,215,241,243,249,0]),([a1,a0,a9,b1,a4,a2,a6],[1,4,9,15,20,25,30,31,39,54,212,218,241,249,0]),([f3,a1,a0,a3,b1,a2,a6],[1,9,14,15,20,22,25,30,39,43,149,151,193,215,219,243,249,0]),([a1,a0,a3,b1,e9,a2,a6],[4,6,8,13,14,15,20,23,24,39,43,215,219,242,249,256,0]),([a1,a0,a3,b1,c5,a2,a6],[1,8,9,11,13,14,15,20,22,25,59,74,213,215,216,241,243,256,0]),([a1,a0,a3,a4,e9,a2,a6],[4,6,8,12,13,15,17,23,24,39,43,93,218,219,242,249,256,0]),([a1,a0,a9,b9,a4,a2,a6],[1,8,9,11,13,15,17,24,25,30,31,35,213,218,241,262,0]),([a1,a0,a3,a4,j4,a2,a6],[6,8,9,12,13,15,17,24,29,39,43,93,204,213,216,218,241,256,262,0]),([a1,a0,a3,b9,b1,a2,a6],[1,8,9,11,13,15,20,22,24,25,30,35,213,215,216,241,262,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g54o : KN 7 2 D6_2 D7_1 g54 = true := rfl
noncomputable def g55 : List StP := [([a1,a0,a3,a4,a2,k1,p9],[6,8,13,16,18,20,26,27,29,33,56,213,216,218,243,244,0]),([a1,a0,k7,a4,a2,b0,a5],[1,7,8,11,13,14,15,18,24,25,31,72,213,215,217,233,241,243])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g55o : KN 7 2 D6_2 D7_1 g55 = true := rfl
noncomputable def g56 : List StP := [([n5,a8,a3,a4,a2,b4,a5],[2,3,7,8,13,15,20,24,25,27,31,47,213,216,218,242,243]),([a1,n5,a8,a3,a4,a2,a5],[2,3,7,8,13,15,20,22,24,25,27,37,213,216,218,242,243]),([a1,a0,a3,a4,a2,e8,a6],[4,6,7,8,11,13,15,18,24,31,32,48,213,215,216,217,243,248,0]),([a1,a0,a3,a4,a2,0xffffeeaaffffeeaa,a5],[2,4,7,8,11,13,15,16,18,25,31,32,213,214,216,217,243,246]),([a1,a0,a3,a4,a2,0xffffffaaffffaaaa,a5],[2,6,8,12,13,15,16,18,31,34,87,93,213,215,216,217,241,246,247,249]),([a1,a0,a3,a4,0xffcceeccffcceecc,a2,a5],[1,7,8,9,11,12,13,15,17,22,25,27,37,40,213,216,218,243,245]),([a1,a0,a3,y9,a2,a5],[1,2,8,11,12,13,14,16,18,23,25,33,34,37,93,95,213,215,217,221,243]),([a1,a0,a3,a4,0xffaaeeaaffaaeeaa,a2,a5],[5,7,8,9,12,13,14,15,16,17,22,25,213,216,218,243,246]),([a1,a0,a3,a4,0xffaaffaaffaaaaaa,a2,a5],[2,5,6,8,9,12,13,15,16,17,22,27,34,43,93,213,216,218,241,246,247,249]),([a1,a0,a3,a4,a2,0xffffeeeecccccccc,a5],[1,7,8,9,11,15,19,20,22,24,25,32,92,213,215,216,217,243,245,0]),([a1,a0,a3,a4,a2,0xffffee00ffffee00,a5],[1,5,7,11,13,14,16,18,21,25,33,213,215,216,217,245,246]),([a1,a0,a3,a4,a2,k1,a6],[1,8,9,11,18,24,25,28,30,33,213,215,216,217,243,244,0]),([a1,a0,a3,d2,a2,z6,a5],[1,5,11,13,14,15,16,18,25,31,37,95,213,215,216,241,246,0]),([a1,a0,a3,a4,a2,z6,a5],[1,5,11,13,14,15,16,18,21,25,31,95,213,215,216,217,241,246]),([a1,a0,a3,a4,a2,0xffffeeeeaaaaaaaa,a5],[2,7,8,9,12,14,15,16,17,19,22,25,32,34,213,214,216,217,243,246]),([b3,a0,a3,a4,a2,e8,a5],[1,6,10,11,13,15,18,31,36,37,213,215,216,217,247,248,0]),([a1,a0,a3,a4,a2,k1,b8],[6,8,9,16,18,20,26,27,28,29,33,56,213,216,218,243,244,0]),([b3,a0,a3,a4,a2,a5,p9],[1,2,6,10,11,13,15,16,18,31,34,37,213,215,216,217,247,253,256,0]),([a1,a0,a3,y9,a2,b4,a5],[2,5,7,8,10,11,12,13,15,16,18,25,31,213,214,216,217,243,246,0]),([a1,a0,a3,a4,a2,0xffffeeccffffeecc,a5],[1,7,8,11,13,14,15,20,24,25,31,37,213,215,216,217,243,245]),([a1,a0,a3,a4,a2,w61],[1,7,8,11,13,15,20,22,24,25,26,92,93,160,213,216,218,246,0]),([a1,a0,a3,a4,a2,b4,w61],[2,6,7,8,10,13,14,18,24,25,31,32,213,214,216,217,243,246,0]),([a1,a0,a3,p7,a2,b0,a5],[1,7,8,11,13,14,15,18,24,25,31,72,213,215,216,217,241,243]),([a1,a0,0xeeeeeeeeeeeeaaaa,a3,a4,a2,a5],[2,7,8,9,12,13,14,15,17,22,24,25,213,214,216,217,243,247])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g56o : KN 7 2 D6_2 D7_1 g56 = true := rfl
noncomputable def g57 : List StP := [([a1,a0,a3,b9,a2,w59,a5],[1,5,7,8,11,13,14,15,18,25,31,40,213,215,216,241,246]),([a1,a0,a9,a4,a2,b0,a6],[1,7,8,11,13,14,15,18,24,25,31,76,212,215,217,241,243,0]),([a1,a0,a3,b1,a2,b0,a6],[1,7,8,11,13,14,15,18,24,25,31,76,212,215,216,241,243,0]),([v7,a1,a0,a3,a4,a2,a6],[1,4,6,7,9,13,16,22,30,35,53,69,70,213,216,218,241,243,0]),([a1,a0,a3,y8,a4,a2,a6],[1,9,11,13,15,22,25,30,35,39,78,213,216,218,241,249,0]),([a1,a0,0xeeeeeeeeeeeecccc,a3,a4,a2,a5],[1,4,6,7,8,9,15,20,22,24,32,45,69,213,216,218,241,243,247,0]),([a1,a0,a3,p7,a2,a5],[1,2,4,5,8,11,12,13,14,18,23,25,33,40,93,95,213,215,217,221,243]),([a1,a0,a3,a4,0xffccffccffcccccc,a2,a5],[1,9,11,12,14,15,17,22,53,78,85,95,213,216,218,241,243,247,0]),([a1,a0,a3,a4,a2,0xffffeeeeffffcccc,a5],[1,7,8,11,13,15,20,25,31,32,68,213,215,216,217,243,245]),([w36,a1,a0,a3,a4,a2,a6],[1,6,7,8,9,13,16,20,22,25,30,46,69,212,216,218,241,243,248,0]),([b3,a1,a0,a3,b9,a2,b0,a5],[1,8,13,14,15,18,20,25,31,40,43,213,215,216,241,247,0]),([a1,a0,a3,d2,a2,b0,a5],h8),([a1,a0,a9,a4,a2,b0,a5],[1,7,8,11,13,14,15,18,24,25,31,72,213,215,217,241,243,0]),([a1,a0,a3,b1,a2,b0,a5],h8),([a1,a0,a3,a4,j4,a2,b0,a5],[6,8,13,15,16,20,27,31,43,71,213,216,218,241,247]),([a1,a0,a3,a4,a2,z5,a6],[4,8,11,13,14,18,24,25,33,39,212,215,216,217,241,249,0]),([a1,a0,a3,p7,a2,a6],[1,4,8,13,15,18,20,22,25,30,39,93,198,213,216,218,241,243,249,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g57o : KN 7 2 D6_2 D7_1 g57 = true := rfl
noncomputable def g58 : List StP := [([a1,a0,k7,a4,a2,a5],[1,4,8,9,11,13,14,16,18,25,33,37,51,62,93,213,218,234,241,247,0]),([a1,a0,a3,b1,a2,m8,a5],[1,5,11,13,14,15,18,25,31,40,95,213,215,216,241,246,0]),([a1,a0,a3,a4,a2,m8,a5],[1,5,11,13,14,15,16,18,21,25,31,95,213,215,216,217,242,246]),([a1,a0,a3,a4,a2,z4,a5],[1,3,6,7,8,11,13,16,20,25,26,31,32,213,215,216,217,243,245]),([a1,a0,k7,a4,a2,a6],[1,4,8,9,11,13,14,18,25,30,33,39,51,93,213,218,234,241,243,249,0]),([a1,a0,a3,p7,a4,a2,a6],[1,4,9,13,15,20,22,25,30,39,78,212,216,218,241,249,0]),([b3,a0,a3,a4,a2,b0,a5,b8],[1,6,11,14,15,18,19,31,34,40,55,213,215,216,217,247,0]),([a1,a0,a3,a4,a2,0xffffffccffffcccc,a5],[1,8,11,12,13,14,15,18,24,25,31,72,93,213,215,216,217,241,243,247,0]),([a1,a0,a3,b1,a2,m8,a6],[1,11,13,15,25,30,31,39,195,212,215,216,241,249,0]),([a1,a0,a3,a4,a2,m8,a6],[1,11,13,15,18,25,30,31,39,195,212,215,216,217,242,249,0]),([a1,a0,a3,a4,a2,z3,a6],[1,8,11,13,18,25,30,32,33,35,39,212,216,218,241,243,0]),([a1,a0,a3,a4,a2,z4,a6],[1,6,7,8,11,13,20,25,30,31,32,39,212,215,216,217,243,245,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g58o : KN 7 2 D6_2 D7_1 g58 = true := rfl
noncomputable def D7_2 : BTree StP := (BN (BN (BN (BN (BL g51) (BN (BL g52) (BN (BL g53) (BL g54)))) (BL g55)) (BL g56)) (BN (BL g57) (BL g58)))
theorem I7_2 : LevelNN na_Traw 7 2 D7_2 := (LN2 (LN2 (LN2 (LN2 (L7_2 g51o) (LN2 (L7_2 g52o) (LN2 (L7_2 g53o) (L7_2 g54o)))) (L7_2 g55o)) (L7_2 g56o)) (LN2 (L7_2 g57o) (L7_2 g58o)))
abbrev L8_2 {xs} := levelLeafN (b := 8) (t := 2) (nextB := D7_2) (nextT := D8_1) (xs := xs) na_Tlt na_Tp na_W (Or.inr I7_2) (Or.inr I8_1)
noncomputable def g59 : List StP := [([c7,a1,a0,a3,a4,a2,a5,b8],[2,6,7,8,9,12,15,16,17,19,22,25,36,90,93,213,215,216,217,243,246,0]),([a1,a0,a8,a3,a4,a2,a5,b8],[6,7,8,9,12,14,15,17,19,22,24,25,29,36,93,114,213,215,216,217,243,247,0]),([b3,a0,a3,a4,a2,a5,b8],[1,2,6,7,9,11,15,16,19,20,27,34,37,55,113,136,137,213,215,216,217,261,262,263,0]),([b3,a1,a0,a3,a4,a2,a5,b8],[2,6,7,9,14,15,16,19,20,27,37,43,55,95,136,213,215,216,217,243,247,248,253,262,0]),([a1,a0,a3,a4,a2,b4,a5,b8],[2,5,6,7,8,14,15,16,18,25,28,31,55,66,88,93,213,214,216,217,243,246,0]),([a1,a0,a3,r2,a4,a2,a5],[1,2,11,13,16,19,23,25,27,32,33,37,86,93,95,124,213,218,221,245,247,0]),([a1,c9,a0,a3,a4,a2,a5,b8],[2,5,6,7,11,14,15,16,19,20,22,29,34,49,92,93,95,137,213,215,216,217,247,0]),([a1,a0,a3,b9,a4,a2,a5,b8],[2,6,8,12,15,22,34,40,41,54,95,113,213,216,218,241,247,262,0]),([a1,a0,a3,d2,a2,a5,b8],[2,6,8,9,11,14,15,16,18,20,29,34,37,93,176,177,213,215,216,243,247,258,0]),([a1,a0,a3,d2,a4,a2,a5,b8],[2,6,9,14,15,20,22,29,34,37,93,129,213,216,218,241,247,258,262,0]),([a1,a0,a3,a4,a2,a6,b6],[4,8,11,14,18,20,23,25,30,33,39,55,92,93,218,219,243,249,0]),([a1,a0,a3,a4,a2,a5,b6],[4,6,8,9,11,14,15,16,18,20,37,88,93,95,120,213,216,218,243,247,258,0]),([a1,a0,a8,a3,a4,a2,a5,b6],[3,4,6,7,8,9,12,14,15,17,19,22,24,213,215,216,217,243,247,0]),([d0,a1,a0,a3,a4,a2,a5,a6],[1,4,6,7,8,9,20,22,24,28,29,39,40,53,70,213,215,216,217,243,257,0]),([a1,d3,a0,a3,a4,a2,a5,b8],[2,5,6,7,8,9,11,17,19,22,30,34,53,55,57,213,214,216,217,243,263,0]),([a1,a0,a3,a4,a2,b8,a6],[6,8,9,11,12,14,15,16,18,29,39,48,55,90,92,93,98,138,173,213,216,218,243,262,0]),([a1,m4,a0,a3,a4,a2,a5,b8],[6,7,8,9,11,14,15,20,22,25,26,29,34,93,213,216,218,241,243,246,247,0]),([d5,a1,a0,a3,a4,a2,a5,a6],[1,6,7,8,9,12,16,17,22,24,25,30,93,168,213,215,216,217,243,262,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g59o : KN 8 2 D7_2 D8_1 g59 = true := rfl
noncomputable def g60 : List StP := [([a1,a0,a3,a4,a2,a5,e5],[1,6,8,9,11,18,20,24,26,34,90,92,93,95,98,213,216,218,241,243,246,0]),([c7,a1,a0,a3,a4,a2,a5,e5],[2,3,6,7,8,9,11,12,15,16,17,19,22,25,90,213,215,216,217,241,0]),([a1,a0,a3,a4,a2,a5,u5],[1,5,9,11,15,16,18,20,25,26,27,34,53,54,90,92,93,95,127,128,213,216,218,241,247,0]),([b3,a1,a0,a3,a4,a2,a5,u5],[2,6,7,9,15,16,19,20,27,37,42,90,95,127,129,213,215,216,217,247,248,253,260,262,0]),([a1,a0,a3,r2,a4,a2,b4,a5],[2,6,11,13,16,27,32,33,37,122,124,213,216,218,247,248]),([d0,a1,a0,a3,a4,a2,a5,b8],[2,6,7,8,9,15,17,22,24,25,28,53,136,213,214,216,217,243,246,0]),([a1,a0,a3,a4,a2,a5,f6],[1,4,5,7,9,11,12,15,25,40,73,90,92,93,149,150,213,215,216,217,247,0]),([a1,c9,a0,a3,a4,a2,a5,f6],[1,4,5,6,7,11,15,16,19,20,21,22,49,92,95,213,215,216,217,241,247,0]),([a1,d3,a3,a4,a2,a5,a6],[1,2,5,11,18,19,20,24,25,34,39,40,53,57,62,93,189,213,218,235,249]),([a1,d3,a0,a3,a4,a2,a5,a6],[1,6,7,8,9,10,15,17,19,22,34,53,57,213,215,216,217,241,243,0]),([c7,a1,a0,a3,a4,a2,a5,a6],[1,7,8,9,11,12,15,17,19,22,25,36,92,93,213,215,216,217,241,243,0]),([a1,a0,a8,a3,a4,a2,a5,a6],[4,6,7,8,9,15,19,20,22,24,29,30,36,45,93,102,116,213,216,218,243,247,257,0]),([b3,a1,a0,a3,a4,a2,a5,a6],[1,7,9,15,16,19,20,25,30,45,93,95,145,146,213,215,216,217,243,248,262,263,0]),([a1,a0,a3,a4,a2,b4,a5,a6],[7,8,10,11,12,15,18,24,25,28,30,31,62,88,93,213,215,216,217,243,262,0]),([d0,a0,a3,a4,a2,a5,b8],[1,6,7,8,11,15,20,24,26,34,93,113,170,213,216,218,257]),([a1,c9,a0,a3,a4,a2,a5,a6],[1,4,6,7,9,11,15,19,20,22,24,49,92,95,146,213,215,216,217,241,243,247,269,0]),([a1,a0,a9,a4,a2,a5,a6],h2),([a1,a0,a3,b9,a4,a2,a5,a6],[1,8,9,11,15,22,24,25,39,40,41,73,95,213,216,218,241,262,0]),([a1,a0,a3,b1,a2,a5,a6],[1,4,8,9,11,15,18,20,24,25,30,40,93,149,195,213,215,216,241,243,262,0]),([a1,a0,a3,b1,a4,a2,a5,a6],[1,9,11,15,19,20,22,24,25,30,146,213,216,218,241,262,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g60o : KN 8 2 D7_2 D8_1 g60 = true := rfl
noncomputable def g61 : List StP := [([a1,a0,p5,a8,a3,a4,a2,a5],[3,4,5,6,7,8,9,10,15,17,19,22,24,34,103,107,213,215,216,217,243,247,0]),([d0,a0,a3,a4,a2,b4,a5],[1,4,6,7,8,11,13,15,20,24,26,32,113,158,213,216,218,243,247,257,0]),([a1,a0,n7,a3,a4,a2,a5],[1,8,9,13,15,18,19,20,25,32,34,45,68,87,90,95,100,103,113,167,213,216,218,243,257,269,0]),([d5,a1,a0,a3,a4,a2,a5],[8,9,13,15,18,20,24,25,26,32,46,55,87,90,93,98,116,190,213,216,218,246,269,0]),([d0,a1,a0,a8,a3,a4,a2,a5],[3,4,5,6,7,8,9,13,15,17,22,24,28,29,103,107,213,215,216,217,243,247,0]),([a1,a0,p5,a3,a4,a2,a5],[1,7,8,15,19,20,24,25,26,32,34,87,113,114,116,119,213,216,218,243,247,257,0]),([a1,a0,a3,a4,a2,m7,a5],[1,5,7,11,13,14,15,16,25,52,92,93,113,122,124,125,213,215,216,217,245,247,0]),([b3,a1,a0,a3,a4,a2,m7,a5],[2,6,13,14,16,20,27,37,42,122,125,213,215,216,217,246,248,0]),([d0,a1,a0,a3,a4,a2,b4,a5],[2,7,10,12,13,15,18,24,25,28,31,32,53,55,112,213,214,216,217,243,246]),([d0,a1,c9,a0,a3,a4,a2,a5],[1,2,4,7,13,20,21,22,24,28,29,49,70,87,90,213,215,216,217,247,257,0]),([d0,a1,a0,a3,a4,a2,a6],[1,4,6,9,13,15,18,20,24,28,32,39,40,53,92,102,171,213,216,218,243,244,249,0]),([d5,a1,a0,a3,a4,a2,a6],[1,6,8,9,13,15,18,20,30,32,39,46,55,92,93,102,190,213,216,218,249,269,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g61o : KN 8 2 D7_2 D8_1 g61 = true := rfl
noncomputable def g62 : List StP := [([0x8800880088008800,a1,a0,a3,a4,a2,a5],[2,3,6,11,16,19,20,90,91,92,93,94,95,213,215,216,217,0]),([0x8888888800000000,a1,a0,a3,a4,a2,a5],[4,6,7,8,11,13,16,20,26,27,28,87,90,92,97,213,216,218,241]),([a1,a0,a3,a4,a2,e5],[1,2,6,8,9,11,12,13,14,18,24,29,90,92,93,98,99,100,213,216,218,0]),([c7,a1,a0,a3,a4,a2,e5],[2,3,6,8,11,12,13,16,17,90,92,98,99,212,216,218,241,0]),([c7,a0,a8,a3,a4,a2,a5],[1,6,7,8,11,12,13,14,15,19,34,36,92,102,103,213,215,216,217,243]),([c7,a1,a8,a3,a4,a2,a5],[2,8,9,13,14,15,16,18,19,24,25,37,38,90,102,103,213,216,218,247]),([c7,a1,a0,a8,a3,a4,a2,a5],[7,8,9,12,13,14,15,22,25,102,213,215,216,217,243,0]),([c7,a1,a0,a3,a4,a2,b4,a5],[2,7,8,11,12,13,15,16,18,25,31,32,38,90,213,215,216,217,243,246,0]),([c7,a1,a0,a3,b9,a4,a2,a5],[1,2,3,11,12,13,15,22,25,40,41,91,95,213,216,218,241,246,0]),([b3,a0,a8,a3,a4,a2,a5],[1,4,6,7,9,13,15,19,20,24,27,34,37,92,107,109,213,215,216,217,247,248,0]),([b3,a1,a0,a8,a3,a4,a2,a5],[3,7,9,13,15,20,22,24,25,27,103,107,213,215,216,217,247,248,0]),([a0,a8,a3,a4,a2,b4,a5],[3,4,6,7,8,11,14,15,20,24,28,32,34,47,92,108,112,113,213,216,218,243,247,248,0]),([a1,a0,a8,a3,a4,a2,b4,a5],[7,8,12,13,14,15,18,24,25,31,32,38,108,213,215,216,217,243,247,0]),([a1,c9,a0,a8,a3,a4,a2,a5],[4,6,7,9,13,14,15,20,22,24,49,92,107,213,215,216,217,247,248,0]),([a1,a0,q7,a3,a4,a2,a5],[1,2,13,16,19,20,23,25,27,32,33,34,86,93,95,107,213,215,217,221,247,248,257,0]),([a1,a0,q7,a8,a3,a4,a2,a5],[3,6,7,9,13,15,20,22,24,27,34,49,107,213,215,216,217,247,248,0]),([a1,a0,a8,a3,b9,a4,a2,a5],[3,4,5,6,9,12,13,14,15,22,34,41,45,47,95,107,213,216,218,241,247,0]),([a1,a0,m5,a3,a4,a2,a5],[1,8,9,13,15,18,19,20,25,27,34,45,47,87,90,93,95,103,113,123,213,216,218,243,248,257,0]),([b3,a1,a0,m5,a3,a4,a2,a5],[6,7,9,13,15,20,27,45,90,107,123,213,215,216,217,248,261,0]),([v6,a1,a0,a3,a4,a2,a5],[2,4,6,8,14,15,23,32,45,52,86,90,95,113,213,215,217,221,248,0]),([b3,a0,a3,a4,a2,b4,a5],[1,2,6,7,11,13,15,16,27,28,32,37,113,122,124,131,213,215,216,217,248,262,0]),([b3,a1,a0,a3,a4,a2,b4,a5],[2,7,10,12,13,15,16,25,27,31,32,37,112,124,213,214,216,217,247,248,0]),([b3,a1,a0,a3,b9,a2,a5],[1,5,8,9,13,14,18,19,20,25,33,40,43,54,93,95,128,150,213,215,221,247,258,262,263,0]),([a1,c9,a0,a3,a4,a2,b4,a5],[2,5,7,11,12,13,16,18,20,21,25,31,32,49,92,213,215,216,217,247,0]),([a1,a0,a3,b9,a4,a2,b4,a5],[2,5,8,11,12,13,15,25,31,40,52,54,95,113,213,216,218,241,247,262,0]),([d0,a1,a0,a3,a4,a2,b8],[6,8,9,13,15,18,20,24,26,29,32,55,60,69,90,170,213,216,218,243,247,258,0]),([a1,a0,a3,d2,a2,a5],[1,6,8,9,11,13,15,16,18,20,27,34,37,93,95,176,177,213,215,216,0]),([a1,a0,a3,d2,a4,a2,a5],[1,2,11,13,16,19,20,23,25,33,34,37,60,86,95,137,213,218,221,241,247,0]),([a1,a0,n6,a3,a4,a2,a5],[4,6,8,9,13,16,18,19,20,27,34,37,87,92,93,95,103,113,179,213,216,218,243,247,248,0]),([a1,c9,a0,n6,a3,a4,a2,a5],[2,4,5,6,7,12,13,14,15,16,20,21,22,49,87,92,213,215,216,217,247,0]),([a1,0xcc00cc0000000000,a0,a3,a4,a2,a5],[1,5,7,8,12,14,15,16,23,25,26,32,34,41,86,92,95,213,214,217,221,247,0]),([a1,a0,a3,a4,a2,f6],[1,4,5,6,7,9,11,12,13,14,16,92,93,150,213,215,216,217,0]),([a1,c9,a0,a3,a4,a2,f6],[1,4,5,13,14,16,20,21,22,25,49,92,95,102,148,215,217,219,247,0]),([a1,c9,a0,a3,b9,a2,a5],[1,2,4,5,8,11,13,16,18,19,20,23,25,33,63,73,75,93,95,149,213,215,221,241,247,0]),([a1,d3,a0,m6,a3,a4,a2,a5],[5,6,7,12,13,17,19,22,25,27,30,53,57,92,213,214,216,217,243,248]),([a1,d3,a0,a3,a4,a2,a6],[1,4,7,12,13,14,19,29,30,53,57,92,102,189,213,215,216,217,243,0]),([a1,a0,a9,a4,a2,a5],[1,4,5,8,9,11,13,14,16,18,25,33,51,93,104,147,192,213,218,0]),([a1,a0,a3,b1,a2,a5],[4,5,6,8,9,11,13,14,15,18,20,40,93,95,149,195,213,215,216,0]),([a1,a0,a3,b1,a4,a2,a5],[1,2,4,5,11,13,16,19,20,23,25,33,63,86,95,146,213,218,221,241,247,0]),([a1,a0,a3,a4,j4,a2,a5],[5,6,9,11,12,13,14,15,16,19,34,43,92,113,128,137,207,213,216,218,247,262,272,0]),([a1,a0,a3,b9,a4,j4,a2,a5],[2,6,8,9,12,13,14,15,22,34,40,41,54,95,213,216,218,241,247,262,0]),([a1,a0,a3,a4,c5,a2,a5],[1,4,6,9,11,12,13,14,15,19,40,45,75,90,113,149,150,213,216,218,241,0]),([a1,a0,a3,b9,a4,c5,a2,a5],[1,4,9,11,12,14,15,22,25,41,95,146,213,216,218,246,247,257,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g62o : KN 8 2 D7_2 D8_1 g62 = true := rfl
noncomputable def g63 : List StP := [([c7,a1,a0,a3,a4,a2,a6],[1,6,7,8,11,12,13,14,36,92,102,105,213,215,216,217,243,0]),([a1,d3,a0,a8,a3,a4,a2,a5],[3,4,6,7,8,9,10,13,15,17,19,22,27,30,34,103,107,213,215,216,217,243,248]),([a1,a0,a8,a3,a4,a2,a6],[4,6,8,9,12,13,14,15,18,30,36,48,92,93,102,115,213,216,218,243,248,0]),([b3,a1,d3,a0,a3,a4,a2,a5],[2,7,13,15,19,20,22,25,27,30,37,42,87,90,109,144,213,214,216,217,248,263,0]),([b3,a1,a0,a3,a4,a2,a6],[1,6,7,9,13,20,27,30,39,92,93,102,145,146,213,215,216,217,248,249,0]),([a1,d3,a0,a3,a4,a2,b4,a5],[5,7,12,13,18,25,27,28,30,31,32,53,57,92,213,214,216,217,243,248,0]),([a1,a0,a3,a4,a2,b4,a6],[6,7,8,11,14,20,30,32,39,92,93,102,161,162,213,216,218,248,249,0]),([d0,a1,a0,n7,a3,a4,a2,a5],[4,6,7,9,13,15,17,24,28,29,53,90,167,168,213,215,216,217,257,0]),([a1,m4,a0,a3,a4,a2,a5],[1,6,7,8,9,13,20,26,27,34,39,87,92,93,98,114,175,213,216,218,241,243,248,0]),([a1,c9,a0,a3,a4,a2,a6],[1,4,7,12,13,14,20,24,25,39,49,92,150,213,215,216,217,269,0]),([a1,a0,m6,a3,a4,a2,a5],[6,8,9,13,18,19,20,24,26,27,34,87,92,93,95,103,113,187,213,216,218,243,247,248,0]),([a1,a0,a9,a4,a2,a6],[1,4,8,9,11,13,14,16,18,24,25,33,51,93,104,147,192,213,218,0]),([a1,a0,a3,b1,a2,a6],[1,4,6,8,9,11,13,14,15,16,18,20,30,93,149,195,213,215,216,0]),([a1,a0,a3,b1,a4,a2,a6],[1,4,9,11,13,14,15,20,24,25,39,146,149,195,213,216,218,241,249,0]),([a1,a0,a3,b9,a4,a2,a6],[1,4,8,9,11,12,13,14,15,24,25,39,41,92,150,213,216,218,241,262,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g63o : KN 8 2 D7_2 D8_1 g63 = true := rfl
noncomputable def g64 : List StP := [([a1,n5,a0,a3,a4,a2,b4,a5],[2,7,8,10,11,12,13,15,18,25,31,32,39,88,213,215,216,217,243,248,0]),([a1,n5,a0,a3,a4,a2,a5],[1,3,6,7,8,11,13,20,26,27,28,62,87,88,92,93,159,213,216,218,241,243,248,0]),([a1,a0,a3,a4,a2,0xffffcccc00000000,a5],[1,5,8,11,14,15,16,18,19,20,25,26,32,87,92,185,213,216,218,246,0]),([a1,a0,a3,a4,a2,b0,a5,u6],[1,8,11,13,15,18,24,25,31,72,92,213,215,216,217,241,243,0]),([a1,a0,a3,a4,a2,k1,b4,a5],[2,5,6,7,8,11,12,16,18,28,33,113,213,214,216,217,243,246,0]),([a1,a0,a3,a4,a2,e8,a5],[4,6,7,8,11,14,15,16,19,20,32,37,87,93,95,108,113,118,213,216,218,243,247,248,0]),([a1,a0,a8,a3,a4,a2,e8,a5],[3,4,6,7,8,12,13,14,15,18,24,31,32,108,213,215,216,217,243,247]),([a1,a0,a3,a4,a2,b4,e8,a5],[5,7,8,10,11,13,15,16,18,25,31,32,213,215,216,217,243,247,0]),([a1,a0,a3,a4,a2,a5,p9],[5,6,8,11,13,15,18,20,26,34,92,93,95,164,165,213,216,218,246,247,258,0]),([a1,a0,a3,a4,a2,b4,a5,p9],[2,5,6,7,8,10,11,12,13,15,16,18,25,31,213,214,216,217,243,246,0]),([a1,0xcccccccccccc0000,a0,a3,a4,a2,a5],[1,5,7,8,13,25,26,27,28,34,39,41,57,87,88,92,93,211,213,216,218,241,243,248,0]),([a1,a0,a3,a4,a2,k1,a5],[1,4,5,8,11,15,16,18,20,25,26,28,32,87,88,113,163,213,216,218,243,245,246,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g64o : KN 8 2 D7_2 D8_1 g64 = true := rfl
noncomputable def g65 : List StP := [([a1,a0,a3,a4,a2,w59,a5],[4,5,7,11,13,14,15,16,20,25,41,92,93,180,181,213,215,216,217,247,0]),([a1,d3,a3,a4,a2,b0,a5],[1,5,7,8,11,13,15,18,19,20,24,25,26,27,34,40,53,88,93,183,213,216,218,241,243,248]),([a1,a0,a3,a4,a2,b0,a6],[1,6,8,11,13,14,18,20,59,92,102,162,184,213,216,218,241,243,248,0]),([a1,a0,a3,a4,a2,z5,a5],[1,4,5,8,11,14,15,16,18,25,26,52,78,87,113,208,213,216,218,241,247,0]),([a1,a0,a3,a4,a2,a6,u6],[1,4,8,13,15,18,20,25,30,31,39,93,197,213,216,218,241,243,249,0]),([d0,a1,a0,a3,a4,a2,b0,a5],[1,4,7,13,15,20,24,28,29,31,53,70,113,213,215,216,217,243,257,0]),([n2,a1,a0,a3,a4,a2,a5],[7,8,19,20,24,25,26,27,69,71,87,90,92,93,182,213,216,218,241,0]),([a1,a0,a3,a4,a2,b0,e8,a5],[6,7,8,11,13,15,18,24,31,32,72,92,213,215,216,217,243,248]),([a1,a0,a8,a3,a4,a2,b0,a5],[4,6,8,12,13,15,18,24,27,31,92,108,213,215,216,217,243,248]),([b3,a1,a0,a3,a4,a2,b0,a5],[1,7,13,15,16,18,19,20,25,27,31,32,42,45,90,122,143,213,215,216,217,241,248,262,0]),([a1,a0,a3,0xff00cc00ff00cc00,a4,a2,a5],[1,2,5,11,12,14,16,19,23,25,32,33,78,86,92,93,95,180,213,218,221,247,0]),([a1,a0,a3,b9,a4,a2,b0,a5],[1,8,11,12,13,14,15,24,25,31,40,41,54,72,95,213,216,218,241,243,247,0]),([v7,a1,a0,a3,a4,a2,a5],[4,7,15,24,26,28,32,41,53,69,70,87,90,113,210,213,216,218,257,0]),([a1,a0,a3,y8,a4,a2,a5],[1,2,4,5,8,11,12,23,25,33,40,41,63,78,86,95,113,213,218,221,241,247,0]),([a1,a0,a3,a4,a2,a5,u6],[1,4,8,13,15,18,20,24,25,40,90,93,95,162,186,213,216,218,241,243,262,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g65o : KN 8 2 D7_2 D8_1 g65 = true := rfl
noncomputable def g66 : List StP := [([a1,a0,a3,a4,a2,a6,k9],[1,4,8,13,18,25,33,35,39,59,62,92,93,197,213,216,218,241,243,262,0]),([a1,a0,a3,a4,a2,z3,a5],[1,4,5,8,15,16,18,25,26,32,52,69,87,88,113,169,213,216,218,243,245,246,0]),([a1,a0,a3,a4,a2,b0,a5,a6],[1,8,11,15,18,19,24,25,31,92,162,213,215,216,217,241,243,0]),([a1,a0,a3,a4,a2,p8,a5],[1,8,11,13,18,20,24,25,26,27,28,87,88,90,92,93,96,213,216,218,242,243]),([a1,a0,a3,a4,a2,b0,a5,b8],[6,7,8,15,20,24,27,29,31,34,40,69,71,92,93,165,213,216,218,241,243,246,258,0]),([c7,a1,a0,a3,a4,a2,a5,k9],[1,2,3,8,11,13,16,18,19,25,28,33,35,90,93,213,215,216,217,241,243]),([a1,a0,a8,a3,a4,a2,a5,k9],[3,4,5,6,8,18,24,28,33,34,35,93,113,213,215,216,217,243,247]),([b3,a1,a0,a3,a4,a2,a5,k9],[2,7,13,16,19,25,33,35,37,42,52,55,90,93,95,154,213,215,216,217,243,247,248,253,262,0]),([a1,c9,a0,a3,a4,a2,a5,k9],[4,5,6,7,11,16,21,28,33,41,49,69,92,93,95,213,215,216,217,242,247]),([a1,a0,a3,a4,a2,0xffffccccffff0000,a5],[1,5,8,11,13,15,16,18,25,26,27,28,41,87,88,92,188,213,216,218,246,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g66o : KN 8 2 D7_2 D8_1 g66 = true := rfl
noncomputable def D8_2 : BTree StP := (BN (BN (BN (BN (BN (BL g59) (BL g60)) (BN (BL g61) (BN (BL g62) (BL g63)))) (BL [])) (BL g64)) (BN (BL g65) (BL g66)))
theorem I8_2 : LevelNN na_Traw 8 2 D8_2 := (LN2 (LN2 (LN2 (LN2 (LN2 (L8_2 g59o) (L8_2 g60o)) (LN2 (L8_2 g61o) (LN2 (L8_2 g62o) (L8_2 g63o)))) levelEmptyN) (L8_2 g64o)) (LN2 (L8_2 g65o) (L8_2 g66o)))
abbrev L9_2 {xs} := levelLeafN (b := 9) (t := 2) (nextB := D8_2) (nextT := D9_1) (xs := xs) na_Tlt na_Tp na_W (Or.inr I8_2) (Or.inr I9_1)
noncomputable def g67 : List StP := [([a1,a0,a3,a4,a2,a5,b8],[2,5,6,8,9,11,12,15,16,18,29,34,69,93,137,165,172,213,216,218,0]),([d0,a1,a0,a3,a4,a2,a5],[1,2,4,6,9,13,15,18,24,28,29,32,53,87,88,111,113,166,213,216,218,0]),([c7,a1,a0,a3,a4,a2,a5],[1,2,3,6,8,9,11,12,13,14,16,18,19,88,89,90,91,92,213,216,218,0]),([a1,a0,a8,a3,a4,a2,a5],[3,4,5,6,8,9,12,13,14,15,18,19,24,34,106,107,108,213,216,218,0]),([b3,a1,a0,a3,a4,a2,a5],[1,6,7,9,13,15,16,19,20,27,37,87,90,121,122,213,215,216,217,0]),([a1,a0,a3,a4,a2,b4,a5],[2,5,6,7,8,11,14,15,16,18,28,32,88,124,157,213,216,218,0]),([a1,c9,a0,a3,a4,a2,a5],[4,5,6,7,9,11,13,14,16,19,20,87,88,92,178,213,215,216,217,0]),([a1,a0,a3,b9,a4,a2,a5],[1,4,5,6,9,11,12,13,14,15,40,41,87,88,113,206,213,216,218,0]),([a1,a0,a3,a4,a2,b0,a5],[1,4,6,7,8,11,12,13,14,15,16,18,19,24,88,92,143,180,213,216,218,0]),([a1,a0,a3,a4,a2,a5,k9],[1,4,5,6,8,11,13,15,16,18,28,69,88,93,113,154,209,213,216,218,0]),([a1,a0,a3,a4,a2,a5,a6],[1,4,6,8,9,11,12,15,16,18,19,24,30,93,104,146,162,213,216,218,0]),([a1,d3,a0,a3,a4,a2,a5],[1,5,6,11,12,13,14,18,19,26,30,34,53,87,88,92,102,113,144,213,216,218,0]),([a1,a0,a3,a4,a2,a6],[1,4,6,8,9,11,12,13,14,15,16,18,24,104,146,162,213,216,218,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g67o : KN 9 2 D8_2 D9_1 g67 = true := rfl
noncomputable def D9_2 : BTree StP := (BL g67)
theorem I9_2 : LevelNN na_Traw 9 2 D9_2 := (L9_2 g67o)
abbrev L10_2 {xs} := levelLeafN (b := 10) (t := 2) (nextB := D9_2) (nextT := D10_1) (xs := xs) na_Tlt na_Tp na_W (Or.inr I9_2) (Or.inr I10_1)
noncomputable def g68 : List StP := [([a1,a0,a3,a4,a2,a5],[1,4,5,6,8,9,11,12,13,14,15,16,18,19,86,87,88,213,216,218,0])]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem g68o : KN 10 2 D9_2 D10_1 g68 = true := rfl
noncomputable def D10_2 : BTree StP := (BL g68)
theorem I10_2 : LevelNN na_Traw 10 2 D10_2 := (L10_2 g68o)
theorem na_imp : ImpossibleN (W na_Traw) 10 2 (rootsW [0,1,2,3,4,5]).toFinset := lowSearchN I10_2 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (15910180373451989730 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xdccc50c0ffff62e2
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨1, by decide⟩
    let r1 : Row := ⟨3, by decide⟩
    let r2 : Row := ⟨7, by decide⟩
    let r3 : Row := ⟨15, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  by_cases hgt : 3 ≤ C.gates.countP isNot
  · omega
  · by_cases hbg : 11 ≤ C.gates.countP (fun g => !isNot g)
    · omega
    · exfalso
      have hprop : proper raw := by unfold proper raw zero one; decide +kernel
      have hrep := get_rep_raw (execute C.gates inputWords) C.output
      rw [goal] at hrep
      have hmem : raw ∈ execute C.gates inputWords := hrep.resolve_right (fun hc => hc hprop)
      obtain ⟨bN, tN, SN, hbN, htN, liveN, subN⟩ := extractN C.gates inputWords legal hprop hmem
      have eqN : SN = inputWords.toFinset := by
        ext a
        constructor
        · exact fun ha => List.mem_toFinset.mpr (subN a ha)
        · intro ha
          obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
          have diff' : bit r raw ≠ bit s raw := by
            intro heq
            apply diff
            rw [← normalized]
            unfold nrm
            cases bit 0 raw <;> simp [bit_neg, heq]
          obtain ⟨v, hv, hd⟩ := liveN_row_diff liveN diff'
          by_cases veq : v = a
          · exact veq ▸ hv
          · exact False.elim (hd (only v (subN v hv) veq))
      exact na_imp bN tN (by omega) (by omega) (eqN ▸ liveN)

def witness : Circuit := ⟨[⟨.and, [0,3]⟩,⟨.or, [1,5]⟩,⟨.not, [7]⟩,⟨.not, [6]⟩,⟨.and, [1,4]⟩,⟨.or, [8,10]⟩,⟨.or, [1,3]⟩,⟨.and, [9,2]⟩,⟨.and, [13,12]⟩,⟨.or, [14,11]⟩,⟨.or, [0,4]⟩,⟨.or, [16,7]⟩,⟨.and, [15,17]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129293__k13

theorem PEqualNP.Outside.V_meta_129293__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15910180373451989730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15910180373451989730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129293__k13.LB.upper, PEqualNP.Outside.V_meta_129293__k13.LB.lower⟩
