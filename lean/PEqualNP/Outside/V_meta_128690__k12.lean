import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128690__k12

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
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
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

def w0 : Nat := 0x00000000aaaaaaaa
def w1 : Nat := 0x00000000f0f0f0f0
def w2 : Nat := 0x00000000ff00ff00
def w3 : Nat := 0x0000aaaa0000aaaa
def w4 : Nat := 0x0000cccc0000cccc
def w5 : Nat := 0x0000f0f00000f0f0
def w6 : Nat := 0x0000ff000000ff00
def w7 : Nat := 0x0000ffff00000000
def w8 : Nat := 0x00ffffff00000000
def w9 : Nat := 0x0c0c0c0c0c0c0c0c
def w10 : Nat := 0x0f000f000f000f00
def w11 : Nat := 0x0f0f00000f0f0000
def w12 : Nat := 0x0f0f0a0a0f0f0a0a
def w13 : Nat := 0x0f0f0b000f0f0b00
def w14 : Nat := 0x0f0f0f0f00000000
def w15 : Nat := 0x33003300ff00ff00
def w16 : Nat := 0x3333303033333030
def w17 : Nat := 0x4444444444444444
def w18 : Nat := 0x5050505050505050
def w19 : Nat := 0x50505050f0f0f0f0
def w20 : Nat := 0x5500550055005500
def w21 : Nat := 0x5555000055550000
def w22 : Nat := 0x5555505055555050
def w23 : Nat := 0x5555555500000000
def w24 : Nat := 0x5f005f005f005f00
def w25 : Nat := 0x5f5f00005f5f0000
def w26 : Nat := 0xa0a0a0a0a0a0a0a0
def w27 : Nat := 0xaa00aa00aa00aa00
def w28 : Nat := 0xaaaa0000aaaa0000
def w29 : Nat := 0xaaaaaaaaaaaaaaaa
def w30 : Nat := 0xaaaaeeeeaaaaeeee
def w31 : Nat := 0xaaaaffff00000000
def w32 : Nat := 0xaaaaffffaaaaaaaa
def w33 : Nat := 0xaeaeaeaeaeaeaeae
def w34 : Nat := 0xafaaafaaafaaafaa
def w35 : Nat := 0xafafaaaaafafaaaa
def w36 : Nat := 0xafafafafaaaaaaaa
def w37 : Nat := 0xb0b0b0b0b0b0b0b0
def w38 : Nat := 0xbb00bb00bb00bb00
def w39 : Nat := 0xbbbbbbbb00000000
def w40 : Nat := 0xc0c0c0c0c0c0c0c0
def w41 : Nat := 0xcc00cc00cc00cc00
def w42 : Nat := 0xcccc0000cccc0000
def w43 : Nat := 0xccccc0c0ccccc0c0
def w44 : Nat := 0xcccccccc00000000
def w45 : Nat := 0xcccccccccccccccc
def w46 : Nat := 0xeeeeeeeeeeeeeeee
def w47 : Nat := 0xf000f000f000f000
def w48 : Nat := 0xf000ff00f000ff00
def w49 : Nat := 0xf0f00000f0f00000
def w50 : Nat := 0xf0f00000f0f0f0f0
def w51 : Nat := 0xf0f0a0a0f0f0a0a0
def w52 : Nat := 0xf0f0f0f000000000
def w53 : Nat := 0xf0f0f0f0f0f0f0f0
def w54 : Nat := 0xf0f0ffff00000000
def w55 : Nat := 0xf0f0fffff0f0f0f0
def w56 : Nat := 0xf300f300f300f300
def w57 : Nat := 0xf500f500f500f500
def w58 : Nat := 0xfaaafaaafaaafaaa
def w59 : Nat := 0xfafafafafafafafa
def w60 : Nat := 0xfbf0fbf0fbf0fbf0
def w61 : Nat := 0xfcfcfcfcfcfcfcfc
def w62 : Nat := 0xff000000ff000000
def w63 : Nat := 0xff00ff0000000000
def w64 : Nat := 0xff00ff000f000f00
def w65 : Nat := 0xff00ff00ff00ff00
def w66 : Nat := 0xff44ff44ff44ff44
def w67 : Nat := 0xffaaaaaaffaaaaaa
def w68 : Nat := 0xffaaffaaaaaaaaaa
def w69 : Nat := 0xfff0fff0fff0fff0
def w70 : Nat := 0xffff000000000000
def w71 : Nat := 0xffff0000ffff0000
def w72 : Nat := 0xffff0000fffff0f0
def w73 : Nat := 0xffff4444ffff4444
def w74 : Nat := 0xffffa0a0ffffa0a0
def w75 : Nat := 0xffffaaaaffff0000
def w76 : Nat := 0xffffaaaaffffaaaa
def w77 : Nat := 0xffffb0b0ffffb0b0
def w78 : Nat := 0xffffbb00ffffbb00
def w79 : Nat := 0xffffbbbbffff0000
def w80 : Nat := 0xffffccccffff0000
def w81 : Nat := 0xffffccccffffcccc
def w82 : Nat := 0xfffff0f0fffff0f0
def w83 : Nat := 0xffffff00ffff0000
def w84 : Nat := 0xffffffff00000000
def w85 : Nat := 0xffffffffaaaaaaaa
def w86 : Nat := 0xffffffffffff0000
def s0_T : Nat := 0xacacacacacacacac
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,5,s0_C.map (mkCut true s0_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w29,w45,w53],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x88f088f088f088f0
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0xeefaeefaeefaeefa
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s2_B s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
def s3_T : Nat := 0x2e2e2e2e2e2e2e2e
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  intro q h; cases h
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0 : List StP := [([w29,w45,w53],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G2x0_ok : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
noncomputable def s3_D2 : BTree StP := (BL s3_G2x0)
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_G2x0_ok)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 0 rfl
def s4_T : Nat := 0xaefcaefcaefcaefc
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x0000000000005555,3,[1,2,3]),(0x0000000000003333,3,[0,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s4_B s3_B s3_L rfl,mkSlice (w := 0) s4_B s0_B s0_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s4_t : Tabs := (2,14,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (2,0)) (RL (3,1))) (RN (RL (9,8)) (RL (11,12)))) (RN (RN (RL (4,12)) (RL (6,14))) (RL (10,14)))) (RN (RN (RN (RL (4,0)) (RL (5,1))) (RN (RL (10,8)) (RL (15,14)))) (RN (RN (RL (9,1)) (RL (10,12))) (RL (2,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0 : List StP := [([w20,w45,w53,w65],[1,2,7,6,3]),([w29,w53,w61,w65],[5,3,4,13,12,8,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G3x0_ok : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
noncomputable def s4_D3 : BTree StP := (BL s4_G3x0)
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_G3x0_ok)
noncomputable def s4_G4x0 : List StP := [([w29,w45,w53,w65],[1,5,2,3,14,4,7,11,9,10,6,15,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G4x0_ok : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
noncomputable def s4_D4 : BTree StP := (BL s4_G4x0)
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_G4x0_ok)
theorem s4_L : LowN true s4_R s4_T 5 := lowSearchT s4_B s4_I4 0 rfl
def s5_T : Nat := 0x8afa8afa8afa8afa
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s5_B s3_B s3_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0xa8eca8eca8eca8ec
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  intro q h; cases h
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,8,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (2,0)) (RL (5,4))) (RN (RL (2,10)) (RL (11,1)))) (RN (RN (RL (2,4)) (RL (5,9))) (RN (RL (5,1)) (RL (11,10))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0 : List StP := [([w29,w45,w53,w65],[1,8,5,4,3,2,7,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G3x0_ok : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
noncomputable def s6_D3 : BTree StP := (BL s6_G3x0)
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_G3x0_ok)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 0 rfl
def s7_T : Nat := 0xa8ecffcca8ecffcc
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,17,21),(3,0,8),(4,5,21)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x0000000033333333,4,[0,2,3,4]),(0x00000000aaaaaaaa,4,[1,2,3,4]),(0x0000000005050505,3,[1,3,4]),(0x00000000f0f0f0f0,5,[0,1,3,4]),(0x0000000022222222,3,[2,3,4]),(0x000000000f0f0f0f,4,[1,0,3,4]),(0x00000000ffff0000,4,[0,1,2,3]),(0x0000000030303030,3,[0,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s7_B s1_B s1_L rfl,mkSlice (w := 1) s7_B s2_B s2_L rfl,mkSlice (w := 0) s7_B s3_B s3_L rfl,mkSlice (w := 4) s7_B s4_B s4_L rfl,mkSlice (w := 1) s7_B s0_B s0_L rfl,mkSlice (w := 0) s7_B s5_B s5_L rfl,mkSlice (w := 16) s7_B s6_B s6_L rfl,mkSlice (w := 4) s7_B s0_B s0_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (7,[]))) (RL (4,[]))) (RN (RL (2,[])) (RL (3,[(0,0,3)])))) (RN (RN (RN (RL (1,[])) (RL (3,[(1,1,2)]))) (RL (5,[]))) (RN (RL (3,[])) (RL (6,[])))))
def s7_t : Tabs := (10,49,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RN (RN (RL (27,26)) (RL (7,5))) (RN (RL (18,16)) (RL (29,28)))) (RN (RN (RL (29,25)) (RL (13,5))) (RL (9,1)))) (RN (RN (RN (RL (8,0)) (RL (10,0))) (RL (8,28))) (RN (RN (RL (8,25)) (RL (19,20))) (RL (21,0))))) (RN (RN (RN (RN (RL (18,26)) (RL (8,20))) (RL (8,4))) (RN (RN (RL (2,4)) (RL (18,24))) (RL (12,0)))) (RN (RN (RN (RL (8,24)) (RL (12,24))) (RL (6,4))) (RN (RN (RL (21,16)) (RL (22,20))) (RL (3,1)))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (8,17))) (RL (3,0))) (RN (RN (RL (10,26)) (RL (18,20))) (RL (10,30)))) (RN (RN (RN (RL (27,25)) (RL (10,16))) (RL (21,4))) (RN (RN (RL (9,0)) (RL (21,1))) (RL (2,20))))) (RN (RN (RN (RN (RL (21,17)) (RL (9,25))) (RL (8,26))) (RN (RN (RL (21,5)) (RL (19,17))) (RL (12,4)))) (RN (RN (RN (RL (21,20)) (RL (12,28))) (RL (8,16))) (RN (RN (RL (2,26)) (RL (22,30))) (RL (6,0))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0 : List StP := [([w25,w29,w45,w65,w71],[1,17,3,5,2,15,4,7,18,14,29,52]),([w28,w45,w53,w62,w65],[2,1,22,6,7,5,11,32,39,21,19,27,16]),([w29,w45,w53,0xff33ff00ff33ff00,w71],[2,1,4,5,24,18,15,14,34,11,17,38,27,35,16]),([w29,0xcc00ff00cc00ff00,w45,w53,w71],[5,2,1,4,10,3,14,18,15,22,19,11,20,26]),([w29,w45,0xfcfcccccfcfccccc,w65,w71],[1,5,7,3,10,42,45,15,14,13,2,52]),([w29,w45,w49,w62,w65],[2,1,46,6,9,29,7,13,5,14,30,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G4x0_ok : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_G4x0_ok)
noncomputable def s7_G5x0 : List StP := [([w26,w29,w45,w65,w71],[33,41,12,3,6,10,4,1,15,9,52,54,0]),([w28,w45,w53,w65,w71],[44,28,40,4,3,8,1,23,6,10,13,9,52,57,56,0]),([w21,w45,w53,w65,w71],[3,28,2,4,13,22,8,1,6,23,9,7,54,57]),([0x3030303030303030,w29,w45,w65,w71],[1,3,10,25,12,2,6,8,11,58,52,54]),([w29,w45,w53,w65,0xffccffccffccffcc,w71],[8,7,1,4,12,9,6,43,3,2,20,5,59]),([0x3300330033003300,w29,w45,w53,w65,w71],[8,4,10,12,1,9,49,7,2,6,5,11,3,37]),([w29,w45,w53,w62,w65,w71],[2,1,4,6,8,9,12,11,3,7,24,5,0]),([0x00ff000000ff0000,w29,w45,w53,w65,w71],[1,2,9,8,17,4,7,6,3,12,13,11,21,5,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x0_ok : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
noncomputable def s7_G5x1 : List StP := [([0x3333000033330000,w29,w45,w53,w65,w71],[1,4,5,8,10,2,3,17,7,11,20,19,26,55,53,54,0]),([w29,w45,w49,w65,w71],[31,25,48,36,8,47,1,4,6,10,9,21,52,57,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x1_ok : K true s7_T s7_t 4 s7_D4 s7_G5x1 = true := rfl
noncomputable def s7_D5 : BTree StP := (BN (BL s7_G5x0) (BL s7_G5x1))
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LN (LL s7_B s7_W s7_I4 s7_G5x0_ok) (LL s7_B s7_W s7_I4 s7_G5x1_ok))
noncomputable def s7_G6x0 : List StP := [([w29,w45,w53,w65,w71],[2,1,5,7,6,12,8,4,3,10,9,53,51,52,50,57,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G6x0_ok : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := rfl
noncomputable def s7_D6 : BTree StP := (BL s7_G6x0)
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LL s7_B s7_W s7_I5 s7_G6x0_ok)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearchT s7_B s7_I6 0 rfl
def s8_T : Nat := 0xaaceaaceaaceaace
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s8_B s0_B s0_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0xeaeaffcaeaeaffca
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8),(4,5,21)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x0000000033333333,4,[0,3,2,4]),(0x00000000f0f0f0f0,4,[1,0,3,4]),(0x000000000000ffff,4,[3,1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_Y : ∀ q ∈ s9_Z, SliceN true s9_R s9_T q := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s9_B s8_B s8_L rfl,mkSlice (w := 4) s9_B s2_B s2_L rfl,mkSlice (w := 0) s9_B s2_B s2_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s9_t : Tabs := (3,13,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RL (1,0)) (RL (21,5))) (RN (RL (7,5)) (RL (30,28)))) (RN (RN (RL (6,2)) (RL (25,24))) (RL (8,24)))) (RN (RN (RN (RL (1,5)) (RL (21,20))) (RL (8,0))) (RN (RN (RL (6,4)) (RL (30,26))) (RL (13,5))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0 : List StP := [([w29,w45,w53,w65,w71],[1,4,3,6,7,9,2,8,13,10,12,5,11,14,16,15])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G5x0_ok : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
noncomputable def s9_D5 : BTree StP := (BL s9_G5x0)
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_G5x0_ok)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 0 rfl
def s10_T : Nat := 0x2efe2efe2efe2efe
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x0000000000005555,3,[1,2,3]),(0x000000000000ff00,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s10_B s3_B s3_L rfl,mkSlice (w := 8) s10_B s3_B s3_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s10_t : Tabs := (2,11,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (2,0)) (RL (7,15))) (RL (13,12))) (RN (RN (RL (4,0)) (RL (11,15))) (RL (2,14)))) (RN (RN (RN (RL (1,0)) (RL (10,14))) (RL (13,15))) (RN (RL (4,12)) (RL (6,14))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0 : List StP := [([w45,w46,w53,w65],[3,10,4,8,1]),([w29,w45,w47,w53],[2,1,6,5,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G3x0_ok : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
noncomputable def s10_D3 : BTree StP := (BL s10_G3x0)
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_G3x0_ok)
noncomputable def s10_G4x0 : List StP := [([w29,w45,w53,w65],[2,1,6,3,11,4,5,9,12,13,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G4x0_ok : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
noncomputable def s10_D4 : BTree StP := (BL s10_G4x0)
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_G4x0_ok)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 0 rfl
def s11_T : Nat := 0x0acaffca0acaffca
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8),(4,8,24)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x00000000cccccccc,5,[0,2,3,4]) := mkSlice (w := 2) s11_B s10_B s10_L rfl
theorem s11_L : LowN true s11_R s11_T 6 := lowProjected (k := 5) s11_B s11_slice (by decide)
def s12_T : Nat := 0x808a808a808a808a
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x000000000000aaaa,3,[3,2,1]) := phaseSlice (w := 1) (flip := true) s3_B s3_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0x038a038a038a038a
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x000000000000aaaa,3,[3,2,1]),(0x0000000000000f0f,3,[0,3,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s0_B s0_L rfl,mkSlice (w := 0) s13_B s3_B s3_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s13_t : Tabs := (2,13,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RL (1,0)) (RL (7,2))) (RN (RL (7,5)) (RL (8,12)))) (RN (RN (RL (8,10)) (RL (7,15))) (RL (3,10)))) (RN (RN (RN (RL (8,0)) (RL (7,6))) (RL (3,2))) (RN (RN (RL (1,5)) (RL (8,4))) (RL (3,11))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0 : List StP := [([0x00aa00aa00aa00aa,w45,w53,w65],[4,3,5,1,9,7,12,2]),([w29,w45,w61,w65],[1,2,8,6,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G3x0_ok : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
noncomputable def s13_D3 : BTree StP := (BL s13_G3x0)
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_G3x0_ok)
noncomputable def s13_G4x0 : List StP := [([w29,w45,w53,w65],[1,3,5,13,2,11,4,10,14,15,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G4x0_ok : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
noncomputable def s13_D4 : BTree StP := (BL s13_G4x0)
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_G4x0_ok)
theorem s13_L : LowN true s13_R s13_T 5 := lowSearchT s13_B s13_I4 0 rfl
def s14_T : Nat := 0x002e002e002e002e
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s14_B s3_B s3_L rfl
theorem s14_L : LowN true s14_R s14_T 4 := lowProjected (k := 3) s14_B s14_slice (by decide)
def s15_T : Nat := 0x0003808a0003808a
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x00000000aaaaaaaa,5,[4,3,2,1]),(0x000000000000ffff,4,[0,1,2,3]),(0x0000000000ff00ff,5,[0,1,2,4]),(0x000000000f0f0f0f,4,[0,4,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_Y : ∀ q ∈ s15_Z, SliceN true s15_R s15_T q := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 1) (flip := true) s4_B s4_L rfl,mkSlice (w := 0) s15_B s12_B s12_L rfl,mkSlice (w := 0) s15_B s13_B s13_L rfl,mkSlice (w := 0) s15_B s14_B s14_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (2,[(1,1,2)]))) (RN (RL (2,[(2,0,3)])) (RL (0,[(3,0,3)])))) (RN (RN (RL (1,[])) (RL (2,[]))) (RN (RL (3,[])) (RL (0,[(1,1,2)])))))
def s15_t : Tabs := (8,38,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (1,23))) (RL (7,23))) (RN (RL (15,6)) (RL (1,6)))) (RN (RN (RN (RL (16,18)) (RL (15,31))) (RL (7,11))) (RN (RL (7,19)) (RL (15,5))))) (RN (RN (RN (RN (RL (16,0)) (RL (7,13))) (RL (3,9))) (RN (RL (15,11)) (RL (3,18)))) (RN (RN (RL (7,6)) (RL (16,4))) (RN (RL (16,20)) (RL (15,13)))))) (RN (RN (RN (RN (RN (RL (7,5)) (RL (3,5))) (RL (16,24))) (RN (RL (3,19)) (RL (1,19)))) (RN (RN (RN (RL (1,5)) (RL (16,6))) (RL (7,22))) (RN (RL (15,23)) (RL (15,9))))) (RN (RN (RN (RN (RL (1,9)) (RL (15,14))) (RL (7,9))) (RN (RL (3,2)) (RL (7,21)))) (RN (RN (RL (3,11)) (RL (16,8))) (RN (RL (7,2)) (RL (1,11))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0 : List StP := [([w3,w45,w69,w82],[1,7,4,3,21,19,32]),([w3,w16,w53,w65],[1,3,4,2,23,25,9,29,20]),([w29,w43,w69,w71],[1,2,5,3,7,22,6,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G3x0_ok : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
noncomputable def s15_D3 : BTree StP := (BL s15_G3x0)
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_G3x0_ok)
noncomputable def s15_G4x0 : List StP := [([w3,w45,w53,w65,w81],[1,6,11,4,12,8,16,9,2]),([w3,w45,w53,w69,w71],[5,2,1,7,3,27,6,21,24,4,0]),([w3,w45,w53,w65,w82],[1,2,4,7,23,3,9,38,19,6,24,0]),([w9,w29,w45,w69,w71],[1,6,10,3,12,8,5,17,7]),([w29,w45,w69,w71,w82],[1,4,2,15,5,7,22,20,10,0]),([w29,w43,w53,w65,w71],[1,2,3,6,4,7,9,22,30,35,28,13,14,0]),([w16,w29,w53,w65,w71],[1,5,4,2,15,26,29,25,9,20,33,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G4x0_ok : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
noncomputable def s15_D4 : BTree StP := (BL s15_G4x0)
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_G4x0_ok)
noncomputable def s15_G5x0 : List StP := [([w3,w45,w53,w65,w71],[5,31,15,11,18,8,1,36,3,27,40,41,39,0]),([w29,w45,w53,w61,w65,w71],[1,3,8,10,12,11,4,16,9,34,2,5,6,13,14,43]),([w9,w29,w45,w53,w65,w71],[1,4,17,3,12,8,6,10,5,11,7,9,2,30,14,0]),([w29,w45,w53,w65,w71,w81],[1,6,4,11,12,8,10,16,9,28,5,2,13,14,3,0]),([w4,w29,w45,w53,w65,w71],[1,6,4,11,12,8,3,2,10,16,9,5,26,23,24,45]),([w29,w45,w53,w69,w71],[1,5,2,3,17,7,21,18,8,6,42,46,44,0]),([w29,w45,w53,w65,w71,w82],[1,5,4,7,18,2,15,17,19,13,6,10,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G5x0_ok : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
noncomputable def s15_D5 : BTree StP := (BL s15_G5x0)
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_G5x0_ok)
noncomputable def s15_G6x0 : List StP := [([w29,w45,w53,w65,w71],[1,5,31,15,11,18,3,37,7,8,39,44,42,40,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G6x0_ok : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
noncomputable def s15_D6 : BTree StP := (BL s15_G6x0)
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LL s15_B s15_W s15_I5 s15_G6x0_ok)
theorem s15_L : LowN true s15_R s15_T 7 := lowSearchT s15_B s15_I6 0 rfl
def s16_T : Nat := 0xeaeceaeceaeceaec
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x0000000000000f0f,3,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s16_B s0_B s0_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,9,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RL (2,0)) (RL (14,12))) (RL (5,4))) (RN (RL (3,1)) (RL (11,10)))) (RN (RN (RL (2,10)) (RL (9,1))) (RN (RL (5,1)) (RL (14,10))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0 : List StP := [([w29,w45,w53,w65],[1,5,7,8,4,2,6,9,3,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G4x0_ok : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
noncomputable def s16_D4 : BTree StP := (BL s16_G4x0)
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_G4x0_ok)
theorem s16_L : LowN true s16_R s16_T 5 := lowSearchT s16_B s16_I4 0 rfl
def s17_T : Nat := 0xeaaaeacceaaaeacc
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,10,14),(3,1,9),(4,1,17)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x00000000f0f0f0f0,5,[0,1,3,4]) := mkSlice (w := 4) s17_B s16_B s16_L rfl
theorem s17_L : LowN true s17_R s17_T 6 := lowProjected (k := 5) s17_B s17_slice (by decide)
def s18_T : Nat := 0xa8ecf8eca8ecf8ec
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,12,28)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x000000000000ffff,5,[2,1,0,3]) := mkSlice (w := 0) s18_B s16_B s16_L rfl
theorem s18_L : LowN true s18_R s18_T 6 := lowProjected (k := 5) s18_B s18_slice (by decide)
def s19_T : Nat := 0x88aaf0f288aaf0f2
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,3,19)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x00000000aaaaaaaa,5,[3,4,2,1]) := phaseSlice (w := 1) (flip := true) s13_B s13_L rfl
theorem s19_L : LowN true s19_R s19_T 6 := lowProjected (k := 5) s19_B s19_slice (by decide)
def s20_T : Nat := 0xaefefffeaefefffe
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x0000000055555555,5,[1,2,3,4]) := mkSlice (w := 0) s20_B s10_B s10_L rfl
theorem s20_L : LowN true s20_R s20_T 6 := lowProjected (k := 5) s20_B s20_slice (by decide)
def s21_T : Nat := 0x08f808f808f808f8
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s21_B s3_B s3_L rfl
theorem s21_L : LowN true s21_R s21_T 4 := lowProjected (k := 3) s21_B s21_slice (by decide)
def s22_T : Nat := 0x88a8ffa888a8ffa8
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,8,24)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_slice : SliceN true s22_R s22_T (0x0000000033333333,4,[0,2,3,4]) := mkSlice (w := 0) s22_B s21_B s21_L rfl
theorem s22_L : LowN true s22_R s22_T 5 := lowProjected (k := 4) s22_B s22_slice (by decide)
def s23_T : Nat := 0x000a88aa000a88aa
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,17,21),(3,1,9),(4,5,21)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x00000000aaaaaaaa,4,[4,3,2,1]) := phaseSlice (w := 1) (flip := true) s6_B s6_L rfl
theorem s23_L : LowN true s23_R s23_T 5 := lowProjected (k := 4) s23_B s23_slice (by decide)
def s24_T : Nat := 0xeeeeeefaeeeeeefa
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x000000000000ffff,4,[0,1,2,3]) := mkSlice (w := 0) s24_B s2_B s2_L rfl
theorem s24_L : LowN true s24_R s24_T 5 := lowProjected (k := 4) s24_B s24_slice (by decide)
def s25_T : Nat := 0xeacaeacaeacaeaca
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x00000000000000ff,3,[1,0,2]) := mkSlice (w := 0) s25_B s0_B s0_L rfl
theorem s25_L : LowN true s25_R s25_T 4 := lowProjected (k := 3) s25_B s25_slice (by decide)
def s26_T : Nat := 0x0aca0aca0aca0aca
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x00000000000000ff,3,[1,0,2]) := mkSlice (w := 0) s26_B s0_B s0_L rfl
theorem s26_L : LowN true s26_R s26_T 4 := lowProjected (k := 3) s26_B s26_slice (by decide)
def s27_T : Nat := 0xaaacaaacaaacaaac
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s27_B s0_B s0_L rfl
theorem s27_L : LowN true s27_R s27_T 4 := lowProjected (k := 3) s27_B s27_slice (by decide)
def s28_T : Nat := 0xaefeaefeaefeaefe
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s28_B s3_B s3_L rfl
theorem s28_L : LowN true s28_R s28_T 4 := lowProjected (k := 3) s28_B s28_slice (by decide)
def stop_T : Nat := 0xbfafffeebf0fb100
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,9,13),(3,0,8),(4,0,16),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xcccccccccccccccc,7,[0,5,3,4,2]),(0x3333333333333333,6,[3,5,0,4,2]),(0x5555555555555555,6,[3,5,1,4,2]),(0xff00ff00ff00ff00,7,[1,2,4,5,0]),(0x0000ffff0000ffff,6,[5,3,2,0,1]),(0xf0f0f0f0f0f0f0f0,6,[0,3,5,1,4]),(0x0000f0f00000f0f0,5,[5,3,0,1]),(0x00000000ffffffff,6,[3,0,4,1,2]),(0xffffffff00000000,6,[0,3,1,4,2]),(0x00ff00ff00ff00ff,5,[5,0,1,4,2]),(0xffff0000ffff0000,5,[2,1,5,3,0]),(0x5555555500000000,5,[3,1,4,2]),(0x0f0f0f0f0f0f0f0f,5,[4,5,3,0,1]),(0x0000333300003333,4,[3,5,0,2]),(0x0055005500550055,4,[1,5,4,2]),(0x5050505050505050,4,[3,5,1,4]),(0x0303030303030303,4,[4,5,3,0]),(0x0000000022222222,3,[3,4,2]),(0x0505050505050505,4,[4,5,3,1]),(0x2222222222222222,4,[5,3,4,2]),(0x5500550055005500,4,[1,2,4,5]),(0x00000000ff00ff00,5,[1,2,4,0]),(0x0000050500000505,3,[5,3,1]),(0xc0c0c0c0c0c0c0c0,4,[0,5,3,4]),(0x0044004400440044,3,[5,4,2]),(0x0000000033333333,4,[3,4,0,2]),(0x00000f0f00000f0f,4,[5,3,0,1]),(0x00cc00cc00cc00cc,4,[5,0,4,2]),(0x0000ff000000ff00,4,[1,0,2,5]),(0xf0f00000f0f00000,4,[0,3,5,1]),(0x000000000000ffff,4,[3,2,0,1]),(0x00ff00ff00000000,4,[0,1,4,2]),(0xf0f0f0f000000000,4,[0,3,1,4]),(0xcc00cc00cc00cc00,5,[0,5,4,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) stop_B s7_B s7_L rfl,mkSlice (w := 0) stop_B s9_B s9_L rfl,mkSlice (w := 0) stop_B s11_B s11_L rfl,phaseSlice (w := 8) (flip := true) s15_B s15_L rfl,mkSlice (w := 0) stop_B s17_B s17_L rfl,mkSlice (w := 4) stop_B s18_B s18_L rfl,mkSlice (w := 4) stop_B s16_B s16_L rfl,mkSlice (w := 0) stop_B s19_B s19_L rfl,mkSlice (w := 32) stop_B s20_B s20_L rfl,mkSlice (w := 0) stop_B s22_B s22_L rfl,phaseSlice (w := 16) (flip := true) s23_B s23_L rfl,mkSlice (w := 32) stop_B s10_B s10_L rfl,mkSlice (w := 0) stop_B s24_B s24_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,mkSlice (w := 0) stop_B s21_B s21_L rfl,mkSlice (w := 4) stop_B s26_B s26_L rfl,mkSlice (w := 0) stop_B s2_B s2_L rfl,mkSlice (w := 1) stop_B s0_B s0_L rfl,mkSlice (w := 0) stop_B s2_B s2_L rfl,mkSlice (w := 1) stop_B s2_B s2_L rfl,phaseSlice (w := 8) (flip := true) s12_B s12_L rfl,phaseSlice (w := 8) (flip := true) s13_B s13_L rfl,mkSlice (w := 0) stop_B s0_B s0_L rfl,mkSlice (w := 6) stop_B s6_B s6_L rfl,mkSlice (w := 2) stop_B s3_B s3_L rfl,mkSlice (w := 0) stop_B s8_B s8_L rfl,mkSlice (w := 0) stop_B s27_B s27_L rfl,mkSlice (w := 2) stop_B s5_B s5_L rfl,phaseSlice (w := 8) (flip := true) s14_B s14_L rfl,mkSlice (w := 20) stop_B s6_B s6_L rfl,mkSlice (w := 0) stop_B s12_B s12_L rfl,mkSlice (w := 32) stop_B s28_B s28_L rfl,mkSlice (w := 36) stop_B s28_B s28_L rfl,mkSlice (w := 10) stop_B s4_B s4_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (3,[(0,2,4)]))) (RL (0,[(2,3,4)]))) (RN (RN (RL (0,[(0,0,4),(0,3,4)])) (RL (0,[(3,1,2)]))) (RL (0,[(0,0,3)])))) (RN (RN (RN (RL (7,[])) (RL (0,[(2,0,1)]))) (RL (0,[(2,1,3),(3,5,4)]))) (RN (RN (RL (7,[(1,1,3)])) (RL (3,[(3,1,2),(3,5,0)]))) (RL (8,[(0,3,4)]))))) (RN (RN (RN (RN (RL (8,[(3,0,2)])) (RL (0,[(0,0,1),(3,5,4)]))) (RL (0,[(0,2,3),(3,5,1)]))) (RN (RN (RL (3,[(2,1,4),(1,0,4)])) (RL (0,[(2,3,4),(0,2,4)]))) (RL (6,[])))) (RN (RN (RN (RL (14,[])) (RL (0,[(3,0,1)]))) (RL (11,[(1,0,1)]))) (RN (RN (RL (0,[(2,2,4)])) (RL (0,[(3,1,4),(3,5,3)]))) (RL (3,[(1,2,4)])))))) (RN (RN (RN (RN (RN (RL (4,[(3,3,4)])) (RL (3,[(3,2,4),(3,5,0)]))) (RL (0,[(0,1,4)]))) (RN (RN (RL (11,[(2,2,3)])) (RL (3,[(2,0,3)]))) (RL (26,[])))) (RN (RN (RN (RL (12,[])) (RL (2,[(0,1,2)]))) (RL (1,[(1,3,4)]))) (RN (RN (RL (0,[(0,2,4)])) (RL (3,[(1,1,3)]))) (RL (3,[(1,1,4)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (31,[]))) (RL (0,[(0,1,3)]))) (RN (RN (RL (20,[])) (RL (5,[(2,2,4)]))) (RL (5,[(1,0,4)])))) (RN (RN (RN (RL (12,[(1,3,4)])) (RL (33,[]))) (RL (7,[(3,1,3),(3,5,0)]))) (RN (RN (RL (0,[(3,3,4)])) (RL (0,[(3,1,3)]))) (RL (29,[]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (8,[(1,0,3)]))) (RL (0,[(2,3,4),(3,5,1)]))) (RN (RN (RL (2,[(2,3,4)])) (RL (0,[(1,1,4)]))) (RL (3,[(2,0,4),(1,1,4)])))) (RN (RN (RN (RL (11,[])) (RL (7,[(2,0,1)]))) (RL (0,[(2,0,4)]))) (RN (RN (RL (2,[(2,1,3)])) (RL (8,[(3,0,3)]))) (RL (8,[(2,3,4),(1,5,0)]))))) (RN (RN (RN (RN (RL (0,[(3,0,4)])) (RL (0,[(0,0,1),(1,5,3)]))) (RL (0,[(2,2,3)]))) (RN (RN (RL (18,[])) (RL (21,[(3,1,2)]))) (RL (3,[(3,1,4)])))) (RN (RN (RN (RL (16,[])) (RL (3,[(2,0,1),(1,5,4)]))) (RL (0,[(0,0,2)]))) (RN (RN (RL (0,[(1,3,4)])) (RL (3,[(3,1,3),(1,5,4)]))) (RL (7,[(0,0,1)])))))) (RN (RN (RN (RN (RN (RL (6,[(3,2,3)])) (RL (0,[(3,0,3),(1,5,1)]))) (RL (0,[(2,1,4)]))) (RN (RN (RL (3,[(1,0,4)])) (RL (4,[(0,1,2)]))) (RL (3,[(0,1,4),(3,5,0)])))) (RN (RN (RN (RL (0,[(1,0,3)])) (RL (3,[(3,2,3)]))) (RL (1,[(2,3,4)]))) (RN (RN (RL (8,[(1,0,2)])) (RL (3,[(2,1,3)]))) (RL (28,[]))))) (RN (RN (RN (RN (RL (4,[])) (RL (32,[]))) (RL (0,[(2,1,3)]))) (RN (RN (RL (0,[(1,0,3),(2,5,4)])) (RL (3,[(2,1,2)]))) (RL (4,[(0,2,3)])))) (RN (RN (RN (RL (5,[(1,0,3)])) (RL (3,[(2,0,2)]))) (RL (25,[]))) (RN (RN (RL (0,[(2,3,4),(1,5,0)])) (RL (4,[(1,0,2)]))) (RL (3,[(3,2,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (7,[(1,2,4)]))) (RL (0,[(2,3,4),(3,5,2)]))) (RN (RN (RL (4,[(0,2,3),(1,3,4)])) (RL (0,[(3,1,4)]))) (RL (0,[(0,0,1)])))) (RN (RN (RN (RL (8,[])) (RL (3,[(3,3,4),(3,5,0)]))) (RL (11,[(0,2,3)]))) (RN (RN (RL (0,[(3,0,3),(3,5,1)])) (RL (0,[(2,3,4),(1,5,1)]))) (RL (4,[(3,2,3)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,1),(3,5,2)]))) (RL (3,[(3,2,3),(2,0,4)]))) (RN (RN (RL (17,[])) (RL (3,[(3,1,2)]))) (RL (8,[(3,0,4)])))) (RN (RN (RN (RL (15,[])) (RL (3,[(0,0,1)]))) (RL (21,[(2,0,3)]))) (RN (RN (RL (0,[(0,3,4)])) (RL (5,[(0,2,4)]))) (RL (21,[])))))) (RN (RN (RN (RN (RN (RL (5,[(3,0,3)])) (RL (2,[(1,1,3)]))) (RL (0,[(2,1,4),(1,5,0)]))) (RN (RN (RL (6,[(1,2,3)])) (RL (3,[(0,1,2)]))) (RL (3,[(1,1,2)])))) (RN (RN (RN (RL (3,[(0,0,4)])) (RL (1,[(3,1,2)]))) (RL (0,[(0,0,4),(3,5,3)]))) (RN (RN (RL (22,[])) (RL (0,[(1,1,4),(0,5,2)]))) (RL (27,[]))))) (RN (RN (RN (RN (RL (3,[])) (RL (3,[(1,3,4)]))) (RL (0,[(2,1,3),(1,5,0)]))) (RN (RN (RL (0,[(1,0,3),(0,5,4)])) (RL (3,[(3,2,3),(1,1,2)]))) (RL (3,[(0,1,4),(1,5,2)])))) (RN (RN (RN (RL (3,[(0,1,4),(1,0,4)])) (RL (3,[(0,0,2)]))) (RL (11,[(2,0,1)]))) (RN (RN (RL (0,[(3,1,4),(1,5,3)])) (RL (3,[(3,2,3),(1,5,4)]))) (RL (3,[(2,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(2,0,4)])) (RL (7,[(2,2,4)]))) (RL (8,[(3,0,3),(1,0,2)]))) (RN (RN (RL (0,[(2,3,4),(0,0,4)])) (RL (0,[(1,1,3)]))) (RL (0,[(2,3,4),(3,5,0)])))) (RN (RN (RN (RL (0,[(3,0,2)])) (RL (3,[(3,3,4)]))) (RL (0,[(0,0,4),(1,5,3)]))) (RN (RN (RL (21,[(1,0,3)])) (RL (3,[(1,2,3)]))) (RL (8,[(2,3,4)]))))) (RN (RN (RN (RN (RL (0,[(1,0,4)])) (RL (0,[(1,0,1)]))) (RL (0,[(0,1,2)]))) (RN (RN (RL (19,[])) (RL (4,[(3,0,2)]))) (RL (3,[(0,1,4)])))) (RN (RN (RN (RL (0,[(0,0,4)])) (RL (3,[(2,0,1)]))) (RL (24,[]))) (RN (RN (RL (0,[(1,3,4),(2,5,0)])) (RL (3,[(2,2,3)]))) (RL (0,[(0,0,2),(3,0,3)])))))) (RN (RN (RN (RN (RN (RL (7,[(3,1,3)])) (RL (30,[]))) (RL (0,[(0,2,3)]))) (RN (RN (RL (4,[(1,3,4)])) (RL (0,[(0,2,4),(0,3,4)]))) (RL (3,[(2,1,4)])))) (RN (RN (RN (RL (13,[])) (RL (15,[(2,1,3)]))) (RL (0,[(2,0,2)]))) (RN (RN (RL (0,[(2,2,4),(1,5,0)])) (RL (3,[(2,1,3),(1,5,2)]))) (RL (0,[(0,0,2),(3,5,4)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(1,0,1),(0,5,2)]))) (RL (0,[(2,1,3),(1,5,4)]))) (RN (RN (RL (0,[(3,0,3)])) (RL (3,[(3,1,2),(1,5,4)]))) (RL (5,[(3,0,4)])))) (RN (RN (RN (RL (2,[(0,3,4)])) (RL (5,[(2,3,4)]))) (RL (0,[(2,0,3)]))) (RN (RL (23,[])) (RL (8,[(3,0,1)])))))))))
def stop_t : Tabs := (191,158,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (34,32)) (RL (42,62))) (RL (13,4))) (RN (RL (18,2)) (RL (17,20)))) (RN (RN (RN (RL (33,1)) (RL (25,11))) (RL (15,5))) (RN (RL (53,5)) (RL (8,30))))) (RN (RN (RN (RN (RL (33,32)) (RL (13,21))) (RL (8,2))) (RN (RL (8,32)) (RL (13,1)))) (RN (RN (RN (RL (53,52)) (RL (40,9))) (RL (12,52))) (RN (RL (29,9)) (RL (28,4)))))) (RN (RN (RN (RN (RN (RL (41,9)) (RL (55,7))) (RL (60,52))) (RN (RL (37,36)) (RL (8,1)))) (RN (RN (RN (RL (15,7)) (RL (33,36))) (RL (19,3))) (RN (RL (29,30)) (RL (15,9))))) (RN (RN (RN (RN (RL (25,9)) (RL (18,0))) (RL (34,0))) (RN (RL (26,10)) (RL (25,30)))) (RN (RN (RN (RL (37,5)) (RL (55,21))) (RL (48,0))) (RN (RL (29,21)) (RL (34,6))))))) (RN (RN (RN (RN (RN (RN (RL (8,9)) (RL (53,6))) (RL (31,23))) (RN (RL (18,22)) (RL (28,62)))) (RN (RN (RN (RL (13,5)) (RL (27,11))) (RL (50,54))) (RN (RL (15,30)) (RL (12,36))))) (RN (RN (RN (RN (RL (53,21)) (RL (17,3))) (RL (17,9))) (RN (RL (16,32)) (RL (13,10)))) (RN (RN (RN (RL (12,14)) (RL (46,30))) (RL (15,1))) (RN (RL (58,62)) (RL (33,9)))))) (RN (RN (RN (RN (RN (RL (8,10)) (RL (8,11))) (RL (24,9))) (RN (RL (34,54)) (RL (12,6)))) (RN (RN (RN (RL (15,11)) (RL (38,22))) (RL (40,0))) (RN (RL (12,30)) (RL (18,3))))) (RN (RN (RN (RN (RL (28,20)) (RL (19,23))) (RL (48,36))) (RN (RL (33,5)) (RL (33,54)))) (RN (RN (RL (26,30)) (RL (13,0))) (RN (RL (33,0)) (RL (38,62)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (13,9)) (RL (48,20))) (RL (15,10))) (RN (RL (46,62)) (RL (28,9)))) (RN (RN (RN (RL (48,52)) (RL (26,62))) (RL (26,14))) (RN (RL (60,62)) (RL (12,2))))) (RN (RN (RN (RN (RL (34,2)) (RL (13,30))) (RL (12,0))) (RN (RL (55,54)) (RL (13,6)))) (RN (RN (RN (RL (53,54)) (RL (41,62))) (RL (13,11))) (RN (RL (16,21)) (RL (28,21)))))) (RN (RN (RN (RN (RN (RL (38,54)) (RL (61,62))) (RL (12,10))) (RN (RL (17,21)) (RL (8,14)))) (RN (RN (RN (RL (31,30)) (RL (37,6))) (RL (28,52))) (RN (RL (12,20)) (RL (17,0))))) (RN (RN (RN (RN (RL (16,0)) (RL (18,20))) (RL (37,32))) (RN (RL (17,5)) (RL (28,22)))) (RN (RN (RN (RL (48,32)) (RL (63,30))) (RL (12,9))) (RN (RL (16,52)) (RL (37,21))))))) (RN (RN (RN (RN (RN (RN (RL (8,0)) (RL (53,20))) (RL (46,14))) (RN (RL (12,4)) (RL (33,2)))) (RN (RN (RN (RL (17,1)) (RL (31,21))) (RL (8,4))) (RN (RL (16,2)) (RL (12,62))))) (RN (RN (RN (RN (RL (16,20)) (RL (17,4))) (RL (33,3))) (RN (RL (38,6)) (RL (24,0)))) (RN (RN (RN (RL (15,14)) (RL (48,54))) (RL (31,62))) (RN (RL (63,62)) (RL (34,3)))))) (RN (RN (RN (RN (RN (RL (28,30)) (RL (12,22))) (RL (44,36))) (RN (RL (38,36)) (RL (12,32)))) (RN (RN (RN (RL (13,14)) (RL (38,52))) (RL (53,1))) (RN (RL (16,1)) (RL (18,6))))) (RN (RN (RN (RN (RL (40,32)) (RL (24,10))) (RL (55,23))) (RN (RL (42,10)) (RL (35,3)))) (RN (RN (RL (16,4)) (RL (16,22))) (RN (RL (37,52)) (RL (42,14))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0 : List StP := [([w32,w46,w53,w65,w82,w84],[7,24,4,17,19,29,32,46,14,20,3,100,116,2,89]),([w11,w32,w46,w53,w65,w84],[24,4,17,7,20,2,19,14,32,75,3,111,100,102,116,47,89,226]),([w29,w38,w53,w71,w79,w84],[4,3,12,77,2,11,15,9,64,30,86,14]),([w13,w17,w29,w38,w71,w84],[2,17,13,39,12,74,1,3,96,62,26,114,77,95,63,104]),([w13,w29,w38,w45,w71,w84],[12,3,17,74,39,13,2,117,90,62,95,26,135,63,114,91,104,76,77])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_D5 : BTree StP := (BL stop_G5x0)
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LL stop_B stop_W stop_I4 stop_G5x0_ok)
noncomputable def stop_G6x0 : List StP := [([w6,w18,w46,w53,w65,w71,w84],[8,17,53,38,3,2,24,5,61,15,14,4,13,12,150,99,47,108,43]),([w29,w46,w51,w65,w71,w84],[19,29,20,8,1,12,2,15,30,53,5,26,13,16,11,3,18,201,204,192]),([w12,w29,w46,w65,w71,w84],[12,4,39,10,2,13,7,107,5,26,1,19,8,15,16,11,18,78,189,205,193]),([w22,w46,w53,w65,w71,w84],[3,24,2,18,4,20,17,26,8,6,15,9,44,5,13,16,11,218,169,186]),([w35,w46,w53,w65,w71,w84],[7,24,2,4,6,10,13,19,11,26,8,1,38,5,15,3,221,195,189,163]),([w36,w46,w53,w65,w71,w84],[7,24,12,4,14,44,2,9,26,6,5,19,13,8,15,11,207,228,186,169]),([w17,w29,w51,w65,w71,w84],[33,10,25,19,3,2,35,11,13,16,7,1,15,5,30,53,8,18,185,204]),([w12,w17,w29,w65,w71,w84],[35,39,10,4,13,5,7,2,78,1,18,15,16,11,107,8,25,202,164,193]),([w29,w45,w51,w65,w71,w84],[3,7,12,4,14,10,23,11,22,21,8,13,9,1,5,33,18,15,16,30,190,269]),([w29,w45,0xf0f0a000f0f0a000,w65,w71,w84],[3,7,12,4,14,10,23,11,67,22,8,9,1,13,5,33,18,16,30,190,179]),([w29,w45,0xf0f0a0f0f0f0a0f0,w65,w71,w84],[2,13,5,7,6,3,4,8,18,22,11,10,21,23,1,9,15,16,183])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w29,w38,w39,w53,w71,w84],[2,20,19,18,9,1,13,4,25,15,6,3,40,30,17,252,251,0]),([w17,w35,w53,w65,w71,w84],[10,25,58,15,3,7,11,16,56,6,1,2,27,19,5,24,71,182,195,221,164]),([w17,w53,w65,w67,w71,w84],[35,10,122,25,3,7,16,11,8,2,14,1,6,18,71,5,182]),([w11,w29,w45,w65,w74,w84],[3,7,4,17,12,39,2,21,31,10,51,9,1,5,46,18,8,16,29,14,269,193,190]),([w26,w35,w45,w65,w71,w84],[39,10,23,4,7,58,71,11,3,35,1,5,15,16,66,9,8,202,193,273]),([0x4040444440404444,w35,w53,w65,w71,w84],[6,16,17,71,7,15,3,25,2,58,1,8,11,24,5,200]),([w1,w35,w45,w65,w71,w84],[39,16,7,3,23,58,15,22,1,71,47,9,8,200,273])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w34,w46,w53,w65,w71,w84],[27,24,12,36,14,10,2,26,1,6,11,13,19,3,5,8,18,15,72,189,214]),([w17,w29,w38,w53,w60,w71,w84],[14,17,3,6,2,9,40,1,36,29,26,103,77,37,56,84,4,54,115,12]),([w17,w53,w58,w65,w71,w84],[94,27,13,5,6,3,1,4,18,25,11,35,8,10,122,16,183,159,257]),([w17,w53,w65,w68,w71,w84],[6,35,37,2,13,7,4,17,3,50,19,11,1,15,153,25,10,253]),([w29,w38,w45,w53,w60,w71,w84],[3,14,17,1,6,36,37,40,29,9,26,56,103,84,2,4,54,115,77,12]),([w35,0xefefeeeeefefeeee,w53,w65,w71,w84],[16,6,10,71,7,15,24,2,8,58,11,26,1,3,96,5,200,186]),([w29,0xeaeaeeeeeaeaeeee,w53,w65,w71,w84],[12,4,14,10,2,11,7,15,24,6,26,1,5,8,18,13,16,3,202,189])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w7,w29,w46,w53,w65,w82,w84],[4,24,7,32,14,1,6,49,19,46,20,16,79,17,3,131,2,62,93,220,0]),([w7,w11,w29,w46,w53,w65,w84],[4,24,7,2,49,1,20,6,14,19,30,127,17,32,75,3,131,102,195,201,0]),([w7,w17,w29,w53,w65,w82,w84],[4,7,3,32,14,1,9,16,6,27,36,49,79,17,24,140,56,2,62,93,167]),([w7,w11,w17,w29,w53,w65,w84],[4,7,3,2,49,1,9,14,6,30,127,17,52,56,32,75,24,70,78,74,88,89,185,167]),([w29,w45,0xf0f00000f0f0a0a0,w65,w71,w84],[3,7,12,4,14,10,23,11,22,21,8,13,9,1,5,33,18,15,16,30,190,179])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w29,w31,w46,w53,w65,w71],[10,12,2,15,19,14,20,5,3,1,43,196,210,208,166]),([w29,w46,w50,w65,w71,w84],[19,2,7,20,12,10,15,8,24,26,4,14,1,11,13,3,5,240,239,201]),([w17,w29,w50,w65,w71,w84],[19,7,2,20,8,25,24,1,3,15,240,248,185]),([0xaa00eeccaa00eecc,w29,w45,w53,w65,w71,w84],[9,8,12,4,14,28,17,2,13,21,10,7,117,55,47,41,43,159]),([w11,w29,w45,w65,w72,w84],[19,7,46,2,3,82,39,17,28,1,4,9,21,27,14,10,5,195,330,288])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w32,w46,w53,w65,w71,w84],[7,24,12,4,14,17,2,9,26,13,19,11,8,15,5,207,236,187,209,0]),([w29,w38,w53,w71,w73,w84],[2,5,4,9,18,11,25,15,52,152,3,1,16,40,14,250,202,251]),([w17,w29,w38,w53,w71,w78,w84],[2,17,3,13,11,9,26,110,1,15,12,4,86,250,185,0]),([w17,w29,w53,w65,w71,w78,w84],[2,15,17,1,8,3,25,11,12,9,53,54,13,4,86,14,185,164]),([w17,w29,w31,w53,w65,w71],[17,35,2,15,10,14,33,19,20,24,1,41,43,248,165,208,253]),([w29,w38,w45,w53,w71,w78,w84],[3,12,17,1,25,11,15,2,9,13,26,110,54,4,86,90,145,77,14,185,249,0]),([w27,w30,w45,w53,w65,w71,w84],[12,13,5,8,2,14,17,9,4,3,19,101,47,43,282,160,281])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w29,w46,w53,w54,w65,w71],[12,10,4,14,2,24,7,26,6,19,11,1,13,8,16,5,15,3,225,189,166,207]),([w17,w29,w53,w65,w77,w84],[32,4,14,17,7,3,37,6,19,1,55,29,10,31,13,5,46,79,16,138,243,242,182]),([w17,w29,w53,w54,w65,w71],[6,35,2,20,17,1,37,4,8,11,10,3,19,25,24,41,15,248,225,253]),([w29,w45,w53,w65,w77,w84],[3,7,32,4,14,10,21,29,51,6,55,9,1,31,13,5,46,79,16,243,242,174]),([w29,w30,w45,w53,w65,w82,w84],[55,4,17,19,32,14,28,6,46,20,10,29,3,7,96,81,141,2,41,243,288]),([w29,w45,w49,w64,w65,w71,w84],[3,7,17,12,14,74,2,13,5,24,97,66,95,63,142,70,91,52,76,31,15,39,130,4,43])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w29,0xe0e0eeeee0e0eeee,w53,w65,w71,w84],[17,7,4,14,24,34,1,12,26,2,5,19,8,15,16,11,3,18,184,222]),([w11,w24,w29,w45,w65,w71,w84],[3,17,7,2,105,31,39,12,9,5,58,14,62,90,4,57,26,98,91,113,76,137,88]),([w0,w29,w45,w53,w65,w71,w80],[7,2,12,19,15,17,63,8,11,132,3,157,100,81,14]),([w29,w32,w45,w53,w65,w82,w84],[7,19,17,4,9,46,20,1,32,14,27,29,3,124,10,2,89,288,0]),([w11,w29,w45,w64,w65,w71,w84],[3,7,17,12,39,59,74,2,5,58,14,24,66,95,51,63,70,91,55,76,4,57,54,88])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w8,w29,w46,w53,w65,w71],[10,4,14,7,26,24,1,2,18,5,13,19,16,6,3,196,231,232]),([w29,w46,w53,w65,w71,w83,w84],[12,4,17,2,24,7,11,53,8,15,19,3,100,99,41,14]),([w17,w29,w53,w65,w71,w79,w84],[4,10,12,11,2,7,8,3,15,9,24,64,30,86,14,0]),([w8,w17,w29,w53,w65,w71],[6,9,18,16,2,13,7,17,19,25,1,8,3,11,15,10,5,24,253,231]),([w17,w29,w53,w65,w71,w83,w84],[4,12,17,7,3,25,8,2,11,15,1,24,41,14]),([w11,w29,w45,w50,w65,w84],[19,49,20,27,3,1,28,39,5,33,13,30,2,9,10,21,16,32,201,330])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w11,w26,w46,w65,w71,w84],[4,17,19,12,8,109,26,111,2,9,154,38,14,78,5,11,192,195,194]),([w29,w46,w48,w53,w71,w84],[4,12,14,10,2,34,26,1,8,24,11,19,5,20,15,16,18,3,224,189,163]),([0x4f4f44444f4f4444,w29,w53,w65,w71,w84],[96,11,7,19,2,1,52,5,25,3,144,16,24,8,6,156,182,184]),([w17,w29,w48,w53,w71,w84],[35,10,25,15,3,14,34,16,29,1,2,27,19,5,18,24,20,182,224]),([w11,w29,w30,w45,w53,w65,w84],[55,4,17,28,6,20,2,19,14,10,139,32,75,43,113,81,47,41,185,290]),([w29,w45,w50,w65,w72,w84],[19,7,46,20,3,4,27,10,28,82,49,1,21,33,13,9,2,5,240,330])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w17,w29,w53,w66,w71,w82,w84],[10,29,3,4,73,6,37,103,36,106,1,136,12,64,32,2,121,14,49]),([w17,w29,w38,w53,w71,w82,w84],[17,4,3,1,37,6,12,40,36,29,26,73,77,64,54,41,32,2,14,49,243]),([w29,w38,w45,w53,w71,w82,w84],[4,3,17,1,37,6,12,36,40,29,26,64,73,54,41,77,32,2,14,49,243]),([w29,w45,w51,w65,w74,w84],[3,7,4,10,21,29,51,12,14,8,9,1,31,13,5,46,33,18,16,30,2,190,269]),([w15,w29,w45,w53,w71,w82,w84],[4,17,3,7,28,6,36,27,29,65,81,54,41,51,63,55,76,32,12,2,14,49])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w26,w46,w49,w65,w71,w84],[15,11,53,8,26,9,5,12,19,14,109,13,16,78,111,18,30,192,190,191]),([w29,w46,w55,w65,w71,w84],[12,4,14,125,2,24,7,26,1,39,19,13,11,18,128,8,15,16,3,189,238,166]),([w17,0x4f4f00004f4f0000,w29,w53,w65,w84],[14,2,83,4,17,7,3,6,37,1,13,10,19,5,27,29,16,24,163,245,244]),([w17,w29,w55,w65,w71,w84],[39,18,20,1,9,4,2,47,7,128,35,8,3,19,25,24,15,11,248,238,253,164]),([w24,w29,w45,w49,w65,w71,w84],[3,7,5,2,105,31,13,12,14,9,17,90,4,26,97,91,52,76,39,130,43]),([w11,w29,w45,w51,w65,w84],[19,29,20,8,3,1,51,39,2,5,33,13,30,9,10,21,16,12,201,269]),([w29,w45,w53,w65,0xffff3030fffff0f0,w84],[3,7,32,4,14,10,21,29,28,6,27,9,1,82,13,5,46,79,16,243,220,174]),([w11,w29,w32,w45,w53,w65,w84],[7,4,17,14,2,9,6,19,1,20,52,32,75,3,78,124,39,70,47,89,337,290,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL [])) (BL stop_G6x1)) (BL stop_G6x2)) (BL stop_G6x3)) (BN (BL stop_G6x4) (BL stop_G6x5))) (BN (BN (BN (BL stop_G6x6) (BL stop_G6x7)) (BL stop_G6x8)) (BN (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BL stop_G6x11)) (BL []))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) levelEmpty) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LL stop_B stop_W stop_I5 stop_G6x2_ok)) (LL stop_B stop_W stop_I5 stop_G6x3_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x9_ok) (LL stop_B stop_W stop_I5 stop_G6x10_ok)) (LL stop_B stop_W stop_I5 stop_G6x11_ok)) levelEmpty)))
noncomputable def stop_G7x0 : List StP := [([w14,w29,w46,w53,w65,w71,w84],[30,16,1,19,6,26,2,17,3,210,196,177,229,0]),([w6,w29,w46,w53,w65,w71,w84],[2,5,7,20,18,53,15,8,6,11,24,1,26,4,3,183,233,197,189,201,213,207,0]),([w14,w17,w29,w53,w65,w71,w84],[30,16,1,9,6,17,24,56,248,165,177,253]),([w6,w17,w29,w53,w65,w71,w84],[2,5,20,15,8,9,6,18,7,3,11,1,25,4,24,250,162,164,185,167,166]),([w29,w45,w53,w65,w71,0xffff5050ffff5050,w84],[17,7,4,3,2,1,22,9,6,5,10,21,18,16,23,34,14,184,174,263,160,159,171,172,175,176]),([w29,w45,w53,w65,w71,0xffff5500ffff5500,w84],[17,1,9,2,19,22,18,7,45,10,23,21,34,69,14,283,203,202,159,175,176]),([w29,w45,w51,w65,w71,w84],[3,7,12,4,14,10,23,11,9,22,1,33,13,5,21,200,283,240,204,185,269,0]),([w12,w29,w45,w65,w71,w84],[66,12,7,4,39,13,10,5,23,78,1,21,200,168,174,195,205,272,0]),([w29,w45,w53,0xff00aa00ff00aa00,w65,w71,w84],[2,13,5,8,9,22,1,6,18,4,11,10,23,19,183,279,159,160,168,179,176,175]),([w6,w29,w45,w47,w53,w71,w84],[5,8,38,20,4,1,22,6,3,68,15,35,18,11,73,84,16,9,67,121,69,183,172,325,168,211]),([w29,w45,w53,0xfafaaaaafafaaaaa,w65,w71,w84],[19,29,20,8,2,1,25,22,5,10,21,13,16,30,97,33,38,201,263,159,160,172,171,176,175,0]),([w35,w45,w53,w65,w71,w84],[3,7,4,56,10,5,6,21,9,1,28,23,71,16,58,168,173,202,221,184,334,294,301,0]),([w29,w35,w45,w53,w65,w71,w84],[10,4,6,13,7,2,1,5,16,58,12,38,202,184,173,168,159,160,195,0]),([w29,w36,w45,w53,w65,w71,w84],[7,4,20,21,17,1,6,9,44,12,23,13,177,263,345,228,160,171,0]),([w29,0xaaaaffaaaaaaffaa,w45,w53,w65,w71,w84],[2,13,5,7,6,15,3,8,21,18,11,28,10,23,1,22,183,284,299,174,159,160,168,179,175])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w17,w29,w39,w53,w65,w71,w84],[18,30,9,4,6,7,8,25,2,35,16,15,24,17,248,177,160,164,185,163,0]),([w29,w45,w53,w65,w71,0xffffffff0f0f0000],[2,19,7,22,9,43,34,1,11,62,21,5,177,173,168,336,182])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w29,w46,w53,w62,w65,w71,w84],[8,31,5,53,14,1,6,4,26,3,2,18,15,13,54,16,196,183,230,177,207,0]),([w17,w29,w53,w62,w65,w71,w84],[8,31,5,2,4,20,1,6,10,3,37,24,18,15,13,54,16,165,183,182,177,166,0]),([0x0000505000005050,w29,w45,w53,w65,w71,w84],[27,36,44,20,3,5,1,9,22,21,33,13,16,30,6,12,2,201,263,159,160,172,171,176,175,0]),([w6,w18,w29,w45,w53,w65,w71,w84],[8,17,9,38,7,61,14,44,2,3,5,6,15,4,13,28,12,66,56,148,108,171,277,0]),([0x0000550000005500,w29,w45,w53,w65,w71,w84],[7,2,48,13,11,6,9,22,8,15,18,23,1,21,3,4,45,69,183,168,159,160,179,285,176,175,279,0]),([w29,w45,w51,w53,w65,w71,w84],[19,29,8,3,20,1,5,9,13,16,30,53,2,32,201,263,204,160,172,171,161,176,175,0]),([w29,w45,w51,w65,w71,w76,w84],[11,19,8,12,20,1,5,25,2,13,16,53,51,3,18,14,212,202,174,168]),([w12,w29,w45,w65,w71,w76,w84],[12,8,15,23,11,1,5,22,20,16,18,25,51,66,13,39,212,202,174,0]),([0xaa00ff00aa00ff00,w29,w45,w53,w65,w71,w84],[2,13,5,7,9,6,28,8,18,15,11,10,23,1,4,25,183,284,249,160,168,179,176,175]),([w6,w29,w40,w45,w53,w65,w71,w84],[22,17,3,15,14,6,44,67,12,1,2,5,7,4,13,27,23,70,108,160,277,171]),([w22,w29,w45,w53,w65,w71,w84],[6,44,12,36,7,13,23,5,3,8,16,1,9,18,202,174,168,171,172,255,175,176,0]),([w29,w45,w53,w65,w67,w71,w84],[5,8,2,13,4,21,1,6,22,10,60,23,18,16,183,263,182,159,176,175,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w0,w29,w44,w45,w53,w65,w71],[2,19,20,83,6,42,7,10,17,13,4,11,63,48,8,15,3,112,5,60,99,44,21,307,308,303,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w29,w45,w53,w65,w71,0xffffaa00ffffaa00,w84],[2,61,7,9,4,22,10,23,13,27,67,29,147,177,174,279,184,160,159,179,168,0]),([0x5500ff005500ff00,w29,w45,w53,w65,w71,w84],[3,7,2,45,5,25,18,8,61,10,6,20,11,28,1,23,4,171,287,161,160,159,168,179,176,175]),([w29,w45,w53,0xff005500ff005500,w65,w71,w84],[7,22,31,45,48,9,11,2,19,20,8,6,1,18,4,171,285,161,160,159,168,179,176,175]),([w29,w45,0xfafafafaf0f0f0f0,w65,w71,w84],[1,6,149,20,4,10,28,2,47,23,21,41,280,263,161])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w17,w29,w53,w65,w71,w84],[2,4,14,17,35,1,37,8,6,11,3,25,18,24,15,16,162,161,160,165,166,167]),([0x7070707070707070,w29,w45,w53,w65,w71,w84],[19,20,7,23,6,3,8,4,17,25,143,11,13,15,1,5,177,169,171,172,173,174]),([0x7700770077007700,w29,w45,w53,w65,w71,w84],[3,7,2,13,5,42,6,18,21,10,8,11,1,23,4,171,180,178,168,179,174,173,176,175,160]),([w26,w46,w53,w65,w71,w84],[19,14,3,12,26,24,4,6,13,17,109,15,37,2,9,8,5,11,177,186,196,187,169,188,183,0]),([w29,w46,w53,w59,w65,w71,w84],[4,20,7,10,19,2,14,5,1,38,13,37,24,26,196,177,170,169,183,197]),([w18,w46,w53,w65,w71,w84],[3,4,14,17,6,15,44,24,2,8,26,38,5,9,13,11,169,177,196,200,199,184,187,0]),([w18,w29,w46,w53,w65,w71,w84],[4,14,17,7,6,2,1,13,5,38,15,16,11,24,12,3,107,8,184,202,161,201]),([w20,w29,w46,w53,w65,w71,w84],[7,2,45,48,18,6,11,8,1,24,4,9,26,106,183,202,203]),([w29,w46,w53,w65,w71,w76,w84],[4,12,10,2,7,20,8,15,13,11,25,24,1,5,202,177,184,201,183,197,0]),([w21,w29,w46,w53,w65,w71,w84],[15,12,8,2,10,20,53,3,1,13,5,196,202,177,197,183,0]),([w29,w46,w47,w53,w65,w71,w84],[8,11,14,26,34,1,24,68,12,4,16,3,38,2,36,84,18,212,211,183,213,207]),([w10,w29,w46,w53,w65,w71,w84],[5,13,7,38,36,19,1,6,24,2,4,14,3,26,74,18,72,196,183,215,161,213,207,0]),([w29,w46,w52,w53,w65,w71,w84],[6,40,26,72,14,19,3,24,12,2,18,29,47,212,210,227]),([w29,w46,w53,w63,w65,w71,w84],[59,34,4,7,50,24,14,134,15,10,12,2,3,1,5,200,177,189,201,198,0]),([w17,w29,w53,0xf4f4f4f4f4f4f4f4,w65,w71,w84],[6,10,37,19,13,11,16,27,3,40,25,15,5,24,70,35,7,8,2,185,164,241]),([w17,w29,w37,w53,w65,w71,w84],[11,19,14,35,7,1,3,25,6,5,13,16,27,31,83,212,160,186,162,183,167,166,0]),([w17,w29,w53,w66,w71,w84],[2,14,17,6,3,25,18,10,73,19,11,110,20,106,1,15,162,160,247,185,202,248,246,182,0]),([w17,w29,w38,w53,w71,w84],[2,14,17,35,4,9,6,3,13,11,10,19,25,5,1,15,26,73,40,160,252,183,185,182,253,202,249,162,0]),([w17,w29,w38,w53,w65,w71,w84],[2,13,5,9,6,3,18,1,11,25,26,250,162,160,164,185,163,167,166,0]),([w17,w29,w53,w59,w65,w71,w84],[6,10,19,27,13,2,1,5,11,38,15,16,24,8,94,37,3,12,201,202,164]),([w17,w18,w29,w53,w65,w71,w84],[33,10,4,7,2,1,6,13,5,38,15,16,11,8,37,12,3,58,184,202,169,185]),([w17,w20,w29,w53,w65,w71,w84],[7,2,45,48,11,31,8,9,6,20,1,25,18,26,19,3,4,65,183,203,178,248]),([w17,w29,w53,w65,w71,w76,w84],[10,35,4,7,2,20,8,15,1,13,11,53,3,5,202,177,184,185,183,162,0]),([w17,w21,w29,w53,w65,w71,w84],[8,2,15,35,11,1,20,10,3,37,24,25,13,5,165,177,182,162,183,0]),([w17,w29,w47,w53,w65,w71,w84],[8,11,14,68,3,34,1,25,12,4,16,24,2,36,84,18,212,185,183,161,167,166,0]),([w10,w17,w29,w53,w65,w71,w84],[5,13,7,3,6,9,1,4,24,12,18,250,165,162,167,166]),([w17,w29,w52,w53,w65,w71,w84],[6,40,37,72,20,3,24,18,29,47,212,248,253]),([w17,w29,w53,w63,w65,w71,w84],[59,34,37,20,7,19,50,2,35,4,1,3,15,24,25,5,253,177,164,185,163,0]),([w29,w37,w45,w53,w65,w71,w84],[19,29,20,37,6,5,3,35,13,16,31,83,201,186,259,160,172,171,173,176,175,0]),([w29,w38,w45,w53,w71,w84],[12,14,17,4,3,42,2,11,13,15,5,10,6,249,252,160,185,182,253,202,171,0]),([w29,w38,w45,w53,w65,w71,w84],[3,2,13,5,42,6,1,18,10,11,23,40,4,171,162,249,160,168,179,174,173,176,175]),([0x4c4c4c4c4c4c4c4c,w29,w53,w65,w71,w84],[2,19,20,7,35,3,25,6,13,4,1,17,15,24,8,5,11,177,160,165,179,261,183]),([w18,w29,w45,w53,w65,w71,w84],[7,4,17,14,44,3,6,9,27,36,20,2,263,262,169,161,264,175]),([w24,w29,w45,w53,w65,w71,w84],[3,7,31,13,5,42,6,18,19,10,8,11,1,38,4,171,266,161,160,159,173,174,175,176,0]),([w26,w45,w53,w65,w71,w76,w84],[11,19,8,1,56,3,12,9,25,16,22,10,21,71,5,2,119,98,14,259,263,186,177]),([w29,w45,w53,0xfa00fa00fa00fa00,w65,w71,w84],[2,13,5,27,9,22,6,1,18,4,11,10,23,8,36,183,275,159,160,174,173,176,175]),([w29,0xc4c4c4c4c4c4c4c4,w53,w65,w71,w84],[7,20,3,4,9,12,2,1,13,24,10,52,5,263,177,160]),([w29,w45,w53,w57,w71,w84],[7,20,9,4,28,12,45,1,21,17,31,6,48,263,177,276]),([w29,w45,w53,w57,w65,w71,w84],[7,22,48,45,9,31,11,20,38,1,6,18,263,171,265,161,160,159,176,175]),([0x5000500050005000,w29,w45,w53,w65,w71,w84],[27,34,68,2,20,17,3,42,1,4,18,23,21,8,11,28,31,36,61,16,183,159,160,266,174,173,176,175]),([w29,0xaf00af00af00af00,w45,w53,w65,w71,w84],[2,13,5,7,9,6,3,8,18,42,36,11,10,23,1,4,183,262,249,160,174,173,176,175]),([w18,w45,w53,w65,w71,w76,w84],[8,15,44,1,5,56,3,25,2,9,16,22,21,119,58,71,126,259,263,177,169]),([w3,w18,w45,w53,w65,w71,w84],[7,4,22,14,3,25,10,6,21,15,5,58,27,23,1,9,56,44,45,263,177,169]),([0x44cc44cc44cc44cc,w29,w53,w65,w71,w84],[2,19,20,7,35,42,8,3,17,6,11,4,1,15,177,162,160,182,184,185]),([0x50f050f050f050f0,w29,w45,w53,w65,w71,w84],[8,15,42,14,3,6,29,1,2,259,177,262,278,160]),([0xa0f0a0f0a0f0a0f0,w29,w45,w53,w65,w71,w84],[19,29,40,6,13,3,42,8,31,5,16,2,59,201,185,259,171,172,175,176]),([w20,w29,w45,w47,w53,w71,w84],[8,11,14,68,9,34,1,19,12,4,42,16,101,84,65,21,35,105,18,212,171,211,161,280,286]),([w29,w45,w53,w65,w71,w76,w84],[7,4,10,5,25,22,2,1,21,18,16,14,263,174,181,279,161,175,176,0]),([0x44444444cccccccc,w29,w53,w65,w71,w84],[1,9,6,18,23,20,22,4,17,8,15,41,11,280,160,184,161,185]),([w19,w29,w45,w65,w71,w84],[20,12,23,9,1,4,6,22,8,21,15,280,177,259,295,253]),([w19,w29,w45,w53,w65,w71,w84],[6,22,36,8,44,20,9,5,21,259,280,161,295,253]),([0x55005500ff00ff00,w29,w45,w53,w71,w84],[9,1,6,18,13,22,23,4,17,8,21,48,11,15,280,161,296,253,294,184,201]),([w29,w45,0xf0f0f0f0a0a0a0a0,w53,w65,w71,w84],[19,20,8,42,3,40,6,29,12,21,31,13,10,5,259,177,160,159,171,172]),([w29,w45,w53,0xff00ff00aa00aa00,w65,w71,w84],[2,20,7,60,50,5,6,9,4,13,12,10,23,15,11,177,171,302,160,168,179,174,173]),([w29,0xcccccccc44444444,w53,w65,w71,w84],[3,42,7,12,4,14,2,15,8,10,1,6,11,176,160,161,304,183,182,184,185]),([w29,w45,0xf0f0f0f050505050,w53,w65,w71,w84],[42,8,15,44,3,14,5,6,1,2,21,16,23,38,13,259,161,176,160,159,171,172]),([w29,w45,w53,0xff00ff0055005500,w65,w71,w84],[7,60,31,45,48,11,9,2,19,20,8,6,1,18,171,306,161,305,160,159,168,179,174,173]),([w29,w45,0xeaeaeaeaeaeaeaea,w53,w65,w71,w84],[7,12,4,14,10,23,11,28,21,6,42,13,5,18,15,16,160,170,179,171,172,173,174,175,176,241]),([0x3f003f003f003f00,w29,w45,w53,w65,w71,w84],[2,13,5,7,28,6,9,40,18,21,11,3,4,22,183,215,312,174,173,176,175,160]),([w2,w29,w40,w45,w53,w65,w71,w84],[9,14,28,1,12,7,6,13,2,17,16,44,4,5,27,23,70,87,280,171]),([w33,w45,w53,w65,w71,w84],[4,17,3,14,9,12,13,27,6,5,19,44,40,18,263,169,301,313,253,160,184,202]),([w29,w33,w45,w53,w65,w71,w84],[10,33,12,21,23,27,6,13,5,40,15,16,11,3,7,8,18,184,202,169,160]),([0xa2a2a2a2a2a2a2a2,w45,w53,w65,w71,w84],[7,20,3,4,9,12,2,13,10,1,5,263,177,186]),([w29,w45,w53,w56,w71,w84],[3,17,15,14,2,9,6,13,5,27,19,16,263,211,183,299,160,253]),([w29,w45,w53,w56,w65,w71,w84],[2,13,5,27,3,6,1,9,18,22,11,10,35,8,4,183,314,174,173,176,175]),([0x30303030f0f0f0f0,w29,w45,w53,w65,w71,w84],[29,19,27,20,3,6,22,1,83,13,5,9,15,16,11,8,59,201,320,294,172,171,174,173,321,0]),([w15,w29,w45,w53,w71,w84],[9,1,6,18,13,2,5,22,4,19,8,11,15,10,280,319,252,202,294,160,185,0]),([w29,w45,0xf0f0f0f030303030,w53,w65,w71,w84],[19,20,7,23,40,6,3,4,10,11,37,35,13,15,22,50,5,177,227,171,172,173,174]),([w29,w45,w53,0xff00ff0033003300,w65,w71,w84],[2,20,50,3,5,1,6,21,22,10,13,12,23,11,177,171,323,168,179,174,173]),([w29,w45,w53,w58,w65,w71,w84],[2,13,5,27,6,4,28,1,21,18,11,10,60,23,8,61,16,183,185,170,174,173,176,175,0]),([w29,w34,w45,w53,w65,w71,w84],[5,7,13,3,6,36,2,21,10,1,23,18,72,183,263,214,299,160,175,0]),([w29,w45,w53,0xfafafafaaaaaaaaa,w65,w71,w84],[19,20,7,2,40,10,4,33,11,37,12,60,13,23,21,8,6,15,3,5,177,179,160,159,171,172,173,174]),([w29,w45,w53,0xff00ff00f000f000,w65,w71,w84],[7,20,3,34,4,10,28,27,9,12,17,1,177,263,339,340,160]),([w29,w45,w53,w64,w65,w71,w84],[38,20,7,3,59,6,5,36,22,8,13,10,11,177,171,341,160,159,174,173,0]),([w29,w45,w53,w65,w68,w71,w84],[10,33,12,4,7,23,15,50,1,6,13,11,134,3,5,202,177,179,168,173,174,0]),([0x00f000f0f0f0f0f0,w29,w45,w53,w65,w71,w84],[29,19,27,6,13,3,22,1,59,10,8,11,9,21,15,16,201,341,253,321,294,174])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w29,w45,0xeeeeeeeeaaaaaaaa,w53,w65,w71,w84],[2,19,20,7,12,17,33,15,42,8,6,13,11,60,92,5,177,298,185,294,160,168,171,172,174])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w4,w29,w45,w53,w65,w82,w84],[10,3,4,21,5,6,55,9,35,14,28,13,16,7,120,34,46,31,2,79,30,243,318,217,288,0]),([w4,w11,w29,w45,w53,w65,w84],[28,21,10,14,9,5,13,16,6,55,2,23,30,33,7,34,32,185,318,223,290,0]),([w7,w29,w45,w53,w65,w82,w84],[9,1,16,28,21,18,6,14,49,7,82,13,79,34,17,46,33,133,2,93,288,331,243,176,310,332,0]),([w7,w11,w29,w45,w53,w65,w84],[9,1,4,14,16,28,6,2,20,33,49,21,30,17,32,23,133,88,329,331,245,176,195,310,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w17,w29,0xbbbb0000bbbb0000,w53,w65,w71,w84],[15,11,2,25,18,7,1,3,33,10,5,19,16,24,8,6,45,165,160,202,183,255,162,167,166]),([w29,w45,w53,w65,w71,0xffffffff55550000],[7,20,3,4,2,9,1,151,17,13,24,12,5,177,263,293,182]),([w29,w31,w45,w53,w65,w71],[9,1,14,10,12,22,5,23,4,21,33,20,43,263,280,209,208,253,0]),([w29,w45,w53,w65,w71,0xffffc0c0ffffc0c0,w84],[22,8,15,11,9,12,2,1,10,21,5,16,35,18,14,259,174,217,160]),([w29,w45,0xeeeeaaaaeeeeaaaa,w53,w65,w71,w84],[7,4,10,5,14,21,22,12,23,42,1,13,16,30,18,263,181,160,171,172,175,176]),([w29,w45,w53,w65,w71,0xfffff0f0ffff0000,w84],[11,8,15,3,12,22,23,1,9,5,10,21,16,18,14,212,174]),([w29,w45,w50,w65,w71,w84],[9,1,18,30,22,23,4,10,8,11,21,20,33,41,280,201,174,330,239,253,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([0x0000ffff0000aaaa,w29,w45,w53,w65,w71,w84],[19,2,7,9,12,22,1,17,14,21,45,23,112,5,283,177,254,160,171,172]),([w29,w45,w53,w65,w71,0xffff0000ffffcccc,w84],[23,21,85,8,28,1,12,9,80,4,5,182,177,174])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w17,w29,w53,w65,w71,w73,w84],[2,5,4,3,25,18,45,8,6,15,11,53,7,16,250,160,212,164,166,167,0]),([w29,w45,w53,w65,w71,w73,w84],[22,12,10,15,8,9,11,23,16,21,18,5,52,14,182,174,254,160]),([w29,w30,w45,w53,w65,w71,w84],[18,16,8,30,10,23,28,15,11,13,3,7,5,200,206,185,160,174,168,171,172,255,175,176,0]),([w29,w45,0xf0f03030f0f03030,w53,w65,w71,w84],[19,29,8,20,3,1,22,5,9,10,21,13,16,30,23,33,2,120,201,263,216,172,171,176,175]),([w29,w45,w53,w65,w71,0xffffaaaaaaaaaaaa,w84],[7,4,21,2,20,10,5,50,12,25,60,1,13,23,33,177,263,160,159,171,172]),([w29,w32,w45,w53,w65,w71,w84],[2,19,7,20,12,17,1,15,9,8,4,13,37,177,236,175,348,160,179,168,171,174,0]),([w29,w45,w50,w53,w65,w71,w84],[19,11,27,20,3,1,28,5,9,10,21,33,13,16,2,79,30,201,263,159,160,172,171,176,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w29,w46,w49,w53,w65,w71,w84],[15,11,8,53,1,26,14,5,2,16,3,12,6,32,13,30,196,201,216,197,183,213,207,0]),([w17,w29,w49,w53,w65,w71,w84],[15,11,8,1,25,3,5,14,16,24,12,6,32,13,30,165,201,182,162,183,167,166]),([w20,w29,w45,w49,w53,w65,w71,w84],[1,17,8,9,19,2,14,48,25,11,45,61,3,26,12,6,32,201,203,171,168]),([w2,w29,w45,w49,w53,w65,w71,w84],[9,22,1,8,2,14,16,17,69,11,13,4,5,12,6,32,87,271,280]),([w29,w45,w53,w54,w65,w71],[9,1,6,20,10,4,28,5,12,23,21,280,168,173,253,225,0]),([w29,w45,0xf0f000f0f0f000f0,w53,w65,w71,w84],[61,29,8,6,13,3,1,22,5,9,10,67,16,12,201,263,159,160,176,175])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w29,w45,w48,w53,w65,w71,w84],[2,5,7,34,20,3,9,8,18,22,11,10,1,23,4,183,328,159,160,176,175])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w5,w29,w46,w53,w65,w71,w84],[11,19,8,1,53,16,14,13,12,26,5,2,6,3,38,57,30,196,201,219]),([w11,w29,w46,w53,w65,w71,w84],[11,19,8,24,6,1,2,16,26,34,5,12,14,3,57,212,223,177,197,189,183,207,0]),([w5,w17,w29,w53,w65,w71,w84],[10,25,15,7,3,33,5,1,19,13,16,30,2,6,24,12,57,165,185,219]),([w11,w17,w29,w53,w65,w71,w84],[11,8,19,3,1,6,2,25,5,34,16,12,14,24,57,212,182,177,164,162,160,183,166,0]),([w11,w26,w29,w45,w65,w71,w84],[19,11,10,12,8,31,3,2,39,1,23,21,129,38,14,66,9,98,5,195,269,194,185,0]),([w11,w29,w45,w53,w65,w76,w84],[19,29,8,51,20,2,1,64,6,5,85,13,10,21,16,12,14,98,3,23,34,212,177,267,245,290,0]),([0x0000f0000000f000,w29,w45,w53,w65,w71,w84],[27,68,13,3,31,6,17,28,4,1,67,18,8,11,2,36,34,9,22,16,183,325,159,160,324,260,176,175]),([w11,w29,w45,w47,w65,w71,w84],[3,8,11,68,12,39,1,22,4,34,9,35,18,2,16,58,31,14,23,74,212,328,327,185,274,329]),([0x0f00ff000f00ff00,w29,w45,w53,w65,w71,w84],[11,13,2,9,8,10,1,22,6,23,18,4,277,183]),([w2,w5,w29,w45,w53,w65,w71,w84],[9,1,28,27,14,12,13,17,31,16,29,72,4,5,2,6,52,57,87,43,176,280]),([w29,0xc0c0ccccc0c0cccc,w53,w65,w71,w84],[3,7,4,14,10,9,5,13,12,1,6,16,24,2,18,168,160,173,202,184,335,294,301,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w29,w45,0xf0f05050f0f05050,w53,w65,w71,w84],[7,4,10,11,14,3,6,21,22,9,1,13,5,27,36,16,12,263,179,161,160,159,171,172,175,176])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w0,w7,w29,w45,w53,w65,w71],[2,19,7,20,10,132,12,1,8,11,16,9,44,158,13,80,23,21,33,15,17,48,43,209,175,259,310,309,308,292]),([w2,w29,w42,w45,w53,w65,w71,w84],[9,22,12,1,14,7,2,17,13,80,35,16,4,5,8,33,52,87,280,171]),([w1,w7,w29,w45,w53,w65,w71],[19,27,62,3,17,20,1,22,16,11,146,33,13,21,8,15,29,80,10,9,5,88,177,175,330,331,309,173,168]),([w8,w29,w45,w53,w65,w71],[10,9,1,6,22,20,18,17,4,23,21,263,309,175,253,231,0]),([w29,w45,w53,w65,w71,w83,w84],[18,69,22,8,9,10,23,11,1,21,4,14,294,174,338,0]),([w29,w45,w53,0xff00ff00ff000000,w65,w71,w84],[2,20,7,34,19,22,8,9,31,10,11,177,171,338,160,159,168,179]),([w29,w45,w53,0xff00ff000000ff00,w65,w71,w84],[2,20,7,34,3,5,8,22,15,12,10,23,11,177,171,346,160,159,168,179])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w4,w27,w29,w45,w53,w65,w71,w84],[2,17,9,4,8,14,12,10,13,23,5,7,3,19,101,47,43,249,160,161,172,171,0]),([w29,0xcccc4444cccc4444,w53,w65,w71,w84],[2,19,20,7,35,22,9,67,10,8,4,6,11,177,160,291,183,163,174]),([w29,w45,w53,0xff003300ff003300,w65,w71,w84],[2,13,5,8,3,1,6,28,21,18,11,9,22,4,183,230,317,168,179,176,175]),([w29,w45,w53,w65,w72,w84],[46,19,20,7,3,4,27,10,6,28,82,49,1,21,177,259,342,299,220,331,174,0]),([w29,w45,w53,w65,w71,w72,w84],[7,4,3,9,12,1,28,10,21,31,5,32,263,177,174,220,160,175,171,172,0]),([w29,w45,w53,w65,0xffff00000f0f0000,w84],[2,19,20,7,3,18,25,50,17,1,4,13,24,5,177,173,343,344,179,182])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w29,w45,w53,0xff00f000ff00f000,w65,w71,w84],[27,31,34,68,3,20,22,17,4,1,18,9,8,11,36,183,260,325,159,160,176,175]),([w29,w45,w48,w53,w71,w84],[3,7,4,14,10,5,21,34,2,22,16,12,20,168,173,299,224,182,277,294,0]),([w1,w11,w29,w45,w65,w71,w84],[19,27,22,9,39,18,59,1,2,17,21,129,12,23,47,14,10,8,5,88,195,330,175,185,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w29,w46,w53,w65,w71,w82,w84],[4,10,7,6,26,12,24,1,5,19,38,34,16,3,8,31,32,2,18,14,11,196,217,184,161,183,197,207,213,0]),([w17,w29,w53,w65,w71,w82,w84],[11,8,19,3,25,1,6,12,5,10,34,16,24,32,2,14,212,164,217,243,0]),([w17,w29,w45,w53,w65,w71,w82,w84],[4,17,12,6,3,10,35,37,36,29,7,64,32,2,54,41,14,49,243,217,260,168,259,0]),([w20,w29,w45,w53,w65,w71,w82,w84],[1,17,12,6,27,9,19,48,31,34,37,29,3,4,26,65,64,55,32,2,14,49,171,168,259,172]),([w29,w45,w53,w65,w76,w82,w84],[17,7,4,64,6,21,12,20,10,51,1,8,5,31,34,16,46,3,56,85,32,2,18,13,184,174,243,161,288,289]),([w5,w23,w29,w45,w53,w65,w71,w84],[7,4,3,17,12,14,28,1,27,36,29,16,30,18,2,6,9,10,65,56,63,52,57,75,175,263,179]),([w29,w41,w45,w53,w65,w71,w82,w84],[3,17,4,1,28,6,12,48,31,34,29,40,36,65,51,7,21,73,32,2,14,49,243,315]),([w29,w45,w53,w65,w71,0xfffff000fffff000,w84],[61,11,8,3,12,22,1,34,5,9,10,67,31,16,82,2,18,14,212,174,172]),([w29,w45,w53,w63,w65,w71,w82,w84],[3,7,60,50,4,17,12,6,59,34,36,29,65,81,32,2,16,5,41,14,49,175,168,259])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_G7x19 : List StP := [([w5,w29,w45,w53,w65,w71,w84,w85],[7,4,9,17,19,20,12,1,37,27,29,14,38,2,6,26,92,3,52,57,75,123,30,10,179,263]),([w29,w45,w53,w65,w71,w80,w84],[50,18,22,15,9,17,23,21,16,7,80,5,14,294,174,322,160,0]),([w29,w44,w45,w53,w65,w71,w82,w84],[3,42,4,12,6,83,7,17,36,27,29,1,10,81,55,76,32,2,54,41,14,288,260,168,259,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
noncomputable def stop_G7x20 : List StP := [([w29,w45,w53,w65,w74,w84],[46,19,20,7,3,4,8,10,6,51,31,29,1,21,9,177,259,268,183,242,267,174,0]),([w29,w45,w53,w65,w71,w74,w84],[7,4,10,3,5,21,12,9,1,22,31,16,46,18,263,174,161,242,160,171,172,175,176,0]),([w5,w20,w29,w45,w53,w65,w71,w84],[7,17,9,61,12,14,48,31,45,37,29,1,27,19,2,6,3,4,26,65,56,57,43,171,263,179]),([w11,w20,w29,w45,w53,w65,w71,w84],[7,17,9,19,2,6,48,1,34,12,14,3,26,78,64,70,55,57,47,49,212,203,202,171,178,177,280,168]),([w23,w29,w45,w53,w65,w71,w82,w84],[7,4,12,6,3,17,1,28,18,16,27,36,29,9,10,65,51,63,55,32,2,54,14,288,177]),([w5,w29,w45,w53,w63,w65,w71,w84],[3,7,4,17,60,50,12,14,59,28,27,36,29,2,6,65,81,57,16,5,75,41,43,263,174])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
noncomputable def stop_G7x21 : List StP := [([w25,w29,w45,w53,w65,w84],[20,2,19,7,3,8,12,17,1,4,13,28,9,5,177,173,244,270,179,182]),([w26,w29,w45,w49,w65,w71,w84],[11,19,8,1,20,2,12,3,31,5,9,13,16,66,90,46,97,39,18,30,190,269,191,271,0]),([w29,w45,w49,w53,w65,w71,w84,w85],[7,19,9,17,15,2,14,25,8,1,11,20,26,4,92,3,12,6,32,123,10,283,179]),([w29,w45,w47,w49,w65,w71,w84],[8,11,68,3,20,1,2,4,12,22,9,33,30,23,35,74,82,39,18,16,201,324,325,326,271]),([w1,w29,w45,w49,w65,w71,w84],[19,27,22,9,14,18,59,1,2,10,21,33,13,5,23,32,47,39,62,240,330,175,0]),([0xa0a0aaaaa0a0aaaa,w45,w53,w65,w71,w84],[2,19,7,14,3,45,9,22,1,12,10,21,5,23,177,168,173,182,258]),([w29,w45,w55,w65,w71,w84],[9,1,39,18,20,23,4,22,125,11,21,104,280,168,174,349,195,238,253,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
noncomputable def stop_G7x22 : List StP := [([w29,w45,w53,w65,w71,0xffff8888ffff8888,w84],[22,12,21,11,7,9,16,10,23,1,18,5,27,14,182,174,181]),([w29,w45,w52,w53,w65,w71,w86],[19,7,2,43,34,3,40,11,22,12,10,72,4,23,21,8,15,5,37,80,29,177,175,338,173,168])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x22_ok : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
noncomputable def stop_G7x23 : List StP := [([w7,w29,w46,w53,w65,w71,w84],[16,18,14,11,1,2,8,15,17,3,26,200,210,177,189,201,0]),([w7,w17,w29,w53,w65,w71,w84],[18,1,9,14,4,8,2,25,16,15,17,24,248,177,253,164,185,0]),([0x4444cccc4444cccc,w29,w53,w65,w71,w84],[7,20,3,4,9,2,1,12,13,24,52,17,5,263,177,160]),([w29,w45,w53,w65,w75,w84],[64,1,6,18,20,23,4,10,8,28,126,21,3,41,280,161,174,294,253,297]),([w29,w45,w53,w65,w71,w75,w84],[25,18,8,15,10,23,11,28,1,21,16,3,48,14,294,174,161]),([0x55550000ffff0000,w29,w45,w53,w65,w84],[9,1,6,20,4,17,22,2,10,23,21,41,263,280,161]),([w29,w45,w53,w65,w71,0xffff0000ffffaaaa,w84],[7,9,4,10,2,22,11,21,18,20,1,23,48,16,85,13,174,184,161,176,160,159,179,168,171,172,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x23_ok : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
noncomputable def stop_G7x24 : List StP := [([w29,w46,w53,w65,w70,w71,w84],[18,69,26,2,50,19,3,11,196,210,177,235]),([w17,w29,w53,w65,w70,w71,w84],[18,69,25,50,2,1,24,11,248,165,177,253]),([w29,w40,w45,w53,w65,w71,w84,w86],[3,4,22,11,30,21,6,80,2,7,15,1,12,9,27,23,70,62,86,43,14,17,160,176,294]),([0x3300ff003300ff00,w29,w45,w53,w65,w71,w84],[12,11,22,1,9,14,10,13,23,27,6,18,4,277,171,233,160]),([w2,w4,w29,w45,w53,w65,w71,w84],[9,12,28,23,14,50,17,13,16,8,10,4,5,7,33,55,47,87,43,280,171,319]),([w29,w45,w53,w65,w71,0xffffffffff000000],[7,20,3,4,155,9,28,12,21,10,17,23,177,263,338]),([w29,w45,0xf0f0f0f0f0f00000,w53,w65,w71,w84],[7,4,20,3,6,15,22,9,8,2,1,10,21,5,13,263,177,179,160,159,171,172])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x24_ok : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BL stop_G7x4) (BN (BL stop_G7x5) (BL stop_G7x6)))) (BL stop_G7x7)) (BN (BN (BL stop_G7x8) (BL stop_G7x9)) (BL stop_G7x10))) (BN (BN (BN (BL stop_G7x11) (BN (BN (BL stop_G7x12) (BL stop_G7x13)) (BL stop_G7x14))) (BN (BL stop_G7x15) (BL stop_G7x16))) (BN (BN (BN (BL stop_G7x17) (BN (BL stop_G7x18) (BL stop_G7x19))) (BN (BL stop_G7x20) (BL stop_G7x21))) (BN (BN (BL stop_G7x22) (BL stop_G7x23)) (BL stop_G7x24)))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x5_ok) (LL stop_B stop_W stop_I6 stop_G7x6_ok)))) (LL stop_B stop_W stop_I6 stop_G7x7_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok)) (LL stop_B stop_W stop_I6 stop_G7x10_ok))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x11_ok) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x12_ok) (LL stop_B stop_W stop_I6 stop_G7x13_ok)) (LL stop_B stop_W stop_I6 stop_G7x14_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x15_ok) (LL stop_B stop_W stop_I6 stop_G7x16_ok))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x17_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x18_ok) (LL stop_B stop_W stop_I6 stop_G7x19_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x20_ok) (LL stop_B stop_W stop_I6 stop_G7x21_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x22_ok) (LL stop_B stop_W stop_I6 stop_G7x23_ok)) (LL stop_B stop_W stop_I6 stop_G7x24_ok)))))
noncomputable def stop_G8x0 : List StP := [([w29,w45,w53,w65,w71,w84,w85],[7,12,4,14,23,9,60,17,21,8,6,15,11,92,3,10,177,300,299,298,202,301,160,168,173,0]),([w23,w29,w45,w53,w65,w71,w84],[20,19,2,1,6,8,3,22,18,9,4,10,17,63,15,177,280,311,253,294,0]),([w29,w45,w53,w65,w71,w84,0xfffffffff0f0f0f0],[7,20,3,4,9,6,1,18,29,13,24,47,2,17,177,263,321,339,299,160,0]),([w14,w29,w45,w53,w65,w71,w84],[9,1,30,16,22,21,6,12,44,29,23,17,20,62,280,263,177,229,160,253,0]),([w29,w45,w53,w62,w65,w71,w84],[22,8,9,12,11,10,14,1,4,23,31,19,20,15,16,263,172,230,299,280,182,161,160,176,0]),([w6,w29,w45,w53,w65,w71,w84],[22,8,12,17,23,9,1,15,20,11,6,3,7,5,67,18,69,250,277,172,263,280,299,161,160,159,176,174,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([0xaaaaaaaa00000000,w29,w45,w53,w65,w71,w84],[20,2,19,1,8,6,3,22,12,9,4,17,92,10,15,177,280,256,253,294,159,160,168,172,173,184,201,0]),([w0,w29,w45,w53,w65,w71,w84],[2,19,20,7,12,8,9,60,10,1,13,15,3,17,63,161,176,303,184,201,306,183,200,160,159,168,173,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([0x8888888888888888,w29,w45,w53,w65,w71,w84],[23,21,85,112,12,3,25,7,13,4,15,11,177,160,184,180,159,183,185,168,173,0]),([w29,w46,w53,w65,w71,w84],[12,4,14,10,2,24,26,11,7,13,19,5,1,8,6,15,3,159,177,197,0]),([w17,w29,w53,w65,w71,w84],[2,4,14,17,35,7,3,25,6,10,13,11,8,19,1,15,41,177,162,160,159,0]),([w17,w29,w45,w53,w65,w71,w84],[35,33,10,21,3,25,2,11,13,5,6,15,160,177,159,185,162,250,202,253,168,172,173,175,182,0]),([w26,w29,w45,w53,w65,w71,w84],[19,20,7,12,17,3,8,31,6,1,13,11,9,15,2,94,5,177,263,186,185,266,159,160,183,0]),([w29,w45,w53,w59,w65,w71,w84],[7,4,10,14,22,37,6,5,1,23,21,13,94,3,38,263,200,177,170,160,172,175,0]),([0x0a0a0a0a0a0a0a0a,w29,w45,w53,w65,w71,w84],[20,17,7,4,37,28,6,1,12,13,3,2,66,263,177,241,265,159,160,172,183,0]),([w18,w29,w45,w53,w65,w71,w84],[7,4,14,17,44,6,3,15,8,23,9,38,1,13,5,11,66,200,177,263,169,262,160,184,175,179,0]),([w27,w29,w45,w53,w65,w71,w84],[2,13,7,4,17,6,9,8,42,12,5,15,11,19,10,1,177,172,249,212,160,159,168,173,184,0]),([w20,w29,w45,w53,w65,w71,w84],[1,2,14,17,31,9,8,48,42,45,11,21,6,12,61,172,202,177,280,178,203,160,168,173,0]),([w28,w29,w45,w53,w65,w71,w84],[61,38,11,23,8,3,1,9,14,22,20,24,51,45,5,263,177,255,182,159,160,172,0]),([w29,w45,w53,w65,w71,w76,w84],[7,12,4,10,11,25,23,8,22,85,21,15,1,51,41,200,177,263,279,181,212,160,175,174,0]),([w3,w29,w45,w53,w65,w71,w84],[2,19,7,14,10,25,12,8,45,5,1,4,22,6,15,20,118,11,177,263,254,285,183,160,159,201,174,0]),([w21,w29,w45,w53,w65,w71,w84],[8,15,2,11,3,18,1,9,20,5,10,22,24,118,13,263,177,206,202,284,160,175,294,0]),([w29,w40,w45,w53,w65,w71,w84],[28,21,6,44,13,12,9,5,2,22,18,15,16,11,160,201,263,159,312,202,253,161,176,175,0]),([w9,w29,w45,w53,w65,w71,w84],[10,33,22,9,4,5,27,12,2,40,13,19,7,23,102,6,18,263,160,301,314,253,161,159,172,176,175,184,202,0]),([w29,w41,w45,w53,w65,w71,w84],[12,9,14,17,22,6,11,2,4,18,15,1,21,73,16,315,160,202,183,280,299,182,185,0]),([w29,w45,w47,w53,w65,w71,w84],[3,7,14,10,34,22,11,12,8,4,68,38,20,9,1,36,16,172,212,299,211,280,185,161,168,160,173,176,0]),([w10,w29,w45,w53,w65,w71,w84],[3,7,5,14,10,6,36,13,12,21,28,4,38,72,263,172,250,299,280,161,159,160,176,0]),([w29,w45,w52,w53,w65,w71,w84],[37,40,6,12,20,4,23,10,22,72,17,8,47,15,280,200,179,177,227,168,160,173,0]),([w1,w29,w45,w53,w65,w71,w84],[19,27,20,3,18,22,10,1,6,59,13,9,21,8,15,2,62,5,177,263,185,320,341,160,175,299,0]),([w29,w45,w53,w63,w65,w71,w84],[60,50,59,34,9,20,2,4,10,1,11,21,15,175,172,200,177,234,294,160,168,173,0]),([w2,w29,w45,w53,w65,w71,w84],[9,1,12,14,23,22,8,6,16,69,4,5,10,87,280,177,319,301,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w29,w44,w45,w53,w65,w71,w84],[42,83,6,3,21,2,20,17,7,16,8,11,10,76,15,280,160,177,202,294,159,168,172,173,185,0]),([0x00000000cccccccc,w29,w45,w53,w65,w71,w84],[23,21,33,28,12,9,13,1,17,50,4,6,15,11,7,10,22,99,177,160,323,299,182,168,173,301,185,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w29,w42,w45,w53,w65,w71,w84],[22,67,80,35,9,16,2,7,14,10,1,8,33,52,18,30,263,160,316,202,212,161,159,176,175,294,0]),([w29,w45,w49,w53,w65,w71,w84],[22,8,15,11,9,2,1,14,10,21,16,20,12,6,32,30,263,324,216,182,201,294,161,160,176,175,0]),([w5,w29,w45,w53,w65,w71,w84],[3,7,4,17,14,9,1,12,13,5,19,16,30,28,2,6,38,52,57,18,263,219,201,333,185,161,160,175,176,0]),([w11,w29,w45,w53,w65,w71,w84],[22,8,15,11,9,1,2,10,6,21,16,12,14,57,173,168,328,223,182,184,301,294,161,159,160,172,176,175,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w4,w29,w45,w53,w65,w71,w84],[28,23,21,10,18,14,9,16,13,8,11,5,30,160,263,200,174,159,185,317,161,176,175,0]),([w29,w45,w53,w65,w71,w82,w84],[3,7,4,10,6,5,21,12,9,22,1,16,38,8,32,2,18,54,14,11,263,260,217,184,301,161,160,175,176,0]),([w29,w45,w53,w65,w70,w71,w84],[25,18,50,69,23,21,28,14,10,17,20,33,11,43,263,280,177,235,253,160,0]),([w29,w45,w53,w65,w71,w84,w86],[2,19,7,3,6,22,12,11,8,30,1,15,4,9,43,14,177,263,322,338,299,174,160,175,0]),([0x00000000ffff0000,w29,w45,w53,w65,w71,w84],[8,22,12,15,9,23,1,17,30,14,11,34,5,93,177,263,347,182,160,172,0]),([w7,w29,w45,w53,w65,w71,w84],[9,1,18,14,22,4,23,11,16,33,8,15,93,280,263,200,177,237,160,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BN (BL stop_G8x2) (BL stop_G8x3)))) (BL [])) (BL [])) (BN (BL stop_G8x4) (BL stop_G8x5)))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok)))) levelEmpty) levelEmpty) (LN (LL stop_B stop_W stop_I7 stop_G8x4_ok) (LL stop_B stop_W stop_I7 stop_G8x5_ok)))
noncomputable def stop_G9x0 : List StP := [([w29,w45,w53,w65,w71,w84],[3,7,12,4,14,10,23,11,22,21,6,13,9,1,8,16,18,15,172,159,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (13812539983041376512 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xbfafffeebf0fb100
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
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 12 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨8, by decide⟩
    let r1 : Row := ⟨10, by decide⟩
    let r2 : Row := ⟨26, by decide⟩
    let r3 : Row := ⟨30, by decide⟩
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
  omega

def witness : Circuit := ⟨[⟨.or, [0,1]⟩,⟨.and, [6,5]⟩,⟨.or, [7,3]⟩,⟨.or, [7,4]⟩,⟨.and, [0,2]⟩,⟨.not, [6]⟩,⟨.or, [10,11]⟩,⟨.and, [12,8]⟩,⟨.and, [2,4]⟩,⟨.not, [14]⟩,⟨.and, [15,9]⟩,⟨.or, [16,13]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_128690__k12

theorem PEqualNP.Outside.V_meta_128690__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13812539983041376512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13812539983041376512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128690__k12.LB.upper, PEqualNP.Outside.V_meta_128690__k12.LB.lower⟩
