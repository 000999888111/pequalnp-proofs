import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126389__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xcccc0000aaaa0000cccc0000aaaa0000cccc0000aaaa0000cccc0000aaaa0000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf0f0aaaaa0a00000f0f0aaaaa0a00000f0f0aaaaa0a00000f0f0aaaaa0a0
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xcccc303000000000cccc303000000000cccc303000000000cccc303000000000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xcc0000ff00000000cc0000ff00000000cc0000ff00000000cc0000ff000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0f0ff00f0000000f0f0ff00f0000000f0f0ff00f0000000f0f0ff00f000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xcccc3030aaaa2020cccc3030aaaa2020cccc3030aaaa2020cccc3030aaaa2020
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xcc0000ffaa000000cc0000ffaa000000cc0000ffaa000000cc0000ffaa0000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf0f0ffaaf0a00000f0f0ffaaf0a00000f0f0ffaaf0a00000f0f0ffaaf0a0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xcc3030ff00300000cc3030ff00300000cc3030ff00300000cc3030ff003000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xcc3030ffaa302000cc3030ffaa302000cc3030ffaa302000cc3030ffaa3020
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_51
def pairsG : List (Nat × Nat) := [(1, 17), (3, 19), (16, 17), (49, 17), (18, 19), (18, 50), (34, 50), (35, 51), (48, 50), (49, 51)]
def r1sG : List Nat := [1, 3, 16, 49, 18, 18, 34, 35, 48, 49]
def r2sG : List Nat := [17, 19, 17, 17, 19, 50, 50, 51, 50, 51]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [54087111479569]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000f0000000f0000c000c000c000ca000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf233c3ca8b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83fffca9f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(1, 5), (1, 17), (4, 5), (4, 36), (16, 17), (49, 17), (20, 21), (53, 21), (32, 36), (33, 37), (52, 36), (53, 37)]
def r1sG : List Nat := [1, 1, 4, 4, 16, 49, 20, 53, 32, 33, 52, 53]
def r2sG : List Nat := [5, 17, 5, 36, 17, 17, 21, 21, 36, 37, 36, 37]
def mpG : Nat := 0xfff
def pool6G : List Nat := [58502639060229]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9f0353f5531db19e4b506e33003f90fb
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11001100110011880088008800880000000330033cc00cc0088008b3003300000000cc000000cc00030003000300030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4464445422c46884
  | 5, 0, 0 => 0x4454
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x55caa305ffa3fa0cf0ccc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x508af70f7ffff080f2fcd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(4, 36), (18, 50), (22, 54), (32, 36), (34, 50), (38, 36), (52, 36), (38, 54), (48, 50), (52, 54)]
def r1sG : List Nat := [4, 18, 22, 32, 34, 38, 52, 38, 48, 52]
def r2sG : List Nat := [36, 50, 54, 36, 50, 36, 36, 54, 50, 54]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [41945022080036]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x52b47db62326961a
  | 4, 0 => 0xf5222b96956f51b886e9c2f87bb06986359d7af430dc39480ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa000000014001400140014000000002a802ad00050000000008800880000000154000001540002a002a0000000044004400440044
  | 0, 1 => 0x14001400140016a002a002a002a11001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x24332103
  | 4, 0, 0 => 0x720a4729047260472404726847263426054
  | 5, 0, 0 => 0x72604
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe2e501ee02c346bc0b6
  | 0, 1 => 0x11abdf49
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeed002ede5b96fff96
  | 0, 1 => 0x112ffc69
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 6 := S_54.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(8, 24), (10, 26), (16, 24), (18, 26), (18, 50), (56, 24), (58, 26), (34, 50), (48, 50), (58, 50)]
def r1sG : List Nat := [8, 10, 16, 18, 18, 56, 58, 34, 48, 58]
def r2sG : List Nat := [24, 26, 24, 26, 50, 24, 26, 50, 50, 50]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [64021757171736]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 4
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbf2337e88d285dd77e91241139c16ddc
  | 4, 0 => 0xd800ff35d2fd553f9fdde4f387ff54455f4bd11c30f56f512ed1435e1d5f388d1bd657a30d863f3a
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000014100000141000028280000000000050000000500000080808080808080941400001414000282028200000000500050005000500
  | 0, 1 => 0x101010100000000080808080808080d0405040504050400a000a000a000a00000001414141400028280000282c04000004040000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x7483760354332103
  | 4, 0, 0 => 0x720e47203472084720d4250347243472c04723b4203a470394
  | 5, 0, 0 => 0x72034
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8278d8260b6b7cb8263
  | 0, 1 => 0x2c0496fb6701f20e58
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe43ffe406ff6bffe406f
  | 0, 1 => 0x390097ffe406f003da
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 6 := S_58.noCircuit

def isoMv_60 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 5), (1, 17), (3, 19), (4, 5), (4, 36), (7, 5), (7, 23), (16, 17), (49, 17), (18, 19), (18, 50), (20, 21), (53, 21), (22, 23), (22, 54), (32, 36), (33, 37), (34, 50), (35, 51), (38, 36), (52, 36), (39, 37), (53, 37), (38, 54), (39, 55), (48, 50), (49, 51), (52, 54), (53, 55)]
def r1sG : List Nat := [1, 1, 3, 4, 4, 7, 7, 16, 49, 18, 18, 20, 53, 22, 22, 32, 33, 34, 35, 38, 52, 39, 53, 38, 39, 48, 49, 52, 53]
def r2sG : List Nat := [5, 17, 19, 5, 36, 5, 23, 17, 17, 19, 50, 21, 21, 23, 54, 36, 37, 50, 51, 36, 36, 37, 37, 54, 55, 50, 51, 54, 55]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [36512172541201]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 1
  | 4 => 65
  | 5 => 395
  | 6 => 270
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf211931c
  | 4, 0 => 0xfeeddf2cfc67fe66fad9d399f5010e1bec9081c2ebc3ec62e9bc7383e7fe3b34e748426be6696053e3de049fe12120fcdffee268dab141c9d1ea93e6b796c5d5b47b24c5b0161aadad05913baaf5283b9ddd4626976ef3ec9655a8e495bc9251949156e78c4afeea893c51ec8924a98c8628fa6185c70e4582d6100b7f59d3227e6b99c47caeee9c7849e484744aa2d76f9e9b026e93fe206cb0887e6b918e86672c846e6689670f66110ffd5d3a09f75637f3b254f3afe7538423934b798c824a973ae64544f2cd41504007403b134d3cdd780632a609c230d0640f2de80ba92b610c981e463aae1df4a7951a5363b10ba2d2df097593bf061430800100f508
  | 4, 1 => 0xffed0f11
  | 5, 0 => 0x276703692697b0652506b806246d29ac24509fab2352f7d622e3b4b822b257692242489f219395b82156cddc20f304641feb95931ee0c0671c8dfa4c1c4613f71c32628018ba3fef1859b94d1816d9c11635af2f1587127d152e2ee214c7870c149089bf13e894e413478ea812d813e81250335511a12de6114f0cab113c3c0a1126443011220865111a234f10f1d9f410d7a64f1079fe4c1045b34c0f7698f60f31ae2c0efcb8350ee284900e2b181e0dfcb2c70df494e00ddbac030dcdc9120db2c10c0d751e1b0c8ccfdc0b118ede0acd7cd70a5525c508f96f7a07918c1e053b4b06033abe2902cb34ce027e50a6016c8caa015ba87a0100f50800759248
  | 5, 1 => 0x4c4df8154bfce4de4be3df164bb4cb0d4bb0fb6a4b68e9c74b4210cc4afacc474a466e4449a574a349369afb49037d5a48458b0144ada5b141ec5c9c418c2a684039e5c23fa1f40a3f5cda3b3e4624383afd143e3a92b1393a2283d139cbf56d3981935738d56caf378c71983769284f372c2e6637167450362da72135c733cc35299575351c893f34a4322d345eddf3340cf77634007f4833ce931f336e46d23354132d333cb85532c7244e32a609c23022aab130046dee2f6989072eb3352e2e297cdd2d64002b2d33c0022c1f76d02bcc0d812b66a2db2b29f6f32b08f2162aee4bc929d624bb29b23944282aa73528182a3227b801ee27ab56cf2781370e
  | 5, 2 => 0x7a671a4f79b8b4e87902bc1f77c8838876e44489768e2ffe76769ce67673fc597632796f73f5b8607138746770b27d536f5367036f4493926ed98ef06e2de41c6dce96f16b6c3f126a6000596a1087d6695c9b0368ce95696798c3196668932b6570fa22653626a36511c49064f790eb64c23269643b27d263bfaffd621dbcb86203891361d88b5c60b103f76096229e601e2a465fc4b3415f214d135ee665c65e1d9f875cd57d615cbb49bc5cb136db5bfe00355a72ec2458afd57c588a3b3b5699af97565f6d4f54bd32e8542531235337137652db389652bebc645275198451fa6337518c533e512c1e6d50b9002b4ec72d034e7f13324d898bc84cfe128c
  | 5, 3 => 0xa9fff9b7a954bc1ca8984e99a68f903ba59acd1aa55d752da545cccda542467ea52812d9a44d22f0a43124d9a331f4f4a2932d08a1e83186a1cf9611a0dd3c66a07d0caea05a0de69fbe7ab59f1de9619f04e3999c35d3f49ba0737899d910539840c57f97ceaa34956c00ba9522cdfe94cf060b942510a293c15aaf93b6334592bb6ebc91b5898691716ac490fa47ae908ca1dc906bc6188fc0068a8f0f97828ea467df8e8a343a8c2797c48aad761b897b2ed488e957fc88079831877fe27686aba873856536c484536ba980587cbb800895367fee61917fe9b5387eef005c7e4afb767e1bb6187cc9b6c57c3c4dbb7bb13ab07ba16b767b8737d17ad90671
  | 5, 4 => 0xd4437ad0d30ab9bbd2fdc38cd21004dfd1e60b74d14c2529d09c4806ce44a528cdd1ffe1cd81015ccd62e453cc373deecbcc2c7ccadac58bcad0e089ca0faffdca05490cc96cf5c9c92a959fc7e1002bc50a3a1dc4dabf2bc3d381d6c3cb1af8c346c10dc281578ac237fb6ec16f853cc0912a16c039702bbe8d4395be4b4200bdd0d1aebd32e6f4bd24aec9bc304ad7bbc0772cbb73dd54bb482cd5ba76c079b9fe6967b8bd9636b7690a9eb7342142b6db6cacb59fecddb5940d4cb4249f94b3d2087ab2425196b1ddb592b1992bcfb17ef82ab04c966faffe97e0af136d6dad9df2a7ad8eb27eacc9b5b0abb3c16dab998dc8ab49fdafaad41116aa405760
  | 5, 5 => 0xfba6b2a3fb8ceb16fb652f28fad9d399fa688745f9511169f92cf392f8d8ba57f8b95f8cf88ff6e7f8634b01f849175cf7d72b3af75bdc30f58f129df5389473f4545574f3fe40e9f3f6ec0af3e6add1f2076a75eff7c41aee0ddd60ed0473edeb9b8b93ea309744e9e6352ee9bc7383e8c59e09e88d053de771acb6e767e305e71f098be6e5e339e6d2fbfde68899e7e5b4682ce59b5ebbe5812b16e3f56fcde30ca29ee2a6378ee293d7ffe23dc374e2238fcfe21b80ede0481604dfc9f90cdf4b38d1df489c47df327a03dcab91a3db37d54ddb2fc1aadb289cb4da84f07fda28e532d95071c6d8f46de0d6cab792d68de46bd5973cbdd4d85529d48f63c8
  | 5, 6 => 0xff7631a3ff74a49aff541501ff2ada7bfe6b0232fdf2210bfd17f701fd0193fbfc792f15fc3a23a1fbc0e648
  | 6, 0 => 0x37b848e4379e153f36a95e29355327d82f7892332e91394b2e297cdd2d0dfcc72c7c9cd62c1af6ec2bb2598e2afc17e62aa13bac2a28e49a284bd6bb2823286127b801ee26f831bc25dd97ca25cd91e924ee3b74236d2b7b2352f7d621ce839f2182bb76216887d120c65b701e286fb21bda94ab1b58d5fa183709d6180b7bd417fcb753161751111570480014a6b23413d1ffbe13c0a56113a671bc12c3ee3b12b9b5ca128b312f124ff59f1249c6e81212acb9111a234f10aca41e1085cab80ffabc5e0eb786d90eb15ea20deaccb50d4f08d70728131f04e9a55003de45710322b61c02faf5b5029f703e027e50a60211824901e5f44700d1709f0096414b
  | 6, 1 => 0x6c5436476beba39968c866b2685077d168111a2b67d5ee4e67d0cec265b2af3a659c91b3656acb6b64b37ee464b2f19363cc237f63a4733163069edd60db804460769a7160480247602887c15f214d135f12804e5c4907235bb4e5075acf0d6c5a3bd4ed59a155e6595aa6a757adc6a0571f52dd568436f9566a03545643ba9f55bbd1f453f2752253a251f4535d14a65246f923511544f25010f0714f577b814f3d47dc4f2bed7f4ec72d034e181c254bfce4de4a1274d949a9e39045e4ebd642749a46416dcc4a40c6c3393f9a6a393f1df3553e5066413e3a45a53d22f5d73d08c2323c7becc63c61b9213c505ec43c111c863c031f573afeb71c3a140ce9
  | 6, 2 => 0xa96ded2ca93cb40fa8dcd677a6560e16a542467ea52812d9a27b84a8a0dd3c669f1de9619ee141ed9d71095a990c61559553dd509519b073941ee1eb9367956492bb6ebc928aab7391225c20910e8eb58ffb421a8fd40b788f1cbef18f028b4c8da17df38d251d198cef5f288c2797c48b2f61f28a68fb8787ac81338603f16f856379f18544b8f784f7d11f84d010b882112b2681b23dce811e803b80acfaac8092c7077f13f05c7e36a1b87df95a5e7dc654b37dac210e7cb261947b1e66d67ad9067179ebcb4579d197a0792c266a77e734e476e44489768e2ffe7673fc5974ef882274e14ff774c71c52744373fa7323910272c2b7ec6ed249926e98fec8
  | 6, 3 => 0xece08e9dec2d65d8ec090fb3e9d907e1e9a5e9c5e982f356e9576554e55b1352e540dfade537f148e4937828e3e7d248e2ec55e1e2e69821e114841ce0ad8e9cdf4b38d1de1e2226dd9e58cadc488484d887ca38d6b52038d52a2ef1d48a524cd3806238d3461684d32be2dfd071de20cdd1ffe1cb3f5396c97b5766c96cf5c9c8be71d0c305b3c9c1bbf05bc1896d32c16b656ac01d9fcdbfb70f65bf413fccbef1a836be98f3a0be4f6e8cbde63789bc1842cabb2ae187baf1d345ba2e0454ba154586b9c2216cb9319cd1b8bd9636b863c4dbb7ac7854b7342142b710b62fb5e40242b5571363b3498c44b1f9781cb04c9815afbb20acaeadde77ac3a71be
  | 6, 4 => 0xff793b59ff1c5b1cfe1726e6fc6a46dffc39995ffbd5cfe7f903eb6ef8c743faf7197b69f0f1c6abf0ed9ce9f06aea94efc3e183edb8bde4
  | 7, 0 => 0xfc6186b5f903eb6ef7570b67d8f9f269d1cd36f1bf98b147bef1a836ba2e0454a5e2e6eba3f876e69661eed3963660d182092a6e67d0cec25ed8739955bbd1f44bfce4de27b801ee236d2b7b2352f7d61249c6e811927a610893e0840322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aaff00ff00cc00ccff00ff00000000ff000000aa0000f000f000a000a0ff00f000aa00a0ff000000cc0000cc00cc00cc00cc
  | 0, 1 => 0xff00ff0000ff00f000000000aa00aa00aa00a0f000f000f000f033003300220022ff000000ff0000fa00f000aa00a0f0000f00f0000f
  | 0, 2 => 0xff005500ff55005500550055ff00ff00aa00aacc00cf00cc00cfcc00cc00dd00dd00000f0055005faa00a000aa00a033003000330030
  | 0, 3 => 0xf000f0000f000f00000000ff00ff0000ff000000fff000f000f000a0f0000000f0000033003300330033ff0000000000ff0f000f005f005f
  | 0, 4 => 0xcc00c000880080ff00f000ff00f0ff00ff0000000faa00af00aa00afff00ff00aa00a0fc00fc00a800a8ff00fc00000000aa00a800aa00a8
  | 0, 5 => 0xcc00cc00880088cc00c000cc00c0ff00000000000000000f00ff00ffcc00cc00ff00ccff00f000ff00a0fc00fc00ec00ecff00fc00aa00a8
  | 0, 6 => 0xff00ff00ff000000000000550055ff000f00ff000f00000f0000000ff000f000e000e0cc00cf00cf00cf33003000300030ff000000fa0000
  | 0, 7 => 0xff00ff000000ffcc00cc00c000c0ff00fa00aa00aaf000ff00f000ff0000f0000000f0f000f0000000f0ff000000ff00550f000f000f000f
  | 0, 8 => 0xcf00cf00cf00cf03000300030003cc00cc000000ccfe000000fe0000ff00fc00ff00fcff00fc00f000f0fc00fc00fc00fcfa00fa00aa00aa
  | 0, 9 => 0xff00f000fc00f055005000550050cc00cc00ff00ffff00f000f000f0f000f000000000fe00fe00aa00aa00000000aa00aaff00cc00000000
  | 0, 10 => 0x550055005500000000ff00f0f000f000f500f5af00af00aa00aacc00cc00c800c8ff00aa00aa00aacc00fc00cc00fcff00ff00f000f0
  | 0, 11 => 0xff000000ff00ff00000000ff0000fc00fc00000000fc000000fc0000fa000000fa0000ee00ee00ee00ee0000ff00000000aa000000aa00aa
  | 0, 12 => 0xf000f0ff00ff00fa00faf000f000ff00f0ff00ff00fc00fcff00ee00aa00aa000000000000ffff00f000fa00f0ff00fc00fc00fc
  | 0, 13 => 0xfc000000fcff00cc00cc00ccff000000ee0000ff00fa000000000000ff000000aacc00cc00cc00880000ff00ff00fff000f000ff00ff
  | 0, 14 => 0x33003300300030ff00aa000000000f000f000a000a05000500550055a000f000a000f000000300000003fe00fe00000000aa00ff00aa00aa
  | 0, 15 => 0xff00ff00ee00eeff00ff00ff00f000000000330033fa00fa00000000fe00f000fe00f0ff00aa00ff00aac000f000c000f0cc00cc00cc00c0
  | 1, 0 => 0xff000300ff0003cc00c800cc00c8a000a000aa00aa00000f000f000fee00ee00000000ff000000f00000000000000f000fcc00cc00cf00cf
  | 1, 1 => 0xff00ff00ff00ccff00cc00ff00ccaa00ff00aa00fffa00fa00fa00facc00c000c000c088008800aa00aaff00f000ff0000ff00ff00ff00aa
  | 1, 2 => 0xfe00fe00fe00fe11001100110011fc00fc00cc00ccff00ee00ff00ee0f0000000f000005000500050005fc00cc00fc00ccfa00aa00fa00aa
  | 1, 3 => 0xee000000ee000000005500000055ff00fa00ff00fa00003300000033cc00ff00cc00ffff00ff00f000000f000f00000000aa00aa00ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201003
  | 4, 0, 0 => 0x190c00074050400184050300174050a1610415050a104050a1407405040c134050a00124050a111040c00070f40e0a000d405040c0b4050a09004050800074060403004050403004
  | 4, 0, 1 => 0x210a00204020a001e40502001d4050a141140a1f0007405021b0040504031a40a07101e40507101d405020a1a4020e0a0040e00111d405041c0040e0a071040e1b001140e0a111a4
  | 4, 0, 2 => 0xa14071e40514071d405042900405280a0040e0a1407405020a274152601004250a140740502040040e0a00204050a14244050a14164230e0a00415050a1440403001e4050422004
  | 4, 0, 3 => 0x5020a2e405043300405020a004050a320740504032f4050a07314050a07104053003004042d0300405020a2f40e0a2e114020a2d0040a00112c4150a0c2b4210a00114052a04004
  | 4, 0, 4 => 0x6020a004
  | 5, 0, 0 => 0x260e0a0016505390c0007505071a381d5052600111d51505260a1a515260e0a005250a0c00075060a0c0036537262d00075210a0c0007505260a07105050a0c003650535000734505261b0011500050403004050a0c2e165
  | 5, 0, 1 => 0x153f0c001d5050c3e071d50e0a0c000750a071a381e50c071a1d1e5053d260a00515050400385260a00111e5053c00073b5050a2f07385050c2f071d505260a161a500071d3b1e515050a1c005053a00071d5050e0a00115
  | 5, 0, 2 => 0x52a0a000750544410007505430a00115372d410007505261b001650a0c3e071e50e0a0c2e07505420a0007515040c001e50526020a0050a0c2f071e51505261b005050a4140005050a29000750a0c00072c5050a3e07385
  | 5, 0, 3 => 0x50c2e071d505300c000754c0a4b0007515050a031a5260a00161e5050c00071d5260e0a071a50007381d1e5050a4a0c0050a0c1a1e49515480a0c00515260a001e5052600161d5050a4707465150526001d5050c45071d5
  | 5, 0, 4 => 0x5520a0c005050a510007505430a00165500a4b3e0750a0c2e071e505261b071a505040c2f07505350a00165260e1b000751505430a005054f0a00075050a0c004e5150a0c4d0050a0c00071e51505350a005050a2e07385
  | 5, 0, 5 => 0x260a00075650526071a1d5260e00071d5050a550007543210a000752305260a005150a41001e50a00381e4950c001d1e49506520a0c005054100161d500050a14074374c2d00075050a0c00545150541001d515050a0c535
  | 5, 0, 6 => 0x5350a071a50a2d400c00505040c5a0053f0c00075950a0c00581e5150a03001e505260a0020505260a3e075260a071a1e51505260400505260a2f0750a0c2b071e50a4100161e515050a22005150503001d5050a0c00575
  | 5, 0, 7 => 0x1505020a00505260a000750a2d030007505260a140751505044100505600a000752600071d1e5150a2d0c1a5050a14000755f0c00075e5500a5d0007505435c0007505265b0007506040c00075430e0a00075261b00071e5
  | 5, 0, 8 => 0x640a5d00075350a00071e505630a0c005054300071d5050a0c111a5050a2e073450e0a0c0011515050403005053500071d52d0c0007625050a032f075050a4b00115050a0007345050a140734515056104005050a4100205
  | 5, 0, 9 => 0x15050c2f1d515050a003b505610a000751505390c005370c000769505440c00075372d0c000750a6800076754100071d1e5150a2d00385152d0c001d5050a0c07105260a001e49566050a03005050a6500075430a00071e5
  | 5, 0, 10 => 0x5020a0c005050c00076b5053d0a0c00505390c003650a0c00111e5050a00164650e0a0c00165150a0c2f1e515050a00465050a00163b5050a0011385050c00111d515050a29005150e0a0c00515050a0c6a515050a2f385
  | 5, 0, 11 => 0x50a071a3b51505300c00515042d0c005050a0c00705054c0a0007515050a00385050a00076f515050c001d5156e0a0c00505040c0300505260100075056d0c0007515052a0a0056c260a000750a41001e495050a0c1a365
  | 5, 0, 12 => 0x50a0c0074515260a2d0050a0c001e365050007731d5050a0038365050c001d365050c0007175050a0c070b51505040c2f5050a00077250e0a0c071a50a7141000753d260e0a00506150a0038506150c001d5150a0c001e5
  | 5, 0, 13 => 0x1505040c00505260a2e11550150a4b005050a55003650a00073b1e5050a0011345050007461d50a0c00075650e0a00073850e0c00071d50500071d3b51505260a2f5050a0c0777515760a0c005050a000775515050a55005
  | 5, 0, 14 => 0x50a4100115050a7b00075050a0c1a4951505260a005150a2d0300505040c00365057a040c00505520a0c1a5150a2d410050615040c005050a0c13075050079071d5500a4b001650a0007461e505260a78075153f0a0c005
  | 5, 0, 15 => 0x500a4b071a521260a0007505260a0036505260a2e165050a0c14075050a0024345050a00163450a0007381e50c00071d1e515050a032f50615260a0051505260a2e505260a0024515050a00345150a7c0c005050007381d5
  | 5, 1, 0 => 0x1505610a00537152d0c005250a0007345050a0038495050c001d495154c0a2d005520a0c001e525260a00075050a4700165050a0054385150a0c007d505520a0038505520c001d505040c071a5055100071d515050a47005
  | 5, 1, 1 => 0x6150a030057f05040c00505040007385210a4100075504b00071d5050a4100365260e0a2e075050a071a3450e0a000734515050a03005260a00072c5260e0a000757e0e0a00075372d0c00165050a0c2b07515050a33005
  | 5, 1, 2 => 0x15054c0a005052600071d56c0a0c000750552040c005050a400c1a505430a0020515056d0c00505261b2e0750a710c00075051b0007345050a0300365040c00071e50a4b0007815050a0c8007515050c006b505265c00075
  | 5, 1, 3 => 0x526520a00515050c001750526820007515050a0c0b5260a2e071e5050a03071a50a0007341e505260a004e5260a00071e505262e071d5054c0a001650500071d34505260a000d5150a2d0c2f5372d0c071a50e0a4100075
  | 5, 1, 4 => 0x150a2d0c0051505001d3b5150a010c005372d0007385050a4a410050a400c001e515050a007550a6500071e505260a004950a0c00851e50a4700071e505400c001d5050a00078453d0e0a0c005150a0c83005054700071d5
  | 5, 1, 5 => 0x5520a4100505260a8607515050a0c3e5150a0c1a1e505260400075050a161a385050c161a1d5050a2200075050300071d50500161d3b5054c0a071a515050a1a38515050c1a1d54c0e0a00075150a0c00695000e0a00114
  | 5, 1, 6 => 0x54c00071d5150500381d505870a000750500071d6f5050a0c13365050a0403005050a0c2f365050a4100495050a0c2e115050a0c3e1650a0c161a1e500050a071040a2d0c0036515050a0c1350a0300071e537522d0c005
  | 5, 1, 7 => 0xc00161d1e58805040c005500e0a000750005020a0040561040007505260a111a505020a00075260e0a001154c0a00071e505044100075150a00381e5150c001d1e505071a1d3b5050016381d5150a0c005e5050c00701d5
  | 5, 1, 8 => 0x54c0a8b07505260a4000505040300075054c520a0051505040c1a50a0c008a1e515050a0c2e515050a00185050a0c00245892d0c000750a0016381e5
  | 6, 0, 0 => 0x50c00071d59600050a00073b5050a4100071e63705260a0007615050a2d0c006050a5c0c0007605890a0c000760a0c4b00071e650050a0c00076050a0c4d0007605430a410007600050a0c00365050a0c071a386050a8c0c071a6050a0c000736605260a0c00116
  | 6, 0, 1 => 0x50a900c00076058e0a0c0016605260a0c001668f050a0c00076050c0007381d6050a8c0007386058c0c00071d6053c0c00071d615058e0a0c006050a0c008d07600050a0007465050a0c00071d61505260a0c006000e0a0c00075050a2d0c0016664050a0c00076
  | 6, 0, 2 => 0xa0c00071e5050a000738936050a2d0c071a60a0c5a00071e615050a410c00600050a000738500050c00071d57f050a0c00076050a5a0007386050c5a00071d637050a4100076050a0c0007926050a820c00076050a910c000760a0c0007381e60a8c0c00071e6
  | 6, 0, 3 => 0x50a2d0007386052d0c00071d60a0c00071e676050a0c000796606050a0c00166050a040c000760005520a0c005050a950c0007605520a0c000760615050a0c00615050a0c0300605940a0c0007605260a0c071a6260e0a0c00076050a410c0016605260a4b00076
  | 6, 0, 4 => 0x5520a2d0c0068e0a0c00071e6260a0c00071e60005040c00075050e0a0c0007600500a4b00075050a410007466058e0a0007386058e0c00071d605260a000738605260c00071d605260a8c00076055f0a0c000760a2d0c00071e6050a414b00076050a974100076
  | 6, 0, 5 => 0x50a0c00071e615050a0c003660a410c00071e615057a0a0c0060a0c00071e5e6056e0a0c000760005260a2e075050a41000738605410c00071d6050a418c0007600050a0007345370a2d0c000760005260a0007505260a5a0007605430a0c00076050a415d00076
  | 6, 0, 6 => 0x50a00073899605260a2d0007688050a0c0007600372d0c00075050a0c1b00166050a0c009807615050a0c1b006060a0c00071e6050a0c000762650050a0c0016600050a400c005050a400c0007600050a470007506050a000738606050c00071d65015050a0c006
  | 6, 0, 7 => 0x50050a4b00076057a0a0c071a6050a0c00161d60a2d0c4b0007600050a0c161a505260a000734637050a0c0007605268e0a0007600050a030007515050a0c001d60015050a0c1a57e05260a0007605760a0c00076050a0c9b0007615050a0c071a69a050a0c00076
  | 6, 0, 8 => 0x150a0c001e500050a001638500050c00161d5150a0c00071e605260a410007600054c0a000750015050a003850015050c001d57f15050a0c00615050a000738615050c00071d6050a0c1b071a6050a2d41000760a680c00071e650050a0c071a63f050a0c00076
  | 6, 0, 9 => 0x50a0c0007816050a0c0007466500a0c00071e60a0c4d00071e67a0a0c00071e615050a040c006050a970c0007650050a000738650050c00071d60605260a00076000a0c00161e5050a0c071a1d6057a0a0007386057a0c00071d6050a7c0c00076050a00071d3b6
  | 6, 0, 10 => 0x1505040c005050a0c0007596050a5b0c000761505040c00076050c008d071d6050a0007381d600050a071a38500050c071a1d50005260a0011537052d0c00076050a5d0c00076000500071d3b5054c0a2d000760a0c1b00071e6050a0c00077d6050c1b00071d6
  | 6, 0, 11 => 0x50a0c00079365005260a0007615050a0c001e605267a0a00076000a0007381e5000c00071d1e50005260a0016500050007381d5001505260a005059d260a000761505260a0007666050a0c00076050a3c0c00076050a0c00079c60a0c00071d1e6000a0c071a1e5
  | 6, 0, 12 => 0x50a010c00076050a0c00079e6057a0a41000760015050a0300505260a00071d60005260a071a500260e0a0007515050a0300076000a0c001e49500050a41001658815050a0c0060015050a4100515050a4100076050a0c830007605260a1b00076050a0c00161e6
  | 6, 0, 13 => 0x50a0c9f0007605260a0c2e076050a0c0007346050a411b00076050a0c071a1e6050a415c000760005261b00075060a2d0c0007605260a0c000767e050a0c0007637050a0c001665f0a0c00071e650050a4100076050a0c00076963715050a0c006050a2d0c00076
  | 6, 0, 14 => 0x150a2d0c0050a0c0098071e6150a2d0c0007600054100071d5050a0c4b001660005430a0007515050a0c4b0060005350a0007537050a0c071a6050a0007381e6050c00071d1e6050a0c00075e600260a00071e5050a4100071d664050a410007600052600071d5
  | 6, 0, 15 => 0x50a0c00163866615050a0c0063f050c00071d6054c0a0c00076370a0c00071e615050a0c0038615050a8c0c00637050a000738637050c00071d605260e0a000760015050a0c2f5050a0c001e496050a0c000799615050a0c2f076050c9b00071d6000a4100071e5
  | 6, 1, 0 => 0x50c4b00071d6050c00071d3b60006150a0c00506150a0c0007605480a0c0007605260a00071e60015050a0c005059d0a0c0007615050a0c5a00650050a0c3e076050a680c0007605438e0a000760543260a00076050a0c4b071a6
  | 7, 0, 0 => 0x50a0c5a00076050a0c0007386050a8c0c00076050a0c4b0007637050a0c0007600050a4100075050a0c00071e60005260a00075000a0c00071e500050a000738500050c00071d5050a0c00071d600050a0c071a5050a0c1b0007650050a0c00076057a0a0c00076
  | 7, 0, 1 => 0x50a0c001650015050a0c00515050a0c0007606050a0c00076050a410c00076058e0a0c0007605260a0c00076050a2d0c0007600050a0c00075
  | 8, 0, 0 => 0x50a0c00075
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xab288b3ffffdd93fff2201e501100cfc08307fe04583ca0ee001ae6664
  | 0, 1 => 0xd7f7407fe04402aca22c19f87878f28c881f941fe03bf022c1857f807
  | 0, 2 => 0xd7f77faa6bba63fff22ce1afe6670d7377e001fba7eac022c1e501998
  | 0, 3 => 0xcfc0b438001bbfc35f00ff9f87860c283c007946666fca022fe607ef9f
  | 0, 4 => 0xd400307fe1ffe3fff220f5679167fffc8b067f84193ffc22015641164
  | 0, 5 => 0xd7003206a19983ca02200007eeff0d737727fe1ff833fcecc9ffe1164
  | 0, 6 => 0xfffffc00001ba63cafff0e0078007cfc383006bf9b9fca03231e507900
  | 0, 7 => 0xfffc8bf86b98183ffa22cf9fff87f0d4003c67e041e3ca0ff306078787
  | 0, 8 => 0x3d7f3f39806060c35c00c9c507f00fff3ffe7ff9e5e33fcfcf9dfd1167
  | 0, 9 => 0xffc3fbc2a61ba6035cddffff87978cfc080077fc459c00000cfffe1100
  | 0, 10 => 0x45774c0001bbe33f0fdf176791670d730327dd4459c35cccf9ffff978
  | 0, 11 => 0xf283fff8001ba033fc20018507e00e283c8057bddd9c35f00014401167
  | 0, 12 => 0x343c7fffe5ff3f0fdf1fffff7cfff88b3800001ffff0f2f1ffe7f7c
  | 0, 13 => 0xd7003e7ff9dd93ca0ee01ffd11000d7c03386b9999035fddff9f87eff
  | 0, 14 => 0xf28cc8c7dd44400c0f020e202ee988f4083c0006000fbfe22015ef9167
  | 0, 15 => 0xffffbb3ffffffe00001137dfd1100efc3fbc7dd5ff9c350c0f01ae6660
  | 1, 0 => 0xf28ffc186b199922c020ce0078687af788807941e4000000d0e1ae66e7
  | 1, 1 => 0xffffff27ff9ff92bdf22ffdfd797f0d430300490019fff0ff01fffffe7
  | 1, 2 => 0xeffbfbfa84222633fcecc9fff7fe730003c0080a1a033fcfcc9d757967
  | 1, 3 => 0xa203b80022a0063ffafffe001801b0d7f33fffffe400c0f02015657fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab29df7ffff9953fff8821f867fc6cfcfc3cfffffffff0ccc89f866644
  | 0, 1 => 0x3cddeb7fff1042aca77df9f9f87903cccddfe19ff1bbfbf7ff9807840
  | 0, 2 => 0x3cc01caa6b1043ffffffff866644fc3332200000002aca77de07999bb
  | 0, 3 => 0xcfce1cb0000efbc0f300739f9f879cc03c2001e666eff0c88526060786
  | 0, 4 => 0xfc333227ffffffffff88215653befffffffffffff9f7fff88215653bef
  | 0, 5 => 0xfc333227e199913f0c88000003beffc33fe37fffffffffffcfbfffffff
  | 0, 6 => 0xfffffeb00000003f0cff8c0000000cfcfc3cfe199f180f33073f867fc6
  | 0, 7 => 0xfffe21cfe199103fffffff9f9f87903cc01ce7e700e7f0cff8c6060786
  | 0, 8 => 0xfc333e30000060bf0c8801f867fc6ffffffffffff1e7ffffcfbdfdfbff
  | 0, 9 => 0xfffff3eaa6b1043f0cffdfffffc79cfce0087ffffffc00077dff864400
  | 0, 10 => 0xc40080000efbf3f3f0f37673feffc333227f9dffbffffccfbffffc79
  | 0, 11 => 0xfc33ff78000ef1bfff8821f867e44ec23de37f9dffbc0f300215043bef
  | 0, 12 => 0x1c34ffffffff3f3f7ffffffe7dff3bff7800000a7fffffffffffe7d
  | 0, 13 => 0x3cc01cfe199913f0cff8dfffc41003cc01cfe1999100f377ff9f9fbff
  | 0, 14 => 0x3ccc1cff9d1000c0c0f0c20204008bcdc3c80000003fff882157dbbff
  | 0, 15 => 0xffffffffffffffc0003357dfdc010fffffffff9dffbf3f3c0f3f866644
  | 1, 0 => 0xfc33fe37e1999122c277de0000386ff3a2007e19f100000070df8667c6
  | 1, 1 => 0xfffffeb7e19ff1aafb77ffdfdfbfffc332205410efbffffffadfffffff
  | 1, 2 => 0xfffffff80620043fffcca9fe77fef30303c308081003f0cfc89de57bef
  | 1, 3 => 0xfc33fe300620043ffffffe0798039ffff33efffff140c0c08015653bef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 160 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 160 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 160 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 160 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 182
  | 6 => 200
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdfc9f90cc78bf08f97da6b5c6bef65a765c8443848e2e0f9
  | 5, 0 => 0x5aedabc0595aa6a759466a435878d24c579ceba057901079577f3bb5577b56c3571f52dd5613db52543d678a50b01b595010f0714f81e8c74d5280124ca784284c5d22124a68005349841e5747f817fa451f143f44ddcd4d4264b3ae40fbfabc40cbe5463f9a6a393e50664138cf7912356a32e53541454334d9ae4a340ee73f32023e922fc3c6682e74d4052e6991892a6ab79225b22e89259751d0245cbb2f23c6cd7223ac06d5236d2b7b21fe1f8f2106a6d920468c911e2da31e1da90b921ce7e8bb1c1870671ad007d71914516f17b2bd1314aae80711927a611126de8a109eab7a0f0af0600eb786d90dbd5ba20a0c5a000972852f0958518a02e86bd0
  | 5, 1 => 0xbc1b317dbad3905db927f93bb8d2fa4db7ac7854b70cb394b5e40242b1f9781cb0de8765b0a435bdafa604d2af5dab68af589515af4377c3aa8909e9a9f6f27ea9e08f78a824ae4fa5e2e6eba27b84a89ed6030c9d8904d69685af1d96190a03949fb246940885de93b1f77a9367956492cde7809134e3a7906b9b188f1cbef18f028b4c8e81e8198da17df38be8409f8aec7c9e894af87a88a5ee63885206a2864426f984f46b5b81f950868040f6bf7e36a1b87dff89157c1d06087c0696927b26855a79ebcb4579d197a077a18c7a703c87006d6cc1456d0c6b7b6b693e6169c6ba5c659c91b364e6368e64b37ee462ec7f2c61039b115ed873995d580c04
  | 5, 2 => 0xfea24485fe1726e6fdb93c9ffda9df5bfc89f3b2fc6186b5fc5d8be8f96e662cf903eb6ef797d415f6ba65e0f4e43a9bf1c825fdeec746bdeda75cbceab95d53ea68ececea623ca5e9a6b3a0e91e897be79e3ee7e793b512e7878000e6290e31e4937828e17ca09de1626cf8e0ad8e9ce085f5a2de650322de1d1905ddfc9752dc488484db9230abdac92bcbd9f00b22d8a1bf30d818a8f8d7ed64cbd7756c08d6e4eb37d6b52038d48a524cd3cdd285d3b39ee0d2764d4dd0a8a97fd03b723ecfa1ef83c77719b7c2cee653bfb70f65be9bd267bc713771
  | 6, 0 => 0x66643a24663d229664ee17b563f25c0d62457c0661f5ebf25fd736de5ed873995cee03945996289b57227ddb5718155056baafed56438df5551d18f754cfd6d55496adee4dd5ab314973cb5a47cf14f8479e5ac5477f15a44675f5bc44a985df447179b144608fe2410799a83ed527903d7cca673aa3c6ac39f23b4437f33d3e3580ea2a342935c6340ee73f32abd2bd3262073831d366d83135faf82b4844bd2932dee327170f232659db282485f8791c0f70781b3fc826153da8bc143b806812bc9db911927a6110710c500fe011240fa80a5c0ed4e76f0e9757710e50dca60b0410e40a5e13fe0893e084066ea6de046f0bf603f2196300804d26003c1023
  | 6, 1 => 0xa6a2efcea5e2e6eba3f876e6a3e41fb8a3c9ec13a2103d09a0cea4a19e3895129adf2fac997e9dea996aad2397819465976a7321970843d39661eed3963660d1954c8cce9400931893b1f77a91f62c1391ef7f17917273a590aa02728ffdd16b8dfb50e08c5f2bff8c44f85a8bf49dec8bf2a1508be8409f87e8588e863cd907861e251482092a6e81ac4a31802b286e7fb17ead7cd87af27c89c1b17c53e3667be4219c7a847ae57a374195797adfab788e3df5783eeb3e7824b79975a9ceb2737c8a95732590316fbbb0286edab9be6ec086196e2182756e01e2966de3f2776ddf7d246d263ee76cf22bba6b70d9b56b56a6106b454bb36adaf0ae67b154f3
  | 6, 2 => 0xfa7716b0fa5cabccfa317b8ff7cab43ef7570b67f365db08f150752eeff69d78ede69525ecb5009bebabc705eb919360ea7a8dd5e7878000e5da9ff9e4ef2583e25e28a0e2286b91e0ba0062dfe6ef12df4f67d6dd1e0fa6dbfaeb30d8f9f269d891550bd70844bdd1cd36f1d182bf82cf4fe8d5cf4cdcd6cc73d91bca88070fca21c25cca141635c7ca741dc7af0354c635aae5c5933e73c53e9485c5095a34c1ead472c1d0a0cdc1975700c14286f8c0aa4293bf98b147bc67f6b4bc5f6c20bc45387bb4eee562b4d44326b437223bb3aa335cb14e5d99b1452999ab525bfcab07f9e6aa84bb06aa4601dca9f6f27ea912d827a82ef62ba6dc21d3a6bd2373
  | 6, 3 => 0xff936efeff3c613efea998f5fd561c90fc6186b5fc33dcaafb295814fab4a6ae
  | 7, 0 => 0xfab4a6aef150752eede695256e21827544608fe23ed527902932dee32659db280ed4e76f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8400000610100300400000e1010032040000851010000000000c410000008404004110000028404000000100304404000e100002144000006100000284000000002c83108034085200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100400
  | 5, 0 => 0x2890c735a86b04559d67524e210d0741c4629062
  | 5, 1 => 0x589e211dad9344b744e8822094a9ca43c421b94d
  | 5, 2 => 0x4a0ad93c4b81e4d349b091069699c23b1a740902
  | 5, 3 => 0x609a671cc7809126a5c813da541d0f6b5106a052
  | 5, 4 => 0x680e41c20d049287266671c4e1106d3b265909a6
  | 5, 5 => 0x4733d0d291b3290464090338a73
  | 6, 0 => 0x13da26a1084290d441a51a102435a86884d4204d
  | 6, 1 => 0x9b50d6b50844c4c6b66d6b50b109083a1ad42048
  | 6, 2 => 0x108485acc76cda741068140d24b50d6a1a41b5ae
  | 6, 3 => 0x4b5b2490a25b5077344d6950d420ca9106543448
  | 6, 4 => 0x68948835a29250d32044194465204884d0844152
  | 6, 5 => 0x6890a6a1066b483735a54a1ad43508135026b9c8
  | 6, 6 => 0x109a869d0d
  | 7, 0 => 0xd435a86a10d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 65 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 65 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 395 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 395 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 270 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 270 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 17), (3, 19), (8, 24), (9, 25), (10, 26), (11, 27), (16, 17), (16, 24), (49, 17), (18, 19), (18, 26), (18, 50), (56, 24), (57, 25), (58, 26), (59, 27), (34, 50), (35, 51), (48, 50), (49, 51), (58, 50), (59, 51)]
def r1sG : List Nat := [1, 3, 8, 9, 10, 11, 16, 16, 49, 18, 18, 18, 56, 57, 58, 59, 34, 35, 48, 49, 58, 59]
def r2sG : List Nat := [17, 19, 24, 25, 26, 27, 17, 24, 17, 19, 26, 50, 24, 25, 26, 27, 50, 51, 50, 51, 50, 51]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [65125580083473]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 11
  | 5 => 85
  | 6 => 23
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd4138c98d30ec91dada154c39c21e6bb9b08c98c97ef33dd8a50152c3e2fadc13825e65414727ea3062621e0
  | 5, 0 => 0xae44cc72adf15047aa42a9eca828d88ca4b4bddaa41fe39ca036da8e9d1f2e439d149ed09b273e669a66f9519a34f06a959286bf8a730b7f8515ad87826963ef7e9735917c8c19e37bc6974c7b882e13795292f6777c7dbb71fc4fc3711f0003702d51cb6e44cfd46c0f63db6bdba0536a85b077686ed04f670c46a466cc042b5ffd09795ee04e0c5b9f2cc45900280157dd6d6856370fcf5552ce984602f55d44c40fa4413a1e7440c688123956f5c43915742238c9eb163413961431a80ded2ee4641f2eb3dbda28a53d0b2395a0e31cf4c71f1af15dc1197663cf1912fc0118a6540d1466c7a70dba9dd00cbdbcef065d060b0645ab6b03f690900323eb30
  | 5, 1 => 0xf3410454f179e0def0e9bf22f0dd32ccef5a3071ef0b5d62ee31682cecb908c5e82b639be1ae5990e032646dde9de427ddc13115ddb676d6dcbe49bbd91c4c91d330ca47cb3b0a71bb78fa15ba75676faf86099c
  | 6, 0 => 0xebb17d13e4fac21bdf9b2bafd98da83bd44a488bbb341e12b5f0be62a967b509a693b882a1841c5a9d544d899113e54381e50c0778f12a1a7407ca1a6ecbae43638b81de5bafac8c4638bc033d5622631233023a1047868008a582c6
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000f0f0000f0f0f0f00000f0ff000f0f0f000f0fa0a0a0a0a0a0a0af0f000000000000f0a00000f0a0000f000f000f000f00c0c0c0c0c0c0c0c
  | 0, 1 => 0xf0000000f000000f0f00000f0f0000f0a0f0a0f0a0f0af030f030f030f0300000000f0f0f0ff0f00000f0a0000c0c00000c0c0000f0f0f0f00000000
  | 0, 2 => 0xc0c0c0c0f0f0f0f003000300030003f0f0f0f0a0a0a0ac0c0c0c0000000000f000f000f000ff030f030f000f0000000000f0f0000f0f00000a0a0000
  | 0, 3 => 0xf0c0f0c0f0c0f0c3030303030303030000f0f00000f0ff0f0f0f0f0a0f0af0f0c0c00000000f0f0a0a0a0a0a0ac0c0f0f0c0c0f0ff0c0f0c0f000f00
  | 0, 4 => 0xf0c0f0c00000000c0c0c0c0c0c0000f0c00000f0c00000000f0f0f0f0f0fc0c0c0c0c000c003030f0f03030f0fc0c000000000000f0f0f0f0c0c0c0c
  | 0, 5 => 0xc0c0c000c0c0c0000500050005000530303030f0f0f0ff0c0f000f0c0f00e0e0e0e0a0a0a0a303030300000000f0f0c0c0f0f0c0ca0a0f0f0a0a0f0f
  | 0, 6 => 0xf0f0f0f0f000f00f0f0f000f0f0f00000000005050505f0f0f0000000000c0c0c0c08080808303000003030000f0f0f0f0f0f000000f0000000f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x20e4844181244404911142103c0420e34c404710b420a040420204942011c4418500440c20404
  | 5, 0, 0 => 0x708381015b38100455483804d4e0c0113568e0c1014838500455483815148381644520e601114e0c150453815c42d48381116554e0402d4838c044520e5044d463810045
  | 5, 0, 1 => 0x20e066114838d05e520e2444d483a50445201504754e040124520e3c479483818c4504011d2d483811225383061114e04910b554e0c10160381504539f0442d4804479d5
  | 5, 0, 2 => 0x20e06b015520101d520e044a94838f5045229049114304011d538d0402d5520e049520102875483820405383049115520e7c1520e9c1114e3c010b5200113754e0df0445
  | 5, 0, 3 => 0x20e06111483815c4521f04475710c100453833410148380130554838f0148390040520e06f114e0cf004520e040b948381028520e044b54868e040520e34151483ac0445
  | 5, 0, 4 => 0x201644754e0c111e5d0e040114834101d53815042d71201244520f00475483847935381004454838d0495181004754838f2445548381cd4e04478b520e044c94804911d5
  | 5, 0, 5 => 0x1520e05e520e06b514814011d53801132d483810355
  | 6, 0, 0 => 0x229381004601520e040500e0c1004580838100460083801135008381504520e0c10046236381004600e04010b520e040504600838111e520e04010b620e04011e600838d0405c48381004600838f0045
  | 6, 0, 1 => 0xdc8381004600804011d520e04011d6008381244500839f044520e040244620e7c10046
  | 7, 0, 0 => 0x83810045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc33b03ff13fcfc0feaa12bf3c4038f100c3c0f33ce32
  | 0, 1 => 0xc3c003cffc0ebc4ffcf1fd003bffcf100c33803ff100
  | 0, 2 => 0xcf3bfcc01c1ffc4af3c0003c3f0fcf13c003b03cf100
  | 0, 3 => 0xcff8f8c31cd0c00ffff13fffc403ef12bcf38ff3f03c
  | 0, 4 => 0xcfc0033ce00c3f80030effcf00c0f31ffc30003fff32
  | 0, 5 => 0xc338c050ec030ffff0fe3cef84acc3100ffffcaba13f
  | 0, 6 => 0xffc4f3cfffc003b53cf100cf0088c31c0ffff00c0fc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffff080003d2f2aa36bfc2002af7ff03d2f3fce32
  | 0, 1 => 0x3d2f3fffffabdffc0f5fd03dffffffffff38cbf0800
  | 0, 2 => 0xfffffc00141feadaff0800fc2d0c0f4bc03dffffab6b
  | 0, 3 => 0xfffaf8031cd000003ffffffc2003fab6bff38cbffcbc
  | 0, 4 => 0xfc2003fce32fffaf80f7ffff30c0031cdfc2003fce32
  | 0, 5 => 0xff38c95080003dfffffebefeadac00000fffffeaa36b
  | 0, 6 => 0xfff2f3fffff015253f0800fe2888031cdfffffff0b43
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 56 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 56 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 56 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 56 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 41
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb9dfacfa81d621193faf0ab4
  | 5, 0 => 0xf9d48034e9f4cf0dd77aea0bd0fd7416cded6a97c921681ac7074105c64a0e62badcf482b59994d2a576a76f9a098d8f94c62ddf944486c382d368a17a7ef467730a82927263318a7025b56a673df37c670f24d16334584e620001ae5bf39d3a569e1000565bcd14518fca97511efd44501afa8a4d7874084260f15b3cfef8d32f47939722d606a11c2b91e019fb94d10f0260ba0ee62dc50bd62446038767820175fa69
  | 6, 0 => 0xff8168a2ff13f26af051ad01dd329d31cf7e460ebc640ccdbc5f363e9374a8b289a9dbc07d6da2187a230fa4771306256cb2dc4843cbfcf30f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210400000a1000020040000411000032040000c0100000384000006100000084000000000000000061080200c82108024041200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x210
  | 5, 0 => 0xacba3933644389433647385765343333
  | 5, 1 => 0x3d333d7cb
  | 6, 0 => 0x3444444444333444
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 85 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 85 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 23 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 23 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 4, 5)] (by decide +kernel) (by decide +kernel) low_60

namespace S_62
def pairsG : List (Nat × Nat) := [(4, 12), (4, 36), (8, 12), (8, 24), (10, 26), (14, 12), (14, 30), (16, 24), (18, 26), (18, 50), (20, 28), (22, 30), (22, 54), (56, 24), (58, 26), (60, 28), (62, 30), (32, 36), (34, 50), (38, 36), (52, 36), (38, 54), (40, 44), (46, 44), (60, 44), (48, 50), (58, 50), (52, 54), (62, 54)]
def r1sG : List Nat := [4, 4, 8, 8, 10, 14, 14, 16, 18, 18, 20, 22, 22, 56, 58, 60, 62, 32, 34, 38, 52, 38, 40, 46, 60, 48, 58, 52, 62]
def r2sG : List Nat := [12, 36, 12, 24, 26, 12, 30, 24, 26, 50, 28, 30, 54, 24, 26, 28, 30, 36, 50, 36, 36, 54, 44, 44, 44, 50, 50, 54, 54]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [68437049871372]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 26
  | 5 => 196
  | 6 => 188
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff99d151ff00a4bff850cdb7e88dee2cdee8a826d144219fba0c265eac980b95a446344c9e15401c93f08637898c490485fc5c3e7d3988347b4543a0718baa7a67876083627f9cec5f49d2cf5eefb0264a7efe624988792f493771422fb8afe60fc43a4205f5543e
  | 5, 0 => 0x50683d5d4efb8ecc4a7fd2b74a2fc11a49bbf60348b25dcc488c529847483cca47462960463a0c264606be1145c405df45a9e933444b92d3430f55c642dc07b141db6f353f6de0e93ecd30613eb9a5c63d64e4133d2b0f413a0058e13864d23737e0ff343638131835312ffe31c95a62300ad86e2fb6f4782e9ea4022daac2852c8c3e182c2707b22b8020de2ae318942a1beedf28fc515228556a7e26d50a9d255adc75223c2a7a216b000f20ffb74d1fb2fe821f11741a1ef429dd1ab5a974170f6f1a15a3d981148b9f8e13e4b8ba13b4ace2137f82541054cbf40c12a68f09205b50091b4521070cfb8106ecb2d90645cc0505f08ec1037d894602b5df3f
  | 5, 1 => 0xa8f54952a84e627ea23cdbcfa21625b9a07c5053a01cbcfaa01a1a5b9cd978ea9aa9dbf799aec28a980acfef959fd6a29218afaf90b9b47f904dc3f49046c04c8f9dc4538a791d118717f62387117d99863e8df18609b886860715e785d3f3cd84dd6e9a82aed73f82a93d6d8298508b825b3813821f8da281b2b83a7ef4d7427e8fa0dc7d4f297c7bfe170e7b64ea7c78a42ebf76d14245750a50b871d0ebde71ce493f71ab77496fc95b1b6eca3d306d5f90896d4e4a8d6ca967b36ada092a6a1eef1866f438b864ecd3c362c562405fb335c95ea7925d59554c0358156647580dd1ce57d447a157579a76560bd9b95456f3c754140ee15345dd7e50c704b6
  | 5, 2 => 0xf844c5d1f79ea3dbf62527aff4e7cfe2f1bd1982f0fca005efffdac2effdea40ee452d7bed4ea848ea42f07be8c09d8be80cd611e80bade1e7af8742e7033ddae414e5ede20e9909dffddc00dee3e2a9ded2f50bde757f0edc12233bdbb2f321db6b3c67d96a3587d7f160a4d63f7f27d60b7d9ed3e5b3ced14b7666d144219fd05819b9ce5bb87ccd52eac9cc89291ccc0577d6cb67a69bcadbdbb0ca01e179c9c2fe03c60d72c9c59bb6ffc50593d4c3abbc83c36a9dddc3084dc6c00db739bf511573bbc128adb88e7d9fb7b57f69b563c73fb5524c3fb4f4fd70b448b408b2d798c9b26930b2b0476fefb03b73f2aface269afa220a7af3e7a52ab7918de
  | 5, 3 => 0xfe8898dcfc5da3f2fb5de27cf850cdb7
  | 6, 0 => 0x5520dbb9545e8bd253802aa84eddb08a4e0866dc4d54d3a94ce1e6e64c8498174a759e844a70dfc04a5d770a4a2fc11a49b730864968b5bc4853ddc147fdffd5474ae8244563143142a4d7b041add2ab41782dc640d4c2e93f2ed2b23f087e6b3ea55e613c176f7c3bba20ad3bb55b303b0dd745389af75a381f7f5836c831cd3484217c33f562683392251531c95a622e6c0b082cdb1c9929fd525229e206dc29186e5427dd5e9b272af6b72470867523a3cfc4226651e72078518b1e20ac6f19b565d91943b97d18c456a217b655ee1712e7311543760312a14670106662df0fcbd32f0f9f7bc20f0569e00b5e997d0b281df3096e60aa05ae739b0247aafc
  | 6, 1 => 0xa3a24136a2130047a1bb194ca16944b89f91547c9ee849e79ec082bf9e9f8adb9e8d53559dd492579d54de909c669e1c9c0957f79b50c2cb9aa9dbf799ac438898dde2e0988dc7ea9850b4ea984e124b98029d5f9719ef319409aec993787a549373b4d792d7c9cc91ff33658f166cc68c218fa68ac78e468a2be464880c489487012e048634cdb685d4c82285d3f3cd84de9fd182aa11c282a93d6d80af3a7a7deca0477d2307bf7d1800dc7b62296b7b35d1fe79f8515f750a50b874685c7d6e5e6a026db4f8616d4e52e86bf221a067f6157267ee39f26787a0be6505540265007d2a6304fc68625146055e5d17965cb7dc245c0800fe5afa3884581a250b
  | 6, 2 => 0xff679edafefc9648fed03edbfe83d35ff66b0519f65de482f4d5c5ecf4275665f29f1d63f124f1daf115197fedb95bf5ead57825e707fc9ee5223ad3e3fe4f6be12916b5e02c2911dc5800a5da3f6721da0b00bbd9d1d6f1d86d9421d23ef8abd0aa4ca2cea83d2ccdf7e3e7cb86f1b2c66252c8c6330426c62e3ea9c5cda1a8c5483f88c51ec452c3b07b47c38f8363c2a3927fc17fe893bb28c6a4b90b1695b88e7d9fb81aee53b6cffbabb563c73fb28a5633b26930b2afb786ceae1cb33dadf05bd0ad97bf2fad39bea2ac1fffb2ac1b3a35abd77041ab745361aa0f0842a9ad1fc7a7e4669ba75076e9a4e5cfac
  | 7, 0 => 0xd1229a47c872f5e8b88e7d9fb0c2758fa92b7524a4e5cfaca21300479e7b792b9c08994085d3f3cd7d2307bf5f32b75e4a759e843ee011902e159a261a3d9d911a38d8140c99170a096e60aa02274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa00000000aaab54015401540154028282828282828284444444444444444aaaaaaaa0000000155540001555400008888808088888080055005500550055
  | 0, 1 => 0x22222020202020200001555400015556a802a82aa802a82c444454544444545aaaaa0a0000000015401500154015002a8028002a8028000000050555555555
  | 0, 2 => 0xaa00aa00aa00a0011111010111110102aaaaa2a000000001111111111111111aaaaaaaa00000a0a000000015555555622222a2a2a2a2a28000555555550000
  | 0, 3 => 0xaaaa0000aa0000015151515151515152aaa2aaa0000000001010101010101010000a8a80000a8a955554141555541422222222220022000000050500000505
  | 0, 4 => 0x88888080808080815554000000000000000000000002aaa8505050505050505a8a80000a8a80000000004040000040400000002aaaa8285555505055005000
  | 0, 5 => 0xaa00a000aa00a141414141415541568282828000028281111111110101010aaaaaaaa0000aaaa0001555400000002aaaaaaaaaaaa8285555505050505050
  | 0, 6 => 0x88888888808080814141414155554142aaaaa2a2aaaaa2a5555000050500000aa000000aa00aa0000014140000141428282828280028005555555555550000
  | 0, 7 => 0xaaa80000aaa8000151515151500150002828282828002805555444455554444aa880000aa8800015401555554015402aaaa8282aa828280000050505050505
  | 0, 8 => 0xa8a8a8a80000000155514141555141400002aaa80002a805555000055500000aaaaaaaaa0a0a0a1555400015510000222222222aaaa2225555545454545454
  | 0, 9 => 0x888888888888808000015555555555562222220222222205555545450505050aaaaa0a0a8a8a0a155540001111000022222222000022225555555554545454
  | 0, 10 => 0xaaaa0000aaaaaaaa0000000155540002aaa80002aaa802a80005555005555558080a0a08080a0a11111111115151516aaa8080aaaa8080d000505050005050
  | 0, 11 => 0xaaa0aaa0aaa0aaa1555555555401540220022002a802a8055555550000000008888888888aa88ab1111515111115152aa800002aa800001111111111001100
  | 0, 12 => 0xaaa0aaa00000000155551110000000000000888800008888000005500000055a0a0aaaaa0a0aaaa0000000044444446aaaaaaaa22222225554555455545554
  | 0, 13 => 0xaa00aa00aaaaaaab5555540000000002aaaaa802aaaaa805500555555005555aaaaaaaaaaaaaa015511551155115512aaaaaaaaaa22aa24444555544445555
  | 0, 14 => 0xaaaaaaa0aaaaaaa00044004400440046aa22aa2000000005555555555505550a0a0a0a0aaaaaaab11111111555555540028002800280028000000000550055
  | 0, 15 => 0x5555550055005500aaaaaa88aaaaaa880000000014141416aaaaaaaaaaaa2225555444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x162420e416083014060848140418612406083114061808e40c142104160830c4060830f4060848c4061860e4060868c416085044042420840e18284406080804
  | 4, 0, 1 => 0x1608b84416084964060830142a08504406086004060830c42a0848441608494404180924260830c4
  | 5, 0, 0 => 0x16182841ca0cf863c11419a0c50729a161820e5047430508a0c4850839419a121072830c10e0e5060830436a0c1060a05418b042422830418a185160830430a0cd020c0541860a64728304242185
  | 5, 0, 1 => 0x342c10628a0c1090a51458212142283500832754c182844aa0cd0212514d0b042422830418ca450614a001ca083050885419a0c8c22820c10c125060830444a68106088541a00418228016084844
  | 5, 0, 2 => 0x260830430a142001c494106087092830419704506196841ca541060a114a9a0418228304182ac5561828454a083053249411d0c7822860a10712506112001ca2c1060a514d06083892a916083045
  | 5, 0, 3 => 0x60833608ac1306089141820c30c2835008304506d410400a0c1144801419a6818228266142125340831424a08485084941820a117a8308007325049833108ac13060a514d0212109283340822f5
  | 5, 0, 4 => 0x6182961ca0cd062c3941820c11ea820890012506f1d860aa541063c1141820c58c2820a50012506e82841ca0d402080141b93e1822830418238506182b71ca0da864611431e083892830418a325
  | 5, 0, 5 => 0x6084852ca0c1061811419a045c228334084965070830508a08305824941820c10c2833e182995060833132a0e0020c1141b9041822837e18284506198841ca0c1067c115a95041822820c119125
  | 5, 0, 6 => 0x60a30608a0c3050915419a0418ca820c15b925071030508a0cf860a5141820cc4a2830c1420e5060868508a0c1040061419a0c1072c316083045061820e36a2c1060a59419a0434229a16083165
  | 5, 0, 7 => 0x66811400a68582080141cb0418228335283045060821c00a7c30508494106621092820c14b125342c10608a681062c4941860b2472c8041a3845860834708a0cf860891419a080072837e18f045
  | 5, 0, 8 => 0x160831e08a0c1093c1141060a109283340834f5340830424a0da860839419e080072830c5120e5041828410ac13060a1158060a127283340834d5340830410a0e6020c11581a4c18228b04142005
  | 5, 0, 9 => 0x618284a8a182241c495a8b041822830410032506182531ca0c1060b4941820c160a830c50732506d410908a0e8820c11419a042822830d4020e50c14a0e24a0d40608394d02080092b04c142005
  | 5, 0, 10 => 0xc1073224a0c1060a31419ab2182283340830c50609d0508a0c1060b6141a80418a2833e198845502c10608a4c1060a11419a0419ba9334083045ae18284acac13063c1141d50c142280060830c4
  | 5, 0, 11 => 0x6d410a08a08284ba4954020c1092dc04182845b86810608a0cd1f0c1158284c18228304182db5061820e30a0c10d08614182147822830415b8056a0830424a0c35a0839411e080092820c512125
  | 5, 0, 12 => 0x60829600a083360849419a0458028006083014
  | 6, 0, 0 => 0x600c1060891ab820c14212606083630a1180030c14a0e5000cd02080141bc0c1420e60608305098981823e182846860c1050801b08304142006600c1060a518182c0182846057c3050849800334083045900c1060a11af024c182846
  | 6, 0, 1 => 0x60b3860a1181820c14a0e607981060a1180060a107125bc0c1060a658182c018f046bc0c305083981060a10956660083050849819a04142006900c1063c1181820c142656860c1063c1180030c1120e50608305099181860a107126
  | 6, 0, 2 => 0x6681260c11b58304182846bc0c1060a5181ea0c1420e60608304484981820c8c2846d20c1060a1181860ba020e60608304483980036a083045000c11e0801419a0418f046000c106289141bc04182246000c3041cc941820c14a126
  | 6, 0, 3 => 0x8304484941820c107326c2093060a1181ee0418284604182841c49af030418224606d41060a1181823c14200606093060a1180020c14a12507b4305083980035008304506d4d020c118182d8182846060830509399e020c142126
  | 6, 0, 4 => 0x6d41063c1181ed04182246075c1060a1181824c18f0460609a060a1181820c1422a6060830509c18182d418224605bc305084981ed04182946060831e461195830c1420e6bc083050849819a057c304606a01060a1181824c142006
  | 6, 0, 5 => 0x6685820c1181060bc821260608305086180030c1420e5060830509c5819a04182186000cd0608394182be18f04606083050959980304182846da083050849a1830c1420e6c20c3050839980334083046000c1060861416a0c142126
  | 6, 0, 6 => 0x669e020c11818276182846bc0cf860a11af0304198846060ba860a11800334084845860c1060a5180030a1000e5066830508398003041821c5061b1850839ba0304182846041b9850849980304142006062c1060a1181a804983046
  | 6, 0, 7 => 0x608305087181820c1420e606681060849bc830418284607dc1060a11819a041820e6600d3060a1198030418f046c20c1060891800b0418284507e01060a1181f734083046060830509d980033408314500685820c1141820d1c2846
  | 6, 0, 8 => 0x608284004980304c18284506082840039a1820c142126c2083050849af0334083046520c1060a1180030414a00506681060a5181bc05a83056342c1060a1194833408304606f01050801819a04242846000c31e083941820c142126
  | 6, 0, 9 => 0x60831e084980020a1001253408305084981820c174046066816a0c1181820c7821c60698305083981820c7820e607b03050839818294182846060831e8e118182de1828460008305084941863c1420e6000c1044801401a04182125
  | 6, 0, 10 => 0x418f05084981824c182246560c1060a1181fb0418284606182841ca981820dcc284606093060a5181820c179046000831e084941820c1427a6077c3050839af030418f046860c1060add98024c18284607b4d020c1181b578083046
  | 6, 0, 11 => 0x60ac860a11a18334083046c20cd020c11819a041829660498305084998030c1420e60608305089580033e18284507b41063c1181fc04182846060af860a51800334083165
  | 7, 0, 0 => 0x608305084981820c1420e6000c1060a5141bc04182846000c3050839580304182846060af860a1181824c182846060831e0a1180030418f045000c1050801419a04182846000c1060a11400334083045860c1060a11b08304182846
  | 7, 0, 1 => 0x1ed04182846060b5060a1180020c142125bc0c1060a11800304182245
  | 8, 0, 0 => 0x304182845
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf88f03fd70781f337338c74ad5b70ffff0007c47fe016214906a3e1f83
  | 0, 1 => 0x588520183b801feb8fc0f94ef5b7cfdcf000560781c2b03c0c00461fff
  | 0, 2 => 0xae0f03052a56d83f7bc000b52a48fffff00e00007ffe9deb7f80ee1f80
  | 0, 3 => 0xf88f00076f77dcfbfbc000242208c0560039fee7ff8e95a80e0046001c
  | 0, 4 => 0xa54ac307c47800000000fe646639ce88ef80010800300003fc7fb9e060
  | 0, 5 => 0x51c0fc1e6e67f8f37300c6b52a403ffff03f83b80003fffffc7fb9fc63
  | 0, 6 => 0xa56ac3066e67f8ff7bffe7f11fc00a80f03e02a0018f37300c1fffff80
  | 0, 7 => 0xe88ff8076f701c0c8cc039fbdfff0a80fd8057bf81f3f73f8c6046039c
  | 0, 8 => 0xedee00076e7fd8c1dc00f9f11fc00ffffe31fc47ec0295abfe1fbdff73
  | 0, 9 => 0xa56adb003b87ffe952b6e1fbdfc63fdcffb1fc47ec0295a80e1fffff73
  | 0, 10 => 0xf88ffff80007e03e23ff060ee1fff8548c31d2b56ff3ea7ff191a98063
  | 0, 11 => 0xefcfe3fffff81f290280f9ff9e000a56aff9d2b56dcfa23f800b52a00c
  | 0, 12 => 0xefcf0007ef78000084001e02e0003cffce3f8000123fffff6e1dfdff7f
  | 0, 13 => 0xae0ffffff478003fa3fff95efe07fffffffe57b7edf3ffff6f94ef5b7f
  | 0, 14 => 0xffcffffa848120ebdbc001ffffc7fcdccfffd2b57ffc40c07000001f83
  | 0, 15 => 0x1fd1e07cffefffe00000e73fffffe1fbdfb70
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf1209128707b7f73f738cfe255b50fff09017897ff603b5495fe3e1202
  | 0, 1 => 0xed42138768009c383dbfbe255b50fff09010707b7f4383dbfa001edfd
  | 0, 2 => 0xe0f6fef8956d43ffc24041daa4affff09010007b7f7c4af7b01dbedda
  | 0, 3 => 0xf12ffec7fff7ddfffc240400020880ed0013ffffffffc4ab6a00000000
  | 0, 4 => 0xf128d2078904800000004a6046398f12efa800000000003dbfbfffffff
  | 0, 5 => 0xf1f090167ee719f3f4204e1da8427fff09138768000bffffffffff9e67
  | 0, 6 => 0xf128d2067eff7fffffffffe259e40000f6fe8768009f3f738cffffffda
  | 0, 7 => 0xf12ffec7fff7ddcc08c731e25ffd8f12ffec076fb7ffffffffe0006198
  | 0, 8 => 0xfff09017ffffffc3b4004fe25ffd8fffcf33f897ff63c4bffb1fffdf77
  | 0, 9 => 0xf12ada8076fb7ffc4ab6a1fff9e67fffefbbf8956d43c482401fffdf77
  | 0, 10 => 0xf12fffe8007b763c4bffb01da0027cfd8c33f895ef63c4bffb01db8c67
  | 0, 11 => 0xcfdfefffffffffc003dbfbffe1202f12ada87ffd6ddf043fbb01daa4af
  | 0, 12 => 0xcfd0801789048003b4004e01a0002cfdce33800292b7ffeb6a5fffffff
  | 0, 13 => 0xe0f6feff904803fcbfffa1dbedfffffffffff97fff7ffffffffff5b77
  | 0, 14 => 0xfffffff8068000bfc82401fffffffcfdfefff897fff4c0804000000000
  | 0, 15 => 0x1fe5fffdff2fffe80018663fffffb5e255b50
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 125 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 125 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 125 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 125 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 7
  | 5 => 148
  | 6 => 210
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff8e8cc5eab9c5ebdb4865dabc4d560971c8e6ff56fe419c1ab5a974
  | 5, 0 => 0x68cfb528671e0ba861e2e2b06125490b611079bd5d3a2cd05be37f315b3c985d5a386222596cacad57acab975520dbb952ca9b135137034b50bde1b84cfad8264bcab7114ba93d464abed99b4a70dfc04a60f3d04969253b49310f43482203a63c897b823c176f7c3a66f0713932d90a381f7f58363e37b536152b56359d0d1e347fa99332fafaa632c8d73d31cca9f42e159a262def369124ba2bed2446d086233f3a98226651e720626ac71ecff32c1e8c3e451c726b991a3d9d9118044fc917b655ee1712e731139c0365126095710f066df00d0f63510c99170a0a97b53a096e60aa08ef9f4d03f375cc038ba2ac02794a4301cbdcec01b1090d000e4d6b
  | 5, 1 => 0xd0f32546cdf9d19dcd9c82cecc76b31ec938923dc8e3b985c8c66d5fc6330426c5ceb85ec42a0750c332e481c1683491c01107eebee4a295bae035c9b9cfb1bcb9af9833b94478c8b8cec2e9b43381eeb3662a52b2d95b93b0455725aed0d5b3ae4c185bac6df98dabbf2f9fa92b7524a75076e9a7110b379f3174549e7b792b9dd492579c421e9a9b52d6359b50c2cb9719ef3196a247a99477f72f93787a54931e26689070b0a2902ee17e8e6c59458e32221788ff49d686d370a88689eef683786b8a83706a157f28cd6e7f0950ca78eb17d278e8753375f683a5745954d171d192f7708851866f4405546bed62dc6b519b4e6ace96a36ac8e4b769656716
  | 5, 2 => 0xff328e7bfc989a20fae52918f4275665f4114363edb95bf5ed4c6e84ebaefa78e92639b5e5278b7ce4537499e11833dfdf4c3c50dc13ce7bda0b00bbd7a5a397d78304f5d530cd1bd288103fd2377178
  | 6, 0 => 0x4ad47ae34aa6d13a4a8681084a7d491048e9f6c2475bcaa845093d40445e367d4234885741c788de3ee011903926cec838eb2da836fc7e4e364db4603430462c3429a5a13330c9512e159a262deafb612d8b32a72d4f1bbe2bcc839029a42bec2957f7c728d6cd9d262d4167244abdba2377785722dd9ca421bfbc8620b8053b1f7c0f2b1eea002e1e19899d1dec13431d8d4edb1b5608241a9e1ee91a3d9d911a38d81415b533ea133c174a12ad228511b6feb81110da7010c692c60f826c250df60a700de22c090d603d620d4f12330c99170a0b1203990ae763060838bf6e06c6225404ef2b3004e11b64040787cf02587f5e02274ca801faf53b0043396a
  | 6, 1 => 0xa5170262a48f84a6a403bdbda2f73029a2d63845a292d48aa1bc92ada02e17639ec973069eb9aac29e7b792b9cef1a329c0899409b89bde99a44a59199ffdb2c99f2e1fe99c463d29560467f93dd575c915cd87790cb0ee88c26b56e8be7ff488b32a04a8b03fdee8a42ac838a016f898895658687271ee186d370a886b9d33084dfda7982e759e98159b5297e2efec97db42a847b4d420b7800731176a859d5725c7890709df2ce6d738d916cd73de56c03042468e5567068cf341766a0421165eb532362a5bcad616ad6cd5f32b75e5e40206d5dce554d5c4358d95a555809582b078f547c4b6f54687809528e11455134d6174cdf4d914c93db9b4bd84eaf
  | 6, 2 => 0xf424b3c6f34d38eef18e07f4f10dfa6ef0e41255eff19a92ef945754ed2bffb1ec69a0f4ea4e3e79e9ef7904e96adfeae7de3c41e797c824e718df22e640298ae36f554fe276f2b0e171decde0d1f76bdec720cede55da72de47286ddde55a01db726faadb1c1704dacb947adaa5b390d88a11b3d7c1ea25d78304f5d70f1a9dd6177c6fd54d5e5cd4191629d2f8d1add1229a47d0c273b1cfaf19ffccad6bd0ca011d10c872f5e8c79a7315c492eaf1c3c15dcbc34e9ebfc28d1a22bff7fc47bee4a295bea2891abe66fc16bd851c5cbd4a6355bcda4e93b9f5ec8eb9d7929eb6cb362eb6ae9b28b29a675cb0c2758faf9bf0daaf93ea70a962e3a7a92b7524
  | 6, 3 => 0xfeb5ff2afdfd34e7fd6d7d12fd4f6edffd38dddbfc0dce55fbc51578fafa2682fa9491ecfa42c6b2f9219bcdf89ee378f70f6671f67be79df6065acbf5f6e56df5584717f438b0ce
  | 7, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754e96adfeab9f5ec8e8159b529616ad6cd4a8681082957f7c720b8053b12ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc51020030040000801000010440000c410100008400000610200210400000e1020003840400c810000018400000e1000001840400021010000000400851010030040400000020002840400000000020440800411010000840800c810100028408000a100c821080320c4201c43208074085201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x310020
  | 5, 0 => 0x24e4b644ea8112c539e52b8cc6a98b52507318a4
  | 5, 1 => 0xb3807b5b34c1ef253c8553ed6a25952a685224a4
  | 5, 2 => 0xa3de976e6ba619572ce4965f136a50cdad652899
  | 5, 3 => 0xc270f929f52a9e9ea98c4c94c62144e618a2a32c
  | 5, 4 => 0x9b1e64a58c3ce4c73ed355558
  | 6, 0 => 0x631517314f5320a5318a7aaaa661559a94c5298f
  | 6, 1 => 0x6518c225ec4318c6618a5118c5558f62d3363d0f
  | 6, 2 => 0x521ee7e545230af630aa911ea731ecc29eff3199
  | 6, 3 => 0x96546415966298c659e75a64c79ce43e5857b14c
  | 6, 4 => 0x7d98c7b1555326c2b1ec549ec8b15253e0f7b2ca
  | 6, 5 => 0x541496318f4b18a528ea7bdec7bdca5314b7d94a
  | 6, 6 => 0x1f162b0f56169532767a94c
  | 7, 0 => 0x6298c529ef631ea
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 26 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 26 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 196 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 196 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 188 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 188 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 5), (1, 17), (3, 19), (4, 5), (4, 12), (4, 36), (7, 5), (7, 23), (8, 12), (8, 24), (9, 13), (9, 25), (10, 26), (11, 27), (14, 12), (15, 13), (14, 30), (15, 31), (16, 17), (16, 24), (49, 17), (18, 19), (18, 26), (18, 50), (20, 21), (20, 28), (53, 21), (22, 23), (22, 30), (22, 54), (56, 24), (57, 25), (58, 26), (59, 27), (60, 28), (61, 29), (62, 30), (63, 31), (32, 36), (33, 37), (34, 50), (35, 51), (38, 36), (52, 36), (39, 37), (53, 37), (38, 54), (39, 55), (40, 44), (41, 45), (46, 44), (60, 44), (47, 45), (61, 45), (48, 50), (49, 51), (58, 50), (59, 51), (52, 54), (53, 55), (62, 54), (63, 55)]
def r1sG : List Nat := [1, 1, 3, 4, 4, 4, 7, 7, 8, 8, 9, 9, 10, 11, 14, 15, 14, 15, 16, 16, 49, 18, 18, 18, 20, 20, 53, 22, 22, 22, 56, 57, 58, 59, 60, 61, 62, 63, 32, 33, 34, 35, 38, 52, 39, 53, 38, 39, 40, 41, 46, 60, 47, 61, 48, 49, 58, 59, 52, 53, 62, 63]
def r2sG : List Nat := [5, 17, 19, 5, 12, 36, 5, 23, 12, 24, 13, 25, 26, 27, 12, 13, 30, 31, 17, 24, 17, 19, 26, 50, 21, 28, 21, 23, 30, 54, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 50, 51, 36, 36, 37, 37, 54, 55, 44, 45, 44, 44, 45, 45, 50, 51, 50, 51, 54, 55, 54, 55]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [69540872783109]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 185
  | 6 => 1468
  | 7 => 1498
  | 8 => 274
  | 9 => 19
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7f6703e2
  | 5, 0 => 0x4f3e3c374f2e1c234dd721d54dc921d24cf0a6c24cde537b4cd75e004cb4feec4be1c3ec486905d947964d91454f72de444d5aaa43a915cb43457e5241d333ac3dc6609d39b0ffec397c6528359898f534e2dacc32dec1333072d0fa30277b992f9166b42f0e18db2ecf17642e11ddf32d563cd12a990d0e2a94f90528d7f3c0288b6418253ce18a2530fb9023c6ce55220149f520a91e001fd9e0871fb724861f7793e11d6955c31c9d45091b851f161ad3632f19301ae817da441e141ceab2119d131810f86d900e8875860e5162e50ab92f940ab086f908c2514008be3d370685ca36050810e304bbf1d604a08bbc01c31329019eb7ed00eb7ffb001b2a54
  | 5, 1 => 0xa78dcedea74fe931a616968aa6128281a2b101b8a1ebcc479e3594499d88f9099b16475b979a08299760003196fa8fa395747c1594c687c194ad8f5393af9b8a93892111927fdd4491a3b172917ad21a9027a0488f74d95d8f4176b68f19f2ce8eef05ea8eaa7c7c8595b186856df67f856921e584d4ed5884c0984784360201843429d28385bed482215bb780984774805bcd82802983d880265832801510797fd7130c7d0bd3837aee0c2477cb72c476b74baa7579e4fa73302a407264198672186431712d8f637039f1d36b07761969e345ae69be62a26414235963973ab15e8511b45bf2fba85a40977f59ae7dbb590a2b0356b25478515b548f504fc20d
  | 5, 2 => 0xfff03d70fef21335fe094810fdc20211fd16bdaefc3e880efbd956fefaeb97bbf9ebae8cf877d635f5b4d7c8f438eb1ff27d343fede2414eecc16420ea7463d0e5198672e4e0c74be4b5da67e3ea2b6fe1062626e098b784e07ae2a7dcfafcf7dc4ff1f8db0c72b7d6830930d599d380d4d23891d4c13dd2d315334cd160c9ffd0b0cc98cff782f7ce26ce0ccbfcfdedc6211825c50c8eb2c3b981e1c2f5e340c2136fa1beed20d3bc758fbcbae7f28cbaadd56eb94f6b97b611333eb53f9c0eb42606f8b3518de8b2fb7cc3b0bef5b9af8a0e31aae69f8fa919a00fa7fb2d94a7d4df72
  | 6, 0 => 0xc3b1c200c2365bd0c06e40b0bd4c53f0bd249470b736b620b65fa650b5da71a0b599ba20b4f50960b2883040b1cef790ae672ed0add9ce20aceeb270ac67fd80ab90b9e0aa1e3fc094afe1a0920d6f408ee2e2e08d7f62e08ac0e7f086be08e07ce14c007bb4ecf074337dc072df91f0718778306bc96ab06a3132806a12dde064459900618ff2d060b12180588c9340514ad1204fd8b730483197504548b5103cee4370348ace502af9743028efeb8027e671f026e2efd021d00400213e9860212f79e020c753601df05d501d10f5b019b9df001925d2d015246ef01138e6b010d915900eb7ffb00e2a47500d0e4e500b2ba4500676462005f45fc003cb3bd
  | 6, 1 => 0x18a79c251879fcc3182ac52517ed733d17e1da0317da441e17c51be8178d84661781332d16fb67f01681ac95163ee16815da73de15ac6c4a158916871544859214a4a04314166b2a13df6ad213ddb79b136ffcd2136ca9f71363fc40135f6bfa135a696812fbee4d127c4637125e997e1254242b123c930211e1815f116b3cc711208ab3110c7901110c222e10f2954c10deba92107ecbbb104c5278103cb913102cdcdf0ffce6d90fdfaa5d0fc76a7d0f7f57400f2e6e330ee48bb40ee45cd20ed956de0ec839780e6c97fb0df7e8a60d8b6eb00d7d39c90d6ae7b90d587b960d2510460d213aee0d19cac30cf204230c72443c0c56223f0c50b34f0c432ff8
  | 6, 2 => 0x252662e5250098ec24fd9f7c24f266bc24ef1b4e24e05bda24da465224d1173b24cb68d5245dd38d2438b6a32419cc0f23c7df502342997622ca3a9522b29444228d854b2287efb022844c9c22725c462162de5f215485e0212df099210efa1120e88d0220bb205e20b66140207fcbb11ffe574c1fd74f641fc111e31fade84a1fab40131f6445561f4265011f3107981f14d9b71f086d581ef30d2d1e5d406f1d757f531d6955c31d20eb931ced2c9a1c6c07d01bed0e7c1be473661be0e4381b9444561b58d89f1b3867eb1b3742301b0d3e9a1ada01c51a87a6b31a86a3771a7eb57d1a2c019b1a24a56119eecc1f194387bc18d7f04518b0759918ab92b6
  | 6, 3 => 0x32dec13332d313a232c9511a327fdad33255878932124cbd31ebf9b431e3d66131e38b7d31b62f753190fda7318f4eca3172c34630e0bf5e30007fe02fa27b8b2f70d2602f622a7e2f6155352f5212f42f18b1722f02f2142ecf17642ebf608f2e9bfc242e8946602d8c53332d8a3db72d3462e82d02c8e62d0021542cd675732caedc642c85a2af2c7fbdec2c5aedbc2c1fb7682be826502bbdefa72b2517102ae135e92aae37792a030b1729eed83929d3661f29cccde029620d97290daeee2865c7a5286219b52813a490280bfd84279544132758d89b271dc719268171d5267b850c26135ace2604d49e2601c5d825cf10ad2560e4f8253ee5092529e447
  | 6, 4 => 0x3df09c783ddb33873d9d0fbc3cf7943e3ce3daac3cb0bd933c8da8ad3c0271133b7a38063af3b84e3a9b6ad83a824e843a5b34b73a4dd0d73a3de22d3a331fe039c62a5739b6939d39b0ffec39a88907399a65b9396440343957eefb38fab25f38d43ce3389f59f53894a26c388b86a73871fe9c38479702383a77d1381caa1e37e054703733b42b3705a40037002d3d36cea75f36b134363687643436634f28365259a5364969c93611aabf35d92fb935d26c7735b0074a3520c25c35107dd334e981cb34de24d234d4440f34ca2f5234c2a41b3488f81f34846e7a34786f8d34070e2c338ebe3a3383b785337e40d3334396ad332e701333246735330110fd
  | 6, 5 => 0x483270da47b74cd3478d720b472112ce46f8474e46c5d71c46b8a8b646acb11e4697fce74671c686461ad15145f6a4a945dcd6e64565c1754551f1cc450b60cf44e39d6d44de51ad44cc0c38447c21364455cc0a44530e2e43f00e1b43aebfc6437abfa5433bc458432e441042ec56004274edd642502f864247047f42415342421e5f374219c13d41e4649a41d13dce41c86d42419c09a0418260784181fbe1415c31d1414ffee4412c759340e30ec940c54c4840b60a144097a1d740854729402833d73ff9db443fce2c4b3f9a3f523f89443c3f8599403f80b7473f6a061b3f3923a63f2fc2573f20088d3f0c18a63f082ffe3efc9d943eef30343edbd82c
  | 6, 6 => 0x53746fa1536309fe53367dfb52d8e57352ce335352c085a752717a135263c00b525dd70a5203cf7e51fe6de851da807051bd4cb951aa9dc15179b8bd5175617751714d6e51682264514f93ba51314fa05128d1c850d5312f50d3973b50c056b7507d8d65504fc20d5027b53e5010d6ba4fa43d494f4be36e4f02fe524eb663804e9c2ab64e6aba234e61ac294e4390834da8cb604d70d4394d62eb2a4d3adbc34d1001624cf80b744ce317564cde537b4ccb60b04cb7f1b74c755c8d4c695bfb4c1a197a4bfbcd8a4bf8c1df4bea62a54bdea5ec4a7d3a354a524d514a1fbf8049f37a7b49c678844993c23048f4b38348c7cdd64880f2af486fa221486c70dd
  | 6, 7 => 0x5f6ad1e05f67b4eb5f37f3ae5f0dbe8e5f0a34595eef0f165e14491f5da580565d99309e5d3696635d1a0def5cc06d085c8af0e75c2920f75c1f765c5c071a045bef53285bcddb2e5b8a315c5b617f6f5b5abd345b4b89a85b3b094a5b1e3a365ae31dc35a3e5d8759ec99ed59e1317f5986e7985977a7615956b601591f80a658fef1c158cda01a58bbb63c589bc2af5888625f588006195876db0f581116a65810509157ac7e735783a310575f6d20571940a056eeaaa756d7aa7556bd1db656a238ca565effba564852af562a24d65622067056193ee255e86dfa55ddc9fa551c1e3d54f22e965472ebbc5415b54f53e5f25353a1e5cb5385a21753841538
  | 6, 8 => 0x6a57ae7d6a276c906a0f2bb469dc412669b946436972d44b69110fca68fcbffe68db143a68d7dbfd682aec9167ff537667d0e3a767ae2a06674c799c6725abf766a924e26663cada665cd7e266514ed36639c2a3660f12ec65dbd52e65bfa74d65b6581c6564ec67653d59ad64f542b064cfacd264a71d46648dec5d6470d2ca646cb92b645c24926446fceb63cbb92963b839f3638df68f635e74fb635add5663388de66315d2af630b82e662fa6cc462e1b5b262d22d9b62cd887b62b3309862ad92236249c1f5621cf6bc621bcd9061f23781610c4def60f2734e60d53f9760ce79a860a05d5660066f415fd5dfd95fca6ee75f907b815f87d0df5f77e489
  | 6, 9 => 0x754b75e274ba95c7745170c3743af8167427dab4740178d8737e0e217367d9427364daac735f2646734b4dae733c355c7318f06a72df1e8672cb8a1272c8049d72c0e35c72abecfd72a5e96d728f0bfb7268bd3d7260a10d725f96f77222f390718511947122b5b170bb862470a0d642709af20b704175f17020915d6fd709fc6fc3a2a26f66f5ca6f0e0c216edfc4fb6e7267336e5ec42a6e4c7e4d6e36a5f96e23623d6dc803d66dbfd48f6dbe4c296db7dd8d6dabdd1c6d7c6da66d723a8e6d43fe706d1dcb976d15000f6d0fb47d6cff06606cbe28646c886e976c83a08e6c446d096c3c95036c223d206ba6d7496ba0e13d6b9d34526b9062d86ae38439
  | 6, 10 => 0x8166d931813a2ce78122fb738116926580a80a668075b4dc8070f7ed806d8af880450170802672897fe1804f7f3f70027e5751877e3de88f7e0136aa7dffdcc57dd184327d8bd5117d8893207d60ed2a7d5e51737d4e98d77d3231ca7d2ebc427d0b34b77ccddb537cb38ef27ca540a67c92737d7c4e6e617c4432497bc1bf777b86ff3f7b1718e37b0eabae7acf3d2c7ab1dbc27a65519b7a4ae74b79be123479748ee178eced987808072477f4f69b77ca09b777ac9b0c773bf66a771b394f76fe7e7076fbaf6e76af906176adc76576ab4d7676a061df767702e37649a78a7647c9447622642576066d9475c117c075866d92757bbdb8756a2e25754eca54
  | 6, 11 => 0x8d2be94c8d238c5c8d1c941c8cf6749f8cc59ee78ca085fe8c8126cb8bf81b258ba553578b9f695a8b8c05858b5695fd8b26eecc8b03cda38afbefca8a9103cf8a472eee8a3daa578a2a99ce8a05ff0289ffacea89e23e3f899723968971999d8960e4748952c33888ee5a058889a4b688733ad8884586708814baf887f7686e877fb09886fae19986f038fa86e1fc958668d1dc8657ae2b86371c0b8614d3b185d9146085c7545d858ef5c1857d7839856b869a85229c4084905bc383f1601683ed371f83dda3d383bab4c783a423cc83742a3d835d270c8345447e82e309bd82e25bdb82db6ef982bd5c92829600ff82427e608210000c81c0946d81aa1c30
  | 6, 12 => 0x9678ca88964f0adf9648079d9622da529602e23c95dc0f60955f3ded94b1cd8f94ada464944290ad944069059417bb0793f9af5e93e5a95993a84ea19393cf45936d6a479342376192ac3a9692a69b209297d7ee9278f16c92779210926ba44d921d236c920c946f91fa643491c204e09175e87e9157fd5a9153e3cd910b64ff90e42a3e90cb0e6a90c20f0e90bd92a490ad448790a4b13190738bc2904fd7db904923019036d9dd90357ff88fe5b8198fe439838fbe36538f96905d8f93f4a68f5cf44e8f5b41178f5036c18f48f65c8f4820e88f4176b68f3fcb528f173e738f15cb7a8eef05ea8eed864e8ee932258e90e3948e6b8df88d562af98d2d513f
  | 6, 13 => 0xa101b766a0f42f7aa069d6e7a01100929fb1d15c9fadc3b09f42dfdc9f2ee7b89f2c17d29f21a8a59f1dce9a9ee348fb9ed629319ebb1e279e890cf59e8394f59e5767279e2dbe589d8783339d4c26929d3192fd9ce5677c9c8897909c84f47c9c7cb6b49c47926c9c2a12409c1d8a579bd1d8019bca97099bc7c11c9bc6ebd39b9687a79b8360ab9b4f21b09b2775489aa49e809aa3f86399dec2f299b553cb99b2ce8f998a5542997bc63b9965b7f2995f065f9927072f99233296992260f199179fc898f308cf98b27ea998a93b7e989007eb986ab6169802816a97b5c4cf979cddac976c0bb1975e9086970fe58296da815296b8edb796af946e96935f2a
  | 6, 14 => 0xaaeb80fbaacf9c70aac19820aaae9fcaaa7fbad6aa7496c5aa71903caa516a0faa4edbfeaa1c15f7aa19242faa143df1aa08281daa05aaeca9d8fc9da9bb1180a9b6507ca946d5aca92c046da8f761bfa8b1ec64a89fb9f0a89dcab0a88109efa7f62f17a7ef2edfa79d40e4a7800d2da73821eba6e7e522a6e3ee4aa6a378cba641e8a0a616968aa6128281a6084a97a6069ca6a5ca9ce7a5c9d6d2a5c32ccea59316f3a5595201a550ef9ba5480275a51c2a07a495c293a480cdd0a4751f1ca4467390a3e6bbdaa397503ba3910430a374c51ca36b3a9ea3056335a2a77c33a27ec634a2666f85a24bd05aa219dcb6a190e44aa185d9f4a11891aca10c96ba
  | 6, 15 => 0xb663b12eb636f39fb611c360b5ffd800b5cd529ab5c6a763b5b8eeadb5ac19c3b54530f1b52e8968b50afff7b4d57877b4a5a77ab482f664b4565877b441f038b40e4494b3fa0d13b3ce35d1b3c6d237b3a9d3f6b398c0aeb35e9c09b35b63c0b32a1e08b294733fb2832d7cb26ad728b248f4bdb21d51feb1f47a52b1ed975cb1ebe16bb1a27f24b1574064b0c7277fb08d0a5ab06c187eb05e1bdcb04851a4b0282001afef75c9afbbbc18afa3f1f3af9b40c2af81c9c5af1077b5af02237baf014101aeabf98fae513ff5ae311898ade7927fadd31105ad8439d5ac6125b2ac4a4ae8ac49b4c2ac420587ac146625ab9558f5ab83860aab39ba52ab38b9f3
  | 6, 16 => 0xc2f63c67c2906bc9c28fbb74c276095ec26c8d0dc2436098c231ccd5c22a3a9ac2136fa1c1c4e00dc0ecffafc0ba04c9c098a4c7c0986a46c07b4bedc05f6faec0569d63c04c4ee9c01a274ec0124934bfe75c50bf6e3197bf604482bf3280bfbee4454dbe6e5bf3be4d5dcabe420f5bbe2e3c0dbe2aff8bbe18c306bdb9293dbdb52a58bc4ec762bc268b4ebc06048ebc012d61bb61a7a0bb59b636bb34383fbb2d04f2bb2a32bebb210a7cbaf0d05abae8d9ebbac16888babc0b47ba26174fb9e702f2b9b5b060b99daaaeb991e627b989ec1cb950b703b939d991b91d8855b87f843db7fe49c9b7552c59b7431169b71cc139b6e96634b6e0177eb68df2db
  | 6, 17 => 0xcdb7b70fcdb0907ecd8cca2bcd45468bcd1e7d1ecd139f72cccd1d36ccc1dc61cc83e1f6cc5120b7cc39c357cc2845cfcb7f8c4ccb6841d3cb081f18caeb9b70cace1d8dca887169ca4ef162ca4b65bdca365a8ac9fdb88ac9d3fe25c9bed4e6c99de1e7c991eb7dc940ce95c915bab1c8ee2909c8e9993ec8c820b0c8c438c6c860a0d2c855967cc854e9c6c8357b33c81ed7dcc7c035c4c70cfc7bc6ad1323c696f9f7c661f438c63b31e0c61d2f5ec5cd6fd9c5cae93dc5b87569c59aea73c4fd7ae0c4aece0cc4a2856fc49749c6c4916540c481f70fc470d3a1c465b469c464d30cc421849ec3f9666dc3eff498c380fa4dc37a9e01c33d4113c3390f0b
  | 6, 18 => 0xd81ae453d81345e7d802caf0d8008c70d78a777dd76cdca4d75cc6e2d755dcb9d73d60e0d6f19b6ed6c20ac2d6bd451bd6b79a42d69bc3b2d65cf6f4d651864dd63ec23cd62597cbd607c1e4d5f2ee7ed5ea98e8d5b69d80d5b5caa0d5ace93ed59e56b2d58ad93cd54afafdd540d39ed50d5fc7d4c66fbad4a14a27d49b82d6d48103e5d442e8a3d43e90c7d41fb08bd4007c08d3fa8340d3c29d39d34b5394d3225edfd2f6df7cd2e51502d22d22afd2232349d1ca8305d1ae9b39d1a7ae52d1844af0d17eda47d16e6783d0dc6e55d0d3a13bd0b8c498d0a2e0aad05393d8cf933ecbcf62f9b3cf4d6758cede48f1ce7c7f1bce462d89ce2f3b1dcde69a33
  | 6, 19 => 0xe318fd0ae318eb6de2f3729ee2a57a7be286c68be283b555e2375352e2316428e22d262ae1f3c1abe1f20331e1ce3c1de1c4c416e1849bdae161d4e2e134161fe050f7b3dffa538ddfed5a42dfd356a0dfc48667dfab15dedf299cfedf1583acdf11839bdec637abde95d0acde8494abde7b954fde5dfc2edd57d54fdd4d7ae7dd167a8fdd03c0c0dcbb40a5dca70c8fdc9663ebdc92c715dc86dcf6dc8627fbdc54218adc0a0b83dbf3c541dbd6e439dbca292adba88756db9082e7dad5e777dac2889dda5a0c3fda531c37da2de251d9ed04f7d98f5280d96877a6d9250454d90b88ebd8ff1e36d8f383fad8cc9d2ad8670055d8415a78d83bbd0fd827786e
  | 6, 20 => 0xebbeff6debbc265aebaab9f3eb7b2ef9eb00d7e0eace4efdea716042ea702aeaea345496ea27a418e9360f7fe90368e1e8f9f722e8f7adf5e8d920c4e8b6879fe8a9c8e7e8a7455ee88d9fdbe8703de1e86c55dce85d7ea4e83bb1e0e8341b1be80808dae7c6ce44e7c35f42e7b5980ee7825f46e7673c1be734d3cae71abdcee6fc12ede6d12609e6cae839e6b6a718e698f1d5e6788bd6e66c92fbe658b2dde6589146e657fb50e62ba7dde6243c57e5f8406ce5edad72e5d537f9e58728ffe580f6c7e574e9d2e557b61be541bbb5e53d58bae50fcad9e4ff8f6fe4d8bb64e498d2fbe47a497ae458c67ce3fa5b0de3f3d329e3ea2b6fe3c07dfbe3ba6a32
  | 6, 21 => 0xf5851674f509fdd7f4f1a82cf49f7cb3f49eacd3f486f378f4603afcf45cff0cf44176e9f403b810f3f4f89cf3803ce8f32a2488f2b36325f25b3195f23f7728f2323363f22ea55df22d3e02f2199926f208af04f1e0b911f1cab197f1c025cbf1994104f1431753f12e4b5df103a984f05ad66aeff3263befc584bdef9e9c33ef84ff26ef78adb7ef5cb9faef48a05bef489846ef3f6504ef2e6223ef2cad93ef0537bbee7d1712ee75f4c6ee48b6bbee44bfeeee297679ee0220b8edebff52eda89b72eda7aa80ed7b9ae1ed5b591fed2150faed0c5ecfecfc661dec8faf72ec8bbb32ec79999fec4bda48ebfb3931ebefbe7aebe74499ebe7133eebbfa004
  | 6, 22 => 0xffe83b4fffe0e9b7ffdd4db3ff90fc52ff3e8533ff359994ff240698fea72436fe609339fe46909bfda65a0cfda28f18fd3b5006fd367b13fcfb078efcaee881fcaeb99ffcaaa596fca5ce1dfca50cc3fc66393ffbe74aa3fbd956fefbae8cfafb9dafd3fb8e208cfb8c9746fb80460dfb267038faf14422fac0e49dfa89ae24fa841a07fa438e44fa3e2c7cfa1023e4fa063156f9fe343cf9d7acc9f8ff2275f8ce9508f8a7f9aff89864f2f8614b10f83d1e68f82350a5f7f85fb9f7bccc32f78d594ef761950af7560a7bf737d7f0f7285ff1f6d2ed97f66b72a5f6540957f5fcba34f5e2db17f5a2cfd2f598718d
  | 7, 0 => 0x8bbea8708ac8c4208a115d808934d010883b66b087c9c300853b25d08485be90810a62407bfec8d07983db6078c48b2076e1a64076b26c6075f54fb072164de06afd4fc06a947f1065b88aa0635ec2905ca8ef705ab6a77055e9a900558e743053be41f0535e85f0532d2370514ad1205050e0104fa6d9d04defdab0478c49104715e16046b341a045b3bb6044d7671044918ea041cbc310405c0820405487603ddc97903ddb4b703b5059203a3b396038d424b0374f1ea0371beab031baaee02e65fec02c7e1c6027a6b3d02436c3d01dfe0b301bb2cb601925d2d0154eef401387c5e0118105d0106332200e7982100e2a47500b133e200868fed003b0509
  | 7, 1 => 0x132e5ae612e6d71512dc1a0212cfc4cb1288b0461231c29f122fef111210e8a611eba8b811b319ac119996821194d57e119004a5117fb2ac112ec5f5112353b811227e6f10c9a5761082e40b0fcdb3e10fb172a50fa21c940f7f57400f7738da0ef2837c0ec14a8e0ea73b9b0e86cb510e61175a0e5684bd0e25de390e2423290de053a40d7454fe0d719bf50d6a41550d39b4950cec1ba70cd494d50c932bb30c8fcf4b0c6d533b0c6a64f80c5f52d20c3ee54d0c2d1daa0bd00f4f0bcd61570bc6ac7d0bb309740b898b460b79ecc50b2284d00b1419d90aea59960ae4e73e0ac67fd80a200d4a09f6ba3909baeccb098923e809539c7e091e243408cb9ce1
  | 7, 2 => 0x1e6c77dd1dfc4fb01df4fadf1dca328c1dbff0491dbf2e791daf8ff81da5331f1da33ebf1d859dc01d7987dd1ce984f91cd264771c6686f61c22bae51c0377111b5236211b39e8c21abeba701a67ed6b1a370f6f1a10465919f58fc01994d115198257a31924cda418db83ad18c6cd3a1862f0f81826d6a6181b6ec81806210c17fec14d17e0543f17af592817919cb61783d36c1740cf131714a0de16eefcb716b0e23816b0be7416a0d74d169fdec21682538b1650371a164c0b3b160e528215f8679715eaa8c515d111ca15c5698315653d68155c4c6e14a0bc1214903bb41460a6581441040d1416b0c313fda56313bc39b613ad7a4213535a81133bd655
  | 7, 3 => 0x2a5af2ea29cbf64b29979e4e2996a85b293c0fd528d581f52885da4d2830cf20282ec36b282e0aca27bf8f0327b11bd22791efa127010f8626b85e482683b2fb267dfe142660d57026135ace25fd7cc625a5a00525999f732591c76d258bc16024f3d61424f266bc24e01f0f24cde72424c45f2824c03f502494566b2457932723e818dd23d298d4237b121b2366d2af2345d1712343251b22cd2fd5229a90492287efb022877ab222725c462201e1b321c1edf7218a64562176a61621677a51215485e020fa4ce020f0eb9120d83d99206c213a205f91de2059c65c1ffe574c1fde30151fc587ca1f6445561f14d9b71ecd9e481ec8cee61eb1f0a11eabde4b
  | 7, 4 => 0x359964b33592f584358f6ee5355cf286351b3eba350939373502d30834b1b4a734a5df6934a0616334824e4b346266f8343104be34070e2c339a4d6d3355b6583310bcf432a1c46d31fd8e6531f3ad76318797d6316210a2310ed1bb30e8222930c0ac5130aefd9e30a656f930a2bdc8307c57413034e8e0300d730830007fe02faa7f832fa0d4092f9ebac62f3d7c162f164a2a2ed8ed3c2ec9d2842ec65bc62eb036902e73ac012e69e7812e46958b2e3685c72e1f778a2e19b6e22df4cbec2ddaf74e2dd5e4112dca71d42dba570b2da2fbfc2d72caf82d4d54c12cb458b02c7c11932c6fea422c60eef42c0ba0a72c028ebf2b6d142c2b1126e02a5e56ce
  | 7, 5 => 0x403aa2ec3ff414543ff162513f6a061b3f3cca1a3f3b4be43f1be5e23f0c18a63ea08fc43e611e2d3e3b7bf63e2a98cc3db07c623d807afc3d7093d53d4269893d1f58a03d1bc8603cdef75a3c9e943e3c8abdd63c7fcf293c771e663c4e2a8a3c3d1c933bfbc27a3bb3e9403b97b0ca3b62a3043b2e08403ac39a043a75749a3a57310839ecf7dc39cae74639c62a57399658483977cb6c396fe2233936b2b9391f6c3e3898d3af3897499a387aa2db38769a903861051337eb4e1037cf64fc37cf236537c41bdf37c10e64378b94aa377ae475374a03d6371be02137093148369397e23668da8b3622b46f360d776e35d6de8935c4726635ac22d8359ae37e
  | 7, 6 => 0x4a058ddf4a04c69849fcdcc349cb5ef449c53bb149ada8f149a50a4549a3e91c48ebab6c48acad094891aa7f4859eb604819470e47ffbc8a47ef4efc47dc3ca447c2ddf347b74cd3479c2ab94798a982479295b9478cd28847899ae0472615a146f8474e46e5d29f46c5dd06465ec409464ba70945f94b6d45b3e40645a4de7d458ce263457b42064566e49144fb38f7448eeb01447f4c8044714c1744435040443331984404930443c8224a439c6158436f07e94336437e42fd434042d94c2d42b50acd4242dd0841dcf2c141be98b941be40194197cdb141953c0c416dd782415b09e6413d7bb7411eb6a2411605df40fbfef9409f8ab4407e9ace4052142b
  | 7, 7 => 0x536d4d265359b3fb530800f952baea5c52b1133e528cf08452368d0152324c4f52029f2b51e1ba9751d54e51519e474551750ba651682264515d39d75154e8345127dd345125eac6510b374150e9e2c950d632f750a187cf50816807506c24dd4fe884164fcdfcf24f9d3a074f780cbc4f67ad934f4026b54f36880c4f0a1a614eb014614ea2fe414e5a8cf94e42b01a4e40162e4e3716484e0a2cdf4dcc32744dbdc7b54d959b6f4d6d7cb44d5e5d8c4d5415874d3091f84cefaf374cba35bc4c9d082d4c87034d4c2e2dab4c18d7b74bfbcd8a4bd2582b4b5a26174b4480574b0cff514aac883f4aac3dc34aa74b354a9c663a4a97a0934a8512674a43c5f6
  | 7, 8 => 0x5e66f0635e6399fe5e4e7aea5e1717b35e055b835d6f4c635d44ea225d2de73a5d0c7e285cd6a9295c7bdf605c6aa0065c4051925c0102275be23d125bd8f5bf5b99d9e55b96d7675b8d4f6b5b5d46ae5b45e9a95b221e865af33ad65ac252a75a9973f75a94f74e5a85dc805a7c05d15a06035559fe281759c808ea59bf3e1359b8f8d459b3ce0359a936995977c60658fc5c9c58a549a95878a5ac583f96595810509157f89b7457a4a252578794ff577ac78a575732b956f76e8856f73cc156e55a4156d73f1f56aa92da567a3c0b55ddc9fa55ca845455204f805516521354e78c6954daeb1f548cc5b55478803b53dc75bd539e2506539944a453857156
  | 7, 9 => 0x6bad69396ba21ac26b7aa4ea6b78b4ba6b584cd06b4113d56b1381826b02ee206aa680f36a6356dd6a5e2e496a03c48169cd1f9469c67d5369b06abd697efa2a69431b1968f9245d689eda766845e96467d5fceb676f473c672e59816728436f670a5f7466f4d3a066c0728d66531f0b664606fd6625159d64f66f0d64875a6a6487385b64747c22645625fe6455f2216434111b62d4eeda62cb7f0262b7c7fd629c0816624b2c8961eea8e661e4b65861d63c5961ac3cee6175c9e861698806615ea2ed61204c1e60f8d64660f2734e60dda77760d6c19560d53f97608d545560867eb160808b51603fd0126001d5a75f67b4eb5f165cf25eb0a15f5e91211b
  | 7, 10 => 0x784229d5784166e8780cde3877f91bf477a5ef7f76d0c1e376bcfd9d768b95547685a3e8767b2076761ee8ec75e8794b75d26a9f75c5b47475c117c075b181ed75acfccc7583bad2757bbdb87543508b754218e674e94d0974b948fb749472c57480d247747f65287438a398743129e87413256c739446207367f3937357c99472df1e8672bc21e472a5e96d727d8857723416fc7224cbf97211011571d0983e719645337160043b708db2d5704a65906f61c3f26f43ea976efb140d6eec8df16ebfcb176e9e44216e98553f6e6252416e5c8f106e4253e66dcd307d6d9722a26d8340c86d7b8cdc6d7663b46d72199c6d70ac7d6d57c1b96cdc10756c0ecbaf
  | 7, 11 => 0x82e7ea2982ca3dec82b308ac829600ff82771924825d3a7f823c15fd82045bf681a30f918130b740812d517a81220cbe8115682e808efa9b8077f719802b755c7fca39d47fc2e3f07fb49baf7f93f1847f8349fe7ed9ecf27e6c32297e49c0ca7e2a12b67e0febbf7df7b7d97dc7732a7dc6060b7db8f8e07db3fede7d945c937d80f6937d76b7087d6ef37c7d6e825a7d5e01fc7d4e98d77d19276c7cff47577ccfd06b7ccd82057c5ce5bc7c2395e47be4edde7bddeb747b4e81d47b4b2ef97b483cc37b38ee6a7adeaeee7a8d2c777a7fc5a97a76ac3e7a5716df7a451b037a1b180479fd2fbd79faa6447952a44e792a76d3789e7b0c784d1d887844ff22
  | 7, 12 => 0x8d17cfa38d15c3858d0a84aa8ccda0508ccad26d8ca085fe8be93fc38baa665b8ba664528ba3db628b55b5f88b37c86b8b07fee68aeb1c628addff2e8ab862ad8a9f31418a5a917d8a4444178a22a43e8a224c2889dea0d689d7460b891c294588e78e8188ddb23a88d6051288cc1d9488cb8f6e88b5fc048899a5608869664f885e50b388320b9e87e29fff87b5d46687846d87874a584a873ce128871ac4fd870f8c9a870ce97986e1fc9586dafd7686d1922f8698a2f585e7ee4185ae6d3f859d96c6858ef5c1857aead4851e3772850bebc384f7cd5e84eb872d84b77d6d849e607084366cf78428a1a98369c1f58352eaf483358b6c83324e8f8315c732
  | 7, 13 => 0x97d2aaca979e95799781008d974f6ef4971dca5a96e1771695fc3ef995a8d53d957c051895522fc3954c1bfa94b4fa7594945a09945db65794502a65944b4964941f7fc493e120c093d56e6b93a84ea1931bfd9992cfb15a92be588f9297d5c5928cbc7b92646ea391ecb7d991b41eab91aeb734917e05679176a9b49172167c917016bd9157fd5a9144f6149133136590c20f0e907da581906c05739063d3a49050defa904a09fe903b5a43900e35ef8fced5ce8fa4fb548f93f4a68f68e0b38f5cf44e8f577a9f8eed864e8ed298248ec18bb78e9b012b8e9288ef8e9106df8e5ff6d78e5910f58e3d634f8e032ec18de04ada8dd613028dc02d048d922570
  | 7, 14 => 0xa19e83e6a190e44aa18dea4ea186a4eda1827db4a15ce8ffa14f8231a0f9ab16a0d0a45ea0cfbfc5a0b0d0eba06ff038a06a0ba9a04acc1ea006866a9fee243f9fbed9729f67cab99f4d72d69f42dfdc9f2bf38e9edb144d9ed629319e8fb9389e5944149e2dbe589e05792c9df02fc19dd97e959dd249f19dc1a8b89d5b85b99d4e037f9ce503cd9cd4d4749c6e1dd79c14133a9ba312b49b3b93bf9b0590289ae2e1f49acf7e1f9aa3f8639a850e289a5e5fd59a3b7aaf99f4b2f699884166996dd3cc99428cac9937be1a99179fc8990e95b29909388398ce462898c6859298be673d989e750f9885625f986ab6169832dbef9830983f981d3ae398196824
  | 7, 15 => 0xac2a5629ac08012babf9e0bdabf783c4abbee1c4ab94a992ab8739f5ab78be69ab74f234ab5944a7ab49c28aab0e0fa3aaee736eaadfb3faaadedeb1aaaa4cddaa90d43daa020b17a9c2e99ca99cd265a9851227a8b1ec64a8948f16a87daad0a8729471a8615918a7db6d6fa7c839a2a778c454a74fa659a747b3a1a7153f15a715035ca6ea9da8a6bdcddda6768364a6102fd1a5f1ecc4a55df34aa54fb864a543a8c3a4f94880a4e9b397a4dc312ea4c25faea4aa894da4a7ac98a497a2f7a434ba03a3b74bbea3a7b9afa3898700a3285326a2f3526ca293f09fa28e19baa26b9c69a24ca910a241a4fda23da854a22d73c5a1fefb51a1fc13b2a1cc0342
  | 7, 16 => 0xb52e8968b51960c5b511409cb4e1c9b0b4d57877b4734b87b46b6fb3b45fa2a1b45d4cd6b453e18fb4265a72b401a675b3ffe0c5b3f82c57b398c0aeb34cace1b320141eb31eb77ab3162dc0b2e37348b2e26436b29c2d66b299699db2832d7cb23ccd8fb223c772b20837f8b176d427b1591675b1514e89b13f9c81b1200722b0f208b0b0da7c02b0d33885b098c836b08d0a5ab086c2b3b085131bafbbda67af9bda1caf81c9c5af196d51aedd696eaea873a6aea45c1eae972db8ae58c01fae46da96adfd644fadfaec91adf95653add31105adbb5be8ad7b17e1ad7796d4ad7136f2ad444677ad3be70cacfdeca1acb7aac9ac75ed0fac6d534eac6a27a0
  | 7, 17 => 0xc273569ec2436098c1d0ef29c172c3d7c1573223c10d345ac1009540c0e46e0dc0de16d9c0a7fd53bfb0bb14bfad3a07bf604482bf3df222bf11ad0dbeec347ebeab9042be3ae4efbe16890ebdcb34bdbdc4de85bdc06684bd3696c7bd2416a1bcff855dbc878051bc2fc6b6bc1ca523bbece67cbbce6b82bbcd4431bb806acdbb629a3abb61a7a0bb35131dbad603c7bac02397bab6ad22baad4bd3ba4894cfb9fb3ed2b9b508d6b9a82248b985498cb8cf998fb8af93dcb893c449b867cf20b85c1267b82ebfcdb80decfdb7fafb32b7abc222b7a27342b7901f62b725776ab6f7c182b68ad78fb66a5d36b66361b7b657f013b5ffd800b583c673b54a1540
  | 7, 18 => 0xcfd785f5cf933ecbcf4e52a2cf3115a0cf2afe9ecf1d5e9bcf019eb4cee27a34ce43ae61ce317d5acdba5a30cdb5d8c2cd6d5593cccd1d36ccc52f3ccc13e0cdcbffae46cbcbe528cba4b9ddcb69ce5ecb675f7fcaea07e8caac0d7dcaa402a1ca91b59aca7c096fca73a4a4ca33ecfcc9d81675c9d3fe25c9c03996c9a305dfc977419bc95b1a9dc8f8b2c0c8b0bc41c8870988c87d2bb5c8357b33c7fc6e05c7f2e609c7b969a6c796669ac77fa827c7433378c722c4afc698a4f3c68d83fac5a5e5b9c5545aadc4debdb0c4cf2a05c4cc83fec4a93b1dc4a52cf7c4828b8bc46975e9c45b15b3c4454f72c407a5f9c3c143e6c3bdc268c31a44bac3101f35
  | 7, 19 => 0xdbace4cedbaaaeb5db73afb5db5f4acddb3dab48dad162fdda803c01d9dbfa52d9c6cb2fd9466881d92e2414d874624dd8483f97d825c4b2d813239dd807b160d7e03b88d7c12904d7bbce97d7781e3dd76cdca4d7567f3bd7287317d716699ed71460e3d6d828a2d6be49fdd68c982fd63d492cd5fe0fffd5f4e3d1d558a97bd55880b5d556b1f8d5207e7ed4f57348d4ee9b61d4e3be7bd4d44b3ed4b92004d4a7688bd466f399d45b27ced440f37ad40eda1dd3fcff7dd3e6bbecd3d4dddad3b44c3bd3a9581ed3571d07d26c02f7d25fdb2ad25533f1d1e29601d1c6eaa5d1bac628d1a7ae52d195e9f8d17225bbd15b5376d0f86a60d0e8e5bdd0df1bf1
  | 7, 20 => 0xe5f51763e5de61c7e5d537f9e5bab4fce574e9d2e56a5a13e5671822e4ee1657e4c24696e4b2b426e4844c2be458c67ce42ad462e41a242ee3b93d05e3b453c5e3b38938e398d376e38ab7aee35cc72ae2f59de5e2d0f16ee2ba2073e2b96760e2a82170e1c39079e1b74c1fe19503d1e183f5d5e1591fade1360107e0e3dbfae0e275e3e0cafb5ae08f715ae065c2a8e01d51f1e00d90b2dfd37b9ddfd0b776dfb96348dfa88eb9df6b7fc2df4942a5dedd0372decab7badeb61762dea768b3de8ede08de5587e5de498400de49630fde49087ede41b497de3b6f58de165839ddf7d386ddde2f58dd89a623dd27ac9bdc197d18dc04b77edbc75a90dbc56ea0
  | 7, 21 => 0xf1de31ecf1d1c3c1f1c73106f1aa71f6f165d328f1579f18f0ba83bff0a7d2fdf09c0395f0923e93f07522b8f06e53cbf047ce9cefdaafc1efb88192efafc2ddef30bf63ef19a4d0ef015542eedcafc2ee94a449ee894606ee803053ee5cbc09ee297679edde2a89edb79962ed7e5340ed13ceafec520c9cec3903c7ec000843ebbeff6debaab9f3eb9e1ad9eb9651bfeb9304d6eb80d15beb63c747eb412c1eeb222eefeae2002eeae147e4eaa78c21ea44fc3cea043008e9dfdbbde8fc81f8e8f7adf5e8c9bbdbe8bab8e2e8a7455ee881f5cbe858247ee7add361e77177a8e75621b1e71abdcee6c57e21e680779ce6777e7de6711f6ae65553bee61c5f1f
  | 7, 22 => 0xfafd96fafafc04f4faea6e76fad792e2fabea793faac740bfa9ef1a2fa9321d7fa6aefcffa25c3a2f9f77a77f98fd556f97d6641f96dfabbf8de76a6f8b4b663f88e5610f8614b10f82e5cddf82aba96f82350a5f821a1bdf81404faf8097200f7c1bbc5f7bb4c96f7a0f73ef79cbb55f7740959f7568747f708134df6f4507cf6c5c63ff6a9cb55f6a2564ef6883adcf64cc6a8f5e595ebf5e2db17f581bfe3f56e4c46f5387731f534affbf531260cf52540dbf4a423e9f469dc77f41c0488f3e6b4a2f3afeee8f36a8a87f31ebf5af30bc607f30640ecf300452cf2fcb59ff29802e9f2640f8ef238c863f21fbfcaf2091ed0f1fe0360f1f48c5ff1e0b911
  | 7, 23 => 0xffb3f673ff9838c8ff3d1588ff320950fef2921bfeca0541fe8b8b1ffe609339fe30dc64fe24198cfde62626fde41d6bfdaa8cb2fd8afa16fd87d69ffd1d54b4fd03f230fc7614e9fc73cc8dfc28594efc0689a7fbc42e5bfb9c1d90fb2abd33fb0e3fb5fafec3af
  | 8, 0 => 0x3a4a87f93a2919be387f886f37c164933578c84e34bd92e334a3b43e33dbc03533ac494933833edf3263f9b82fdad6522f21b87a2f164a2a2cbd25fd2c9d909e27f3768b2781934226c74c0626c5dee7268e2ccc2563fe1925029ba3249d63ef2358f6eb22d42c9421f40ce01dbf2e791d43fbd41d291e511cc1ea541c3bd1d81c1a73291ae554351acafc52186b8f5c180f157b168319a414e281d5131d3b5412ccf87012b53745126f593f0f970d4b0f52f7e70de1f81f0d2e3d660cc838990cc27f900b8bbf6b0a3f153309efeca509d69a71093db6800895591f0766c93f072164de06d33f7405a02dba0499b2c1044918ea02c7e1c6010c7f3d009cec3f
  | 8, 1 => 0x740bdf8c73e927a1739f2b3971631f67705b21326fef2b266da913f96d7b8cdc6d16df326bee9c076be3cd786aae48df6a75398c69da4585690b81846728436f67108e5265c285b86438425e63ff7f4761d2dd3a603fd0126001d5a75f938c875e4e7aea5c4884d65be34c245a24f22f59bf3e13595bb8d458bcfd2355fdc57d55da71805390ad1951bfab7251726d4d50d632f750a840dd5072fcc45036a9804fed6a864de98c734dcff4e94be20cd84bba97004b550f714acbdc1e4937a4af4842b8b8479295b94716cec646e757da44aae8624433319842de074341e4c453409f8ab44026c499400015073ff1a89f3fd89f2f3d4e78a53c8abdd63bcc4b8e
  | 8, 2 => 0xb1107f00af8e44b8af7aafbbad7136f2ad052152acd99b96aaea7c7eaabb0592a9e770fda99d0106a9536d8da91c00b9a8f48ae1a831e22ca7de7870a6ea9da8a643b4c5a61c3eeda558841ea51431d7a3ac4ce7a1232981a0c6aa12a06ff038a05927dd9e05792c9dd97e959d717a869cf9c3bc9cee05e09c4dfd449b0132a19972845b99661cd897e4107295b97c50958aec4594ffe11f9492ddb292e1305c91ffdd0791c994b7917f8e9790c13cd3902d5b0c8eabe4628d8425078cac4f718afce0bc89941c66859d96c6849badb08402ce3784013fe783d13bd9814818738128f3f38077f7197e2a903d7dd7bdf57db0481d7b9abeb8768bc93175b7bbb0
  | 8, 3 => 0xebe13684eadf4d6eea3d5493ea15debbe8f3ed30e78c552be72b167be71fa43ee6f82e66e2ecd0b8e183f5d5df0b1436defad26fde49087ede355179de199192dbdd221adabcacbbd9e2caf7d963f390d71460e3d70ad8e7d6dad02ad69e5019d676da41d5be2d13d3bd1fd5d304bc80d15b5376cff609b7ce904c00cd52d7cdcc3c097fcae5370fc9d81675c7abb727c6457565c5825014c52293c1c5164b1ec3753fb4c33bcbb0c3101f35bfb0bb14beb3ccfabdc06684bd4946fdbd15572dbc41653bbbcf9da7bb553d6fbae78f97ba06664cb940c30cb9046fc8b7794bf6b6e02c80b535655eb401a675b3f4240cb399a266b34cace1b1838f47b178830f
  | 8, 4 => 0xfffdfc59ffb3f673fed07470fdf4a2a0fb32252bf8437cc5f779aaaaf6c5c63ff6a010b9f5b49804f3caa704f3c7c4c5f36e4cfcf2c5148df071128beeb98278edfb11d3ec9f0221
  | 9, 0 => 0xf9554771f92dd199ee12c54de5f2c308d43a869fc02871debc1d1430b749d50ab03b1c5fa0e1879590600b5162a89ff75d017f515a785beb575aab9646d957713ef2c93019570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ff00ff00ff00ff00cccccccccccccccc00000000fffff0f0ffff3030ffff3030ffff000000000000ff33ff33ff00ff00aaaaaaaaaaaaaaaa
  | 0, 1 => 0xff33ff30ff00ff003333303033333030ffffccccffffcccccccc3030cccc3030ffffffff00000000cccccfcfcccccfcfaaaaafafaaaaafaffffff0f0aaaaa0a0
  | 0, 2 => 0xffffffffaaaaaaaafffff0f0000000000000ffff0000ffffffffaaaaaaaaaaaaff00ff0cff00ff0cff00ff0fff00ff0033330000333300000000cfcf0000cfcf
  | 0, 3 => 0xccccffffccccfffffcfc0303fcfc0303303030303030303000000000ffffffffff00ff0fff00ff0ffffffcfcfffffcfccccc3333cccc3333fffff0f00000f0f0
  | 0, 4 => 0x303fcfc0303fcfccccccfcfcfcfcfcf33333333303030300000000055555555ccccc3c3ccccc3c3fcfc0000fcfc0000ffffffffcccccccccccccfcf00000f0f
  | 0, 5 => 0xcccccfcfc0c0cfcffcfcfcfc00000000cccccccccfcfcfcfcccc0303cccc0303f0f0f0f0f0f0f0f0333330303f3f3030fffff0f0fffff0f00000ffffffff0000
  | 0, 6 => 0xffffffffcccccfcfcccccfcf000000000000333300003333ffffffff00000f0fcccccfcfccccccccffffffff00000303ffff303000000000cccccccc33333333
  | 0, 7 => 0xfffffafaaaaaaaaa0000303000003030ffff0000cccc00000000ffffaaaaaaaa00000000ffff000000000f0fffffffff3333303030303030ffaaf0a0ffaaf0a0
  | 0, 8 => 0xffff303030303030ffff0f0f00000f0fff00ff03ff00ff0300000f0ffffff0f00f0f0f0f0f0f0f0fff00ffffffaaffaa33333333333330303333333300000000
  | 0, 9 => 0xff00ffffff00ff000000f0f00000f0f0ffff0303ffff0303eeeeeeeeaaaaaaaafffff0f0f0f0f0f0ffffffff00000c0cbbbbbbbbaaaaaaaafcfcfcfcfcfcfcfc
  | 0, 10 => 0xffffffffffffeeeeefefaaaaaaaa33330000000000003333333333333333ffff00000000ffffffffffffffff0000fffff0f000000f0fffffffff0000ffff
  | 0, 11 => 0x3030303fcfcfcfcaaaaaeaeaaaaaeaebbbbbabaaaaaaaaa00cc00cc00ff00ffcccccccccccccfcffffffcfc000000000000f0f0fffff0f0aaaaababaaaaabab
  | 0, 12 => 0xaaaaafafaaaaaaaacccccfcfcdcdcfcfffffffffaaaaafafffff0000aaaa5555fcfcfcfc030303030000ffff5555aaaa0000fcfc0000fcfc3333303032323030
  | 0, 13 => 0xffffffff333330303333303000000000ff33ff00ff00ff00ffbbffbbffaaffaaffaaffafffaaffafff33ff33ff22ff22cccccccc99999999c0c03030c0c03030
  | 0, 14 => 0x303030303030303000055555555555500000f0f00000f0fccccc0c0ccccc0c0fcfcf0f0fcfcf0f0ccccc0c0c0c0c0c0ccccfcfcccccfcfc0000f0f0f0f0f0f0
  | 0, 15 => 0xfffffffffffffafafffffefeaaaaaaaaaaaaffffaaaaaaaafffffcfcfcfcfcfcfffff0f0fafaf0f00303ffff0303ffff0000030300000303aaaaeeeeaaaaeeee
  | 1, 0 => 0xf0f55555f5faaaaffffaaaaeeeeffff0f0fffff0000ababababaaaaaaaafffffffffffff0f003030f0f03030f0ff0f0f0f00000f0f0cccc0000cccc0000
  | 1, 1 => 0xc0c0c0c0ccccccccccccc8c8c8c8c8c80000fcfcfcfcfcfc33333333ffff3333fefeaaaaaaaaaaaa000000000f0f0f0fff00ffccff00ffcc000000000000ffff
  | 1, 2 => 0xfcfcfcfcf8f8f8f8f0f0fcfcf0f0fcfc0000cccc0000ccccccccccccc0c0c0c0cccccccc8888cccccccccccc00000000f0f0fffff0f0ffffccccccccffffcccc
  | 1, 3 => 0xfffffcfcccccccccccccc0c000000000fffffffffcfcfcfc03030303ffffffff00000f0f0f0f0f0fffffffff0000cccc0000050555555555ffff030303030303
  | 1, 4 => 0xffaaffffffaaffaaffffcccc00000000fcfcfcfcfffffcfcccccccccffffffff00000000ccccccccffffeeeeaaaaaaaa0f0f0f0f00000f0ff0f0f0f0c0c0f0f0
  | 1, 5 => 0xf0f0f0f0fffff0f0fffffcfcf0f0f0f0ff03ff03ff00ff00cccccccc55555555ffff0000fafa00000000ffff000000000303030307070707ffff0000ffffffff
  | 1, 6 => 0xffff0000ffff55550000000055550000ffffccccccccccccf0f0f0f0ffffffff00000000fcfcfcfcffff0c0cffff0c0cfcfcfcfcccccfcfc00000f0f00000000
  | 1, 7 => 0x3333333300003333c0c0f0f0c0c0f0f0f0f00000ffff00000f0f03030f0f0303ccccccccc8c8c8c8fffffffff0f0f0f0f0f0f0f0f4f4f4f4fffff0f0fcfcf0f0
  | 1, 8 => 0xfefefefeaaaaaaaaf0f0f0f0fcfcfcfcffff0303ffff0000ff00ffffff00ffaaffff0000f0f00000ffff0000aaaa00000000000000005555cccccccc0000cccc
  | 1, 9 => 0xf3f3f0f0f3f3f0f0f0f0f0f0f5f5f0f0fcfcf0f0fffff0f0ffffffffffffaaaafffffffffcfcf0f0fcfcf0f0000000000c0c0f0f0c0c0f0fc0c0ccccc0c0cccc
  | 1, 10 => 0x30303030303cccc000000000000bbbbaaaaaaaaaaaacccc0000ffff00003333333333333f3fccccccccccccc0c0fcfcfcfcf0f0f0f05555000055555555
  | 1, 11 => 0x33333333333333333f3f3f3fffffffffffffcccc0000ccccffffffff0000ffff5555fffffffff0f0ccccc0c0fffffafa00000000ffff3333ffff0000
  | 1, 12 => 0x33333f3f33333f3ff0f0f0f0a0a0f0f033333f3f3f3f3f3feeeeffffaaaaaaaafcfc0000ffff000000ff000000ff00ffffffffff030303030303030300000000
  | 1, 13 => 0xfffff0f0fffffcfc3333333333330000030303030f0f0f0fcfcfcccccfcfcccceeeeeeeeaaaaeeee00000c0c00000c0c0101010155555555ccccccccccccc8c8
  | 1, 14 => 0xccccf0f0ccccf0f0ff00ff00ff00ff0fffff0000aaaaaaaa4444444455555555cfcfcfcfccccccccffffffffeeeeeeeecccccccc88888888fcfcfcfcf0f0fcfc
  | 1, 15 => 0xfffffcfcfefefcfcfcfcf8f8f8f8f8f8ffffffff00003333fffffcfcfffff8f8ffffffff55550000fcfcfcfcfffffffffffffcfcffff0000fffffcfcfffff0f0
  | 2, 0 => 0x30300000f0fccccc0c0ccccccccf0f0f0f0fffffcfc00000000ffff3333fcfcfcfcfcfcf0f0fffffffffafafafafafaffffaaaaaaaafffff0f0fefef0f0
  | 2, 1 => 0xff00ffffff00ffcc00000000ffffccccffff0000555555550000000055555050fcfcf0f0fcfcfcfc00000000111111110000fcfc0000f0f0ffffccccffff0000
  | 2, 2 => 0xcccccccccdcdcdcdccccfcfc0000f0f0ffff0000ffff3333ffffffff0000555500000000fffffcfc00000303ffffffffffffffffaaaaeeeefcfcfcfc0000fcfc
  | 2, 3 => 0xffff0000ccccfcfcf0f0f0f0f0f0f0f0f0f0f3f3f0f0c0c0f0f00000f0f000000000ffffaaaa0303000003030000fffffcfcfafaf8f8ccccccccddddcccc
  | 2, 4 => 0x3333333322222222eeeeaaaaaaaaaaaa00003333ffffffff00000f0f05050f0f0000000000000f0fcccccccccccc0000fffffcfcaaaaa8a8f3f3f0f0f0f0f0f0
  | 2, 5 => 0xffffeeeeeeeeeeeecccc888888888888ffff0000eeee0000ffff0000fcfc0000fffffffffffffcfcfcfcfffffcfcffffffff0000ffff0f0fccccc0c0c8c8c0c0
  | 2, 6 => 0xffff3333ffff0f0f0f0f03030303ffffffff44444444fcfc0000f0f00000fffffffffefefefefcfcfcfca8a8a8a80000ffff0000aaaa0000ffff0000f0f0
  | 2, 7 => 0xffff0f0fffff0000111155555555ccccccccc0c0ccccaaaaaaaaaaaaafaf0000000003030303aaaabbbbaaaaaaaacccccccccfcfccccfefefafaaaaaaaaa
  | 2, 8 => 0xcccc0f0fcccc0f0feeeeeaeaaaaaaaaaffff0303ffff0f0f000003030f0f0f0fffffffffaaaaffffccccccccdddddddd00000000444444443333030333330303
  | 2, 9 => 0xfffffafafafafafaffffffffccccffffffffcccceeeecccc00000f0f03030f0ffffff0f0ffffffffff00ff33ff00ff00ffffffffcccc00003333333332323232
  | 2, 10 => 0xccccffffccccccccffffffffccccc0c0ffffccccffff8888fcfcfcfcfcfc0000ccccffff00000000000000000f0f0000ffffccccfffffffff3f3f3f3f0f0f0f0
  | 2, 11 => 0xccccccccccccfffff0f0ffff000000000000000000003333fcfc000000000000000000003333ffffffffffff33330000fffff0f0ffff00000000000005050505
  | 2, 12 => 0xffffffffeeeeaaaa0000000033330000cccc0000ffffffffcccc0000ccccccccffffccccf0f0c0c0f0f0f0f0f0f0ffff0000333300000000fffffffff0f0ffff
  | 2, 13 => 0xffffc0c0ffffc0c0f0f0f0f0f3f3f3f3ffff0000ffffccccffffccccaaaa8888ccccffff0000ffffffffccccfcfcccccf0f0fffff0f0f0f0f0f0ffffffffffff
  | 2, 14 => 0xffffffffffffeeeeccccffffffffffff0000333333333333fffffffffcfc0000f0f0f3f3f0f0f3f3000033330000fffff0f0f0f0f5f5f5f5
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x580c0c1f00282c0c1e0280140e010007438a170581c360a5058680c1900285c30070301542e16038181ca160302800155058500e0607282c0e1305001416070902800a0b03000221050581c1e0007282c1a0606001416070302812a08038180a045
  | 5, 0, 1 => 0x581c0c2f00281c0c2e168014160d030b000a17030ac0a2850581c0c001528a40c05000a141606028004ea170581c0c2650b01c0c0012a82c0e1b05001416070302848a0b038184600505818440007280c0c000887142c07030001ca210381840005
  | 5, 0, 2 => 0xb82c0e061ca81c0c000707141607008001ca0b038e0360551b81c0c360028185605000a1468070302812a0b03030003551a01c0c3300282c100703029416070309800a320381814005018c40c0008a85c0e060707140c0a0005438a06158c000155
  | 5, 0, 3 => 0xb9180e0602a82c0e450500146207030001ca0703014004451a01c360a00282c0e06000e540e061800086a0701108560550b01c0c0020a80c04060010141606050242aa0b1f81c0c0a50581832001f282c7a060003940c2b028f076a0703028003a5
  | 5, 0, 4 => 0x290080c260029440e06028014a04f028009ca0b26818140050581c0c4c05292c0c05000a14161b050002aa1603818140950b018000e0aa9280e060500141607009243aa0624014002852381c0c0020282c0e060483942e18030142aa170581c0c0a5
  | 5, 0, 5 => 0x390856052ba82c0e062b0294160303000aaa0615800a8285030001c150e285ca6061581541614038184ca160386c140050b8d00e060528a4a6060280142e0b038043aa0b03064004350b81c040613282c0c2600055416070d8001ca0b038181c245
  | 5, 0, 6 => 0x581800390aa82c0e060600140c2b0c80038a16038184c005290080c001ca81c0c2e000954a6061581400a0703028000451a01c0c0a00282c06070080142e0b0181822a0703028121c50581c0c4907282c1007030394160703028b0a14030ac0a285
  | 5, 0, 7 => 0x581c001d2e285c0e020302942e0b038181ca0b0302800155290080c0a00281c360a00071416140381872a060280086285058fc0e0607281c0c00070e942e03010180aa1705818141550b01c0c5b00285c0e02030e54b4070302800a17038180a595
  | 5, 0, 8 => 0x581c360a04a82cc8061581540e063181400a0b030ac0a6250b9400c0530a94c0c480280142c07030b400a170581c0c605038184c000e285c2c0703029416140381814a160381800395038180a002fa82c0e060517947e160381814a0b03818ba0e5
  | 5, 0, 9 => 0x191340c0500285c16073507546806050002aa1703818141c50581c0c2b34a85c0e06158c140e06000e438a0b008003a1551481c0c3000282c0c19340014160703028cea4b298180a00505818440a00285c1607031994ca0b0381814a160381814005
  | 5, 0, 10 => 0x290080c0007282c0e421581541607368003aa651a01c0c0a5058f40c0a00285c1606070554b407030001ca17018080c54503818000e0228d00e060003940e060500038a0701004001d50a14c0c2b02a82c0e6c008754a60615800a8a0b039ac360a5
  | 5, 0, 11 => 0x340401c0c05503014002838285c16061586547e16038181ca17038080c0e53781c0c0037282c0c0007055416290306400a530301400435
  | 6, 0, 0 => 0xd1680c220280181606158b4001560113c56050005580e0602800f21c6030ac0a780a87181614030ac0a1560381800543b8718164b038180a766038180a003a8118000b03818140951a01c0c05001d580c0500054e01c6058fc0e06159d182e07031cc0a1c60b82c9607031c98160638800a8156
  | 6, 0, 1 => 0xb82c52070d8158160624014fa156418580c050005582e0b038180a8260581902050005582e0d01018568063f82c1007030158167e0d01c0c0560b8580c2b028558160703014fa436059f00e063900182e0b3d81c0c5460581c0c002003981614038180a1d62801c9e2b028018162903014007a6
  | 6, 0, 2 => 0x58a40c220015180e0617014008a60b82c3407031d19122b028002a1c60b82c0c050a9d5804060280086886058680e06028258a417010180a4360581c0c2b02a1d8a40b03818000e60581856054305581685030140075603818e8003a8718167e03818560560581c0c4802a118b4070301400756
  | 6, 0, 3 => 0x581c0c900010d8160703204005460381856492a07180e062423c001c60581c022b249518161403818568e60581c560500171852160a01c0c0562801856050a8918160703014008d62901890050015d80e0615801181c60581c0c8b1581582e1603818565460581c0c053c13981607030280a006
  | 6, 0, 4 => 0x58a40e0602a6581698038180a00605834280615a0182e07010192e056148581a06400018a402030ac0a766038192c050007180c2b0f8012a1c6038189094000718000b030ac32005418580e060015182e0b030ad26156108a47a06490018160703028001562d018900500055816064881400616
  | 6, 0, 5 => 0x4182c0e06000398160615864003564e81c0c050027182c0703000a80e60581856050a9d98341603014001560b82c0e0602a6d9342903014001560381800542707182e0b03818a87560591c0e060280182e07031200a57603818e605000718160701018140060581c242b0280182e0b03818560e6
  | 6, 0, 6 => 0x290080c05001d594407030ac0a1c60386c0a003a8718520703240001c60b8a40c050a87182e50030142a4e6058a40e06000958b40703120005460ba680c2b028558160602801421560581c0c0a1b0018160650014001560581d12050013993a17038185c056058680c05001e993e07030ad3c006
  | 6, 0, 7 => 0xb82c1a064010d82e0b0386c560563e01c0c050007181607030aca8766058340e01158018001603818000e50581c0ca5480018341603818005460b9ec2c070301582e07030ad201c60b82c0e061589580e065200086a360b92c0e060287182e0b03120a81560593c0a002185580e0602800c21c6
  | 6, 0, 8 => 0x58680e06000398a00602801544e62912c0c050015d82e0703014863b60581c0c052f1d58161603818140060b82c0e0602aa58161a03088005460b8a40e062a0719500602800863b6030ac0a002b8a187e16038180a7560b81c0406029d5816a7278ac0a1560ba980e0624015852160381814006
  | 6, 0, 9 => 0x148580c22028018160703014009b60581856720005582e5003818900560581c0c002a1d581607030ad282460b8080c4802855816070302800b06038195e90000718000b0386c140050381856053e87195c0703014001c60581d5a2b0280181607030ac0aac60b82c52ab030158a402030ace4006
  | 6, 0, 10 => 0x38196805002cd85206028002a1c6058a5640602801934061581400156290080c480015193a07030b80a0062802c0c050018581607030ac0a9960b82c0e06051d582eae5301c0c0560581962050005582e0701018567260b82c0e06029dd82e4b038180a5760b0340c2b4000187e29038180a3a6
  | 6, 0, 11 => 0x581800540a9858a414010189005610ae00e06490018960703014001c60b8580e06029d58160d03200007560583406060280181607030800a00605adc0c2b02ad98161a038180a246058a40e06029e181607031d0127560bad40e0615a498160703124801d60581900001a8f981614038180a756
  | 6, 0, 12 => 0x1a0a40e060282581614031200a156058180a005e05582e07030ad761c6058a40e06029258160703250007760381856053e95d82e07030143a1c65d0580c050005580e0615a40001c6190a40e060280182e0701018905460581c0cb902891816062601486156038180a001f0718161a0386c0a006
  | 6, 0, 13 => 0x581c0c92000f9816c2030ac0ac160b82c0e01159519060b0401c0c056032bc0a000a87181606600002a4e6058a40e890280181606158017e1560b01c0c2b0500182e29038180a3a6058183ebe00255816140381856726148197a05000718fc5a1481c0c056058a40e01001518521603818e4006
  | 6, 0, 14 => 0x58500e06241518520d03200001c6278ac0a000a87180cc6028002a1c605b140c2b0280182e4b010180a1560002c0e061300142e0b03b1056056058a586060015181607031d000796059f80e0624015974160381800546148500e060287181606159f4a8156030ad28000a87182e50148180a156
  | 6, 0, 15 => 0x185605000a140e065a014000460381800540707182e0d030ad001c60d0180a000a8718a40615800a8576058198e2b0285581607031200a0961f81c0c2b028e9816070322c900565d02c0e060003982e0615814ae3b62912c040600151816070d814127560581c0c0a001d582e0615814ae156
  | 6, 1, 0 => 0x3282c0e06029d58160703014867660592c0c002a0558160d0381814006280a40c05002a98160115814001560b82c0e066795181607033380a2460b01c0c05001d5816291e81800546038199a05000719980b14b080c0566581c0cca0280180e0657800a81c6058180a0064855816062432000156
  | 6, 1, 1 => 0xb9400c2b02aa982e0b1481c0cd26031c40a000a8718160611014007560586810070301582e07030aca85762801c0c2b029f582e0b031503a1562d01c0cd1028018040615814fa1560b92c0e02031518160615815a0156190680e06028018a414030ac0a5760581800540a8f98a44b0a0080c056
  | 6, 1, 2 => 0x1481c0c05000e982c0624014001560001c0c00070714160d030ada80063f068b407030158340703000a81c60b9ec0e0602871816070331c56546058a40e060034d82e0b033440a1560581c9e050013982ea6030ac0a1560592c28060285585207031d0000461901c0c2b028018682903818e8006
  | 6, 1, 3 => 0x581c0c05339d58b42903818e80060581c0c2b02b5581606000443a1560b81c0c2b028e98160703028001c6058199e05000558fc5a03818560560b81c0c970287181607030ac600061a01c0c2b028258520703028001c60b82c0e6a1581586807030280a0060181c0c05000718160703000a8c96
  | 6, 1, 4 => 0xb82c52063a0558160668a5000156058a40e060010582ea60381856546058a40c05048559740703014009c60592c28070315182807030ac0a1c6030ac98050a8718340d03200001c64181c0c05000e982e50030ac0a156298080c2b028019b002030ac005460581c0c050035d8a4b5030adac006
  | 6, 1, 5 => 0x6e8f40c2b490018a40203000a81d60b94004061581581606028549c246038185605003718a04f1581400aa6108192400218558520611014001c66602c0c2b02b6d852da03819240060581c0c91050019b21403818560560b01c0c480015197417038185c0560581c3674001d582e0b1481c0c946
  | 6, 1, 6 => 0x1a0a40e1b0280180e02008ac0a0060581c0c4800039816071581400e26290080cd1028018160736004560560b82c0e062007580c2b490002adf60bad40e0615b5981607569200a0067081c0c050038180e0640814001c60381856300037d82e0b030157c156058a40e060037980e020331c56056
  | 6, 1, 7 => 0x581c0c73028918160668814001561a0180a000a9d581629039140a006280185605002a982e0703014ea1c60b81c04062a07580ce315814001c6058a40e06049519340703014004360b9400e06159518160703000a83960b8080c2b2a05582e0d5301856806058a40cc000055816b80301400156
  | 6, 1, 8 => 0x5ae00e060015180e0615814003a61901c0c05001e58a4140101856546290a404063a00180e06159d0000461a01c0c2b3a0018160303000a8156058180a7d218558961603014001560d01c0c05000e982e0701019a20562813c560500055852161e8180a0060b82c0c2b6005581607031300a4e6
  | 6, 1, 9 => 0x1a01c0c002a1d58521603000a81560581c364802801816073586c0a7560d1680e063a0018160703098009b61081c0c2b4909182e500381902056058687e0703015816030101800546038189090000718000b03818003955d02c10070301580e0615828001c60b81890050a871816070312000256
  | 6, 1, 10 => 0x58181405000558160602af8001560d01844050007182e0b033980a1561f8a42c07031d1896160381800546038180a00508718164b0381800e560b8a40e02031d1800170581c0c0a5058500e062a0758b407030ace80060581c0c2b7201581614030aca8156290180a002195d80e0615814ec1c6
  | 6, 1, 11 => 0x581c0c2b028f18160303014003560b82c5207033a18420b03818140060581902002a0558a44b01018e4006058a40c00070558161403819a20560b82c0c2b3a05581607030ac00416058a40e4f0280182e0b038195e0560b82c52070339d8164b03818e8006058180a780a93982e0b038180a0e6
  | 6, 1, 12 => 0x58a40e061980181607030ac0ae96058190000218d580c73028002a1c60592c0c72000558161a03819a400605b140c480280180e0602800ea1c60b82c0e4f1581581607032d05a0062585828070301580c96028002a1c6250a40e060280182e0703014865766d01c0c2b4900182e0703120a81c6
  | 6, 1, 13 => 0x5a240a000a93981607030ac12546058198e48028558160615bac0a1560581c02050010d8160703028005460581c0cbe0015181607368ac0a0060b82c340703015816030381800406058a40e060502582e4b038080c7261a01c362b028018161a039140a00603000a81527071816070302800ea6
  | 6, 1, 14 => 0x30140015308718160703121e6006148580e06028259e40b1481c0cf1605819e0c000055816060280104156058a40c050a8919de0703014001c605b0c0c05001d58160703001dc1d6058a42807031d182e0b038180aed60b82c0c542185581607033b0007760581c8a2b028018160715800a85c6
  | 6, 1, 15 => 0x58680e064a0018000b03818140050581c0ca4000758161a031d0001561901c0c48028018a40b268180a006290080c2b3a0018164b038180a2460591c0e0600151816060f8009c9560381856720007182e0b03818e20560ba980e060290d82e290b01c0c7460581c0c2b02bd1816290d81400156
  | 6, 2, 0 => 0x290080c050026d8162903818a82460581c0c00070558162903bd80a0064f8a40e064900197016038180a0060581c0caf02801816290381800e760592c2807031c982c0615800a8156058200e06240158163d03014007560581c0cc7241519740703014003a61a01c0c0a001d5816077a81856056
  | 6, 2, 1 => 0x5be00e06690018b4070301400776038194a050007180c2b029f42a1c60b01c0cd10280182e0b2681c0c0561f8580e06159d181607033dc0a00603818980521871816290386c005460b9400e060290d81629268180a0060581c0c1f000f98fc5a03818900560b8080c052185582e070101856746
  | 6, 2, 2 => 0xb82c0c053b85582e0b7c01c0c0560bb080c2b028ed8f807030b80a0060a01c0c480287181606028002a9b60b9400c480285581606001502a7560581c0c8160001852c303014001c6290080c002a10d8160701018000e67c8080c2b0280181606158001c1561081c0c92001398ca34038180a756
  | 6, 2, 3 => 0x148f40c05000718160303818000e6290080c2b0289182e0701018a84360581c0c2b0502582e0b7e01c0c056038080cc72401580e06158017e1c62905004060290d81607030ac660060b82c0e066701593a0617014001567d81c0c2b0289180e064900086df60b81c040602a6d80e067d01400b36
  | 6, 2, 4 => 0xb82dfe07030158160703000a89b60581c8a05001e58161403819fc0560581c0c053e93980c2b480002a1c60bbf40e06158159980b610189005605818560012855816140301486156058500e06159d180e060280074046058a56a064000189606028002a1c61481c0406028918162903014f0156
  | 6, 2, 5 => 0x38198e2b028718160703404560564e81c0c2e00151842171481c0c926148580e060003982e1603818567460581c0c050e89182e0b038180a7960b82e0007030158a0062401400aa60b01c0c2b02825816f803819280060b82c0e062a1dd81629040180a15603121c6050007182c07030280a006
  | 6, 2, 6 => 0x290080d03028018960703000a81c6059340e060280181618038180a006058a512050005580e0115814001c6290080c05001dd8961603818e4006148580e0602a65a040b0401c0c056058500e0602a6d8161603818000e6418580e063a00185206001502a1c6030ad00001a87181607030ad76246
  | 6, 2, 7 => 0x581c362b00151816290401c0c5460581dec2b0280182e07031503a1c64f81c0c2b49001816290386c140060b82c0e063a1d58160703000a81060581c0c2b0c80182e06159502a1c6058500e062a10d816070307c001d62581c0c2e02801816070301412756038189005000e98161a268180a006
  | 6, 2, 8 => 0xb81c0406029dd8160709814007560581c2405001d580c2b028002b0460581814000a9d5816290307c009560b81c0cd10287189614038180a1c6058fc0e06240158160681814001562801856053eaa98160602800ee1560b82d122b02855816f8038180a0060b82d882b02855816290381892546
  | 6, 2, 9 => 0x581c0cc00010d82f0801018560560d0580e063a00180e06000443a1c60b0180a000a9d580e0667814001c6058340c2b4009182e0b030ac3e9560581c0c050041d8a4020301400706148580e1b0280182e29038180a0460b8d05207030158520703418001c6148580e060289181607034140a006
  | 6, 2, 10 => 0x3819a2940007182e07010180a7060b9685207030158520703014121c6058a54407030158160703014007962801856053e85581607031200ae962902c0c050018580e0685814001c6058a40e060296181607030ade30a60b82c0e062a13981606028002a70603014001d0a871816070301401096
  | 6, 2, 11 => 0x581e1a06158158a40203014004e6059ec0e06028918162903014006160b01c0c2b00039816061581492156148180a000a8e981614038180a7760b82c0e1b029d581607229200a006058200c2b028558164f028002a4e60581890c00005581629038180b0c6148200e020301582e2903818e81c6
  | 6, 2, 12 => 0x58fc52060285581607031c4009560b01c0c2b02a6581607878ac0a0060381856a4004398160703000a87060581c0c97028919700703014001c605818e674000558960703014003a60581c0cc76881581607031d0007560580456002a05582c0703014009b60b01c0c002a1d582e0b038180a616
  | 6, 2, 13 => 0x1481c0c002a0e981614038180a706058200e061595186829038180a006058a40e06029f58163f2581c0c0560581c362b0500182806158142a1c60b81c04060293981607030001c75603819a2050007181607034400a006290185605000a18160703200003e60b82cf8070301593a5a038180a006
  | 6, 2, 14 => 0x58199e002a05582c070d8ac0a0060b81c0c2b028118000b03804001d50b8d00e061581580e0615c18001c6032040a000a87182c07030ac0a246058a40e062d80182e0b5701c0c056059340c05001e5a220b030ac0a156030ac0a000ab7181606241d0001560b82c0e6a159518060703000a81c6
  | 6, 2, 15 => 0x586944070301582807030aca81c64d0180a00218558162903348001560b9400c2b2a0558b429038180a006058680e0602961852020301400886058185605000a19f202031200a0062905c52020301581607030adaa546058ac0a007105581607279200a006058fc5207031518160d03818000e6
  | 6, 3, 0 => 0x581c3605001d58162903819200061481c0c050044980e0605014001c6058500e060293980053030ac0a005038180abe0007181606260142a4e60b8080c2b02a218003403818140050b82c52060285581607030ac0a5860581c0c053a89181607031c8009b60b868b4070301581629428180a006
  | 6, 3, 1 => 0x58680c050018580e02030ac0a4960581c0c050018580e0648000861c605ab80e064a00180e0657814000460581c0c2b02c3182e060290c2a1c61481c0c00070718100701018560560b81c0c2b3a07182f1403818560561481c0c050044d82e5a038185605603818560504871816a20381856056
  | 6, 3, 2 => 0x6602d84061595181607278ac0a7d60b01c0c0a001d580c2b028002a3a603808022b0015182e0b03818569060581c0c0007071816298a8180a006058a586063a001816073600456546419680e060280182c070301400776058340c800013982e0b2581c0c0560b82c5207032ed9741603818e8006
  | 6, 3, 3 => 0x5d0185c05000558160615b900a156058a40c94000558163f030ac0a1566ea980c2b400018160d03818e20060381856c0000718a00615800a8aa60002c06060004547e29038080c0560581890050a89181607034580a0062581c0c720007182e50032040a156059f00e06028018167b0401c0c056
  | 6, 3, 4 => 0x1a01c0c2b0280181607032bd200060592c0e064a0018162927814001563782c0e0600039816ae038180a006058183e050018581607030ae302460581c0c2b1300182e0b03818571760b81c0c5421871816291e818e80060d01c0c05000118160703029240061a0680e060280180e06639200a1c6
  | 6, 3, 5 => 0x581c0c2b2d80182efb03818560560581c0c482a0918160615801bc1560b01c0c05002298a429010180a0061481c36050007180e0615800a83a60581800400e85581607033e85a006059340c050046982e0b030ad281561481c0ca40028d82e0b8c81c0c056038180a004107180e061581400286
  | 6, 3, 6 => 0xb8a40e06028ed8040615814008865d01c0c2e00151852a803014003b6058fc0e061595183407031d0001c60301400153a871816b203014007560b81c0c2b5228d80e0652a40001c60b81c0c2b02c6d806310381800546280190205002a98a402030ada40060b82c520d0320182e0b278ac0a156
  | 6, 3, 7 => 0x58200e06029d58a402034780a0060baa00c2b028ed9980b3db080c0560d01c0c050044d82e500381856c060b8a40e020301582e0b03818a80e60581856d200055816065f000a81560d01c0c050044982c07031cce80062d01c0c2b0280182e0b0d0180a1560581c0d1d028018160602c7000156
  | 6, 3, 8 => 0xb01c0c483a00180e0602801361c60381800543a871817211481c0c0560581c0d200280182e0b031c40a1564e81c0cc7170158160703014b0796038185600070718680703014127562801856050047d80e0615814011360581c0c2b4800180e0615814011260581c0c053c10d81629038180a5e6
  | 6, 3, 9 => 0x581c02002a10d800170581c0c0e50002c0c0a0005542c0703014012366e8080c2b9100181607368ac005460b82c34070315181607030001c1160b81c04068f015816070301508776058a40cbd028019063f0b01c0c056290080c2b4a00180e02031200a2460b81c0c053b871816070301492436
  | 6, 3, 10 => 0xb9400c052185580c48001502a1c6058a40e06168018521603819a4006058a42807030158420b03818000e60581d12050010d81629031300a1560b82c0e0602c9182e07032bc0a3b6058195e05000558162903001ce156058180a000705582e0b1481c0c0a6540195e05000ed82e0b0181c0c056
  | 6, 3, 11 => 0x592c0e06260158160663014001567c1680e060280182e0b0381a4e1d60592c0e069301580e02030ac0a3c62906804060280182e07030ac0b2560581c0ccf0003980e06158004a1c6058a40e063a0258280703014861c6038080c0020075816067b814001560581c0c2b7a15182e070101856946
  | 6, 3, 12 => 0x581c0ccd0280181607032bc00546418580e066900182e5061018560560b82c5206110158161a0301400156058a65206028018160640b00001560581c0c0a0282582e0b03818562d60681900002187180e1b15814001c60b82c340d0320185208038180a1c60b82cf607034a184206490002a4e6
  | 6, 3, 13 => 0x148580c74000558a0060280086aa64e8580e0602801816070331c0a7760b81c0c2b028ed8a40602800ae7066602d84060290d906170b01c0c0564d01c0c05001398160695014006160d0fc2c07030158160602801da15605ae00e063a0019500615814003b60b8680e0203015816140381a3c056
  | 6, 3, 14 => 0x5819e0050005580e0681814001c6959680e060280180e060280074756058180a7d0a93980e0602800ee1c60586a42070301582e07030149c1c6058500e0615a518b407030140079605818e205000559745a038180a006148580e064a00186807031d0007562902c0e060500181607278ac00546
  | 6, 3, 15 => 0x5a880e062401582e0b14cb40c0560581a022b02855816290381814006058a65806028018172103818560560581c0c480296181607030ac003960381856052b8918000b03818000e50b81c0c052b9c182e0b3d81c0c0562581c04060289180e0605000ea1c6258580e063a0019e40b030ade2156
  | 6, 4, 0 => 0x58183e000e8558160615801ce15605cbc0e0615cb981607031c400546058180a090a9d58164d0301400156058600c050005582e0b03818560a60586828070301581629038180a766290080c2b260158163f038180a756059180e06028018a402030ae4c056058a40e1b0282582e5a0381890056
  | 6, 4, 1 => 0xb82c34061101581607030ace809605be00c050005581607031503a2460581c0c0a3a00181607030ac5a0064182c0e060500180e02278ac0a0060b01c0c2b6900181606159502a246058a40c05004c180e0615814f01c63282c5207030158160703121d80060b8682c070301580e0602800e01c6
  | 6, 4, 2 => 0xb01c0d1e028018160703348007560380456002a07180e0624014000461a01c0c480280181607031200a7d6418580e06028018160703028000e61a01c3605001d5816ae5101c0c0560381856052487181607033440a2465301c0c2b0289181a0615b50001c60581c022b0292581007030ac0a1c6
  | 6, 4, 3 => 0x9982c0e069901582e50030ac0b3160b82c0c730285580e8915814001c6058180a000ac2582e0b038180a7560581980002185581606718ac0a006000580e060500147e29038180a1c603c340c2b0289180e06399d0001c60581c0c092a1d581607030ac0a8660b82c0c96028558164d0381800546
  | 6, 4, 4 => 0x10189005002218a007030ac0a246108a40c92000559e4070101856f162905c0406240158521603818980560101856050a89181629034d00a0060581c0c71000d582c06159d000156058180a000a9e581629038180a676148580e060039d8160600150ee1560b82c0c540a93982c0703014000e6
  | 6, 4, 5 => 0x581c0c484800180e0624014011260b82c0c050a98581607030ac14006038199e002a07184217030ad241561092c0e064900182e07030ac0a3c6058a40e1b3a0018162903818e40060b81c0c2b02c3980e06241d0001c6058680e06050018162903818e82465d0fc2c07030158161a960180a006
  | 6, 4, 6 => 0x1481c0cd20007181606388002a95605c3c560500055a6a07030ac0a246663080c2b0287180c002a0742a1c60d0580e06028019340615b00001560581c0c94001d593429038180a00605818e8000a9d5816070d8ac0a0963e1680e060280180e0624014011360581c360a0280182e29010180a806
  | 6, 4, 7 => 0x148180a000a81195c5a038180a0061a0a40c05000558160615801181563282c0e06158158162903014fa156058680c220280182e50038180a4e60b8080c050a939816070301400a16033440a000a871816068801400156038080c2b2a09182e0b03818571860581c0c002a1e580e06028026c1c6
  | 6, 4, 8 => 0x581c0c0a049d5974070331c5c0560581c0c00071b997407033280a006058340c80001e5974170b01c0c0560581c0c33001d581607034e056056058192c0500055816290301401376058189094000558160727814004360592c0e06130018a402031cc0a0060581856492a055894070301400756
  | 6, 4, 9 => 0x58a40e0602cf181629039ac36056038185c05004ed8520703250001c60581c0c2b02ce987e07030ac0a1c614818e8000a8718b42903014001562981856050022181607030ae720060b81c040639815816075393c56056290a40c050015d82e0b14b0c0c0560593c900500055816063981400156
  | 6, 4, 10 => 0x5a880c2b0285581607030ac0a6760586c0a000a9d581614030142a4e6030157c000a87182c07030ac00e762d12c0e060280180c2b02800ae8861081c0c2b1800182c07030141275605818573d000558a417030ac0a576258080c05002218520703000a80462905c960203015868290381800546
  | 6, 4, 11 => 0x58180a430a8919741603819280060b82c96060285581607030ace82460381800400e87181606028002a6160b81c0c48028ed8160700800801d60b81c0c2b4a0718a47c010180a0060b8a40e060295d82e0b148f40c0560b01c0c2b26015816ef038180a0060b81c0caf028719500624014003b6
  | 6, 4, 12 => 0x581a2c05000558b4290381800546059f00c050005581607030980a0060593c56053e85582e07033180a1c6058a40c80000d5816296181928006058a40e066381580e0615801bc1c61f8580e0624015816070d8ace800603c340406158159e40b03819e2436058a41007031d19f016038180a006
  | 6, 4, 13 => 0x581c36002a1d580e0615b48001c60581c0c2b02cf982e0b14818a815605c840e062401582e1a038180a1c6058340c710005582e0b030ad00356058500e063981580c2b600002a1c60581c0c0a001e581607031300a7565d02c0e060500181629038040a0060b9f00e02030158160703001ce756
  | 6, 4, 14 => 0x581c0c74001dd82c070301400796030ac0a000a81181607030ac0a8460581c0ca50280182e295301c0c0560581c0c5421891816ae03014001560b82c96070315182e0b03804560560581c04061300180e02030ac925460581c0c002a1858162903014013f61f92c0e0203015816a20381856546
  | 6, 4, 15 => 0x5a881a0615a018345a0301400156058184405001e580406158140028605be00d34028018160d030ac32006058180a00a005581607031205a0060001c0c2b1800140e0615814ae3c60581d5a05001dd8a453030ac0a006058349a0602801842140381856926059f00e0600151a5616038180a006
  | 6, 5, 0 => 0x2d01856050005580e0657814001c61481c0c007387182c07031d0007560581c0cc00013980e06028001c1c6059f028070301581607034a8140061b82c0e060500181607030ac00bf62901856050015d80ef5030ac0a1c60b8580e06240158000703028001c50581c0c002a87580e06520003a1c6
  | 6, 5, 1 => 0x381856002a01186807030ac005460b82c0e066781581607030ac0b3c61f8a42c0602855816073586c560568102c0e069901585207031300a1c60b9400c2b6005581607030acfa5460b940520703015816ae0381800546030ace8000a87182e29010180a156058a47a0602801868290381814006
  | 6, 5, 2 => 0xb82c0c050e85580e0663014001c60b81c0c2b480ed80e0203014862460581c0c05005118a429010180054605818569000055a860b030ac0b3160594c0c2b0280181607030ae85416058180a78218558680b0381814006540185690000ed81606028002a3e60b82c0e06088758164b0301400156
  | 6, 5, 3 => 0x58a40c002a05586816038180a0060d01c0c05000718a41701018565461481c0c74000e9852070324800df6058200e06159d18ca341481c0c0560b82c0c2b5d8558345a0381800546058680c80000d587e4b0b01c0c0560581890e30280182e07030ac0a576058680e066381580e4f15814001c6
  | 6, 5, 4 => 0xb01c0c730280187e290b01c0c546038180a0076871852160381a8c05603000a8430a87181745038180a0060b8a40e02031518b407030ac005460592c0e06000e5816070301400c960581c0c053b8918a4290a0080c05605ab81a06400018040615800a88860b01c0c0500011842170381924436
  | 6, 5, 5 => 0xa0080c2b02a2182e1a5301c0c056058a428060285582e0b5c01c0c05605a240a0021855868070301400b060581c0c2b02b418160703029000060581c0c48050018163f1481c0c7460581c0c002a0f981607030168e0062801856c0002a98164b03818005460581c360a001d582e07030ad24df6
  | 6, 5, 6 => 0x1081856c0000558160703124a8436058a40c050047d9e407030ade21c60b01c3605001d582ea603818560560b8d00e06029d581607034e0e60560b8a42c06028559b002030ac0a0060581c0d200015181607031200a76603818e205000718345a06819000060b82c0e0615d2180e02030ac0a7d6
  | 6, 5, 7 => 0x394c0c2b02801a9229010180a0060581800540705582e07868185605605b140c05001dd8167e1481c0c056290080c050007582e0b0181c0c546058340c80000f982e4b0b01c0c0560592c1a0640001816060f80086956058a40e068300180e4f15814005762d0340c2b4000180c2b520002aa36
  | 6, 5, 8 => 0x581c0c05000e582e02030ac0a1561081c0c92001d586807030ac140060381856007387180e0602824ea1c6282a00c2b0280182e06158142a3b62681c0c050007193406028002a4e6058a42807031518f816038180a0060b82c0c8102855816070333c0a006058687a060280181629038180a876
  | 6, 5, 9 => 0x581c0c052709181603038180011688a680c2b0285582e070101856bb60581c0cf3001dd80c05001dc2a1c605a880e060290d82e02030ac0a3b60b8180a15270719f00703014001c60581e942b0280182e07010180a1d61f8580c2b0285582e290b01c0c5460593c56002a05582e500381856056
  | 6, 5, 10 => 0x5401856002a0ed80e06159d0003a6058a40e130280181629038480a0060b82c520703039816290302800156328d00e06158158160701018003960580c0c0500055a960703014000460002c0c000705542e0b03818140560381a0a0500071816070301400596058680c002a05582e0b3d8180a156
  | 6, 5, 11 => 0x581856eb600558160d03014006161f8580e061595182c07030ae8c0560580c04060280193e29038193c006030ac0a00550ed81629038198000605ae00e060280182e07030aca83b60581c0c050053182e0b0325c0a156
  | 7, 0, 0 => 0x58185605600002ae5205818560500055c1606240b80a000ab82c9a07031200a0070581856002a0546ae21038080c2b00151c000b0a01856050ab02c0e06028009c95705ab80e061581400e0b0681c0c2b0f801d060b1481c0c002a39485207010180a007000d00e0602800eac00148580c0500055816d803818560500385c1607030ac0aaa7
  | 7, 0, 1 => 0x38080c2b0280110e0b0d0a40c0500055c1607030ad480051bd241629038180a007058a40e06028002ae0b8401c0c050010dd7407032d00a000e39482e0701018560570b82e9a07030ac0ae520101856056b001c2e0b148580e0602b948160703014001d70b01c0c2b02a4800e000580c0e06001518a4290101856050038009616038180a006
  | 7, 0, 2 => 0x5d3c2807030ac0af4e0581c0c2b02801c16a8030ac0a000ab82c520703014003b70005c0e062401438c070301400430a871c16062401400770ab884280701018560570d1680e061581400e17058200e0615815d3a0b0381856002a3800160640814001565d02c0e062425000edd03818560500071c162903818005407382c1a070301400777
  | 7, 0, 3 => 0x1f8a42c07030ac0ae0b038180a92001d5c000b0a01c0c2b2a302c0e062401400b37038080c050010c38e17038080c2b02b59c4207031200a000e382d500615814003b70b8a40e02030ac0ae00148580e060015180e0602800861c1db9401607030ad800070b01c0c2b0280074f490b82c0e0615815d740b03818e60500382c5207010180a007
  | 7, 0, 4 => 0x2c5207030001cc000b82c0e06159d1816290307c0a000ab82c342903818005471082c0e0615a9000e000581c0c2b028258163f0b01c0c2b02b82e2a07030ac0a0070002c0e060501400c0d030ac0a000a871c1607278ac0a0055382c0c2b52014001570581c0c4817000a8e170581c0c2b028edc0006028002a4e0e320ca402030ac0a007
  | 7, 0, 5 => 0x38080c2b0280080e52058500e0615815c16070101a3c0500382d5007030ac005470581c0d501581400e0b038189005001e5c160615814e8000ab9485216038180a0075d0840e0615a4800e0b0381890002a1dddba0b03818569200382c0e0602800ee1c70581c0c2ba101448e8305818560500055c1607030ac00547738002e0b0301486156
  | 7, 0, 6 => 0x581c9e2b028002ae0b0381856a400151c16061581400156fb82c0e0657814003b70581c0c2b02802a4e52058340c2b40001c0007031cc0a000e3000164b03818e40066e82c7a061581400e0b03818569400055c2e0b030ac3e050ab85c1607030ac0b277a881c0c2b0280038e21058180a0021855e560b03818900500382c52da038180a007
  | 7, 0, 7 => 0x1481c0c054900038e000b018560500055800170581c0c5421b01c0406240b80a0070581c0c002a04486e52038185605000edc1607030ac0a0092b80016070331c90056058500e0615815acecc0b82d840615815c160701018569400394016060280086157058340c2b490002ae0b148500e0615815c1a07030ac00540e382c520d0381900007
  | 7, 0, 8 => 0x418a42c070301400e17058580e0615815c1607034a89005003aa00e0615814003b71082c0e060015086e00058a40e1b028018000b038180a004130001629038180a246058180a80000549ce17058340e0615a01c161a038180a000ab82c0c0500150861570b8a42c07030ac0ae0b148340c2b40001c160d038180a00273a0c1607030ac00547
  | 7, 0, 9 => 0xb82c1a07030ade2edd5301c0c2b02801ca4170581c0c0521b82c0e0615800a8df70014804060280086c0703121680500071c1607030ac005407382c3407010180a0075401c04061581400e0b038198e2e15815c161a030ac0a000ab8a42c0703014e80070324456050005438e0b1481c0c05002c1c2e07030ac0a920e382c0e06650ac0a007
  | 7, 0, 10 => 0x58185753028002ae0b038180a0027071c1629038180a004abae8162903014001571082c0e061581448e070101856a402801c00160381856002a305c1607031200a247038185c2b0280038e07030ad4805000edc2e0b1481c0c053ab82c0e0638814001570002c3407031d000c83058580e0602801c16070301400434438001606028002a756
  | 7, 0, 11 => 0x59680e062401400e000581c0c2b00039a1007030ac0a000e382c0e0615af40a0077902c0e061581448e0b030ac3e0500055c161a0381856002a385c16290681c0c0570b82cf607030ac0aeba0b82c0c2b02855c1607031200a008d382c0e0602800ae7075d02c96070301400e07030ac0a003b871c0017038080c0521b01856050015c2a1c7
  | 7, 0, 12 => 0x2740e061701400c0b03818564c02855c161a0681c0c8000381c04061581400df70d0a42c070301400e0b03818900500185c16da0381856050038002e0b038180a7760581c0c2b0295048e170581c0c9715815c000b038180a004db000160703000a8756058a40e061582800e520b01c0c2b02801c1607030ac005412b8840e020301400437
  | 7, 0, 13 => 0x2902c0e0602800eae0b038080c2b26015c161a06818568000382c0e02030ae4c057059f00e062401400e0b1481c0c2202801c174b1481c0c0500382c3416038180a007000a40c050005438c210581c0c05001ddc009a030ac0a000ab4082e0b03818900572902c0c221581400e0b038180a002010dd740b1481c0c002a381856050005438a37
  | 7, 0, 14 => 0xab02c5207031d000e170581c0c2215815c0007030ad20000e302e5207030ac0a0070005c0c2b0285438c000581c0c2b000958000b0a01c0c0521b05c1629038180a1c74e82c0c48028002ae002581c0c05000719740b030ad28000ab82c0e061587c005470002c0c48001502ac1705d540e0615815d74170581c0c2b2a382c0e06245500a007
  | 7, 0, 15 => 0x5aa00e060280086e0b3e2d40e0602801ca40b031200a000ab800520703000a81c6292e804061581400e160381856053a001c1607030ac0a00583b301607030ac0a2471081856050005438e830b01c0c2b02801c000b06819000021b05c1607030ac0b5870002c0e1b1581400c00058a41007030158160615d5c0a000ab82d6a07031200a007
  | 7, 1, 0 => 0x5d05c0e02030ac0ae061581400540a871c16290301500000ab82c0e065201400437058a40c48028002ae17058681a0703015d060b038180a003ab8002e07030aca81c60581c0cd11701400e52058080c4802801c0e0615800a8110e3868b407031200a0074e82c0e0624000a8e50030ac0a000a871c2e0b0381856053ab82c0c0500055544e7
  | 7, 1, 1 => 0x1081c0c2e1581400e0b03818561f000d5c420b030ad24000ab8840e0615800a81c70002c0e0602800eec000b82c0e0602939853590b01c0c0500382d3e29038180a0070b82c0f2d030ac0ae5a03818902b02801ca429038180a000e382c0f2c030ac0a0070b82c0e06240142ae0d038180a0021871c1607030ac0a0087382c0e06029d000757
  | 7, 1, 2 => 0x58680e061101400e1a0b01c0c2b02801c52a8038180a000e381c0c2b02800388872905c0e061581438e210581c0c0500139c2e0b038080c4802b85c160615815001570b82c0c48158142af430b82c0c2b02855ca40b0381890002a382c52020301500007292a00c2b0280038e0b2581c0c0540001c164b03818900500380016070302800756
  | 7, 1, 3 => 0x1c0c050007438c171481c0c2b02871c160d03819240021b8a40e0652014001c70baa00e061581438e07033e8560500071c174b03818560500382c520703120005470b82c0c2b02bc42ae500581c0c0500139c16070301400436fb82c0406028002a4e70581c0ccf0015022e000b01c0c05001d581607030ac0a0098382cf84b038180a007
  | 7, 1, 4 => 0x418a40e060280038eba0581c0c2b16801c161a038180a003ab82c520703016440070581c0c736501400eba058500e0615815c0cb41581400150e382c0e0602800a84e70592d6a070301400eba148580e0602801c1607031200a005538842e0b0381856f170581c0c96028002ae0b030ac3e000aa55c1606950ac0a000ab82c3406110ac0a007
  | 7, 1, 5 => 0x581c0cb40280114e52038080c4802801c000b03818560524b000520703014003a67905c1607030ade2eba058340c2b40001c2e0b030ac0a1512380016080381856056058a40e064881400e0b0381800540a939d740b0b01c0c0500385c0e0615a900a1c71481c0c053a00038e0b03258560500055c1607031cc0a000ab85c16070312056547
  | 7, 1, 6 => 0x2902c0c2b02800aee2103818569200055c1607034d0560500394804061581500007058681a070301400e520592c040602801ca402031205605003d681607030ac005470b82c0e06488ac0ae9d03818560500071c4217058a40e0602b8001607008ac005460381856050010038e0b03804560500101c160701018e60500382c0c731581400157
  | 7, 1, 7 => 0x5818560500054c2e21038080c2b49001c2e0b03818574202b8002807030ac0a1c67905c1629038180ae0b038189005000edc1607030ad28000e38002e50030ac0a156058a40e0602800aee0b0381856053eaa9c1607032bc0a000e381c0cb415800a81c70581c0c0500054c2e0b038198e4817015c161a031200a000ab800163f1481c0c056
  | 7, 1, 8 => 0xb82c0e061581582e1a1481c0c0500071e04170581856050ab82c0e060f814004370b82c0e0615814aee000681856800007184250030ac0a000ab82c0e0663014001c70b82c520703014a8e17038080c2b02a01c2e0b2581c040602b85c0e02031205605705a7c0e061581400e5203818560500071c2e0b03818565412381c0c4817014001c7
  | 7, 1, 9 => 0x581c0c2b029f42ae000581800540e85580e0602800861c51b85c0e02030ac0af1705818901f028002ae0b0d01c0c4800151c161a038180a000e3c082e0b0381856bb75401c0c2b0280038e0b1481c0c050028dc162903014001555380016070333c00546059f00e020301400e07031200a003b871ca4b501018560500382c0ec2030ac0a247
  | 7, 1, 10 => 0x58340c2b0f8002ae0005819a2050005582eb5038080c2b02b82c0e0615814005570381856a40280038e0b0381ab82b02801c16295301c0c0500382c5207618180a007001400c2b0280154c170581856050aaa9c1607030ac0a00adb82d6a0615814001570002c52070334800c0b03818560512505c00cc05b080c2b02b14816c3030ac0a007
  | 7, 1, 11 => 0x581c0c2baf81400e8303818560500071ca44b038080c050038a42c0703015000070b81c04061581448ecc0b82c520703015c0017038180a430e30a42c07031200a0078105c1607030aca8e0b0381abc2b02801ca40b031204405003b2c1607030ac0a0070581c0c2b02802bae0b03014001527255c1629038180a0008b82c0e061581401377
  | 7, 1, 12 => 0x58a40c481101400e52258080c2b02801c42070301400430e382c52071e8180a0070001c0c2b0280074c0b0b01c0c4802801ca007030ac0a0044382c0c2b00150801570b82c0e061581422e0b0a01c0c2b02a01c0e0615814e8000e385c16a603818560572901c0c2b02800aee52058f40c2b02801c161403818902b02b85c16076181856057
  | 7, 1, 13 => 0x58a40e0602801d4e0b148f40c2b02801c0e0615814001c6fb81c0caf15814001c705b600e0615800a8e500581856c000055ca00b1481c0c0500382c520203014001575d02c0e0602800eae000581c0c4802891816b50381856002a382c96070301400157a702c0c2b028002ae170581c0c4811015c1607030ad200500382c2807030ac0b2e7
  | 7, 1, 14 => 0xb9401607030ac0ae172581c040615815c16b50a01c0c2b02b85c1602030ac0a1570581c0c2b02800aee0b278ac0a000aaa9ca40b030ac00540ab82c0e0615a40003b70592c0c2b028002ae005d01c0c2e028018000b1481c0c94003000163f03818560560681c0c2b4900038e00058a40c740005582e0b038f40c2b02ba0c16c3030ac0a007
  | 7, 1, 15 => 0x5d02c0c48028002ae52058080c2b00151c000b0381800400eb0002e0b0381856946058340e0602800f2f600581c0c2b02801c160602a4800430abc082e070101856057058a40e06001502ae0b038185680000d5c0e0602800a8430e382c0ec3030ad28007038198c2b0280038e00058180abe000558a40b0381800540eb82c0e06159300a1c7
  | 7, 2, 0 => 0x581c0c731101400e0b038185605004fdc2e0b0681c0c4802b8840e06240b80a0070001c0c05001d438c0b0381856920037dc2e0b0381856540ab82c0f2c031200a0070b82c0e0602a0086e0b1481c040600151c1629030ac00540ab8680e0615814001c70581856054a0002ae210581c0c920010dca40b03819a2050039494c07030ac0a007
  | 7, 2, 1 => 0x58a40e065a01400e29258580e0602801c680b038180a003ab82c521603014001570581c0c2b02802c2e170581c0c057890dc16290a01c040602bae8520703014001c70005c161a038180ac170581c040615951c162903819a205003800160615b00001561a0a40e0602800eae0b0d2980e0602801ca40b0a0080c2b02b82c9607030ac00547
  | 7, 2, 2 => 0x38080c2b0015080e07030ac3e0500071c00062401400150e32e82e07030ac0a1c7058a40e06028006ae52058a40e063a001c16070354056002a385c160703344560571082c34070301400e0b258500e0615815c1607030b80a003bbae816070312000547291400e061581400e0b068180a000a939ca402030ac0a000ab82d4c07030ac0a007
  | 7, 2, 3 => 0xb81c0406158142ae170581c0c2b028d5c16071e818560500382c0e0615815242470581c0c05000742ae170581c0c0521891d740b14b0c0c05003d24160615814001570581c0c2b0015154e170581c0cb415815c1606951200a000ab82c3406240880a0070b82c0e06159524ee1603818560540001c164b0b01c0c0500381c0cfa24014001c7
  | 7, 2, 4 => 0x58a40e060501400e0b038180a80001d5c1607031200a003ab8001607032bc0a0060581c0406028003ae52038080c2b00151c000b1481c0c0073b000160703014000e6058a42c0703000a8e170581c0c2b02c29ca00b03818560500382c040615814001570000016070302800a0b030ac0a000a8edc16070333c560500385c1607031200a1c7
  | 7, 2, 5 => 0xb82c0c2b028552ae520a01c040615815c2e0b1481d840602b8a40e0602800380470002c0e4f1581400c520b82d840615815d3a07031200a000e3ae80e0615a50001c70001c0c480015038c17058a40e06159d1c1602030ac0a001db82c0c05000549c1c70002c5207031300ac0b1481c0c2b02825c000b030ace8000ab02c5206028002a957
  | 7, 2, 6 => 0x581c0cd102801dae000581c0c05003b58000b03000a8430ab02c0e0639814001c7058500e06158142ae5203818900500071c16b8038185605003800161a038180a00605818900500054c2e290b01c0c0500055c1607030ac5a0500381c04061581400aa70381856050007166e0b0381856002a0edc16a20681c0c2b02ba0c162903818e8007
  | 7, 2, 7 => 0x58580c2b028002ae29038180a8000071c5207031200a000e382c0c2b0f800a81570581c0c81028002ae00148580e063a0018161a038180a001abaa00e0624014001c70581c0c2b028023ee0b038185605004edc16b5038180a0021b82c1a0615a0000157148580e020301400ecb0581c0c7302801c6807030ac0a003ab8a42c061581400157
  | 7, 2, 8 => 0xb81c0c2b02a0038e0b148180a000a9d5c2e070312056050e381c0c4852014001c70581c0c48ae01400edd058a40e0602801c16ae0681c0c05003801e40b0381856f16a481c04061581400e0b038185605000d5c4207030ad24000e3948160602800861570002c0c2b0285448c520581c0c2b3a001c160d0101856800038185605490002a1c7
  | 7, 2, 9 => 0x2c0e0602824eac0b0b01c0c2b00151c000b2681c0c0500305c0e0615815e21c70b82c0e0615815b6e0b03818909102801c2e0b038180a430ab868b40d038180a0070681c0c2b5200038edd0b82c0e0615815c52160381856002a394816020301400437038180a000a93838e0b0381800542010dc161a1481c0c7400382c0e06b10ac0a007
  | 7, 2, 10 => 0x58a40e0600150eae000b82c0c050a9398000b7c01c0c050035581629038180a0070581c0c05490009ce170581c04060290dc42170581c0c4802b82c5207030ac000e72902c0e060015086e000581c0c2b2a0918b40d03818560500381c0c2b02d90001c705be40e061581400e0b03818560a02801c1629068180a000ab82ec607030ac0a007
  | 7, 2, 11 => 0x7905c1607031200ae0b038183e055f001c420b03014001527382c0e0615a9000df70581c0c4802800aee0b03818560500599d060b03818567400381c0c2b02800380470b82c1a06158142ae0b038185605b2801c160d038180a001f382c0e0615815a80070592c1a070301400e0b7c01c0cd102801c000b0301400770ab2e816070334528007
  | 7, 2, 12 => 0xd01c0c480280038e9a05818560500055c16070331c902b02b82c0e0615814007a70b82c0e06990ac0ae0b148340e0600151d740b030ac00540ab82c0c2b028002b3074e82c0e061701400e0b038180a0021aa9c16070101856053b39481607030ac0a2470b01c0c2b028002ae061581400150e221c0e06398ac0a000e382c9607030ace4007
  | 7, 2, 13 => 0x581c0c05001ddc0e000b01c0c2b3a0019740b03819a20500382c0e061581400827058a40e061581448e000581c0c05001e58000b030ac0a780ab274160703014007770002c0e0600150eec0b031200a000aaa9cfe17058a40e0602b82c0c2215814001570005c1607031cc0ace10581c0c05001ddc16290301400150e39401606028002a4e7
  | 7, 2, 14 => 0x58a40c91028002ae0b512980e0615815e04170381856050e385c1629038180a9275d02c0e065a01400e0b03818569000071c2e0b030ac0a150e382c0e06028002a757058a40e1b1581400edd058680e0602801c00211481c0c920031480e0203014004370001c04061581448c0b2581c0c0500071c160602800a81527385c160d0381856547
  | 7, 2, 15 => 0xb82c0c91158142ae0b1481c0c2e02801d98170581c0c4802b8001607031d0007560001856002a05438c0b1481c0c002a071ca40d01018560500394816070340c0a0072902c0e0602800eee0b0d01c0c2b3a001e920b038180a0021b82c0e020301400757000842e07030ad24c0b5301c0c4802801dba0b03818560500382c0ec3031200a007
  | 7, 3, 0 => 0x58340c2b028002ae0003819a2050007182e0b0381856540e382c0e3d031200a0070581856053e85554eba058a40e063a001c42071e818569200382c0e0615814009c70002d122b028002acb503818560500071c160d03818560008bd9c2e0b03818560570001c0c002a07438c0b0d0340c0500055c16070308856002a382c0e0602800863b7
  | 7, 3, 1 => 0x581c0406159c800e0b0381856050026dc1607030ac00543ab82c960703014005770002c0e0615924a8c52030ac0a000a871c16298401c0c0500382c0e0615814924072802c0e062401400e001481c0c0500011800341481c0c0500305c1a070101856057058080c48028002ae0b1481c0c0a001d5c2e0b038185c2b02b82c52070301400777
  | 7, 3, 2 => 0x148580e0602800eae1705c200e0615815c161a0681c0c002a3948040615814001c74e81c0c2e1581400e0ba881c0c2b02801c1607035a0560500381c0c2b00150801c70581c022b0015080e07030ad48000e28dc000b030ac3e004ab05c1607030ac0a7771481c0c050005438e9a03818560500055c16ae5301c0c0500382c0c1f0280086157
  | 7, 3, 3 => 0xa40e063a00038c07031200a000e2cdca402030ac0b2200382c2c0703014007575401856050007076e002d0a40e060280182e07030ac0a150e3800160703000a84e605ad40e0615a4800e29038080c0500071c52061581400150e382c0e06b48ac0a0070581c0c48001502ae170581c0c2b02cc5d50061581400150e38a40e0602800383b7
  | 7, 3, 4 => 0x2c0e1b02800eac0b03578560500055c0017058a40c050ab02ed407030ac0a0070b81c04061581438e290b01c0c054f001cfe170581c0c2b02b82c520703014008a70581c0c050007438e520381856002a071c0c2b5201400150e382c1a0703200004370581c040624000a8e170381856050e0edc9607030ac0a000e382c0c4815800a8157
  | 7, 3, 5 => 0x2c0e060290c48c000b82c96070301597407031200a000e382c0e0624014013b70002c0e0602800c2c520581c0c0500139c16061581644000ab81c0c2b02a3c001c70581c0c05001d560e0b068500e0615815c164b03b0c0c0500381c0c0549000861c7058a41007030ac0ae210381856a400071c000b5101c0c2b02b0a42c0d038180a007
  | 7, 3, 6 => 0x290080c2b02800aee210592c0e0602801c0e061581400aa0e3800167c038180a0060581c0c2bb581400e0b1481c0c733a001c160703121680500382c3407030b80a007058a40e060280074e290381856002a071d5007030ac00540e381c0c2b02a50001c70b82c0e061581514e0b0a01c040624015c420b148180a000aba7c5216038180a007
  | 7, 3, 7 => 0xb9401606158142ae0b038180a0021a55c16061581400570ab8a42c0703014001c7058a40c05001502ae0b258080c0500055c0017058a40e062a302c520703000a8117058680e0602800eee0b0381856002a155c0e0615a9000540e3940162903014001571085c1606158142ae170581d560615815c0e0657814001c1db82c0e062401400357
  | 7, 3, 8 => 0x581856050015c76e0003818560500011ac00b030ac0a000ab8006807030ac0a0060581c0c9115800a8e0b03818569400229c1607030ac14003ab85c1607030aca81170b81c040615814aee000581c0c2b029f58420b1481c0c002a380016ae038180a006058a40e06241d000e0b0a01c0c2b02871de4170581856050ab82c0e061581448b67
  | 7, 3, 9 => 0x5aa00c2b0280110e0b030ac0a000aa8dc2c07030ac0a003ab800345a038180a0060381856002a071bee210b82c0e0615951c1629038180a00443d240e0615814001c705be40e062401400e520b82c520703015c0052148080c0500305c160d038180a437058340c2b4000038e170581856052a055c1629038180a0091b82c96070301400547
  | 7, 3, 10 => 0x2802c0c2b0280154e000301400430a87180007030ace8000e30002e29038080c0567905c1607030aca8e0b03818e60500209c005a03818560500302c0e0615800a85770b82c0e061581510e00010185605002218000b148180a000ab02c96070101800547038080c2b0280038e07030ac0a002baa9c00520b8080c2b02b05c16076101890057
  | 7, 3, 11 => 0xb0340e061581400e000581c0c2b480018164b0a01c040602bbc8160761018560570b82ed807030ac0ae0b038189005001e9c2e0b03818913202b82c9a0703014007770b01c0c2b02a7800e0b030ac0a0008855ca450030ac0a000ab800164b038180a00605a980c2b028002ae52108080c2b02801c16c3030ac0a000ab8007e290b01c0c056
  | 7, 3, 12 => 0x4185c1629038180ae0b030ac00540aaa9d3e160381856050038002e0b0381856bb65d02c0e061581448e0b03120440500055c5207030ac0a001d3b302e0b030ac0a1570b82c0e060290c38e07030ad7a0500071c0c2b0f81400150e3a0c162903819a4007058500e0615814aee000b82c0e06028759740b03818560012b8845207010180a007
  | 7, 3, 13 => 0x6e8840e0615a4800e5005818560500055c160d038180a003ab8000e0600150861c6058fc5207030ac0ae5201018560500151c16f88401c0c0500385ca007030ac0a1574e82c52070301400e0b1e818560500055c4217038080c2b02b85c1629038180a7470581c0c2b0280074e0b1481c0c0500101c16070301400351f382c1a06110ac0a007
  | 7, 3, 14 => 0xb81c040615814a8e0b03818902200151ca00b010185605003b302e0b03818565470b01c0c2b0280038e00058a42807030159740b038185c05003800160615a50001567905c0e02030ac0ae9d0b82c0e0615815c1a07030ad00000e385c1607030ac0a40705a980e0615800a8f4b1481c0c0500071dba0b03818900500382c0ec3030ac00547
  | 7, 3, 15 => 0x581c0c2b0280246e0b038f40c2b00151ca40b540185605003b30160761018560570581c0c002a0742ae000381856a40028d81607031200a004e3ae8160703014007770581c0c1f028009ce0b5a81c0c2b6b001ca4070301400430e39481607030ada40070005c5216038180ac00058a41a06400018000b278ac0a000ab02c0c054000086157
  | 7, 4, 0 => 0x2c0e06001501cc000b82c1a0615a0181607033440a000ab9401607030ac005470002c3406028002ac0b0101856002a055c16295401c0c050038845216038180a0070581c0c2b0280110e0b06a980c2b40001ca007030ac0a005538080c2b028002aaa70b82c0e06240b80ae29038180a003a871c160d031200a000ab82c0e06678ac00547
  | 7, 4, 1 => 0x4e81c0c481701400e0b1481c0ca402801c160701019a20500385c16a803818560570005c0e061581476c0b03819f42b02801c1606688ac0a000aba741607030ad280070b82c0e0624014eee00540185605000ed816290381856d2003aa00e0602800861c70b82c3429038180ae0b038180a003a871c16070101800540eb88416140381856057
  | 7, 4, 2 => 0x581c0c9102800eae290b01c0c0500151c4207030ac0a001dbb302e070101856057258580e020301400e07030ac0a000e439c16065a0ac0a000ab800160638814001560381948050010c38e001f8580e0615815816b703818560512381c0c2b028012a1c7058500406158142ae0b030ac0a000ac7dc520d038180a000e3ae80c2b028002a1c7
  | 7, 4, 3 => 0x1607030001ca500581c0c8102801d3a0b0d01c0c05003800161a03818005460005c167b038180ac830581c0c2b69001c160703016440021b9481607030ad280070b8340e061581438e0b031200a000a871c16061581400151ab8840e02030ac0a007058500e0615814a8e170581c0c2b52015c00070301400770e320c1629038180a007
  | 7, 4, 4 => 0x58a40e02031d000eba0381856002a071c1629030ace8000ab82c0e061581400e070581c0c055f0002ae0b1481c0c050037dc16061581590000ab82c520703014000e70005c16070325c0ac0b03818560540091d06170581c0c2b02b82c0e06240ac0a2477082c0e061581400e00058a40e06050018162903818e8000abb741607030ae44007
  | 7, 4, 5 => 0x581c0c480015038e000581c0c2b1680181607030ac00541ab82c960703014e40070b82c0e0615815bee0005818564c028558000b0d0340c8000302c0e0615815e224703818442b0280038e52058680e0602801c1607032d056002a3d2c0e0615814001c7058189091028002ae0b148340e0649001c42170581c0c0521b82c28070101856547
  | 7, 4, 6 => 0x38185605001d438e170581c0c052a10dc1607030ac0a0077382c0e0615b00001574182c0e0615a5000e0b0d0a40e0602801c2e0b6101856050ab8002e1603818560560002c52061101400c0b0381adc2b02801c16070301400778d3bc82e0b038180a437058180a92000549cf6d03818560500071c2e0b0681c0c2b49382c0e060280086577
  | 7, 4, 7 => 0x1c0c050013838c000b82c0e06029d580e062401400150e382c0e06b80ac0a247058a6de07031d000e1a0681c0c0500071c160d030ad00001ab82c0e060280086a370b82c3407030ac0ae0b0301400430aaa9c16a80381856050038842c07030ac0a0070020c2c070301400c0b2581c040639001c164b038180a004db82c0c1f02af800157
  | 7, 4, 8 => 0x1680e062401400c1603818560500151c1629038183e0500382c0e0602800224371082c0e0602800eae0701018900500071d7417058a40e0602b8185605400002a1c705a980e060280086e06240ac0a000a871c2e0b03b080c2b2a382c521603818e80076e94804061581400e07031200a000e0edd060b0d01c0c0500382c0e0615a900a007
  | 7, 4, 9 => 0x58a40e0602824eae0b03818560500039c16071e8180a0021b82c0e0602800eaea71481c0c050007146e0b0d0340e0649001c000b03818560a00305c1607030ac3e0570005c1606240142ac0b03818567400055c1607031200a00453c081607030ac0a2470b8354c07030ac0aedd05818560500055ca40b03818564c02bb302e0b038180a437
  | 7, 4, 10 => 0x5d02c52070325000e170581c0c2b02ad9c2e07030ac0a1c51b81c0c4815800a81c7058340c481101400e500581c0c050010dc16020301400430ab82c5207030ac980570581c0406159d000e2105818900500055c16070301400543ab8001607030ac0a7660581c0c2b02801bee000d0580e060280181607032bc560500382c5207030ac00e77
  | 7, 4, 11 => 0x3819222b0280038e00058192c050005584229038180a000e3a742e0b03818900570581c04060280136eba0b82c0e0615a51c00170581c0c482a302c0e0600150861570381856059100038edd0581c0c2b00151ca00b031200a000ab82c0e0602a00004e7058347a061581400e00058680c2202801800171481c0c050e302df029038180a007
  | 7, 4, 12 => 0x581c0c2b0285448e00290080c48028018160d030ac00540ab8842e07030ac0a1c70581c0c2b02802e2e000581800540a93981606b48ac0a000ab82c0e061581400ed70581c04060015086e0005818e6050005582e0b030ac0a1598b81c0c2b48014001c70002c0e0602800eac0b03818560500095c2e0b3d81d840602bae81607030ac00de7
  | 7, 4, 13 => 0x58500e020301486e0b148180a9200055e560b1481c0c050038a40e0602800a81c70381856900007076eba0581c0c2b69001c1607030ac925420392c0e0203014001c70581c0c2ba981400efd0581c0c2b02801c160703346680500382c0e062401400887148580e06159d000edd058340c2b40001c1629038180a003cb9482e0b0381890057
  | 7, 4, 14 => 0xb82c5207031200ae0b2581c0c0549001e66170581c0c2b02bb740e02030ac0a0070002c0c0500054c2c0b03819f44802801ca40b030140015273dcc1607030ac0a0070581c0c2b0f81400e00108185692000558420b1481c0c9200382c0e02030ac0a247058580e06159d000e0b0381ae42b02801de4170381856050e381c0c2b02800ae1c7
  | 7, 4, 15 => 0x581c0c2b02824eae0b030b8560500055c164d03818560500382c0e0605014007570581856002a05438e21038080c4802801c0c2b028002aaa0e38842e0b038185692705818576b028002ae21058a47a0602801c162903818e8003ab85c160615815241570005c0e02031200ac0b038180a00218d5c2e07030ac0a540e385c1629038180a807
  | 7, 5, 0 => 0x58185605001dc2ae0b03819a20500071c16f803818560500382c0c050010c2a9574e82c0e062401400ea603818560500071c5207032d00a000e3a744207030ad24007058a41a07031d000e0761818560500071ca40b03818e605003b841607031200a0070581c0c002a07438e0b038180a003b855c2e0b038180a1527385c1629038180af17
  | 7, 5, 1 => 0x2c52c30301400c0703120440500071c2e0b1481c0c05123b302e07030ac0a1c705c200c2b028002ae0b03818575702801c1629038180a000238017416038180a00605819222b001502ae34058a40e0602801d7407031205c05003800160615814fa1560581c040602800eee0b03818900500381c000b03818980521b01c0c2b02800221c7
  | 7, 5, 2 => 0x581c0c05002a89ce061581400150e0edd740b0d01c0c0500382c0e0615814f015705c2004061581400e071e818560500071ca42103818569200382c0e06170ac005470581c0c2b02802e8e0b038185605002cdc000b0a01c0c4802b02c5207031cc0a0071081c0c2b0280038e1703819682b02871c2e0b03b080c0521b82c1a07030ac00407
  | 7, 5, 3 => 0x58a40e1b02800eae0b1481c0c7400071c000b148f40c0500305c16b703818560570001c0caf0280038c0b038080c05001c1c165a1481c0c05003cac161a038180a0072801c0c2b0280038e170581c0c7315815c04061581400150e3800a4061581400576290080c2b02a4800e0b5a81c0c2b40001c0052258080c0500302c34070301400797
  | 7, 5, 4 => 0x5c0e0615814aec17038080c2b02a49c0e0615800a8150e38000e0663014001c6038180a800010c38e000b92c0e020301582e0b0d01c0c4802b82c0c2b028002a8a79582c0e061581400e000592c0c05000558422903818569200382d5007031200a0070581c0ccf0280022e02030ac0a000e0edc0007030ad28000e302c0e061581400797
  | 7, 5, 5 => 0x2c5206001502ac000d01c0c05000718000b030ad00001ab02c0e0615dd40a007038080c2b0015038e210381856050015dc1607030ace8003ab80016070331c560566e82c0e060280086e0b03a24560500055c424b038080c0500381c0c2b00150383b70681c0c480280038f430b82c0e0615815c1607031214805003c082e0b1481c0c057
  | 7, 5, 6 => 0xa01c04061581438e0b03818561f00255c1607034a856050038002e0b030aca8156ad02c0e061581400e0b030ac005408855c1607030ac005445381c0cd115814001c70002c960703000a8c000581c022b0280181607010180a0027382c52b5038180a007058340e0615a9000e830581c0c4802801eec170581c0c2b02b81c0406170ac0a007
  | 7, 5, 7 => 0x1a02c0e061581400e2105ae00e0602801c000b258500e0602b02c520703015a40071082c0c2b001502ae290b01c0c0549001ca402030ac0a0044382c0e062401400df70b82d6a07030ac0ae52058a40c0500055c4207030ad24006fbae81607030ac98057058340c050010c2ae2903818560500011c00170581c0c540eb0d05207030ac0a007
  | 7, 5, 8 => 0x2801856050005554e520b82c0c2b02855ca40b148080c0500382d70071e8180a007000580e062401400c1a2d0a40e0602801c2e0b148200e0602b948164b038180a0070581c0c2b1680114e0b1481c0c002a101c161403818560549382c0c1f028002a4e70581c0c2b0280008e07030ac0a001a871c00170581c0cd102b0002ea60381856056
  | 7, 5, 9 => 0x58680e062401400e0b03818560500469c16140381856053b39482e0b01018560570002c0e06000443ac2903818567400071c000b038199e0500305c1607030aca84072d0a40e061581400e290b01c0c05000e9c161a2d01c0c0500385c1629038180a1570b82c0e06b80ac0ae500581856002a055c42a603818560500382c0c2b028002a887
  | 7, 5, 10 => 0x1c0c2b2601438c000b9400e0615815816060280086150e382c0e1b15814007570005c0406158142ac061581400154a871c1607030ace8000e385c1629038080c0570002c0c05000742ac17058a40c2b02855ca40b1481c0c002a382cb407030ac0a0070592c0e0602b5800e0b0681c0c002a10dc16292581c0c0500382c04061581400887
  | 7, 5, 11 => 0x38185605b280038e0b1481c0c054a001c4250038185605003800420703248004362905c1607030aca8e2101018560500055c162903014e8000ab800a402030ac005460381856056a00038e170592c0e0615815d060b148180a000ab82c0e0615814006170005c162903818e8c0b038185692000d5c000b1481c0c0504b02c7e290b01c0c057
  | 7, 5, 12 => 0xb982c0e062401400e0b03818901f02801d74170581c0c4802b82c0c2b02800801570581c0d541581400e0b1481c0c05002a9c0007030ad24006fb02cf807030ac0a0070b82c0e0602a4886e0b0681c0c2b02891c420b1481c0c74003940160640814001572902c0c2b0280154e0b0381856002a221c2e076101856050e382c0e061101400777
  | 7, 5, 13 => 0x16b503818560500382e5e1403818560570581c0c002a10c38e000b81c0406159518420b03818560020385c162903818565479985c1607031200ae0005ae00e0602801800520a0080c2b02b27416061581400157
  | 8, 0, 0 => 0x2e81607031200a0070002c0e0602a48004370005c160701018560571082c0e061581400158001481607030ac005470002c9607030ac0a00700000162903818e80060005c1607030ac0a1570002c5207010180a0070002c52061581400157001481602030ac0a0070002c0e0615800a84070002c520703014001570014816061581400157000001607033440a0060581c04061581400578
  | 8, 0, 1 => 0x4182c5207030ac0a0080000016060280086156000001607030ace80060002c0e0615814003b7419481607030ac0a008005241607030ac0a007000000e0624014001c6001480e02030ac0a0070002c5216038180a0072902c5207030ac0a0080581c040615814005480581c0c2b02800a81580002c0e061581400aa70002c5207030ac005472802c0e0615814001581082c0e02030ac0a008
  | 8, 0, 2 => 0x2c520703014007570581c0c4815814007780014816070301400437000001607030ac0a246058685207030ac0a0080001c0c2b02a48001c70002c2c07030ac0a0070581c0c48170ac0a0080002c1a07030ad00007000a42c07030ac0a00700000160703000a84360002c0c2b0f814001575d02c0e0615815240085d02c0e0615814008a8058a40e0615814e8008058340e0615814001c8
  | 8, 0, 3 => 0x1082c0e0615814001c80002c0e061581400757292e81607030ac0a0080005c1607030ac0a1c70002c0e06110ac0a007000000c2b028002a1c60002c520703014001c74eae81607030ac0a008002e81607030ac005470581c0c2b0280038a381082c1a07030ac0a0080005c160d0381856057058354c07030ac0a00800000160703014007760002c520d038180a007002e816061581400157
  | 8, 0, 4 => 0x2e0b1481c0c0560001c0c2b52014001c74e82c0e06240ac0a0080002c0e06240ac00547000a40e0615814001c7002a00e0615814001c7058340e06158140035841ae81607030ac0a008001480e0615814001c70002c0e02031200a0070002c0c2b02a00001570581c0c2b02800a81c80002c0c4815814001570002c0e0624014001570002c340d038180a007000000e0615800a81c6
  | 8, 0, 5 => 0x6e82c1a07030ac0a0080005c1607030ac0a5471082c0e3d030ac0a008003c82e0b03818560570002c0e0615814005770581c040615815240080002c520703014005470002c9607010180a007058a40e061581500008000842e0b03818560570581c0c2b02a48001582902c0e0615815000082902c0e06240ac0a0080002c0e06488ac0a007000841629038180a0070581c0cb415814001c8
  | 8, 0, 6 => 0x2c0e02030ac005470002c1a07031200a0070002c0e0615800a81570002c0e0602a0000437000001607030ad28006001401607030ac0a0070002c04061581400157058680e06240ac0a0080002c0e3d030ac0a0070002c0e06240880a007003302e0b03818560570002c0e0615814001170002d4c07030ac0a0070002c0ec3030ac0a007000000e0602800861c60002c0c2b028002aaa7
  | 8, 0, 7 => 0x1607030ac980566e8841607030ac0a0080002c0c2b028002a9570002c5207030ace80070581c040615815ac008058a40e02030ac0a0080002c0e0624014001c70002c0e061581400357058a40e0615814001580002c0e065a0ac0a0072902c0e02030ac0a0080002c28070101856057002e80e0615814001c70002c0e06688ac0a0072902c0e06158140015800000161a038180a006
  | 8, 0, 8 => 0x1607031cc0a0065d02c0e0615815280080002c1a061581400157000001606028002a4e60581c0c2b0f814001580002c0e020301400437000841607031200a007000002e0b03818900560002c0e060280086157003741607030ac0a0070581c0c2b02a48001c80001c0c2b02a00001c70001c0c4815814001c7058a42c07030ac0a0080005c160761018560575d02c0e061581500008
  | 8, 0, 9 => 0x2e1007030ac0a0072902c0e0615814001c80002c0e0615814007775d02c0e02030ac0a008058a41a07030ac0a0080002c0e06170ac0a0070002c0e0615800a81c75d02c0e0615814001580002c0c9115814001570005c1607030ac0a9272902c1a07030ac0a008058a40e061581400758000004207030ad240060002c520703015240070002c0c2b028002a1c70002c1a07030ac00547
  | 8, 0, 10 => 0x581c0c2b02a00001580581c0c481581400158058681a07030ac0a00800000162903818005460008416061581400157000002e0b030ac0a1560002c0e0615814008a700000164b038180a0060581c0c2b52014001c800000162903014001560001c040615814001c7058a40e0615814001c805aa00e0615814001c80001c0c2b02800383b72902c0e0615816440080001c0c2b028002a1c7
  | 8, 0, 11 => 0x5c16290381856057290841607030ac0a00805ad40e02030ac0a0080002c0e061581400887001482e0b038185605700000a402030ac0a0064e8841607030ac0a008000841607030ac00547001481629038180a0070002c1a0703014004370002c0c2b02800a81570581c040615815000080581c0406240ac0a008000002e0b03818565460002c0e0615800a81170014016061581400157
  | 8, 0, 12 => 0x581c0c2b028002aaa80002c0e06240b80a0075d02c1a07030ac0a0080000016140381856056000005216038180a006058a40e0615814005480592c0e02030ac0a008002741607030ac0a0070002c0e0615814004072902c0e061581400548000840e02030ac0a0070002c520703014e80071082c5207030ac0a0080020c1629038180a0070002c0e0602800861c7000002e070101856056
  | 8, 0, 13 => 0x2c07030ac0a0060002c1a07030ad240070002c0e061581400df700084160703014004370581c040615814001580020c1607030ac0a007000002e0b038180a4360581c0c48110ac0a008000340e0615814001c75d02c0e0615814001c80002c0e0615a900a0070002d5007030ac0a0070002c0e0624014007770002c3429038180a0071082c0e061581400df800000160d030ad00006
  | 8, 0, 14 => 0x520703014001c60001c0c2b0280038a370581c0c2b028002a9585d0841607030ac0a0080002c0e061587c0a0070000016062401400156002e82e0b03818560570581c0c2b02a00001c80581c0c4815814001c85d02c0ec3030ac0a008002e81629038180a0076e9481607030ac0a00800000160703014007560002c3407030ac0a007058340e06240ac0a0080002c0e0602800a8437
  | 8, 0, 15 => 0x58340e0615814001580002c0e06028002a4e70005c1607030ac0a8070005c16070312056057000841607030ad240070002c0c2b02a48001570001c0c2b02800a81c70002c520703015000070002c5207031200a007001481607031200a007000840e0615814001c75d02c0e061581400548000002e07030ac0a1c6002741607031200a007002e81607030ad280070000016070312000546
  | 8, 1, 0 => 0x160703000a81d600000160615800a8156004082e0b03818560570581c0c911581400158058a40e0615815240080002c3407031200a0070581c040615814001c80581c0c2b02800383b80002c0e06398ac0a0070581c0c2b028002a1c82902c0e0615815240080005c1607030ac0a2470001c0cb415814001c7058340e02030ac0a0080005c1607030ac0af171082c0e06240ac0a008
  | 8, 1, 1 => 0x2902c0e0615814008880002d6a07030ac0a007
  | 9, 0, 0 => 0x5d02c0e061581400e000581c0c050010d816290381856050039481607030ac0a0070002c0e0615800a8c000581856050005581607030ac0a920038001607031200a0060581c0c2b02800a8e210581c0c2b02801c00170581c0c2b02b0001629038180a0060581c0c2b0280038e0b0681c0c2b02801c160701018560500382c0e061581400157
  | 9, 0, 1 => 0xb03818560540001c16070312056050038000e0615814001c6
  | 10, 0, 0 => 0x1607030ac0a006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffa0a0fffff0000333f003fc003ff00cc535ccce38fc31000000003befc0f8ffa0a0fffff000e3fe8283fc4100000fffca3ff104ffc02ab2b2aa8412acc7
  | 0, 1 => 0xfffca0ff104ffc00ce8280cc71c0038fff3fcffffffc313300003338e00038ffffffff10400003317d7f338e3ffc7aacecfaa104aff1fffcfc3fc41280c0
  | 0, 2 => 0xffffffff104ab31fffcfc3fc4100000005f5f00000fffffffababfc412acc7ccfc0cff000ffc1333f03ffc003ff0033a0a0331c700000017d7c00003ffc7
  | 0, 3 => 0xcc5f5fcce38ffffff2b28ff3fe00f0330a0a0301c0000e000000003befffffccfc0fff000ffc1fffcff3ffffff0fccc0c03cce3803cefffcfc3fc413c0f8
  | 0, 4 => 0x3535c03007fc3f3317d7f338efffc733aca3331c4000e000000003bed5338cc5f53cce38f3f0ff28283f3fe00000fffffffff3cfc313317d7f300003f07
  | 0, 5 => 0xcc5f5fcce00fff1ff3cff3f04000000cc535ccce3bfff1f30300f338e00f03f0f3f0f0fc0f03e0ce8280cc7fc0038fff3f0ffffff03e0017d7c03bec0000
  | 0, 6 => 0xfffffffff3cfff1f317d7f300000000000c030000003ceffffffffc4103f07cc5f5fcce38fc313fffffffc4100f03ffa0a0ff10400003314d733030c0f3b
  | 0, 7 => 0xfffbfaff104ab31c000000000000038ffa0a0fff3c00000017d7c00002acc700000000efb0000000303c03befffff33a0a0331c4000e3bbcb03fc413c0c0
  | 0, 8 => 0xffa0a0ff1c4000e3feb2bffc4103f07ccfc03ff000ffc0c00303c03befc0f80f0c0f0f03f0fc1f33fd7ffc003ffc733aca3331c7000e0ceb28ccc4100000
  | 0, 9 => 0xccff5fff000ffc00014d4000003c0f8ffaca3fffff03c0fbb6f7bb8412acc7fff3f0fffc4f03e3fffffffc4103004bbeeebbb104ab31ff3cff3f3fe3f0fc
  | 0, 10 => 0x5f5f00efbfffffbb7f7fb8412acc733a0a03310400000ceb28ccc71c0f3bffa0a0ff104fffffffffffffffc0000fff3f0ff1040fc1ffffffffc413ffff
  | 0, 11 => 0x30c0303efcfc3f2ab2b3aa8412bcc7bbeaeabb104ab31c000d7003bec00ffcc535ccce38fff1fffcff3fc410000000535000efbf03e2ab3b2ea8412afc7
  | 0, 12 => 0xaacecfaa104ab31f317d7f338efffc7ffffffff104aff1ffe8283fc4115338fcf3fcfc10303c0c017d7c03beeacc700535c00000fc3f0ce8280cc7100038
  | 0, 13 => 0xffffffff1c7000e0ce8280cc4100000fffca0ff104ffc03fffbaffc413ffc7eefecfff104fff1ffff28ffc413ff03cc535ccc0c3a8ff3000003038000038
  | 0, 14 => 0x30c030300703c0c00545403bed5338000c0f000000fc1f314d43338e3c0c0fcf3f0fcff8f03e3314d4333803c0c0cc535ccce38fc3f0014d4003b03c0f8
  | 0, 15 => 0xffffffffffffb3ffffeffbfc412acc7aadfdfaa104ab31fffcff3ffff3f0fcfff3f0fffc4f03e00d7d7c0c01fffff000c030000003c0eab6f7aa8413fcc7
  | 1, 0 => 0xc0f00efb5fcfeab7f7ea8413fcc7ffacaffffff00002af3b2eac412acc7ffffffffffff03e00c303c0c01c3f07f0f3f0f0100f03e3300003338e00000
  | 1, 1 => 0xc05350c0e38fc313314d6333803e0c400535c00ef8fc3f0ceb28ccfffc0f3bfeeaeafe104ab31c000000000ec3f07ccff5cff000fff1000000000003ffff
  | 1, 2 => 0xfcf3fcfcfc0f83f3c3cff3c3f03f0fc00535c00000fc313314d7333803c0c0cc535ccc000fc313314d73300000000f0fffff0fc0fffff314d7333beff0c4
  | 1, 3 => 0xfff3fcfff3cfc313314d43300000000ffffffffffcfc3f00c300c0fbffffff000c0f0003b0fc1ffffffffc413f0c400040500efb54ce3feb28ffc41c0f03
  | 1, 4 => 0xeeffdfff104fff1fffcff3fc4100000fcf3fcfcffbfc3f3314d7333befffff00000000e38fc313ffeffbfc412acc70f0c0f0f0040fc1fc3cfc3c3c03c0f8
  | 1, 5 => 0xf0f3f0f0ffbf03e3ffcff3fff13c0f8cffc03ff004ffc03314d7333bed5338ffa0a0fffc400000017d7c000000000030c030303f07c0ffe8283fffffffff
  | 1, 6 => 0xffa0a0fffff54ce000000003bec0000fff3fcfff3cfc313c3cfc3c3fefffff00000000ef8fc3f3fe82b3ffffc3004fcf3fcfcf38fc3f000303c000000000
  | 1, 7 => 0x33aca33310403cef014d4303803c0f8f0a0a0f0ffb000003c300c3c0fc0f03cc535ccce00f8313fffffffff13c0f8f0f3f0f0ff8f43e3ffcfc3ffff3c0f8
  | 1, 8 => 0xfefbfefe104ab31fc3cfc3c3fe3f0fcffaca3fffff0000333fd7ffc003ffc7ffa0a0fffc400003fe8283fc41000000000000000054ce3314d7330003f0c4
  | 1, 9 => 0xf3f3f0f3fc7f03e3c3cfc3c3fefc0f8fcf3f0fcffbf03e3ffffffffffeacc7ffffffffffcf03e3f3cfc3f040000000c0c0f0c0380fc1f014d7303803f0c4
  | 1, 10 => 0xc030000303c0f300003300000000bbeaeabb104ab31f30000333bec000033aca3331c70fcff314d73338e3c0c0fcf3fcfcfc0f03e154808157bed5338
  | 1, 11 => 0xc303cecceb28ccc7fc3f3fffffffffffffc310014d7003befffff005f5f00efbfffffffcfc3ffcf3c0c0fffbfaff10400003feb28fffffc0000
  | 1, 12 => 0x33acaf331c70fcffc3cfc3c0403c0f833acaf331ff0fcffbb7f7fb8412acc7fca0a0fcffb00000cc028003ffc00ffffffffff10703c0c0c300c0c0100000
  | 1, 13 => 0xfff3f0ffffffc3f0ceb28ccc71c0000030c030303f0fc1f3d4d733f8fff0c4eedbdeee104ff31c00003000000300401040101efb54ce3314d73338e3e0c4
  | 1, 14 => 0xcc5350cce38f03e333f003fc003ff07ffa0a0ff104ab31d10445113bed5338cf5f5fcfe3cfc313ffffffffcf3fcc7cc535ccc000a8313f3cff3f3f03f0fc
  | 1, 15 => 0xfff3fcffffcfc3f3f3cfe3f3f03e0fcffffffff10403cefffcff3fffffe0fcfffffffffff00003f3cff3f3feffffffff3fcfffff00003ffcff3fffffc0f8
  | 2, 0 => 0xc03000000fc1f314d43338e3f0c4f0f3f0f0ffbfc3f000000003bec0f3bfcf3fcfcff8f03e3fffffffff13ecfffafffffa104ab31fffcfc3ffff3c0f8
  | 2, 1 => 0xccff5fff000fff1000000003beff0c4ffa0a0fffff54ce000000003bed4038fcf3f0fcff8fc3f00000000030c033800535c00000f03e3ffcff3ffffc0000
  | 2, 2 => 0xcc535ccce3bfcf13314d7330003c0f8ffa0a0fffff03ceffffffffc411533800000000efbfc3f000300c03befffffffffffff104ff31ff3cff3f0403f0fc
  | 2, 3 => 0x5f5f00000fc313f3cfc3f3f03c0f8f0f3f0f0fc3f03e3014d4300003c0f800000000efbab31c0c00000c01c0000fff3fcfffc4f83f3314d7333beff0c4
  | 2, 4 => 0x33aca3331040300fbb2b2bb8412acc7000c0300efbffffc00303c000ec3f07000000000000fc1f314d73338e00000fff3fcff104a8313cfcfc3cff13c0f8
  | 2, 5 => 0xfffbfefff3cff31f31092330002a0c4ffa0a0fff3c00003fe8283ffff00000ffffffffffffc3f3f3fffff3fe3ffffffa0a0fffff0fc1f314d4333803c0c0
  | 2, 6 => 0x5f5f000c3ffffc3c303c3c01c0f03fffffffff3c54003f28283f3f000000ffffffffffcff3fff3cff3f0402a0c4005f5f00000ab31c017d7c00003c0f8
  | 2, 7 => 0x5f5f0003bffffc00100403bed5338cc535ccce00fc312ab2b2aa8412bfc70000000000303c0eab3b2ea8412acc7cc535ccce3bfc313fbefebf8412acc7
  | 2, 8 => 0xcc0c0fcce380fc1fbb6f6bb8412acc7ffaca3fffff0fc1c00300c000ec3f07ffffffff104fffff314d7333beff3fc00000000e3854000ceb28ccc71c0f03
  | 2, 9 => 0xfffbfafffc4fb3ffffffffffcf3fffffff3fcfff3cfc31000303c0000c3f07fff3f0ffffffffff33f00ffc003ff00fffffffff3c00000ceb28ccc7100c3b
  | 2, 10 => 0xcc5f5fcce38fc313ffffffffcf3c0c0fff3fcfffffa8313f3cff3f3fe00000cc5f5fcc00000000000000000ec0000fff3fcffffffffffcfffcfcff13c0f8
  | 2, 11 => 0xcc535ccce38fffffc3ffffc040000000000000000003ceff28283f04000000000000000c3ffffffffffffc71c0000fff3f0fffff00000000000000ec1300
  | 2, 12 => 0xfffffffff3cab31c0000000030c0000cc0000ccefbfffff300003338e3f0c4fff3fcfffc4f0303c3cfc3c3f03ffff000c030000000003fffffffff13ffff
  | 2, 13 => 0xfff3f0ffffff0303c3cfc3c3f0fcffbffa0a0ffffffc313ffcff3fc412a0c4cc5f5fcc000fffffffcff3ffff3f0c4f0fffff0fc0f03e3c3ffffc3fefffff
  | 2, 14 => 0x3ffffffffffffcc7cc5f5fccefbffffc00300c0030c0f3bffffffffffc00003c3ffcfc3f03cffb000c0300000fffffc3cfc3c3fefd3f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff030cfffffcea1803f003fd24bff10ff030ccce38cc210000003fdf7fffdffffffffffffffffffc0c3002080000000fcf3ff492ffcc2ab2b2aa8d36accf
  | 0, 1 => 0xfcf3ff492ffcc003f3cccc71ccf7bff030cfffffcea1bffffff338e3f5fdffffff0082000083fc0c33338e33084aacacaaa34dab33ffffffeaadb6acef
  | 0, 2 => 0xffffffaab6dab3bffffffc02080002000fcf300000315e7ff2f3aaadb6accf00fc00ff492ffc4003f003fd24bff10000000331c702808000000000000000
  | 0, 3 => 0xffffffcce38fd7f7fc0c33f3fe3308400fcf3301c0315e4000003fdf7fffdf00fc00ff492ffc43fffffffffffffffffffffcce38fd7f7fffffc02080c579
  | 0, 4 => 0xfcf30300733deffc0c333f8ff3a8600fcf3301c0315e4000001552495310ff030ccce38cc213fc0c33f3fe33084ffffffcce38cc293fc0c30020800000
  | 0, 5 => 0xff030cc0e20c0203fffffc020800020ff030ccfe3fcea1bfc0c33338e33084f0fff3f0fc0f17e403f3ccfc77cff7ffffffffffffffffc03f3cffdf7f3aa6
  | 0, 6 => 0xffffffcce38cc293fc0c3002080000000fcf300000315e7fffffc020800020ff030ccce38cc213fffffc020800020ffffff0082000083fc0c30ce79ccf5b
  | 0, 7 => 0xffffffaab6dab3bc03f3cc00000c579ff030ccce38cc21003f3cea8d36acef000000ff7dfcea18000003fdf7fffdf00fcf3301c0315e6abfb2bfdf7fffdf
  | 0, 8 => 0xffffff309e0315e7fc0c3002080000000fc00ff492ffc40000003fdf7fffdf0f000c0f03f0e81803f3cffdf7fffff00fcf3331c733dec03f3cc000000020
  | 0, 9 => 0xfcf3ff492ffcc003f3cc00000c579ff030cfffffcea1bff2f3aaadb6accffffffff0fe0f17e7fffffc020800020aafefbaa34dab3bffffffff3fe3f5fd
  | 0, 10 => 0xfcf3ff7dffffffff2f3aaadb6accf000000000000000003f3cccc71ccf7bff030c0082031567fffffffffff3aa6ffffff0082000083fffffc02080c579
  | 0, 11 => 0xfc7d8fd776ab2b2aa8d36accfaafefbaa34dab3bffc0c3002db400cfff030ccce38cc213fffffc02080002000fcf3ff7dfffffeab2b2aa8d36accf
  | 0, 12 => 0xaacacaaa34dab33ffc0c33378eb3284ffffffaab6dab3bffc0c32aadb66996ffffff038270288803f3cd55249966900fcf300000315e403f3ccc8714cd7b
  | 0, 13 => 0xffffff339e733dec03f3cc00000002000fc00ff492ffc42abfbeffdf7fffffaafecaff7dffff7c03f3cffd75fff7bff030c99aaa98e53c3ffcf03803c5f9
  | 0, 14 => 0x30070280800d0c55524953300000000000000003fc0c33338e33084fffffffcff8fd7f7fc0c33038830080ffffffcce38fd7f403f3cfc1f03c5f9
  | 0, 15 => 0xfffffffffffffffffffffeaadb6acefaafefbaa34dab3bffffffff3fe3f5fdfffffffafedfb7fc03f3cc0c01ccf7b0000000000000002ab2b2aa8d36accf
  | 1, 0 => 0x5549254c42abfbeea8d36acefff030cfffffcea1aab2b2aa8d36accffffffffffffffffc0000000c01c0a02f0fff300800315e7fc0c33338e33084
  | 1, 1 => 0xf00300cce18cc213fc0c33238a3208400fcf3fc7d8fd7f403f3cffdf7fffffffcbceaab6dab33c0000003c07c3a0600fc00ff492ffc4000000000000c559
  | 1, 2 => 0xfffffff8fe8f97f7c3ffcfc3f03c5f90000000000000003fc0c33038830080ff030c88a2888213fc0c30020800000f0fff3f0fc0f17e7fc0c33fffff3a86
  | 1, 3 => 0xffffffcce38cc293fc0c30020800000fffffffcff8fd7f4000003fdf7fffdf0000000f01f0e81bfffffc0208000200000005549254c43fc0c300e09c0a02
  | 1, 4 => 0xaafefbff7dfffffffc0c30020800000fffffffffffffffffc0c33fffffffdf000000cc618cc213ff2f3aaadb6accf0f000c0002000003c3ffcf03803c5f9
  | 1, 5 => 0xf0fff3fffdffffffffffffc3f83c5f900fc00ff492ffc43fc0c31572c95310ff030cfafedca21803f3cc000000020000000070170680bfc0c33fffffffdf
  | 1, 6 => 0xff030cfffffdee58000001552491200ff030ccce38cc213c3ffcffff7fffff000000fc7d8fd777fc0c33fffff3a86ffffffcce38fd7f4000000000000000
  | 1, 7 => 0xfcf300000315e7c3ffcf03803c5f9f00300fffdfcea183c00303c0fc3a06ff030cc8e28c8213ffffffc3f83c5f9f0fff3f4fd0f57e7fffffff3fe3f5fd
  | 1, 8 => 0xffffffaab6dab3bfc3ffcff3f63f5fdff030cfffffcea1803f3cffd24bff79ff030cf0fe0c0203fc0c32aadb628860000000000010443fc0c30020800000
  | 1, 9 => 0xf0fff3f3fc7f3fefc3ffcfd7f4bd7f9fffffffffffffffffffffffffffbeeffffffffcff8fd7f7fffffc0208000200f000c0c0380c013c00c03038030080
  | 1, 10 => 0x30070280bfc0c30020800000aacacaaa34dab33ffc0c33fffff3a8600fcf3331c733deffc0c33338e33084fffffff0fe0f17e5540411572c95310
  | 1, 11 => 0x331c733d6c03f3ccfc77cff7ffffffffffffcea98000003fdf7fffdf00fcf35549275de7ffffff338e330a4ffffff0082000083fffffffffff3aa6
  | 1, 12 => 0xfcf3331c733defc3ffce82d02c5f900fcf33f1df3fdfffffffeaadb6acefff030cfffffcea1bfc0c3002db400cfffffff0382702888000000000000000
  | 1, 13 => 0xfffffffffffffffc03f3cccc71c0a220000000f01f0e81bfc0c333f8ff3a86ffcbceaab6dab33c0000000000000000000005549254c43fc0c33338e33084
  | 1, 14 => 0xffffffcce38fd7f403f003fd24bff10ff030caab6dab33d540411572c95310ff030ccce38cc213ffffffbbdf7bcefff030c88a2888213ffffffc3f83c5f9
  | 1, 15 => 0xfffffffeffdff7ffffffffe3fa3e5fdffffff00820315e7fffffffffffffffffffff55cb244883ffffffffffffffffffffffffffcea9bfffffffffffffff
  | 2, 0 => 0x3fc0c33338e33084f0fff3fffdfffffc000003fdf7fffdffffffffcff8fd7f7ffffffebfb7edfffafffbaab4dab3bffffffffbff7fdff
  | 2, 1 => 0xfcf3ff492ffcc0000003fdf7f3a86ff030c55cb254c40000001552495310fffffffcff8fd7f400000044208431000fcf300000315e7fc0c33fffff3a86
  | 2, 2 => 0xff030ccde3acca13fffffc02080c579ff030cffffffff7ffffffc020804130000000ff7dffff7c000003fdf7fffdfffffffaab6dab3bffffffc02080c579
  | 2, 3 => 0xfcf30000000083ffffffc3f83c5f9f0fff3f3fc7f3fefc3ffcc02000c579000000ff7dfefb3c0000000c01c0a02fffffffafedfb7fffc0c3377aeb3284
  | 2, 4 => 0xfcf322145231afff2f3aaadb6accf00fcf3ff7dfffffc0000001404812000000000000000003fc0c33338e33084ffffffaab6dab3bfc3ffcfc3f03c5f9
  | 2, 5 => 0xffcbceeef7def33ffc0c32228a22084ff030ceef7dce21bfc0c33f3fe33084fffffffffffffffffffffff3fe3f5fdff030cfffffcea1bfc0c33238a32084
  | 2, 6 => 0xfcf3331c733dec3c00300c09c0a02ffffff44c3044083fc0c33c3f830080fffffffeffdff7fffffffea2da2a4ed00fcf300000211a403f3cc00000c579
  | 2, 7 => 0xfcf30f01f3fdfc00d0c5552495330ff030cc0e20c0202ab2b2aa8d36accf000000030070280aabfbeea8d36acefff030ccfe3fcea1bfffffeaadb6acef
  | 2, 8 => 0xff030ccce38cc213ff2f3aaadb6accfff030cfffffcea180000003c07c3a06ffffffaab6dbb7fffc0c3377aeb73940000004441044000000000cc71c0a02
  | 2, 9 => 0xfffffffafedfb7ffffffff338e3f5fdff030ceef7dce2180000000c01c0a02fffffffffffffffc03f3cffd24bff30ffffffcce38cc29003f3ccc8714cd7b
  | 2, 10 => 0xffffffcce38cc293ffffff338e330a4ff030cfffffcea1bfffffff3fe330a4ffffff00820000800000003c07c3a06ff030cffffffff7fc3ffcfc3f03c5f9
  | 2, 11 => 0xff030ccce38fd777c3ffcc0200000200000000000031567fc0c30020800000000000331c733d6ffffffcce79c0a22fffffffffffcea98000000140481200
  | 2, 12 => 0xffffffeef7def3bc000000cc71c0a02ff030cffffffff7ffc0c33338e33084ff030cf0fe0c0203c3ffcfc3f03c5f900fcf30000000083ffffffc3f83c5f9
  | 2, 13 => 0xff030cfffffcea1bc3ffcfcff1fcffbff030cfffffcea1bfc0c32aadb62886ffffff00820315e7fc0c33f3fe33084f0fff3f0fc0f17e7c3ffcffff7fffff
  | 2, 14 => 0x3fffffffffffbeeffffffffffffffffc03f3cccc71ccf7bfffffffcff8cc293c3ffcfc3f03c5f900fcf300000315e7c3ffcfd7f4bd7f9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 375 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 375 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 375 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 375 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 115
  | 6 => 1917
  | 7 => 3159
  | 8 => 728
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x89f038da885f5216863e52c985ebe1fd8545f4e08541e0d77e8e6a087e2facce7c98d2287ad431f375bb0dc1732a1fc6707026876eb321426e1e6440696f53d66403262863b0b55c60d2f8505f67b4eb5ec7ae7459736398566490fe53e451f353a9db974e996ab94d0bc29443db2f8e41b484803e9713413ae23005397cda5c37e364d3377d550c3429645d341ac14b329c91a232987d9930addbff2f7f20632c283f7129db9d4626d1fdab25cbf37721a002ed21339f7c1ff439441e8f48671e4e51201c1406321bc771ce1b7501021a614b0118e05e421724d47c0ed720310e72af5e0b5887d507a070a5069871eb041e17010390c6d6011b48ac00d9a329
  | 5, 1 => 0xfe1d7d76fd51d108f99f419cf709a274f643185df2d63311f22b0535ef8fa18eecd84e4dec9bf390ebedb003ead7a2d1e5a319a8e21c9056e1e2ea60e01ade51dcd5bd25db08b554dae70782d9644e93d92a023dd4553e85d09b0670caf913bfc8c873eac636fb04c31989c5bf64bc4bbd341308bb55127cb9104bb4b8abdae1b7153c61b6eed59cb52e8968ac2b657bab54742fab12ceaca970b014a4603f36a142cdf79d0f5e949b71c2c099a7360698a3fadc96d51f1394ada46491f04d718f43aed98d717b138baa8077
  | 6, 0 => 0x8c606b108c070ee0895591f08703363086ae8f60848d4d70823daa607d0354107bfec8d077f82f30766382b072b874506dd35b806be435a067c3353067414ed06712378066c276a0658659406306ddc05f74ccd05f53d3d05efe3d605e5dbd705de0bfa05bb94a905b1800d057edfab055fc7bb055b28da055323a50548197104dc8ace04c22f5204b147c304acde2f043f890804323dea03ecc48203e3ebfc03d7f99c03c1d79e03b336e703a9ed5e03979f230374f1ea0336944e031baaee02f4eecb02c38890026e067e024712d80209b5ea0201b8d001c4d48b01c35beb01b74e0601a84392010c7f3d0105604000b133e2008ce371001b00470008ec97
  | 6, 1 => 0xf9e4a080f92f8420f7738da0f5fcd0b0f408ce10f2fde360f1bfc170f0d22fe0f02fd1f0efd143c0ee048c90edd72e10ed0f34b0e9be3d60e87d9c90e80af7f0e74f0d60e45a8800e33c7b90e33bed60dbeb8af0d9b63460d7bebc20d65614b0d397a6a0d0aaccc0cea3ee90c477c110c469e560c366bb90bf5b6c70be6965e0bd59f9b0bcbbc5f0bc6ac7d0bb309740b9d98250b8d4bbc0b5e8b310b368f5c0abd54ce0abc77530a9634460a86820a0a7db2f10a5b14250a4c01230a23b10709fcb22009f7aaac09e3b32809d61b6709d493ef09d0af37099f228409806107095eb35d0955cb83093726df092b6f9b091e2434090fb1070902167108c8bd9e
  | 6, 2 => 0x1866110f1862f0f8185e10ca185161f3183061731806210c17e7234017bb91b9178028051725f1231661216916597d23164147cb163a5a951611b5ca1603466915f28d4115b90646157f17e6155c4c6e155c002a14f92bc314e281d514ade71114a3a9b11485e53214230f88140a689f13ecf13913e9206313ddba9313dd30bd13c2a8e51392e4911367f7ad1355570113366c821327e2a61314e6bc1310e9e212f849b512f4156012e6d71512e3c74712c25b6a12b76bd812b4ecaf12a71045126dd76112290a6f1214f0d91212da8d1210e8a611c801de11b7e15f116923371150ff7a10f26bd310dcc76910c9a791107a047d1059603c0fd9fb040fd8e60c
  | 6, 3 => 0x207cc3a4202e49b9202745e31fccd53c1f6134931f5e12981f2d70931f12c79f1ec4f4561ebc6b161e83075d1e342df31e2b59fa1dfc4fb01df611d51ddebfc91dddf8721d934a4d1d4cc50c1d4812ba1d480a261d1036e11d066d371cef7b831cec83b81ccdff481cc7bef11c967b861c78fc451c71c7df1c22bae51c19efbe1c0238dd1bef42cf1bdac54b1bcac1801bc13b3b1bbeaa601bb9f6c01b7381661b66ec9b1b3b19ec1b0d567b1afba9e41ae554351acafc521a77ad2e1a3cf1781a239f671a01db0219ff926e19f58fc019d81c9619c3a55a199dcabb1984cbc3197e5ef61975b45a196f3859193939011926811618f588ad189198a2187836f7
  | 6, 4 => 0x293d25fa2905bc3728f418ef2884ead12876eafe285cbc0e27ce4e7727c9b06b27c90d4227bc0e3c27b4c7c827883bdb2729f37b27010f8626fd5bf326c5dee726b66b41268c58a5268baded2676162c2629d1d62613263d260e5fd4260bdf7625e3705725c887c4259d9ae025999f73257b055f25468d152524702724f7fe9d24f0b12e24df4e5224d0f92424abf43224a4250f248fac64245ee9792401d62723d3aeb823949d0c2367254b235c0407235af793233ab8db22f7982b22b5f2a8228ff34322823a11227c8dde226f914021fbb8c821f5219f21f40ce021df45ce21c8202a216f785b210d3fb320fabc0620ca173020bd7cfc20b013b22093846e
  | 6, 5 => 0x316fd1073127b59830fa978930f36d8f30c3066a305b905b304efedd30460896300f82182fa4693e2f8f7fa12f7d6c5c2f795b162f77968f2f70735f2f27b1932f164a2a2f15d3dc2ed8ed3c2ecc985d2ea76b122e928c2f2e84f6692e6f850b2e5e23e02e4563712e16df622e076acb2df169302dacf2402d70bd1f2d636d782d597d392d4e2a542d1f9b672d0c38eb2cf5eb502c9640c62c741f572c6f9da32c66292e2c4944712c17d5f92c076e612bff41ac2bedc5d12bd36dee2bc8daf42b8f179a2b66ea912b6690442b5c24492b2b2be02b1e6b032b03ea3f2ab3b9702aa5db6c2a9f796c2a8b74442a69b03e2a68a0fb2a47a3d02a0650d629c4ab53
  | 6, 6 => 0x3b01737d3afb34fa3accd5ae3ac715183abc12753a993d6b3a8dcdb53a835f673a62be643a590c1d39feb07539f1b16f39cae74639bddf0e3936b2b9390dc09538f5c08d38b5939d3894a9c4381aa4aa380013f637e8a41137b0a89237ac83f137746e863765af12375db7883755d3b4373faee7371e3bff36b902c936b456ef368a09ec368813c1366e59d63660cb9f36527ad33637795a36336e8b35d65b3935d0af8f35cb243735b422c035a3a0cb359cc87e359964b33596ef09354f03c73537e77c350d28503503a5e83503844134bd92e33429645d340be4eb3342e2e63311575d33049af532fc7e7c32dfb30932b266d73282c5fc31b49417317bb982
  | 6, 7 => 0x44086a4043c9fa6243ba7741439c6158438e3099437dbc9a43348b3c42f8a99d42bb7d6e4285d318424b102242117de641b4848041ab9c104167c4c8415b738f413d68e041059aaf40a5283e408a446e406b97e6401ebbc640049ded4002c3473fe41e243fbcb2ab3fae12a03fa7e64a3f7fec803f5ad5703f25b8c33f0928943eb428e63ea9c28a3e9713413e2c5f603e1d34483df523613df477883df392da3df0e01a3dbad3cf3d87339d3d6150443d6089e83d48831c3d4269893d279ffe3d168d123d1305723cecb24a3cbb41b73cb896a23c781e193c378e453c07c4dd3be9f2e13be7e90b3bcc4b8e3b97b0ca3b5447243b4352213b0654663b028100
  | 6, 8 => 0x4cc6026d4cc370e84c9d68384c05f6704bf2e7074be63f9a4bd849744bc7bb254bb7729f4b9cd2424b0b17e04aeb36d04abd33b44a82c7324a70722b4a3d6d2a4a3555514a1e47444a04dd0c49e161e449aa11b9498580754969575e494218ce48deb89248bfad1f4864fe774842b8b84818da5248108b6347e7a2b847d0ba52477a5091476798df473ca83a473346eb473265e8470ecfcd4707790446e759f546d08dad46cad90546b69ef546a59432469a161a466769b34657a1c5464ba7094647dc51463d02c845e0947645b3e40645b28e59457b42064564b4d445486230453de11945020a1244f3821044dda1c844c85a6844a151524495ec48445a07b8
  | 6, 9 => 0x55ff9d9555eb63f455de914555b4101f55b3566d55abc09d54bb764b54ab1c0e54821863547ca7b25478e121546cfecd544072e054102ee153967ffc5390af34533b3de25311b59053019fb252baea5c52b9674b52a0169d528a2b7e5267297c524a3fd4523a41205238667a522be0d1521673c952104849520e7cdc52032f6c51fe82d451d2a51451bee76f51917fdd51665a4351551b20511305de50ff8b9450ec8faa50dc9dc650d5409d50c0f174504483b24ffeec8c4fcdfcf24fa04aec4f9d3a074f8270bd4f4026b54ef951b64ef0e4ea4ec95bb04ec6057e4e8471124e7732394ddac1024dc98a5c4d76225e4d3d4c124d3824334cf93e814cdaa60d
  | 6, 10 => 0x5f685c4b5edb2f095e91fd855e36f2f75e2da96a5e251f825de14e8e5daae2ad5da858db5d97b4845d7a9a985d3949235d38dd815d27162f5cbc3c635cba79485ca6155e5c93a7b05c7df72d5c6ccb7e5c1939e35c173fbb5bce98eb5ba47f1b5ba3ac075b8799cc5b6a6a1b5b1ee78c5b00a68f5a785beb5a50a5335a4e7d855a129f6e5a065d85599ef0575998e42959600fe25953184e594b2a545935eadd59100d8258bcfd2358814a3c5872a5fb58149a6657ef4f6157da189257d8c75f57d21baa57ca54115797a3cc578a3068578794ff5763be48575aab965757b0715738c89656dcdc0656b9e814566490fe5659f93d5656ee565621bb68561503e6
  | 6, 11 => 0x67da38f867696dd5676538cc6755619f6733f57c6728436f66d2137966b7bb9666b5ab6f66761613664a7a62663c47cf6639ec7466115aeb65a0b6306583be806582ef1665725c26656fc1ec656c212e652dd4f365212ab16507615e64ce3aaf6434111b6424ceda641ea3c0640e0ab963f2efec63f2d7bc63a7508a63a2605b639bfd76635e23ba6342c03f6341fca563045fa462a8a212625a4253623defe861d97f1561d2dd3a61c55f55617c2f266175c9e861705fd261623570613bb2ce6131913e611b224a60d0d65b60c5ef6860acd56c609aa3ce608d9b96608d5455607776c9606e8575606c15cd602f5336601eecdb6013a0ae5ff600705f9bb689
  | 6, 12 => 0x70d9fced70c7a0b870a2d770709c0282703f381d702be28770111c016ff251476fc8af7f6fb03dcb6f65a7d56f5cb9626f50bb2e6e8fffba6e5459166e3d47376e3cbd376e3a32e66e1ce4a46e043c1e6de0cc246dd94f3a6da337a46d9722a26d6870fb6d2c65886d203ed96ce9013e6cca0fd16cbdf3d36c7e7a976c7bac006c7899cb6c56b28e6c4e6dfd6c472df96c3c8d9e6c0a8db56bd85fe66bcfe4546bcf3dbd6b49ec056b4113d56b3c127a6b2057ff6b13efdd6adaadf56a7530c26a6d3e3c6a66d3f36a596aee6a2c3f126a1cc2606a07e85669a2c58069904ec968fb2d0a68d768d368aa9bc4688c9189687d845a6869fe1368678a396831336f
  | 6, 13 => 0x781a9e9d78164c8377d6596377c7273677c421cf77b7e21377aabb2d77a7ff5977a5651f76ec1285769ac6a37688eb4476834348768160b3765d414a765293bc7625546f75eeff5e75d0382c75c449fb75be51af7583bad2757da90d756e872f755a65f075319faa752d4076752b9d4f7508f17674f493ec74de1f9674d4aadd7490840c7473931b744b74ea7443e45674391d8f74297a2b740f2248740bdf8c73efa2a773ccac7e73be59cb73a0b8e67397d8a3730ae2ca72fef25272fb929b72ef6dca72db4ed672c7289e72b23bf7728a7f657270dc41725b33117259ef8371fae4ea71f6181e71adb00f71a3d432712fcd497113cd4870ee03cc70dec194
  | 6, 14 => 0x7f2957487f1d82957eb41dca7e7cd12c7e7a87777e723e327e66b4297e61ed5c7e4d2c1e7e4340d47e32e5ca7e09c58c7e0587877dded8a87dceb9d57dc6060b7dac988e7da4c6af7d9630af7d910eeb7d7f8f387d5eaf2f7d3f5a427d34d7827d3445c17d26f40b7cde3c217cda8d567cd580467ccfd06b7c8bd1d47c3e7caa7bfee9b27be4edde7bae78b77b9d7c2d7b97806d7b62aada7b3832d67b03096e7ac163eb7ab109807aaf71917a4fc7077a4e556879eddc2f79edb07c79d356b979c0f4a279ab2add799f11087992dd12798aa6e47973f53779345de278eb4ea278da19f8788136ef7871eb027846fe1e7844fa8578419c1a7830b50b782415f1
  | 6, 15 => 0x87524ebb8744dcee87428dff87191cef870ce97986e384cb869a78f58665290c864ef88c863db3348603615985d0d118856471be8562cbd08514512884e7462884a94bbd84a231fd849fc796849badb0847f9fed8447b6dd8446133484437937842bbb518414abb683b429a4839d62118352eaf4833f6f2d832e4de4831e503083088a0882d2c1c082a7426e829b528e8294c0778268dd078268d62f825abf348255b4de8170af0c8148187381320d0a812dbf0e8115682e810c342a80fc692780f9925780c5a2ed809311f0806f7e4180565904805287d780173e587fee1e4c7fd2e1257fa1636c7fa08e237f9f4e8e7f91c11f7f85c0f17f5106c47f3bfced
  | 6, 16 => 0x8f6efb458f6792298efea0c38ef6ef218eace98b8ea02d678e3f12978e34f5548e1858458de9c8438dc5f5928dc54fb28d7638ec8d689f8d8d372efa8d17cfa38d026f5b8cfec3fc8ceaabab8c83f89b8c47310d8c3bf4848c0b41648c08f9ec8bb804688baa665b8ba747dc8b8de4ab8b54cbdf8b4a348a8b1bd3848b1081be8afce0bc8ae68e518ac187728ab6d77c8aa52ab48a5041d08a4befb68a22e64c8a1dd1c48a0f12508a0e7bbe89f038da89e3441c89dd9f5e89acca3c89a379228989ed488938c81c8928988788e8713588d6051288a687868873489c885a70208830581e8805db5f87e8367687e14aba87beeb2187846d8787614082875d8dfa
  | 6, 17 => 0x976ccc4b974c7af097484afc97350610972a7c9e9664a6cc964a4ee996375ea595d3054495a41f4c9570d31495623d7e952f3656952a9a6b95285fe8952710f09502553f94c27144949b6cc2948b5811948022a49466df2a945de7be9445e7a59421f3f4941b8bbd9411280693edd27993a6523f9383698b936af9ea9364b96b934835ce932dc2d592a37a9f9283170a92508a0f92479fd8923c27779235c3d991fd97d891e7d7cf91c134cf91a47ba791a0d476919aa82a9180cfe5915efa7b915325c890f11e2790c914da90a7e165908de99590600b519043d7499041efab903f68bf902d5b0c902992e190272a959023571290147bdb8ffaed028fa1a606
  | 6, 18 => 0xa06ff038a04b72bb9ffb00af9fee243f9fc24bc89fbb0b2a9f7a86e39f6cd22d9f64b6dd9f62151a9f4d72d69e96e3be9e95ad979e8fa2d89e7521a79e1e51e29e05792c9ded1abc9dc1a8b89d7fd7bd9d735f779d32ad139cf72aa59ce633969cdf4d6c9cb40b2a9c97622a9c6e1dd79c5374f79c44b5839c2ee3b39c18e74f9c18c9fb9c0552589bfd33f29be26d6f9ba4cf5f9b71c2c09b5bbbac9afdfc7d9ab0bb929a8c171b9a67952b9a16eded99faac5299cf3ebd9956588399428cac9912b23898f9b99d98f6fbc698d0b39298c59c36989e750f988dc05d98770929985fa74198535c6f984ca7959839048c97f2fa6197d7cd8597a60a29979a14f1
  | 6, 19 => 0xa86b0790a85631f8a8460b51a831e22ca82e277ea7e524b6a7c5efe0a7955f75a77ccb28a764d989a7519f19a74b21aaa7301331a716e363a70aed3fa6e242a7a67ea5d8a67b8ad8a67833e0a6695dc4a6512ef0a62929a3a62375aca61d02e8a5c1ad00a59a5c9ea58fb637a583da52a543b6a9a52d0a8da51431d7a4e8ec10a4cfed18a48c1c24a47d430ba454ee3da4518f6ea44f4bc0a409ce84a3e92396a3e8e3f4a3e0ea8fa3bb6a52a3898700a3476adaa3325144a31e9967a305c557a29185a5a28fd218a1fefb51a1e14082a1dc900da1cadac2a18ecca8a172beeea13443f6a126b72aa1232981a11bc242a11636cca0bc6e85a09c9ad0a074b5ca
  | 6, 20 => 0xb0fb82e6b0c36703b08ab1ccb089e4e5b067f91bb0622853b03b1c5fb01f075ab0118e1eafa5c19aaf984ac7af8fc29aaf86c06eaf51ec9eaf14f09faf0deac8aef8575eae64ca25ae488cf8ae46da96ade3a625adda80f8add0caa6adbf9c7eacfcb413acdf3292acd99b96ac845264ac2e8c16ac2b657babf48d92abea406eabe5831eabdea5c3ab9ad4cfab99d814ab94a992ab8bfbb6ab8765cdab79491cab7078e7ab6e1cf8ab21f2baaaf6e492aaee736eaadfb3faaadedeb1aa959cc1aa824ac8aa65c5fcaa5a0e26a9ecca3ba9deaf10a9dbad5ca9d0c5fca980098fa961890ea955dcfea9536fa8a92a7bbca9035c7ba8a8b5fda87daad0a86f2c46
  | 6, 21 => 0xb958a6acb93a53c8b91a75eeb904bd19b903f315b87aec77b87557a8b82eb703b7c5596ab78c3a0cb784ca83b73223abb724a211b6fd1794b6f7c182b6b2aa9eb6a60560b683dde2b680a794b6800a7cb65d2095b64a8591b63a373db61ca373b5f2478bb5bb6ba9b5a42555b5a33c50b58f8b01b57d0e0db52709b3b4e1c9b0b4c87f1ab49266e8b4906b40b4458a1bb3fc6170b3a26b2eb3870a9eb374666bb3662d8db353b523b34cf093b34b8316b31502b3b2d35d30b2c7d9f5b29955e6b25e83b3b2472cc6b22b9b1db223c772b21f9a8bb217c285b2059d3db1f7eefbb1aa27e6b185cb8db178830fb17861d4b14a5a40b13b80a4b11ffe58b116ee2f
  | 6, 22 => 0xc29fd9fbc273569ec21f5fcbc21dbc22c1f2a3d0c1a159ecc18bd292c1539f44c10820e4c0d0da38c08d0944c080aedfc07e302bc06c6965c05fca4bc01375c4c011d439c005326ebfe0dd2dbf3800bdbf325746bf0015ccbea00ed4be69df7cbe2a30c5be021099bd903719bd7ab4cabd68f4d0bd652232bd48efe8bd2c2e49bd2416a1bd15572dbd01b8dcbcff855dbce03bc8bcda9f34bca2c1ccbc9b692fbc867af8bc6235f2bbdc6d40bba463c7bb9c4542bb5ee854bb170330bae78f97bae3eb25baad4bd3ba96e76bba4223c9ba369944ba224492ba132687ba06664cba01c5aeb9d47be6b9a2e2b0b980c4ddb9720104b97032b1b96789eab9653685
  | 6, 23 => 0xcb02f793caee5dc3cada1849cad2adadcaaafadbcaa63431caa48a89ca594388ca168839c9c864a1c99e741fc97fa48dc9521004c921dd78c8f9b298c8b5adafc8aa93d3c8a48a65c876c7fdc8582f89c827eabec7f11640c7e568fcc7cd7579c7707083c75cace6c706ee91c6901adec650e25ec64c256fc647368dc63abd30c62e1294c60a7666c5def7e7c5db699bc5d4054ac5bfdf64c5bcadd1c5a5e5b9c59d7a22c59bd0c0c5951022c57b924dc55eeb60c55a2d90c550a569c52293c1c504964fc43dfb3cc43ae6f4c42a5ccec3e0c748c3c9f949c3c7171bc3b13051c37123d7c36a0c21c33de8bbc33543f9c316f74ec2ec0a6ac2eb25ebc2c9fdb6
  | 6, 24 => 0xd505aa39d4cd20d7d4b5b823d4aaefdbd43d47ebd37e4266d364a8a9d3487c02d32ec631d32242abd2d1a221d264661ad257e6b1d25533f1d23b245dd239df1ed21811f3d2013d1ed1c5a1a2d1a09cc7d15b5376d0ff1bedd0ab69e4d089026ed0886cf4d0225c70d01f48c6cfffa1dfcf994254cf69f642cf61d17ccf54d149cf1c8ddecf104267cf0e38b0cf0b0cedcea0ee75ce7f292ece69b8b7ce1dc8c9ce1da019cdd504b5cd98371fcd9727dccd86e243ccf33234cced1a64cc836b37cc4fbfc1cc3c097fcc3768e1cc2001becc0050b3cbfedd89cbf00133cbec28eccbdadb09cbb3cbe8cb9213becb870a6fcb670223cb391579cb339c39cb0e761a
  | 6, 25 => 0xddf31892ddee1d7cdddfd3a6dd522fd1dd2400f6dcd2140cdcaf1abadc819bffdc79fe0ddc71c5e5dc53f80adc4cca95dc4378e4dc27e980dc23351fdc0b2512dc02a87fdc0073a8dbfe07d4dbdd221adbc78eb0dbc621cddb97a595db5780abdb55a28fdb29a04ddae03706dad964dadab61918da3d7edcda1b9687da0f8701d9d65c84d92d1b69d8b666fdd8acc497d8abb8f1d8886d67d881c8a2d8782bacd84b9fbfd8483f97d836a15cd80dd4fcd7df51f6d7dd5a60d7942c14d789605dd70ad8e7d6e9a000d6cd9389d6ae0638d698ea4dd68258fed6708a27d62b055dd609d8e7d5a453e7d5957c62d581c8ddd5738beed572e354d54c9a81d521ad9d
  | 6, 26 => 0xe7da4d8de7c47329e7a88687e79aad41e7476866e730e95ee7268bf5e6f856c2e6f64051e6ef4ae3e6e9c1cfe6c77581e65553bee5e90c56e59d98cee59a4bdce526528ce501d13de4964ba9e44106b2e438e84ce40d9017e3e513b5e3b93d05e39955eee3324082e2bbdb80e2aa7e90e2a79606e29af6ece263c512e254ebf9e24f9cf5e24b0944e2354512e227d30de21d1a67e18669aae153b965e0e275e3e0bb4ecbe08ba656e0885befe03bdd93e01202cbdfe09238dfdeb0e6dfd5503bdfd0b776dfc26d5edfa42171df8dfc11df882f4adf8010fadf4942a5df40e574df3a5626defad26fde9515f2de86f99fde3480bcde262b8ede199192de1799e1
  | 6, 27 => 0xeef7a746eebe97d8eeb73f32ee9b0ff1ee791c17ee5c3771ee12c54dedfc6cafedfbc500ede0eb80edde2a89eddb106dedb5bad5edaafd43ed86f8eaed7da38eed786e66ed5b3aafed49a2bbed24fa29ed24a06aed134f6ded0f080decdfb72aecc7d07eec884faeec7fc234ec6b8d48ec5caf7cec564367ec4582deebedb003ebe7af50eb9e1ad9eb6fdac3eb62be9ceaf60ad3eae267caeade08a1eacd5360eac783faea8142f2ea541a73ea50e86bea43782fea371ad0ea1dfbe0ea08a21ae9f5de2ee9f23870e9dd1edae9bc24cae9b092ede96a9f59e9626b84e95e55a0e8e3a96be8a1bc51e858247ee83f7c1ae829c70ee820eedee8193798e8134a83
  | 6, 28 => 0xf7f4cfd4f7f37b49f7df8088f7c70eedf7c1bbc5f7ae0ff5f795339df7924f4ef790e489f7499f22f7357f62f7340bb8f72e3071f6dc6607f68092eaf6302693f6163552f5ed7766f5a67af9f57f1f75f55d6f4cf524d58ef4e021c3f4c47380f46e80d4f45d9fbbf42c8a9bf425f4c8f411e02bf400ce43f3d68929f3bf9a0af3ae3e87f312763ef30bc607f2d9dba1f2d3c54af2bdff22f29600d1f2781669f216356bf209e5d5f1f48c5ff1f32301f1ecc14cf1d46ef5f1ccc050f1caadf9f18ffdeaf138973df100f11bf0f8113df0ebd785f0bf4b98f0867af2f0820893f025fc4feffd7ab0eff58dc4efc180cfefb9f81fefb88192ef2b8da3ef22032e
  | 6, 29 => 0xffa5838dff6753f3ff65199eff320950ff2be485fed07470febcc8a0feafda26fe83f452fe702700fe5857cdfe44380dfe30dc64fe13fc85fdf4a2a0fda7e52afd67e5f8fd2bae06fd03f230fd03ad73fcf6e7aefcd77fcbfccdb276fccb4fd4fca4f3f1fc813e75fc539f13fc27dba3fc118925fbfe2486fbe63620fba561f0fb6a5257fb0d44f9fb03d737fad875d8fad50a40fa71cdfdfa5b4ee5fa1d1dbafa188701f9f6a795f9eba6c6f9d9766ff9b4162ef9a70035f992ae97f98e1a0bf9860e9af97e2ac6f97d6641f94f0daef924ee16f91f6502f9099332f901dbacf8fd18b4f8e159dbf8de76a6f852928cf806c9e8
  | 7, 0 => 0x499b2c10482adbf047d60710431f9f90414a877040ee78f03f28e3f03e0152903d7f99c03d42f3f03d0d83403bf5ba303b98a9503a9625c039a82b70336944e0313d5cb0311c44902d61de202afeddd02a36d9d028e4848028cb8b4028ca67a02889b7e02824c7b026c09de02463e47023de4950233d51402253f14021ee82b021a30de020eb2de02038aea01e9ecaa01d838ff01cec49201b6670001b3c5c501b19fba01adaa4d019a04f3018e690b018c6943018c5de9017ed56f0174a011015f4010012a4ec10129179e010c7f3d00fe21ef00fb7f9100d3768400bcc88900a8eff10095b9cd0091daa40068a6770062180d003a9293002526510010041b
  | 7, 1 => 0x961452e095537f9094b711c093db6800932536b0931d2630912ab7508f2644d08c98cc608c0586508bd92c00895d5190895591f089175b8088ec9d5086f7c07086df8bb086835270846175408359101082993330809d37407f8a01807cb813407c6446507b1cbb107af1144078e9574078c515207850d320766c93f074e33b2073f35800735b008073325e00722d4e1071ebcc60714f623070b6e2706d1977a06d133fa06cf00e60694c235068d4b130683e8ed0681f29c065d11f0064fd3fa05dba0bf05bf9f1b05b2eac505aa6909059ffcd00563ee9c0560aa72055e89bc055b94ea054819710533fba6052c63330519782504ded43204ddb57304d064d1
  | 7, 2 => 0xdfad3030de5c5b50de050250dde4b6f0dce138b0db766cd0daeef0b0da37dfd0d7ff5b70d65614b0d31a8270d16ec7b0cfdf2310ceaf2070c86f98b0c7ef5830c7d955a0c79ed370c340a840c3025590c20d2270c1531220c00178c0bf1fbec0bee4add0bec84530be15d200bdf5de80bd38b9f0ba9e6860b9d7a580b7a8be00b70e1e80b56d81a0b2d9dd90b0822910afaed940af1588d0accc1990acc9fe20abdb8bb0abd54ce0a75aa570a6e571a0a5db90d0a5c4d820a5222730a4246940a3f15330a3a77c00a3643350a2a73070a1bf75d0a1a17670a1153a30a0eeb5709d41c9d09c9d483099cb74d099a7b44098a34cd097f4255096b8045096563b0
  | 7, 3 => 0x131b09ef131aa0e8130de11f12ed65f812e220cf12ccf87012c24942127d32e8124fe454122391de12238fbb1213e254121028171200824011e2304811c7d86511b7848311abb530119dd04e11932b79115a8b5e114c6d48113fcc381121a8c8111f58f5110d111b10dcc76910987933108dfb00108cbea2108beb8e10873aff105736f1103d2520101cf310101c849a0fe714110fd8b3870fc72daa0fc3a9b80fb89c5c0fa498ed0fa349150f998de60f686b6f0f52f7e70f4801f60f4449ac0f27162b0f00f3070efcde790ef631ff0ef109ec0eeac9300ed4fd100e7304160e5c11b30e5a0b6a0e4dee2b0e499dbe0e4468b30e43a0310e41de8b0e3c2cda
  | 7, 4 => 0x18f4e10a18f0e8f318ec5cbf18ac88f9189eabce186b8f5c186016741859920d184e84e31842d97d17e72fef17e2109e17c0c8c917bee38a178cea6b1782dbd4177eed29176707ad172babbb1720397e17011b651700e75316d0dbd816c7550716c4ecbb16bca63a16b303a4169fe347168319a4167ebc1d16701981165a0db7164ee45c1635ced6161b60761607502e16031c4915e8da1a1585bdc91585b9881577645a15613a26155737d01548cb76153c7a4614e8740b14e20fca14cace5b14c1c47914bc0a8c14b7c4bd14b1d7e8149a4ea1143930801425a5261419704e140467c513e34d8013d3129413b6ff7f1370e8061357233a1345c7c5133c5d62
  | 7, 5 => 0x1e2b5d351e2227861dfba7131df5c4f81ddc6ac51dc428191da47ef71d844cf21d1ff9bc1d134ea11d11d4f41cf35bee1cb356241c9476741c6d03511c60da2c1c5491641c54452b1c3dc4361c3b866a1bff77b61bec3f701bd24d9b1bbc3d0b1bbab6d61ba9074c1ba123781b8240731b31df7a1b0cee2b1b01564c1adb9ef91acafc521ac1d9641aa51f3a1aa455cb1a9a638c1a8dde0a1a812e9f1a7ee44a1a758b3e1a55d2fe1a3de9d31a23412a1a1673fb1a0fd8341a0a201f1a09085a19f1274919d6e25419d108a7199bdb5e198dc9d619729319196c97d4195e4838195878141957081119324a891929eff61923b1bc191c88071907eea118f5ed8f
  | 7, 6 => 0x23023c3b22d42c9422b12ef0229c1ee7229ba06f229b1a9e228611c7227db6c12272c853226708832254b62c225227cd22471aec223fc74c222a6a2d222383cc2220a8cb222016632212a5e52207be2c21da3c2021c27e8f21c269862193e1a32185dc372181d30c213cb7fb211b972d2118d8ca210a49bc210940e420b6d82820aa940920814bc42070a08e206d00e32051b98a202b40b2202745e3202503f92016bee32003aca51ff8840e1fce16b31fcadddc1fc469311fb68f781fb5a0c21f8d8b901f7c6fb91f7674491f485cd71f296a971f25c4b81ef0529e1ed3372d1ec4f4561ebc9cbe1eb906901e9a33da1e90f7041e85d81f1e6e6ef41e4f8fcf
  | 7, 7 => 0x289b69732898a3ce28908bb7287632fc2874461f286739e7282e9b58280ef3e627f3768b27c22b5627a98b8027872db927759b6a2772170e2737a5c42707962226ff04af26e77b1b26c65b7f26c330b526b3fac62693144426541c3f263823422613263d2608b5c725f87f7325e1efd825d1e1fb25cd4ba525c7bf3b2597e269257dd32f257d279f2566d73a2563fe1925492096254384522534ac36253426f525029ba324f858f224d0f92424d0b13d24bc32c924a4de9024747bd6246bc811246a0b8a245dbecd2439478223efb98523da46b823cb3c4423ba021023a5806023a4806d23a218e5239a6cb123949ba32372b9f22354fc282329b213231e048e
  | 7, 8 => 0x2cedeee82ce31b062cab5d472ca409f32c9ae42c2c9474892c7d24fb2c75a4612c74331b2c498b2b2c076e612c06c5122bef46752bdfb1cf2bd7f9582bbf056f2bba6ef62bb346102ba090512b93415e2b85f8632b84ea3c2b696f492b411ce62b3e9fc02b351a482b32a9b92b3290202b2f03cf2b18b8892b08aee72ae3339f2ad1ccd52ad101ba2acb0ae02abf74ef2aa9255c2aa3544e2a8f35402a8b74442a5f79ad2a4637d52a1cd3222a12e8b729fb3a7429fa197129f134ec29e3d32f29d03e9329c7eca729bfe79b29b4905c298930dd297a3f8f297400f82971cc94295f74a6295682c62955d3972945c52b29368a8629067f0b28e07b2128c3a7c3
  | 7, 9 => 0x32f5b1f632e17c9532c927a132ba0bc332afe487329c747a3276ea7c32534cc33217679231ec32ab31df824c31d72c9a31c3c3e131b64a83319a2cef31889bd6316fd107316e3c873125f5d13119d491311656bb310d147d310a344830fa978930c2219f30b5147d30b2f0f530988f173092718e308a8d7e303247ff302c87ea302a0ae32ff39f242fdf8edc2fb4080e2fa75c792fa25b1a2f5c4f4a2f33f4072f23f8c02efe754c2ee6a1a12ed3da532ec3c8822eb1b5e12e9070042e80ed852e55d47d2e54e6e22e4563712e23cb902e1d68462e11824d2dfd8d012df05a092dd212e02da924992d7eac952d79626e2d4ca52a2d0b08af2cf5eb502cf45da3
  | 7, 10 => 0x36fcf11a36fb12e036f8386a36e6415536d57b4236b9fac336948cac368893b6366d6c153629f56a3622fc1e3620a0303613c51835d968a535bab5a635a3a0cb35937adb3578c84e3576bc213574f6883572de9c3570fd183564cd08355f5546355debd3354adb583545db6c353f367835135cb935017f84350161a034d92a7f34d143a234c3851934b7dd4434b3dda734a3b43e34986d8f34835fc4347485a6346473883457b942344b54b8343d615f3434cfff340559ee340164af33e9f53133e6e1d133b8069c33b2c29e33901720338799e9337098c03358e4c733473dcf3342e2e6333fecef333c1ff2332779153326806b33102a5c330c451532f614c3
  | 7, 11 => 0x3bd23dc43bb9a0ba3bb498143bafe2c23ba7c4753b9f76a43b9777a23b92186f3b87ac363b6f5c593b6671ed3b5e08753b4b9e023b4344503b300dab3b2a57b73b22fa393b1412993add98ba3ad5b8b23ac91be63ac044d03abbc6bb3aa944ff3aa0418d3a8916763a84352a3a6372fa3a48df3c3a1afdc03a046aa139f7320a39a7ba41398b1c6a39636bd7395f96ae3955a8f73946c717393c48063911179338f9f1d038e99df938d7a32138c5032e38c12eb938b3a1473893beba38879a07387cf53238773ab03872f208385db8093805db1037f6dad437c1649337a2947b379c66c7375c7b2a3754d5b537410a95374100aa373557a13723a0ac37223166
  | 7, 12 => 0x419ab8da41951fa44185080041842d45413d68e04134187f412aaad740ff75b740fd5c8940c6133740b04b794087a18d407d3646407a1f24405326bf400b153240063302400015073ff9ac7e3fe691eb3fe0c39e3fd2a7f93fcfecc43fc6f07c3f8948a83f85f35b3f633f803f36e8fe3f35d3c73ef2c9303ed7510f3e9bf4f73e8f71cc3e4191e33e294fff3e24e9a83e098a5f3e066e433dfe7e273df0e01a3de72ade3de433ed3d9b459e3d967a183d90978b3d71fd593d5db2783d52d62c3d51cce33d4e78a53d38ae153d323d673d1bf2473ced64dd3ca233863c83af333c7bdb083c73594c3c378e453c30dda73c0b81023c08061b3bf553763be9f2e1
  | 7, 13 => 0x4698d2b6468c6164467f4ef84673928f4657a1c54646852c4624ced9462101e545de9edc45bd00e6459ded53459706d3458c5946457df045457ce1024571c325454206b5451a90dd4516de6e451526ee450d58f644e3171544d8eb5a44c588de44c58180449f66f44488eff6445bc3804452afa343ff470e43f9671443dc1dad43a5743a437f917b4366279843619ea3434d3af74340b35a4334999f43327a6c432efcf8432b72b34328508642f9159c42f2ba7842dd4d4942b870d0429786a64287a39c42869af84270e000426ac36b4266a4e94258c7cf4251eb84424b72b2423d3c4e42234ce841fb84ed41f4fcb941e7118141e0677f41d7fe4d41c8b831
  | 7, 14 => 0x4cfaa1904cc8d41e4cb2d9fd4ca19e834c36b62c4c33baa14c2052274c19b0034c1021324bddeb9a4bc8f8c44b9cd2424b9c124d4b8379624b81ff2c4b6fa6144b550f714b39c8124aee95694ac781234aacdde34a9f577c4a8e4a264a7a776a4a46619c4a28b3734a1e47444a07ce4749f1948249ec05f449c137dd49b03c2b499b52454994dbb9496e59f3496d8ee3496451b749493c1349476e95492a2f2d48df894f48d4dd83489e7dbe4888af37486b9cc54860daab485e935b485598bf48026f4a47d30f0a47bc69ea47b5e78d479405e34783ddaa476fd8d7476d8aaf474faf68473385934722435946f5e80846f3f1d646da15bd46d9577146b09930
  | 7, 15 => 0x521c231652084b2c5205fd8a51f0381351c3d1ac51c2949251bb968e51b23da851a88ed951818b8851726d4d5121ce4250f4e59f50e8a9c950d50cd450d022c950bc1a26509ae3565092b15450927dbd5073a0255072fcc4505db765505894e75048c82e5047ce895036a9804ffb3acc4fee5b804fe586c24fdd21014fb9d9364fa2f82b4f961a4d4f75b00f4f75793c4f6b3fb94f5382074f47ef4c4f3760584f25ad804f1775264f0d32354ee851ed4ee29ddf4ed706454ed160d14ecc87034ec6057e4eabf50f4e9faf814e84270f4e5c99474e54bcf84e2ff7f04df6470a4dde51224dbfc3b94d62d0cc4d5ffaea4d2efb144d2885244d20604a4d121f5c
  | 7, 16 => 0x573cac255729058f56feb1ba56fe6eda56fc166256f51c3656f3747f56d50a2756b3fe7056afb247567e3b71565e118d56461903563e7ee7563a363755fdc57d55eaa36555e35862557f665755784b9c5568978555649359556115e6555df3b9554b56fd55440dc2553eb09b5539a68b5529dc495511610f550d954954ee6dc754ed09cd54d939e754cd266354c0169154abc921547ca7b2547827d05466d4b05431b23f542a9fec540b553a53dac53753c41a2b5390ad195373c67b535d66b7534560e9532868ae532862f0530f7a3a530c534452bc8da352b8d9aa529b812c52996d675288c9f2527f44e1527ce920527689d05271f78f524b30b6521c351e
  | 7, 17 => 0x5b6d297d5b62bd445b3f064e5b351e715b26af105b1b4a615b0a164f5afc5b5a5aef23a75aedd26d5aeb2e685aca5d735ab8a9c85a9fbe915a96d7c95a827f265a785beb5a5f46385a24f22f5a20f6e859d8d2e559cb464e59bd10fd59adaf2659a5a58359a266a45992e51b597be60c595d5d22595c2f3c595bb8d4595af484594cab8e594545ac58d6963f58cfb94d58c59bcf58c2ef5958c2049758c0f65358b5a95e58a0143c589f9f435896b7bc5892eb4b58904433588647da58832e4158814a3c58543af758304ff0582eca52582571e6580558f458039e4a57ca541157c41e7d5789f01b578258d05773844c576b3227575aab965750f65a574a3c07
  | 7, 18 => 0x60fd5a8260e5b79460d72198609ba710608f820d6088d7de605f5b2360431aed6040949d601ec3da5fe54eea5fcd68955fbe902e5fae57ee5fae4bc85f96b7295f8cb9e65f6459b65f597bfa5f1a8cf05f16df6a5f0fe0325ee0e9d25ee0352e5ede3a695ed1d7c75ec7e9dd5ebaaa545e85061a5e74deda5e4828855e251f825e0eab955e0d6a655e0700445de14e8e5dd275755d4631575d10e5535d068fe35d017f515d0113855cbf61cb5cb2738c5cafb8405caae01b5ca778a05c90af7e5c8c99095c8704475c7c04cf5c5eb0e05c48fb4d5c4884d65c4617e25c44b3105c2c90b25bfd26725be34c245bd98c4f5bc170ea5bb9c0fe5bb7f0d95ba17ea2
  | 7, 19 => 0x6599d444658fda26658fd57365795d8e655c4e5a6543c7556541f6776539ae4664ef0a7e64a5f00c647868ef64762c7b64584ea0644c16fc643c9fe56438425e6430b85d640d61ef63fd846063b72ebb63a5592a639a5bfb6390d3ff637f1ca7636d93d46360cb4263536bbb6341fca56340cabb633cbe4b62eb781a62d59e4e62b6067062ae72da62adb27b62a8a21262a89ff7629b960b62935a98628e9098628c736e626b7b616264d46162616783625be2816245d4796241b5f762415fa3623567bb622d0e09621cd3f661d9161e61d2dd3a61c7627361a590746172159f616dfee3616ca6fa616c99a2616c44916158d64e6142d568611b224a610ca978
  | 7, 20 => 0x6a04aed269df3e4269de091c69da458569c1909169bc6b2669a9419169904ec969548d2469506ea26946ec7d693c63056934120d6930df5d692befcd68ff83c268fbc66e68e9a1a368e6746468e057d568ddca6368c733d268badc8d68a3fc9b688509b668832f4968631d32686279fb685ffb7a684bd055681a9d2367f8c41b67d6a2c867c664c3679e3ab8679c45596793ee46677d10146773c1ad675290e66742a7d366cfd18f66c18c7966af1a9a66adcb0366aa643a6678e4496673c3b06673126166704cbc666782f666621f5f66606e58665c40e96658320f6653a3d96640f86d662141df660ddffc660c16c065f7ea3565dc5d0165d89d5165cb200b
  | 7, 21 => 0x6f72cbd06f508a4a6eabd4e56e9fdaee6e8e3d2d6e3433cd6e22d0096e15c05e6e0e8d8c6e09f0ed6e07b1dc6df0fec26deb24366de2735a6de044176ddb42b86dc3ae5e6dc1dc046da913f96da3d86c6d8278a86d4f0de56d2430ba6cee2f236cee292f6cdf4af96cca26066caac5636ca5bfe46c6f25de6c6b07056c1cce2b6c11a4d06bfb747e6bee9c076be971366bcd14fa6bcc8d236ba70ca76b9ca6a46b80cd876b7240b16b58ac7e6b3dc66a6b298e046b21f2666ae415186ad97ffd6acf03966accd4e26ac5e7666ac103f16ac0491a6abb4c916aae48df6aab1d2a6a9f8caa6a9c074c6a7bb2e16a7530c26a2102706a18996d6a0ced6c6a082208
  | 7, 22 => 0x74730a6574391d8f7419a07b7412504374019e5873f841ac73e7ee5673dbe72873ce7ba173c4e75773b59d9373b1119373aad70873a59f56739f2b39738b1b16737e297e73722950736b23c9734c9f767336ca9873205d7b731d845a730ae2ca72c7289e72ab5f4f729b2e077283f4cf7274b948725b08b27259ef83722f623071fe46de71ebea7c71dd02dc71afb552717d774a71631f67713cd90c7135fb6f7114f9d67113677d70e551cc70e3ee0370cd5ae470adc2137090f465707dcbb8707543f1705526b070504f30702759d970197dc3700e5ff37000aa476fec830e6fd9346f6fc2e55f6fc2e2136f9d96116f9d17036f93c2616f8f69a76f8df371
  | 7, 23 => 0x7a810ceb7a6069a17a5a08607a5040567a2be2bb79d5e14979abc871799b0f3d798d444f7964d959790cff89790a25d5790082a578f708f978edd80778d8d13c788c2ff5786dfc59785ddb127843832f783f9206782718a17825d00677c57d5977af7d4477a5651f77932af97774d32c776bf4837765488677478b117728366e771e700576dea87076c34fab76bbf7e3769bd9d376883f0f768160b3767a68d8767020b6765f42f5764ee39e7633279375c0145375b99bd575b1a7e875ab1d787590c5d1758859847581b5ae7579e84875766dee7563c628755f448475319faa7519eab674d9cfda74d49a0874ce106174bf007574ad243074a08c63749b279f
  | 7, 24 => 0x806c43f7805199b48050a21c803070bd80231ba08010e5eb800f3b50800cd3047fdf7b1c7fcd9c997fb81bdb7f8565e67f7cb5047f6f8a4d7f6c93bd7f6227847f4b0fa57f348d087f1dbf9e7f18940b7f08859f7eeda02d7ede64a67eb41dca7ea9206f7e9642097e6e11447e5eb0787e5e935e7e4979c87e151cff7debd82b7de629e77de5e2f37dded1907dc1594a7d7f8f387d34d7827d09f2bf7cf70da37ca027e27c9f7e7c7c9a72d97c85f1297c8289ae7c66fe5e7c14e1757c02c2c77bde17317bd8a2127bcf50657bac4d1a7ba9e04a7b9889c37b6af9b17b4542477b32e8af7b054cc37afe1bfa7afcd7057afa5c747adbcb397ace17ec7aade3e4
  | 7, 25 => 0x85a8c075857534288574e552851f0fbe8510a58d84f2d5e084f0812d84dc3cd984d765d284b1beab849badb08491f8748481011a8453f5e784493c958443902d843e65c4841531ea83f6625883c914e883c05fee83b647ca83b31a7d83a92b8483a64b198394a9d48391425983875cf0837d4c1f834bc157832a8359831ec89d8319913682e3654682d5b01f82b7c71082b0af5c82a62e8182a2a964828b485b828ac9e382476245824705c4823fe56f8236f38f8232e664823070a881f9bccf819b4b08819a19fb817c43b381573a698147aab081342b6c8128f3f3810ac0a180f4aeb780de33ee80d3e75480c5a2ed80b4f637809aa87c8073920480701da4
  | 7, 26 => 0x8b40d7fb8b33bd8c8b1498e28afce0bc8adf88748ac1d3288a9de2f18a7a9db88a7a67f58a25876f89f158f189dd480289dcda8889c21aea89c1bbc689bf680789b94a8a89b4e72c89785c7f89634f318952d794894e9e1a8916cf5389148cd388fcb91a88c355e788b703e688b5d37e88a8d2a688a299c2888486d18856635b883bf9678838fbc38835d797880e5c5387ef3f0887d4a50f87cdf41f87c93d7087bb51d987b820438792ba9e875a1cb3874f8de9873c288b872a371f87276c6e871b03d4871af48786e6c53d86e3b0dd86d62f9686d5e9f3869ca76286453eb9864345b386412037863c78f2862f3cd386059bf285fefde185b2a22d85ae8a63
  | 7, 27 => 0x8f839b2c8f6f7fe28f6a7ab58f69047f8f5934768f533e868f4ddcde8f43dea28f295bc48ee0ec858ecc9f218ecc8e8d8ec815be8ec7b0ec8ec351418e6df7408e5f8db58e4b49138e29d7d78df269888dece4d68decc4d98dd5ed078db99b488d96fa418d927a558d915f9c8d8425078d7e646a8d3aeff68d235a548d166cbc8d10b4f58d0f09468cec58a78ce6acb38cd7e33c8cbaa03b8c8ed1078c8473f68c83f89b8c839dfd8c7d0a998c7cbb378c79a40d8c76e3458c491a168c3afb688c39f18b8c2dc8698c1a6ae38c10cb318bfcbd328bf5798d8bd6858c8bd60d088bb5fa108baeeecc8ba432de8ba2ee7b8ba1dbf28b8fb9c58b74d89a8b566f88
  | 7, 28 => 0x9492ddb29489032f94726a8693ecc45793eae1f393dc1d7d93cfe37993a98caf93a75ff6939c8143938d5b47938b73e293757c6c93593a8c934ff48a93238262930608ea92fb6e8992f74da592e53e3792ddd80692dc81ee92b9b2dd928215f69281b4d3927c0b37923619c0922628d2921a903591ffdd0791fe0eb491d7069f91d39d7891cf0a4291cafb8a91c994b791b813ea91a4fefe919d043e9180cfe5917a50eb915985fb914b6f699121918a911fadd9910a752e90d177e590cf140290aa020d90914d19908d554b90830544907751c8906f606e9061903f90600b5190565615903fdd56903e54b5901c386b900b16fe8ff96af68ff3586c8facd379
  | 7, 29 => 0x99487aa89944d26b993b856d993a6632993863759935c4a29927752599241606990ffb6b990b8d2698f5fe4c98c6cc9598b3b7a998a20661989b05a9986e80b7985a51c7983b3f259836ef269811ba83980954bf97d58bf597d1cea797c3862597a6b384977abe1e976ccc4b974d884097484afc9747c874972d7091971329b996fce5c696c5104b96ae3f2d96abce73967933609677bd2a96774831965c95899652eef89646efc4963a42c696134b26960673409604576795ff77d895cdd5a695c3b19895c31af895b517fb959bf2999575de8b956ad3289565c6799555a612951eb3b8951b54379502553f95016fc594ffe11f94f28c9194d65aa8949a1183
  | 7, 30 => 0x9edc811a9edb54839eb2adcc9ea71ba19e99c5e79e797c3b9e7167139e68ddc59e672afb9e56811f9e500e169e0e12bd9e08ec0a9dfbc3f09dfb72369de779bb9dba5cb29daa7bcd9da9a9399d9c25089d7b8c369d5a891c9cefc4da9cee05e09c8fa1819c8009d79c6d66999c69df519c65d4a19c5935c29c420f6c9c3461a49c13384c9c110dea9c0945a09c029e899bd8f2ff9bd4a9df9bbed0c59ba98c629ba8ca2e9ba4cf5f9b9703f59b4c72869b174c7f9b0132a19adb9c149ad9e68b9ad44bbd9ab8455a9aa928fa9aa8ebcf9a74fbb99a6ee7c19a67f3379a43ff869a3d974f9a1c5bfe99dadac599ba47d099b5398f9972845b99709f4d995097ba
  | 7, 31 => 0xa4d4300ea4d35194a4b7b929a4b1ae6aa4add89ba4a77a7da4a067c7a46f45c9a46e1305a4626ff5a4333b0ba3f3bc78a3d677a9a390c585a36f580da35dcf08a350c817a3476adaa33be304a333f748a3325144a317fe4ba30a0e8da30914bca3071aa3a305c557a2e4d968a28636cea26fa34ca24c4c38a2294b83a226f57ba21667e8a214873fa1bb3ad6a1b7e1a5a1b60c82a19ac5dda18ed7a9a1687ceda14a8c27a1146739a0fdb8f1a0e44d10a0e18795a0cbc47ea0bc6e85a0a63845a099dd19a0855b69a05049a0a0401eb3a03eb38fa0230024a01eb416a0195ee59fb4079d9fa6e6819fa3366c9f7bf9f09f5bab619f52f3889f444fe89eddfd0c
  | 7, 32 => 0xaaa1e396aa8ff4faaa82d705aa4d43a7aa4988f4aa452991aa2f3f5daa229dbaaa18c738aa0b2f28a9f47719a9e94dbea9dbad5ca9ab284fa99fc019a99b3b80a9744f92a96554f9a9536d8da9375109a930a090a9208db7a91edd7ea8ee3e95a8e171a6a8866956a8806b5aa87ecf47a862bd1da853882fa82ed5cca7e9d052a7de7870a7dc57c0a7b134a0a79b69aca78ed38da78141aaa76b4f4da750f76aa74520ada73712f8a7352dc1a7147ac5a70aed3fa6ee82a4a6c90998a6bea662a6b0199ca697cd48a6964205a65cb2a4a6365dcfa62086d1a61d02e8a5bb3f95a5ae4bb6a57950e7a5592595a54714f0a53d39bfa530e5c9a505548da4f18a74
  | 7, 33 => 0xb03b1c5fb03a3b95b03a1670b02d9629affa437cafdef203afd5efccafd1c83baf7e5c2daf5eac3aaf5a27acaf552038af25680daf20b614aef0a1b5aeacd1bbaeab72f1aea94c66ae9ed6f3ae955f3bae7c8ff5ae7a07f8ae762809ae5ec4b7ae553f3fae52b517ae49084eae448bcfae43e66cae40f7faae3592bcadf473f8adf126b1addd0893add85335adcd7a96adb0dd5dada685f3ad916a6aad74bff1ad6d2d3cad5d0bc8ad3417f5ad09eef0acebc603ace4ab47acd6670dacccf684acbab3a3ac565cefac49d75fac40fbe5ac08d977ac0816faabd61055abcc8859ab7f37beab6b67d5ab5d1858ab48556baafe8288aaf1001faadb85f3aab955c8
  | 7, 34 => 0xb5902909b57d0e0db558942eb53cbdd6b53b688ab526af85b4bd4297b4b27f72b4826f84b47971a3b46a988ab465ea5fb4502453b4367bb2b4123340b3fa7eaeb3d1d119b3c95798b388a5f5b3842a74b37c0bf9b3686ebfb35f681bb34fb490b34d471eb34bd9ffb313de72b30ab7f0b2f700ebb2ec7e2bb2db4104b2d35d30b2cc79bab27d87b3b275c1e6b272d08db26a3914b2368c45b205e260b1e9f931b1b90588b1a7c4f6b1a60c98b1a35400b19f3d94b1918fb0b18896bbb1838f47b17c750cb178830fb170656cb165fce9b165918ab148adb3b116ee2fb103425fb0f7f7a1b0e55733b0dcbed4b0add9a7b09ed18cb08ab1ccb08687b5b05f3adc
  | 7, 35 => 0xba35e8acba0cfb48ba06664cb9f6f76eb9e25545b9cd3fe6b9c476c0b9720104b96a9a87b954389eb9432115b9238bb6b91232bfb904bd19b8e6cb82b8db78a7b8d3c4d2b8b4c543b89bc33ab8997bc3b899513fb88ec8b7b86e3115b86b004fb85f5b6fb7df95deb7db5b4bb7da88b1b7d3b0e4b7c5596ab7bc432ab7ae802ab7a8f6efb793cbc6b78a874fb7794bf6b777de39b763f319b749d50ab7401fceb73c8247b711d461b6fd1794b6e02c80b6d82b93b6c9277eb6ad9727b6a98ff6b6967739b66db2f5b66d64e5b66bfad9b646a562b645a547b63e8ff7b6358400b62871f1b622fb0eb5ff4747b5fc08cbb5e1844eb5b0a90db5a3a78fb591592a
  | 7, 36 => 0xbf71c2e9bf4b6417bf2ea517bf1f539ebedb42d2becd5e41bec7ac4fbeb90e1abeb3ccfabeb0c754beac79a2bea8933abe8696e4be82d9b1be69df7cbe5c604abe413618be381453be326f14bdb59ca2bd6eb80dbd569d44bd411f91bd1ab141bd16353ebcf03cf9bce02e8dbcce74a3bc92439cbc885194bc7f2c27bc7e4ed6bc60d16abc55a6dcbc4e049dbc3b9256bc356830bc2d75a5bc242858bc1d1430bc116b7bbbecc5edbbe153b0bbdb0fdabbd5c741bbd43dd2bbcf9da7bbccaad0bbba0dc6bbb9ddd8bbab8e3cbba6a554bb9c4542bb9316ffbb7d0bc4bb6f3436bb151e4fbb0c8070bafd75fcbad421dfba721bc7ba606b29ba5a329cba535459
  | 7, 37 => 0xc500765fc4e6b4eac4c331fbc4bb59cbc4b44e87c4a0ca4cc46e9559c44fb3e0c4475fabc422c476c41d1613c40ed679c405f0aac404138bc4009011c3e5b604c3d8f733c3c1bbe5c3afd2a5c36f4d02c359c793c3399bd9c338e592c32f7f36c2f6b8acc2f3dd45c2ba46e7c28c5949c264e371c24e1988c209ba65c1fec366c1fb6626c1e21322c1d3b50bc1ca29f7c1c565cdc18ac36bc158b17ac1438dfbc129af56c124aa0ac10b07bfc0d4f288c0bf9031c0bb6a95c0981a59c09467eac0922250c08a7c9fc07dd76fc04240e3c0405bd5c03c173ec0324461c02871dec0178e5dc01375c4c00f909ebfe01856bfc70d9dbfc2fd55bfb405c8bfa0fce0
  | 7, 38 => 0xcabe2c2bcab9fbe8cab5f237cab42adacaa3d448ca546425c9f3d846c9eb1f2ac9e8e892c9d473bdc9d0be27c9c45eccc9791836c966aa23c93615f1c9231250c910b8eec91076b9c90b667ac8f98b0cc8f21298c8df3329c8bad58ec8ac3fffc8abae80c895517ac88c5676c861da35c8582f89c85246a6c841e905c828d01bc8227824c806908cc7e4a5b2c7b58e37c7b1441dc78c45aec75c52b8c746e14dc72a8082c6fe3e7cc6f2e5cac6f22494c6d90c65c6af14d6c66b071dc6623e50c65854a2c65403f3c64f0294c64c00a3c62abf24c629c73fc6278cbcc5d895c7c5c7c6c5c5bffff6c59bd0c0c58fd823c58dfe2bc5825014c57fd30dc532c1fd
  | 7, 39 => 0xd0d31777d0b92cb0d09eaf9cd0232a15d008a737d00843b7cff609b7cfe28b99cfbaf8aacfb83305cfa45b40cf7ca7eccf12a7d5cf0e67a8cf0e38b0ceae34f8ce9afe59ce6b0b63ce5aae32ce52f9a1ce470eaece113cf6ce07b4face07748ecdefb0f9cd8e62eacd8bf055cd52d7cdcd4223a3cd2585cccd0bb4e3ccffafb3ccf7e195ccee6e7cccde598accacbfb1cc86101fcc7d1510cc6e980bcc6a1926cc640bf6cc5e9a47cc3c097fcc1e17cecc0a1f19cc095ef6cbbf1298cb914436cb8775b1cb7d8f0bcb7d4e04cb7c3922cb70244fcb619c20cb50d9e6cb468070cb349801cb24d235cb16b70bcb0f48bccae7dc61cae5370fcacfaa16cac05273
  | 7, 40 => 0xd560c7d2d553001fd5512cccd545ee73d545e491d5322d8cd51f7162d5166da5d4f171c4d4e60e6fd4da15bed4c8b3d0d4948ec5d4847d5bd475a5e5d45bfe01d43a869fd432eed7d430d163d41890d1d4144138d3f59f2ad3eac63ed3d9ab78d3c51035d3c3992ad3a57e94d39223e2d38cd556d378cb59d3787394d36d52f2d342f70ad342b7c3d33a7929d32083d4d31e59f0d2f274dfd2d9fe2dd2d5e35ad2d4b27bd2c53f02d2b65212d28c47b6d2776584d27361fed240e528d2283e1ed21d77dcd207a687d202c2d6d1cce4d6d1b988ced1975c16d18ac21ad1846669d16ca0bed130e37ad1279ca5d11415f4d1066093d0e47907d0e32412d0daebb0
  | 7, 41 => 0xdb43c94ddb33d0c5db27b5cbdb02e79fdabcacbbdaa95db6daa45531da7ab10fda778c38da6f878bda61dd2cda53f26ada53e6fcda4f6143da4931d4da457359da34e9b4da15412dda0f8701d9e9accbd9e0ee8ed9a58b3ed98f9349d95bb36bd95b6233d95402cdd94804e8d90ac85cd8efac19d8ed43cdd8b666fdd8987093d897976bd88dcbbed884a5c7d880d1e8d8610b1cd7f5b952d7e19f3cd7db0a89d7899138d7806269d751d736d73f0427d73e7cbcd7154d41d70123abd6ff5fa4d6fafcddd6e7a459d6a4388cd698d3ddd687bc3ad66ef9a4d646215cd61a4d78d5ce2eafd5a62da0d5a576d8d57fac65d57f7a4cd5791cf1d573dae1d5652269
  | 7, 42 => 0xdf96d62fdf85cadedf831af8df4f26fbdf471f4cdf130c3cdeef2220dec9210cdec09f50deafeb57de9849e3de8bffb2de89313ede81e920de53bb01de51811ade4dbcd2de42997ade355179de3480bcde27f28ede262b8ede1c8051ddff65f2ddf86865ddf7daf6ddf50a79dde904dddde6ec61ddafe908dd8c59abdd5c2e0fdd570891dd4984a1dd32f182dd2a8101dd29f3fedd29ad5edd06e3d7dcf8f7dcdceb956adcbca498dcb30a12dcb029fddcaf1abadca985b1dc9485bfdc8e32f7dc6bdf6adc656aa3dc4cca95dc34177ddc20ac21dc0d573ddc0b2512dc0788b6dbff3966dbe31450dbce27a9dbb620e8dbb4a059dbb4332bdbab7c13db94eee6
  | 7, 43 => 0xe525fd7ae50cd6afe4ad2d1fe4ad08b7e4a90531e4a63fcce4966ad9e48f5f95e46f7636e414a759e3fb0dd6e3f4b94ce3e513b5e3b83e5ce3b25197e3913103e3906298e37e735ae3787740e3764d97e37129c5e35d3fd8e32ad76de31177c2e3106e12e30df211e2f9a903e2d452cfe2d1c9bae2c4d993e2b47a3ce2a3a791e29557f5e283c095e23a18e3e22ca416e21c76ede215d365e214348de1fa81cde1e80fc0e1dc2981e1b72359e198f737e1842f02e1560784e150abc4e12ddecce11e3face0e1b77be0c150d1e06f8279e066564ee057fc0ce04d6edde016a831e0017d31dff0c943dfefc40fdfd5d81cdfd0ba67dfb23614dfa7293edfa4a646
  | 7, 44 => 0xea18a4d3e9e2d906e9e08265e9c6af3de9b07041e9a43147e9785706e97494e8e96b01e9e8eb87c7e8d41919e8ce8d80e8ce7feee87c89cfe87c7351e8756799e869473ce85a7ff3e84c34dae8384e7ee818f2fae7f761c3e7e58adae7deeac6e7c7a543e7c4b775e7bc1e00e7baf5ffe7965932e78ea7e2e76dee9ee76c92fde7642472e75a9efae75814d2e731742de72c0a9ce72b167be71fa43ee6f6866ce6e489dbe6e0c1c0e6d3c175e6cd35a2e6ca31f8e6aaed47e650c334e645392be62b425de626c786e6029dcae5f2c308e5f17ed2e5e1b3ece5d66b20e5cdd772e5ae6e8ce5ad3492e5a85258e59d96b3e59b1104e59a4bdce5465ba0e542f83b
  | 7, 45 => 0xef1a9296ef047b0eeee8ad45eebccb9beeb4623aee58d852ee42fa70ee12c54dee091011edf9a4f4edf34286eddbee4dedc2a252edbcd107eda5e1e9ed6973f8ed3bdb6ded365528ed360e74ed2d3eceed28112aed27dc13ed26731fed115675ecfe2e13ecf983c7ecf958ccecf6989eece2a26cecdf00e9ecdc901decce46d9ecc5cb2aeca9c9afec96075bec88b23eec87d0bfec6e8ee7ec621d98ec61777fec55144bec452a34ec38359dec20b13cec0b7a76ec089689ebd032e7eba52384eb9e1840eb9a23a6eb7e1f2aeb584f55eb44c916eb2cdabeeae6ea5deadf4d6eead8cca8ead47602eacdb883eac78317eac36ef1ea9f20b2ea981764ea5edef2
  | 7, 46 => 0xf3dc3983f3caa704f3ae3e87f3a77070f396896af37d4792f36f7df3f367d1f7f353e2dff32a4c71f310b475f2fe5873f2f7c806f2c5148df2a8dc51f2a525acf280ddebf25261f5f24880d0f241a4f8f2372064f21bf636f20fcb3bf207e5eef205c88bf1fc56c6f1bb55b5f1b4f397f197d5e2f164bb2af12742a7f1175549f11123b9f0e4d49bf0da0cf3f0be3d76f0b8a51af0b66f51f09b91cef0857a5ff07d3df4f071128bf04f03a7f041e202f02d76b9f01bde68effe31e1effa4072efdd8b4eefbd2c4eefb18515efaeb364efa703a7ef9e2f1eef8cabc4ef8b2bfcef7db586ef6517d6ef5f9731ef57b8faef56bab6ef4c051def335fc1ef2c4c96
  | 7, 47 => 0xf8fd18b4f8d7630ff8d1ccdff8b0eac8f8866667f874971ff848f742f83c1c2af8272205f81e0110f81aa65df81474d6f8095b50f7f28f48f7c46fa3f7a84e94f795dc06f7932f5cf78bf69ff788e2e1f76a83e1f7566a5bf75095bbf739e369f73443f7f6fb34a4f6ed3c17f6e2d052f6dc6607f6da13f8f6d9a923f6b5bc52f6b0d286f66671a5f660409df656ef8ff642186cf63314b2f62a5c7ff6107421f5f06a92f5e05daef5cd5083f5cb8446f5ae1a73f57a86fef54f8727f52fd0f7f51e6bd5f517e2e5f5175256f50dc04cf4f17eb3f4ea1d6ff4c930adf4b893baf4a1f9dcf49f418ef4995db3f49876baf47dafc5f4782ca3f42ed40ef4081177
  | 7, 48 => 0xfe1e40f1fe1daa88fe19b549fdeaed64fde91a7ffde87715fdd01b87fd90ee05fd73f514fd6a713ffd05efccfcf9cd2ffcef1659fcb525fdfcaa14ddfc9d09cdfc90b708fc8bca0cfc89bda6fc71364efc2f0f58fc2d2480fc27dba3fc0dfcfefc021a49fbfc5270fbef7d34fba0428cfb968ed4fb88fb78fb7e0009fb50f6a5fb45f4fdfb3e6e67fb32252bfb2e4632fb1b61d4fb157fd0fafffa33fa55357bfa4e962dfa3ddd05fa2f0f11fa25ad8bfa24d06bfa0187f4f9fa5aa8f9df76d8f9dc1cdaf9ca7459f9c4bdd9f9c44b15f9c0ca50f997820bf983372af964d1c6f9611aa0f9554771f94f0daef94176f9f940e155f92dd199f9208f7cf91c22e6
  | 7, 49 => 0xffff0634ffd17f63ffbfa373ffbc9c1dffb58b28ffaa18f5ff923532ff919918ff86098aff7f6c7fff6bb1a7ff57afedff4ad4d5ff1875cdfeddf582fed227d0fed07470fea4321afe9bb05efe971ab2fe935de6fe7e7e7afe236c5a
  | 8, 0 => 0x147387c814445611141f8fdd140ddc3213ec0a3313b478a2133606d912fd05a512d88d1712c7ac7e12a036a6128177ed126ac74e122bc8a911f546a611f4d1ad11b6e00f11afac1a1183fcbc1106cdc710dfc44d10bcd6ce109989db1053e4240ecd7e060e9187990e62c7b30e43a0310db3a33c0d7b98300d359d660d31a8270cda57470cd4669f0cc8f8e50c5bdf350c11c00d0bedd9ed0b15b6280b0770120af1fed60ae68dfb0ad6bdf20a9f6c030a4a180909c8d28f088c92c20801277907f0d0240790ca2a07852a5a07695452075d3abb07540f080733838c06940e55056ee26d0402104d03e572760346c6ec01c0cf2f01737d8800f26ece002f4827
  | 8, 1 => 0x2b384c952ad2a9b42a5066c5296eb02d2955dcb1292e66d92900b4f728f2496d28a5bcb427928aca2639e611257200952566d73a24f1d90e24ba3ed623fc0e4423d4986c23937e852359e13c2238b79e2232fccd220a9a9b2205790021da3c2021d460ea212bd5322085ba6f202503f91fbe639e1f96edc61f505e561f28e87e1eb180c41da0f8bb1d42c60e1d22f2e51d0c61251ce606691c91f0b51c02e4e51b9b06e31b96e8611ad3e37a1ac1d9641a52295d1a51558f1a44266019edd2a919e4b47719959b0d194eea6e1917953718ed5c0818b98c20179ba568178028051741648716c885cc167ebc1d167506e11599e57a14c25be714b7efae147be17a
  | 8, 2 => 0x3f521ef63eca17bc3e7442283e0800243df0e01a3dd633843da3a9703da141243d41059b3d0bb5b13d084ce73ce7d84a3cc117773c8ae61d3c79d3023c05e1c63bfb60eb3b9517d93b8c25f93aef4c653a9cdd1a3a97ffb83889bf72386dc6753860df7e385db809382614fb380b1a5e37fc88ca376a4f6936aa1577368a09ec36209e1535efa54335e8537e35db239335d7bc1834d1c21a34bca48e33e83ed833c0c90033513a6032c96d1e32ba0bc33255b50f31c32ec331b30d7c315f0dca30fa978930a6803d307f0a6530797d6f3069bd2d2ff1212a2f1583e82ee5f83b2ea7d59d2df05a092dbb214e2d6782ad2cf45da32c1c5b082b7a0cc62b537948
  | 8, 3 => 0x559741d6555e780a552f3dc75514da2a5400b90d53fe5b6453fb90b353e9ff7853e3298153d9433553ad13b6533d435d52652dd55123e0195111b38450ba5f8b509cfade506e3a1a505960925046c4424fc5f4ae4f2308104ef5be6c4e5787a94def43ed4d2e4be94cfebf194cae6cf64c50a0f34b8b4c2a4b0d46544afa31684a0c99e049e5240849d837ae49c137dd48bfad1f48be36e948a30f484749554c470ecdb246d9577145d1eda145c57163458b61604541e848452bb7f64488eff643fdcee443cfd02243cc419643a4cbbe438a0115436b49e542ed440f42a809fe41a234a6414c6349412582f0411da5b740f62fdf409e34a44038e3473fc0243e
  | 8, 4 => 0x712a2db970e422b070cd10a3706ffaba70519bba700149d46f36b6b86ee55b736e7be1ef6e3ca8b56d97aec66d42739e6ce0bd3b6cd46e566bf5ec266bbf6b7e6b5b14ca6b3d020a6afb3f026ad542766a314b076a0e5a806999900369904ec96986998d68b3dea46874221a679e3ab867360e8c6722ad006716b4736640f86d65962e4f655e0be1655be55d6521bac364ede01563d8096f63ce023662a89ff762740fe8611f665760f5b64260c081b7608a602b604bbc7e6013f4555fecffb25e4f53365e471a635db7a25f5c5f40f75c5597f65b7badac5a9a336259a57c0a58652e3d56cff38d56cdce4e56a65876564fc878563a3637562852a05619d07f
  | 8, 5 => 0x86ac8c48867440dc85db428985b3ccb185823cea84fccbd184d2c17584135e9583b31a7d838f9fac836a9b7e83490ab08319913682fc96368260f229824f20f6824ebd7682017269816c4ed88129707a80e1781880b18522804dee4d7e67abc27dc3c7c37d55c27b7c40e7c27c3a52057c1b05047bdc910e7b7c8fb07af98ef17ac297f57ab727867a98c0657a7938dc7a5bb7ea7a51c30479fc07f67985c09779373824780e408476cf8eee76b73a4776abcfae7673e45e76518918764401fc75a337077596bf2d759045d87584e2737500c0a6745985b3740279ad73f742fa73be14ec73a4843a73793d2472f58c2c7278be207259ef8371e3fb2171801e44
  | 8, 6 => 0x9c6b500d9c26fc249bed4a379bea8a5f9bce994c9b87d20b9b237b579a7af97c99f9d8c3999e3acc97de63a897a2ad88979476b89790a9e0977c745d97181da9967edfc8960bbbd995feb81b95cb9afe95546bd0950b535294ea215094dbd1b49452b81d9406f9df93a06ffc9364b96b92a935379244de8392427637923c767591eda2fd9150519690dec3a2909436918faa1b9f8f9730f68f95124e8ef8c9ee8ed4acb68ea1b5b78e5c135a8e349d828e3118c78d4f66ca8d29a2818c8fab938c27a7848c0b847c8b9a7c8c8b659dc48b3625d88ac1d32889785c7f8969c355895dd9a18911bc2488f2ca4188a3b6dc881c49d687a84624875ce76486bb2776
  | 8, 7 => 0xb19f34c8b19e29acb1914e94b116ee2fb0316723aff87daeaf359018af1d0a4eae739e3fae5dd3faae46b11dadf473f8adb8d1c0ad70b361ad1f9a1caba7945fab8e1314ab858806ab7128a0ab5d1858aa70fe3daa2f3f5da9d2705ea92e1f67a906a98fa8fc3611a8aceb64a888922ba811fe05a7787976a7697e48a7420870a737f872a70cc526a6bea662a64e8b36a648124ca5dd0329a5c5513da5c3c151a59a5c9ea4ef5610a4c9dd97a4c92733a451de4ea3d3d878a3bd12ada304b735a240ba31a1d1a5bba184c90da12b7e51a0bdc985a08ce91fa039bc45a022680c9f57d0349f2309dc9ef0436e9e9b8e0a9df24a1a9deb9d439de491ff9d3b975e
  | 8, 8 => 0xc87c4895c7fd48dcc7b1441dc76b3ee8c74aa3c2c6dc9e7ac66c1ee5c6579413c638f60bc629c73fc58557c3c5547d17c52d073fc492f2f4c2d474bfc1ad5ec7c18ac36bc1522335c11b76cfc0edcc81c09467eac08ae272c088584ac060a091c026c9e4c02126d4c016ba9bbfa320febe769f18bd880469bd541193bb06d224bab4727aba7a062eba53eca2ba11faf3b9fc0058b9c192a0b96ac126b9653685b8db3bf4b806c79fb7f96484b7f0e2c8b7acf0edb772dcf2b750509fb7254df1b6c9277eb65b2236b5e0fc76b5c668b8b57d0e0db536f93db4d33273b4552c9db41a71fab3ef6d88b3c7f7b0b35ff266b319f043b275c1e6b2061d32b1f1f8ae
  | 8, 9 => 0xde262b8ede2570bcddf5fcc6ddce86eeddb2f137dd44ebefdcef9f1bdce9ce0ddc06615adbe0235adb9c4d56db747efcdae1e332dad70576da5e734ed99ad6ebd87e9d01d8286997d80e38fad7cf11d9d7c3a15ed749a837d6a4388cd6363344d58f793dd4b4a79ed48d31c6d45050ead428db12d3f99519d3f12e28d35f5289d2f10dc8d2c7c583d2b37aa2d271ba71d118e234d0e21cd5d0c3bd27d0bc3a17cf7791e2cf584eb3cedaf033ceb7c1d8ce63f497ce16f6e3cdef810bcdc8ba32cccd458fcca5cfb7cb884e68cb78c448cb694c08cb5da1a9cb41d630cb3762b2caf302b8ca94fea2ca93785dca5896e9c9ad816cc972257ac92fe007c90dcec6
  | 8, 10 => 0xf4b6683ef452118af42e45c1f29bf981f26d989ff24622c7f2084b3af1de1c4af1dccc71f1cc6d1af198da04f179c596f0715766f0522384f02aadacef7f27d4ef2e9b0feee8ad45eecba126eeca28f2ee9b0dd6ee18b783edd8922eedacebaced6973f8ed5a8c58ed070007eccf062fecc677f9ec61777fec4ae460eb6b0ca8eb5bd121eb5881baeb406b8feb0b7cedeacf38b1eace13c6eac36ef1e9f6ba3be9877a69e95ac8b5e8a9e5dbe892c0b4e778fdfae6fe5703e6c3db03e6918e0be62388c3e5f93c5de5563db7e50fa160e45de151e4386609e3e0a6aee3cc9162e286305de27df1c3e2182b15e1f09bdde1edd638e1c02f6ee1175dc0e03fa7b4
  | 8, 11 => 0xff652815ff33d146ff123350fe5a0e72fdf7bd66fddc089cfcd4c3e5fc4e4806fc327fb3fbadfa39fba0a51cfb8cf931fb1f7172fabb6945fab21684f98cef47f8037aa5f7fa7a3ef7e5a0b6f7af6be0f75ba0adf6b22f67f6b00b97f4ed8e48
  | 9, 0 => 0xfe971ab2f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172ba47a138b40748eeb158ad0fa42346309437159c8ff96af68f8b65ae8302b3d677cbd18269904ec9608d2adc4e31041e44efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf17a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2ca280b192803d46250c019007b26a128032009741a514c94016eb286480c803d8314020390000000000000018741a514c1400ec202648248025903816325004b28082c64a00f6101514c9401ec21a0b2188025d06949431007a8c2a18012000741a3141240080b286480c80219164163250068aca20264a00f650c0590d4012ca320b192802d935094019007b06480c09200e5594404c94018c3286480c802dd650c5009003b08682c86200761013250c401ec9880b18a8021d06945431003b062804092006159432406401
  | 1 => 0x12a8a81c605d8404c90390062aca20264a00801153100e302ec9800b18280119650c9019004002c82c649808009945006302eca000b20280119650c50090003a0d28262a0076101524c54010ca280b18a80000000d4018808000c82c629806059431402400ec9a82a004801d832406039004b28a82c64a0087994404c94010c81c0b18a8005d068c9049007b28202c82a00b64d415002400eca180b21a8001946416315003a880a8864a00a7514150024000c9320b18a8005d0694931500630ca18a0120006515058c5400
  | 2 => 0x629884040051514324c04006a804091800005803812300000000000c2060065504048c04000000080881800000000e103000000a81c40400000d4048808000002c629000019400806300000008a81c4040032416404c04000021a8610100000000c51030000001024400000000043040800ca1920318080181450c9301000344281c6020040494038c0400ca99282180800c903812301000006201c4040016500048c00000302c80980801183140e3000030a6480c602002600e048c040000000000027610132406401
  | 3 => 0xb0010246000043016404c04008a288649808000031012202002306481c6020006949314c040080a9286180800191500e301000008a18a4040000104048808000302c42980800d50584130000182600246000045016314c00006480c091808018031412300002024a98860200001014308080000000000000011831402300000000002420600404c9038c04004c8aa09180800000180e20200132620246020061149430c04000028886901000005310120200312629886020065101324c0400ca18a0118000141450c5300
  | 4 => 0x822a8246000060145430c0000a2a886498080144058c93010022aa018a6000003816324c04000301c09180800001540e20200000030244000000101038808000d228629800010d4300a301002026480c6020032416214c040000000000008000051101202000328a00c6020040505410c04008c99209180800d50381230100328628246000000145430800008ca926298080000404c4202000344a98860200354d4048c04004c00c091808000015412202000b00a81c60000001414308080000000000028010532504301
  | 5 => 0x3280301c60000404c9430c04000000000001000d90541230000034a4a186020006416324c040080a1a8618080006058c930100000070244040026416314c00002a8a807180800410381230000000001222060001816430c000000218031010019432412301002320b1926020035406048c04008a02c64980800004100e2020018a2081c600000010c038808008ca8262980001951041230000000070244000026504048c040000228209000011835485301002306480c6020060115038c00000002c809010009945002300
  | 6 => 0x3284281c60200164d4048c0400a282c64980800c553105300000008080c4040065109018c04002ca00071800000043006200003028a18a6020061149404c0400c4a180918080105450c530000000628244040021406038c04000002c64900801154500e30000132a21926020060115314c00000301c091800009440406301000b00101c60000104c5008c00000000c091010018432412301002322a01c602000000013440c008c28a649808001a450c9301001aa6a10a60200164d4008c00008aa2842980800940180e301
  | 7 => 0x8a18a4000000041048800008098a62180801940180a301000008a00c4040061115324c0400c4a28629808010d0590c3000020a8a0826000031540414c0000c018a0718000101450c93010000062a084040036485038c04008ca8a60980000d50181230000000a0a084040000101410808000100c09180000c553101300001b22aa0060000354c5048c00000002c6210100085510c9301000004a81c4040062545430c04000a8820918000000314122000018a620146020006514038c04000502c809808001a31412300
  | 8 => 0x2a01c4000032544424c0400c298209180001843240e3010032a070246000036454038c0000ca90a09180800d90590130100312a6202602006254c424c04006a128031808008515412301000002a024404000280e048c04002c8280918000000430c42020000082a084040043016434c04006c928071808004100812300001b24280c6020060105048c0000809a80918080118524c5301000000002420400164d4048c00008a0a801180000c50080e3000022aa219260200604c5048c0000c299209180800c94350c301
  | 9 => 0x2020b19260200264d4018c0400c498a071808000045002200001b2428246020026514038c000062988091808005515012301001926a82460200314c9310c0400c498a0918080101514c9301000aa01024600000001403880000a090a86180800004041220200034a018a60000504c9430c04000d19209180801844240e301002326a90a6020000000018408000002c8210100006028123010028a629826000000104018808000d22820980000d502812301000aa070246000026544404c04000d0820918000041450c5300
  | 10 => 0x86a184000045094018c04008099209180800000590c202000008602440400000000384100000000050820014132504301002024281c6020006885048c04000d2886498080114500c53000002a070246000061514314c00002c92807180800994100e3010022a8a01c6020026414038c00000d0aa801800005905901301000040301c60000154c5400c00008c82c629800008505901301001300301c602000000031040800ac88260980000020381230000000a221840400404d5048c0400ca98a091800001505012300
  | 11 => 0x1c0b18a6000015406048c04008098a80180000d9154123010010a0702460200164c0048c0000a0a1a86180800553141230000034a29826000000816104c00006288209180001012150c301003088a81c6020036455048c00002a81c0918080115450c9301002326a882600006150d314c00000d0820718000195315003000032a8602460200324d4214c04004c0aa071808000000104102000b20b2126020040485018c04006c82c20980001814100e301002128a10a6020005402048c0000a499262980801415250c301
  | 12 => 0x2220600404c9214c04002a00407180000854350c301000344aa08602000180a038c04000312807180800c503812300001326201c6020056485314c0400ca01407180800150500e3000000062a18400006050c018c04000702c809808001a514c9301001322a01c6020045541314c00000102c62980000d510412300001b22a0046000021406048c04000000005083000993501230100202800246000050016314c0000c0a28429808001a5050c3010032a648246020053540414c0000c0a180718080141500c5300
  | 13 => 0x21a0b2186020045501038c040080a1807180801494350c301000aa05024602003150d430c00002a99209180800004050020000192a62126020061514304c000084a2864980800c50541230000302820146020031416104c0000c2982209800010125504301002028a18a60200254c9310c04006c82c4298080019350123000030aa0a186000040494018c0400c2a180918000101454c9301002020301c6020000000008410006280409180001941040e3000002a030246000041504038c04008082c8618080118504c5300
  | 14 => 0x302628046000040485048c0400002180910000041500c53000032a800246000060105038c0000001a809100000d505885301003128600c602003540e048c0000c0a1805180800c90180e301000b2a018a6000031016314c0400c098a071800010143006301001aa6a024600006250d324c04002c02c861800018553105300001322a024602004350c048c00000020009100001894300e301002306a8826000043016434c0000c221209180800c95310530100202a21926020015501048c04008c28a609800008535412301
  | 15 => 0x2326281c60000314d4104c0000c422a07180800000000e102002000b2026000006416414c0000c4a286498080185304c03000032a8099260200614c9038c04008699286180800021500e30000202030146020015441048c0000c4a9882980800d91040e300002080b20a6020036494018c04000020262901001054100a301000322a01c600004350c018c04008aa8a6498080181410123010030a86882600004040a038c0400c29820718000118314123000029aa221260200304c5300c0000a49928618080085450c9301
  | 16 => 0x1aa808246020032485038c04006a992091808000000081104002188a01c600006250d214c040080a000718000141058c53000008286a186000015485048c04004a20207180800593000e300002026a90a60200314d5048c00008080c091808018d4140e300000b20a01c6000010415048c000080a92629808000015002200001aa6a082600006150d430c00008081c091808011931402300002020b10a6020000000038414006282c86180001014300a3010022a8a18a600006050c048c04000022807100000001500e202
  | 17 => 0x3126290a602000004143080000ca98809180800c5154123000032a60024600006154c404c0000a6a98809808000031006202000820b21860000464c5048c000080a00031800018d4240e3010021a86004600006250d430c040080a8884980800d415002300001b22082460000154c5300c00008a82c6298000119324063010030a86004600004040a048c04006002c60980001844540e3000010a6480c60200464c9038c0400c2a18071800001a504c53000028a86a186000036441008c0000caa1809180001014540e301
  | 18 => 0xa4a184020000054038804000021801100000c13000630000232a29926020065105008c0000a2a8880980800410080e30000000a018a4000000816430c00008c8280718000101154123010022a8a0826000006945430c00006490a09180800c915412301001b24aa086020045416324c0400861a809180000d925412301001aa42824602004350c018c00002c82a091800001a154c03000021a62a1860000054c5048c00000018a03101001450590c3000012a64a0860200104d5048c00000018a07101001453150c300
  | 19 => 0x2a8244020000101018804000029a8490080000314c420100000208044000000000048400000021a8610080000424852010000000202204000014c404804000010a82900800005050c2010000082a08402000014041480000002080510080000324c5201000008090a40200000c90388040000192031008000031441200000008a19240200000c540480000000820710000000514c9201000008a98a40000000c5304800000020a071000000005841200000000100c400000010d01880400002828210080000510c9201
  | 20 => 0x6281440200000c4048804000018a801000000040504201000000021820000000d4104800000010a091008000035012201000008081440200000c943080400001826010000000515012010000080a18402000010d028804000020a01100000005110920100000868244000000006038800000000080080000000000e100000000020a204000010c038800000001c091008000002812201000008a00c40200000c10488000000228071008000005885201000004a01c402000010131480400001aa09100800004040e201
  | 21 => 0x6001c4000000055038804000018201100000003241220100000a620a400000009504880400001926210080000214c520100000a498a40200000c5038804000029a809008000035441200000004281c4020000145304800000021807100800004300a201000008298a4000000055400800000012a8210080000054122000000003024402000000a038804000022a2090000000454c4201000006081c4000000115314804000012a07100800000180e201000004a98840200001413148000000000868810000035412200
  | 22 => 0x62824402000010104880000002120710080000314c0200000006281c400000010d04880400002284290080000454c9201000008280c40200000c001880000000aa07100000000540e200000008681c4040000105104800000022a429008000005012200000008202440200000d5214804000019282100800004540e20000000848244020000101048804000020a071008000031406201000004280c402000010c018804000000407100000003140220000000809884020000006028804000002c8090080000154c0200
  | 23 => 0xb18a40200000c403880400001a803100800004540e201000002a824400000014c404800000020a0310100000414122000000042a1840200000c10188000000082869000000052501201000006a0044000000114304800000000003080000000590920100000a6a0240400000d5048808000020a071010000032485201000008480c402000010c048804000019282900800004150c2010000064a1a40200001013248040000000628810000035504201000006a10a40200000164308000000202869008000043406202
  | 24 => 0xb2024000000145430804000021a09101000000010d100000000b21a40000000c4028804000020207100000003150d200000008680440000000c5410804000020a09100800000590520100000a620a402000011530480000000000108000000405052010000000202200000010d0388000000298849008000040509201000008a18a4020000104038804000002c8610080000058c120000000828144020000105324804000020a861010000010501200000002098240000000c0048800000002c869008000025006201
  | 25 => 0x18a20000000003244040000000868808000000006101000000020a200000010d31480000002928690080000535052000000080a0a4040000145404808000020286901000005150d20000000a0a18400000011403880800001828010000000434c9201000008098a40000001153008000000202861000000040006200000008681c4020000101018800000002c829000000043406200000006aa00400000010504880800000a8091008000051101201000008001c4000000101008800000010a8690080000424c9201
  | 26 => 0x820808000000012101000000018a2020000000300400000000084880800000000a1010000000082200000000041440400000008608080000000c110000000002022020000000310404000000042880800000000e101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x68190601703c160241505013040120440a0400f0380d0300b0280902007004060140400c0200400
  | 5, 1 => 0xbc2e0300b03c160b42c0042b004050a82902c2809c260941009023088210801f0641e0741c06c18
  | 5, 2 => 0x78290e81a098150242a04c390481f040380dc01074100883601c1f0583500c340cc320c4300380a
  | 5, 3 => 0x331003f01c3e0b8230f43c084220a0380ac3b038150b82a
  | 6, 0 => 0x15831164580c4571585515053148511345013c4e10c4d1304b128491043912047118451104310841
  | 6, 1 => 0x1c4631c0581bc6e1b46b1b06b1a8681a46819c661946418c6214452138611805f1785d0645c16c5a
  | 6, 2 => 0x228891848821c862148420c821b8812007f1f86d1f47c1ec581e8791e0771d87511c74170681cc72
  | 6, 3 => 0x27c6b2789d0c4392709b2689926097204962549424c922449023c8e0e4552345817c4d2305322c19
  | 6, 4 => 0x2c4b02bcae2b4ac2ac50194312a8312a4a829c4d1604d29841294502086b290a328884284a018485
  | 6, 5 => 0x18850308c1300bf178be2f4bc2ec732e8b92e0b725c96178b62d44d2d0b3130b21608f1204715c81
  | 6, 6 => 0x358d5350d3348d13406a33c503387133470330cb328311acb13244f320481ac6431cc6314c4164c3
  | 6, 7 => 0x188e625ce51606b258bd390e32f4e222c32384381e482160e037cde3746e3708236cda3644c360d7
  | 6, 8 => 0x3e4581a0913e0f73d8f51ac473d0322a8f32d0f23c493144f03bcee3b4ec3ac513a8e93a09539c71
  | 6, 9 => 0x42909421072e9061b9054110340901400ff0e4a7140fe204fd20cfc1b8840c8b02bcfb3e8193886d
  | 6, 10 => 0x4611710490458851305b454a2450bd44d12320be44431440a43110f2b50e258e0434b11a0b94310b
  | 6, 11 => 0x49d261b525310e72d124358562848248c19488d14852047d1e1311d3311c46d1a378821651906462
  | 6, 12 => 0x345334c86b134f52b0474c530418bd3d07f4bc614b92d4b12b334314a86d4a4574a0981884136c31
  | 6, 13 => 0x5006e134984fd3e338fd0c53d411034f13b191064e8954e53835d373e8193d136431354d0bd1f097
  | 6, 14 => 0x5404c0e46143d4f2dd4e1714d2dd4c52cfa3fc6d5290952444521475188651461510a02614350941
  | 6, 15 => 0xc46c5685013922564c411c39160ef1346d10d17515584714755d56555542104d165531f0aa54951
  | 6, 16 => 0x59965590631587c14cc90c563588e9478a7584501ad1c5815f140cb1055e5743214058570e93255b
  | 6, 17 => 0x1dcce1b45c5c5702f56f50d6e1ac951fd6d1f56c0c96b579443d16a1045816c915a4e41256859c61
  | 6, 18 => 0x564fb15d762d90f1b4765d4415917416cdb5a04d5a0e73d4421113f0657322c5f1a04f1f1721192d
  | 6, 19 => 0x1b0ef2f45816d810e4491c01955d802757f25930560915f8ee5f57c5ed7a5e555550a45e1772e8db
  | 6, 20 => 0x6306162d8a538c3574d1624cd0651c1fd881b4bd554fe61c4d161772f58651185610391798336d82
  | 6, 21 => 0x1b9996612665d966541917d9464c581ac80065921f591640bd63c1922d5c525666398d3b86d11891
  | 6, 22 => 0x2d9a2134961acc916c7d1c10a270b111da16805b2dd2a1e48b22d9f4ec61679896759c56c8266d9a
  | 6, 23 => 0x6a5a81b5a76991d334706809d16cb0124af695a40c8fa6604126130185744e8192d89d104df68c45
  | 6, 24 => 0x125b53bcc80c8312f4c5389b4551b36c86e189b16c0976bdae1ac506b46d6b082184914c1ab1adaa
  | 6, 25 => 0x6f998141bd6f0581c9bb185936e880145b91613139d461a88b3b5490e5b86ddb63ec7e1344b69476
  | 6, 26 => 0x1847d1e9ca41ccd1c1c91b875135c871c195008b719c5468aa1a06d710bd621c3708507054c701bf
  | 6, 27 => 0x7456c69585330ac740fa29dcf28431705ce221ac261cd254ee15d1f684fb245cc72c9346c801e5b3
  | 6, 28 => 0x1a04117cc5189a73b5217605075c8539019759002c5d56a09c1049973dc70c47f2c0af751d34d5d2
  | 6, 29 => 0x77c4c13cc86c0be6bc85581de15cb0314af165dd615dc284aa76c827690d204392b1d93bc54299aa
  | 6, 30 => 0x185153005b794964f891339e43f8fb185b85685d78c91384505006a3ecb32d5e24e9e1780510650f
  | 6, 31 => 0x65eb185ea22cb3064597a4db70c982e8317a1be6f5e72c45c1cd47799cf70cc8160c51fc1943cb3
  | 6, 32 => 0x5e9f10c579399f01b4593d1360c4611545c3fddf7bc597b81916032141217b4957952e37d3c24dec
  | 6, 33 => 0x7e0f97dddf7a019140a86044714050134af1ec707d8bd4c06d210bd1e1f5741f43d8b77ccf57c819
  | 6, 34 => 0x804901b600779ff39c53390e07f881401fd7f1df130aa230be0c8bd3ecba2c1fb184507e8af7b9f9
  | 6, 35 => 0x458392f45c7e1123216c29042160bd0e50e0c592435f8810ce1ac59134a380c6010d347920242055
  | 6, 36 => 0x14067198ff25c312852939c4171d2e0e461820563912943c6d3820137a07819e6135c34c0ae814ba
  | 6, 37 => 0x6a4980e4ff131c74b07b065f31f185181702d209660f057cf54a0560c4584bd5f185c13d1365a855
  | 6, 38 => 0x4f49a8420f4a60e25060160648349039127221614e0ee830534d8bd82d3f7dc8729e0a148bd2a85f
  | 6, 39 => 0x85c657f04f160591a2162f439855540e5f441e0b218a320a141806b84cbf1a06d8490c136116949d
  | 6, 40 => 0x220432e2191ae080650f860582f5233fc504e956134ff258960e46d065513ec4d2dd1917a042b050
  | 6, 41 => 0x36cac3455b1a0c986c314445818850868814bc4831c5880c611b4c10e50a0e50671a076904d574bb
  | 6, 42 => 0x490d4204e35aa0318888874fe36c19475962dcde59c19824ff369d54cc4c18d6c774d534a1c7c07f
  | 6, 43 => 0x892113e1fc15e232562288459880902f4191045b5721f0e5415c05187871408bd370511d9c934450
  | 6, 44 => 0x3fc733a5460e44e2906d0e439894513f215429dd2dc503b06e418820c4725f4e4221547f042154bd
  | 6, 45 => 0x2805c2162a324a11ac9814c5e2b50480d1d8a4686dc8f0c8410e5b561a2857419418fb444ee89e26
  | 6, 46 => 0x4188417c5b5711d189c78b4912f456510aa14c977104d8b1533bcc30c4821044d3fc5022d498ad38
  | 6, 47 => 0x3f9d4404582559c308411644c16441664701e86d68197119958bc962c5205c4d18b98f23cc41047f
  | 6, 48 => 0x1645136d9f1857e37d39245a21b89651e13154cb184955f4478c8508083267cbd880ac2d9628c630
  | 6, 49 => 0x2a859284775414f1406b29e3a3e86b1619d782393f9477ee38380988de0d1713e8d8708d4598d233
  | 6, 50 => 0x8a170065c30e45f311a03163e62cba6dd528f4e22d17a6d5ba8f0598b22a255498ece73fc4422d49
  | 6, 51 => 0x90569171c5751c47f06c9018858cfe22c5847a3f0c468130e00651c0c8706fc61681836f04f5211a
  | 6, 52 => 0x335f91c0bd184581604e91039186432bc7b570611385372d5e0c447806311a0a790970064bd431c8
  | 6, 53 => 0x1b530110842a8b719090260a378a461d8193241975e458357a279730662332450751804d5d24b636
  | 6, 54 => 0x924586ed70135c329c5f6a8a4870612e8412d9e00e598744c97d850920ed91cef2286d68d104217b
  | 6, 55 => 0x8bd471b0761b5589344a47082281fc2dcbd391ac62155454f86004d9313e5fc591424b6a41992839
  | 6, 56 => 0x65a50138fe0e0610e5801ec31104a713dec14e4f7a8616949677c4346e4e260191044d6120c11d8a
  | 6, 57 => 0x560962bc7d32c7b9589d16d9826a5525cb74865494c981dd9b7c59a600c92606f2aa52945ef63452
  | 6, 58 => 0x96cf2206031608d0c9ac7ba5a965f96455c0e5a94605023a584f6575a0a3789fe13c6d11c552b0db
  | 6, 59 => 0x4d064ba975ad1fca38e1ee759a52e15f14144160821346b1fc4d26c5f4b90f970b629dfd
  | 7, 0 => 0x7666d9ae6c3926b9a8199a4509a0191ae6799a5f9966498c197f10f988a736058986604aa5f979fc
  | 7, 1 => 0x4f12a9ae6b9ee7a9e4199915f066789bc194a84f9de769d6749cd2a9b6729c6709bd079ba5728546
  | 7, 2 => 0x1628aa24d14a8987f0a7a226b98e873926fa1a85a12839b67ea0930a0674a027f3927e9f66d9f107
  | 7, 3 => 0xa5897a544e47c193bc6da527b2f49795e93a4a6ba46773fcb7a428f1b44fa3a832f68d9f15fa328b
  | 7, 4 => 0x41cbd2f67b43e8b36e9f3fcbd4a968a7a9d9e69ca6e9aa6661a62799905b9e66b166972f4a79a0e4
  | 7, 5 => 0x1aea013e799bea3aaaa9aa0555a2a7a9a97a8a93a952a142a4a8ce4a8aa134670066999a059a81fc
  | 7, 6 => 0x9d66b2dcbda4107abc1929c50aba97a6201ab4c929e74ab26da4c5598e931606d0668b9767aaac19
  | 7, 7 => 0x9deb89aea12f4ff16693adeb6ad67e9a674aaa60ad272acd07066b2ac6839ac590652a13cbda82b0
  | 7, 8 => 0x9dc4fb085bacec17f0195a28fa86c0ade3e4f059afebe4f0ff9a5fcaf4199ac19af264aec97aeab9
  | 7, 9 => 0xa82c2066c716dd99d0ffb1a0c39274a56852b2a39aec532546aca6b9804f1aec49aeb2064a7af2c3
  | 7, 10 => 0x51ac09aea20667c776ae5a27c222cc9de7ca2491a56cb9ae80b2ac9390a7345ddb226434689ac859
  | 7, 11 => 0xb4a70242d110692b406416c19b1cff9cd2a9cacfacaac242979ae74346819de7bb3aa4b345113e8e
  | 7, 12 => 0x9fad7b584f246ab25c19b5546246d4064d195dfc9a9dda15fc9b8bd346b33906da9c6d766a5b4e9c
  | 7, 13 => 0x9b0ffb26db142971b4199aeda2f4bda01fc2f68b13a611565706677aca5fb66b395e6eaaed82b27f
  | 7, 14 => 0xb86e02f46b41c91b110f1388a7f27a25edf47edea1068a02c5af1469c2bc9e277b7680b2a6bb7299
  | 7, 15 => 0xb1641b1c6b346e716ca115669066895a2e62f6ae064ffb96ca99ed9af26da12bcb92c7b8d46af6e2
  | 7, 16 => 0xbb0979ca01bae7e3fe6ebaabc3904fba491a4e73af2e8b5e6bb9a60a62ca2f4509f8599ae602f568
  | 7, 17 => 0xb28bda1269ab4e41bae3164412f4551412a1b60ca26aeaf295ad6e1064b716cd82f688bbeeebb6c5
  | 7, 18 => 0x41eab1aef39166d9bc6da8d46bccd11446b95ef2344fe2f6b3aec199e6f19ca8025cbdbc29997d32
  | 7, 19 => 0xad8feaacbda0e931ac50be657be2f7b62699b546a88b7346d2bd968a686d2f6e4a86f5bd298b26a1
  | 7, 20 => 0x668a9f8a73929bacd1fbf68eace57162b3066939c8979ee97adefcbedfc1b6d895eb225efa7f2bc
  | 7, 21 => 0xbf8191ac4eace779c8e4b9c96a7d07b2aa4154bd1614613ab317c59246dc7f168162b03faccb0450
  | 7, 22 => 0xb9ae1c0279af2bfacaa3b146daf27bb5819ab2a43266eaaaaebec599eacdb68bd2086db5c19bdeff
  | 7, 23 => 0x976bc16660af2ad1b6c7ae27498f0541eb3a066b1a2c73fac03929cc1041b95b8c0d07c092ab2301
  | 7, 24 => 0x9fe7313819a2265a4d1f47ec7a5ee65a30725c19a126936d68a229d066c7af2ca067069d091b2ab2
  | 7, 25 => 0x66fb9dc19ac9461b44e2f657beee816260b6e8d6e0589905097ad89f2cc3fa6d1b6f847e86b2aae
  | 7, 26 => 0x1b6dda1c4e9deff0646d6e193982897f2dbbd891b9709b38febdc58a9447c22b251aa297c519b6e9
  | 7, 27 => 0xc026b1ba729a29795e95bfaa425ec0ad04e7f257c08fe1ae9177507b3819b46574a8a15a2d12466c
  | 7, 28 => 0x9f277064ef97af4c01465a2ad13a64a9132162d916309b9419a5cef9b6740665f106c02f45829f07
  | 7, 29 => 0xa1677066e3a046b0666e2f419aca67162ad9b70b7f284a19b89b8d1bac599a019a06abc2ac40644e
  | 7, 30 => 0x41e7f9f2993bf0c0668017eea1384198cff5a283066c59fa5fa0e6a29c55b6c98b666b284bd0655f
  | 7, 31 => 0x17ed8b8afcabab29b6b1a5edbc3efd9965fa5c91c2d1f1b660c3ac49830d2292a22adf2081947e88
  | 7, 32 => 0xb1264c3677158199ac19c1eb42f699067119a507b8e6da9491980a79f310c0adb346ac97cfea2419
  | 7, 33 => 0xbf130ac660b029f1ae5795d1fb9b149f850b4201a386d4aaaa4a87664e60c4c1913f12afa64a90a7
  | 7, 34 => 0x95c5b7f290c60d89aec61b6c5b6eacc12c436c6d064bd4cab3ab458a44fe1b491c5ecac58e4b6f15
  | 7, 35 => 0xa92b6066a42dd0722b1aa92790666929cbdc667b1b6a7bceb3b084f9930b142e216e0c47c5913af3
  | 7, 36 => 0x9fec6ab4d11b6d6b0168c7ebcae15f9b6999de86c7ac2b3a74c029ac76b36e04fc704e2871baba69
  | 7, 37 => 0x80019ab52a1a31506720142ca4aa7eb02c49811fa4ca7a64324a8911da793fdd99fcbdab5469a2b7
  | 7, 38 => 0xb0cbdaa90713d3c9826fa2ca72f419064a7ac5b8326a45a27b5a04fc8acbaf458c86cab044e4a8ff
  | 7, 39 => 0x3fa6006546aa9dd9812a6e299bfec47646d066c52f674156db43ebeace93a770cb1e7795f23aea99
  | 7, 40 => 0xa926e4a86d2101957c59c9458b546b9aefbb532413cd316dfc7f14616dfc2f68598050b02779de8b
  | 7, 41 => 0xb6cffc6968296c2a106d13ec6b6d1f982cc139fc9d257247267f26613c1916314af2c0981c99aea0
  | 7, 42 => 0x7f29941c4e344bd1b68eb292a066c19f0bda005bb4419b13252f690a6ef2b1e5e3fab406568a8419
  | 7, 43 => 0xc86899dee5b0727246b7a131524671518533cecd2f6e43f8bd3fdfc066959d0fbc96e59908ab0afe
  | 7, 44 => 0xaa8b7a65d97f257b06771b6c406507b7ce4064919cc5043c4eb6e9011d2a7f2fc29ec0b1419bb0fe
  | 7, 45 => 0xca10751b0a4c0bd13b163f819806abbd2b9160bdbb2a11ae99a5d2a1ac19b6e637748a13a992f497
  | 7, 46 => 0xc0a84b0c979be81b61fcb06abaf0556e26bac1fca3b29a6e7395ece0648a34491a79b8a66993fc96
  | 7, 47 => 0xc905964e6b13ac41068da11fcb0a84b6e7c25d5f4ab19aaa60982aeaaa60a54a7212a6ab6839eac4
  | 7, 48 => 0x9e6e5b04bdab26e066babce63ada892584e3fc4ebe09113acc36e8322a724a8ffac266ad0599d419
  | 7, 49 => 0x51851a8c6b1f2cdb1050a02643fea9c88d1b0a9fb0689aaaa41615f1444fc632a066f6392a2b16d4
  | 7, 50 => 0x41ce4b9a93a26db106c506661064aa1631bab6a357e699eacbcac55a3aa4064917f091392b24a819
  | 7, 51 => 0xb354629eb32286d1b8bd1546b7f11fa2507b126db041906593b069ea3ac8066ab36e8f1bace16720
  | 7, 52 => 0x5a051ade679ad5f9cacfb22f4393042472c9cdb8a80ffa6e693fe6a76497aaeb0c32843fc191b4bd
  | 7, 53 => 0x984587f019a1a63adea4ab032af2012f532992ab982c49eea0aa8b1b9e95a972d246579ec19af262
  | 7, 54 => 0x2f6ca208191bae6a105b1b44fb11fc9c84e51aa9c7ac73fe84b6455a26c2392e7766774f2ab99f00
  | 7, 55 => 0x9bed59b8a73906dcac19a5684b86f83fee5ae92a20a8fc7e7b13a7083058a42adb94a7138ffad15c
  | 7, 56 => 0x66b4bd68da26699e5fc57c913fae2a1e820666e064a517f0a066e4b08fe9a6e6bf71ab98bd41c4e
  | 7, 57 => 0x13cbda8280a63241b4a7a5a63c9d2a9926ea2260ba868162ab44ea0b9aa2cbad8a2679a62d5a2695
  | 7, 58 => 0x1629341ee69b44f39262bb082a0d68a65461df2397ee5b1c4e24419138bdab6609b8ff5a2d9baa89
  | 7, 59 => 0x9e2ab9b6dfa8e6b141687f32fa26ab9ecfebf2de140ffa1a719eaa2ab2f02581997ece2f5fc518bd
  | 7, 60 => 0x666daa907a16be142e3aac97bc330164a7064199a04fb24193bc589b667a8a995a2fcc90199bc6d
  | 7, 61 => 0x166fdb10ffc7c502f6733252a3fd1f106dbaaafcade6741d469ec559a1d99dc53caa9aa427e2aa7f
  | 7, 62 => 0x2f663aded7a546b39299cc9c93fee7726b32f491a7e88a9050a05464aaea13b319e68eb9a6b1ae77
  | 7, 63 => 0xa61fcad2d80646b246c0c06a41b4199e6dc154592c4e4a9a88a8ac29a6a898268a067706669a0ed0
  | 7, 64 => 0xbcce49dc4e99e6caaa60518ffc66f341c829dcbda22aa2f46b16ece156e6aae5798292b9a7651a98
  | 7, 65 => 0xadd467f277b62be832c19eeb4a79071b5686e29025c4eb16c113a879a6deb9891a22af1ae8241ec1
  | 7, 66 => 0x392871f2c541ec29ac4f95ef847ece2df00a2c507f055a426ea9298b52699926ba367aba2607f25f
  | 7, 67 => 0x29e84b2a7b9de7ca2146b42809ad079a2adadc6d97e0c9844faeac2b445064ebc1a15fc8b33b0419
  | 7, 68 => 0xb652a065307f0bd9a6cf16d68c3a60add2a9ac971669bb294615a778326bb02ae3ff00390d106734
  | 7, 69 => 0xa927a22a60246db9a2a59c4d199d2aa12669f0c9a2d2ab9491064978fa6da4ac12f6a99cb209eeb7
  | 7, 70 => 0x25c19cb68bb6cfe13ec541c410653c390bda066043efc9fb00392de162886e2647f055a2684b0268
  | 7, 71 => 0x2627f3fc6b22b2c99dfc830a79c2dd065fc06432247175a288166c595d68a5ab2bec19a26a01b6f5
  | 7, 72 => 0xa0856c8c19b11689e31b95c4fb726f3ee61294a11566c9a6aea126ea4d079e6bc519b8b7e014c0bd
  | 7, 73 => 0x3fa90a0eda16e909d096992805a307b12612f676adc91831b8142c556c41ab2ab1ae3e22afbb6272
  | 7, 74 => 0x57f16ac8ee0649716289af06ba4314c0ae63f819ba67f390199bebcbace456d2a067009ae77a4d1f
  | 7, 75 => 0x5a2a1a34fec86b77f2c2b2ace4aae213ab2b6efb98050c408ab2a9a9ae57a64199ed462f4194aae3
  | 7, 76 => 0x192944aaa406496b6c4ea206db3ab8138d122b102945fae55f41d46bb26636e6f246a32f6a141efb
  | 7, 77 => 0xa3b20a76e695d07b16944aab3ba4b7a2ee6b1674ade6f1aeaa2f66051adbcd459b02c2346ab9acbd
  | 7, 78 => 0xbcb1022af7bf96897a6ca0eb3138bd9ea7e9bc6bad28e4a8bdb46849f0eecaa6122ac4a841983273
  | 7, 79 => 0x3268134458b16c2b960cb10bd064fea0c6e9dc1936ec4b3e7695ebeacd2a1b4bda6e63af2daab907
  | 7, 80 => 0xad051a2aae16c4eaf1ed57ea3b166395ed8b1cbd2f46db1263c968b066611a2bc3fc919860ccdab4
  | 7, 81 => 0x651f1af37b469041ec7c04bdb06e695d68cceb525c19a3a7f1b455c22ce1b66c7260c518ffb32c7
  | 7, 82 => 0x6507ae7159be731baa5c395fba4a74ab099a6aca6d077f107a5419ab2d5abab2ca2a1a3b1ea8e57
  | 7, 83 => 0xce5fc2f65f1ae579ced59af1057c91a106d9767fce270b6f21a2264b08bd4f06857edbb14580666e
  | 7, 84 => 0x95e77a0a84142c541e6da765f1404e7f28abb2635a0503f92aaf946b3aaeb759313a80a0ec04c2db
  | 7, 85 => 0x346e5166d847efd992ec9be64c5ca5c28192f49613e6f9c819aacbdae48aa52fdbb0a7a6c199cb09
  | 7, 86 => 0xb1685aac19106a3a0c6db06830665fb4a6320a79b10fe7744eb7019cb27e3fe73245d91666f9b6a3
  | 7, 87 => 0xabede3fe57b62aa29f2ba22019dd460665da2eb495c5f9baa0830ff14cbda56eb138d1a267eb9ac4
  | 7, 88 => 0x663ea64190644f140fea38fbaa6b695efda5b0b1568e9bb29c630d1626e3feaeb012aa0019ace88
  | 7, 89 => 0xaf2b7aacff990fe140192f680a0efbb8c559baa3ad507ade5f7f2a3b415faa260a54bd064ffaea79
  | 7, 90 => 0xbf27e16488ac66eb38bdb1edb228c9a4f245a04f98a807f0bdcbafb97d1f6e313156a341f2006729
  | 7, 91 => 0x34676066db4aa90518a729c5098ec8b3b0c9cdfcc0eca95dd9296731ae6dae419a386bb96579b5c9
  | 7, 92 => 0xb3419162a44a96841f1a9a6fb41d07066c395e7e3fa617f019a3a7295e6da3c19064a799cfeaced0
  | 7, 93 => 0x1b546ade7cb1a6d066abb1019210e4c027a9f84eb51fcae0193fea4be858a066ba8419066f722859
  | 7, 94 => 0xc784fab6e6b1dfc518ffa4e8ec02c49ba74392619b891a4019a92e641c199e4589aeb306468a7263
  | 7, 95 => 0x1b69aa5adba5aba7f280ce819a56afab4bd7f27c3ff189ee5f228559e4d89d2cb140ff41e875a263
  | 7, 96 => 0x9b897cec4f22a649b8197f0a1a65c9066ff98300392a2cacff9be753fa734ab0206699a4cfe162cc
  | 7, 97 => 0xa5a80106c59825f9b95f7f25f9a46d98c557f2794c1fc106bfb966d29ce4154ffa4c19a1f289bb12
  | 7, 98 => 0xa741ec41b6975a2601628e2f6574aa7eabb03c4d2a9ba802f4bda24bd
  | 8, 0 => 0xc3f1cd1cbd1b73bd1b45d128ccff3ecec6dd0f11cfb429eb41c3f40cff3dcf891cf491cf27aa3019
  | 8, 1 => 0xd033cd1e7a1b744cf52a9eb4ad1f11b94bdc473fd2568d0744cff3ccef45d233ecf27ad0340d0019
  | 8, 2 => 0xd233ec473ecff411b7489eb45cfc19b9507cf3442f73dd333d9ea7ac3cbdcfb1ca328cd073cd2d07
  | 8, 3 => 0xd30bda873f518bdc3c6dd3345067422f6f1d034ad1f44cfd072f711d34199e891d2419518bdd2b47
  | 8, 4 => 0x4ab4b5a34c9dc6dc4742d0491a6cbdcff0fd23401b4190668bd268cc3ef1c4677d274d0673f9eb48
  | 8, 5 => 0xa6e7ad052a2f74cc4419cf749bc5fcd00bda334ccfcbd06747cf74dd333ca2c19d0419c3f11cef3e
  | 8, 6 => 0xd2b47d34192467acf7110667a2f69bd29fcd3019a6f3cd0b4141f49d2748c3f3ea3342d073bd1c4e
  | 8, 7 => 0x13b482f74cd2b46c3f45a37477f0192f6a1d028d2f742067412f68dd373e2474b9eb3e4ab4cd3347
  | 8, 8 => 0xcfb3cb9747d10bdd1711d1f45d0348c3e7aa3348d0340cf347c728dcfb3cd133cd0b41d0819d0419
  | 8, 9 => 0xa333ccff45a6f3fd333ccff3ed0107a367ac70bdd1f46c728ccf69bd106da33430652aa3311d24bd
  | 8, 10 => 0xcff40d3342d1741d034bd2677d171cc470fd1419a37472f74bd1d68a6f40cef3fd028dd24bdc467a
  | 8, 11 => 0xcee8dd0b41a368cbc6f17f019a2f1141f0fd2a8cd233fd334d9dc6d2f7412f73f5a28cc468da30bd
  | 8, 12 => 0xcfb4cc727ad1311a8742bc74c518bdc7311cf69bcff117f146a312a0674bc452a06711c730fd074b
  | 8, 13 => 0xd2f4cd2f11d10bdcff4506744d3740d1a7aa871cc474ba6f3bd2743cfe8c067492f73f4ab110673f
  | 8, 14 => 0xd00192f6f1067459eb3e1b743d1b3fd334cd1f40d0f3e9e819c733bbc491cfb3ed0f41d327a2473c
  | 8, 15 => 0x64bdd0cbda3019bc74dcf84ecf019c3f44cf0bd065fccf019cf019d1f4ad1ef19eb41cff46d0b41
  | 8, 16 => 0xcef46a367ad1b3c2f4bdbc73bcfb43c3f43b973e2f7472f74a9eb42cfb3ed1b4ad1f11cf419cff3b
  | 8, 17 => 0x9eb4c067455a28dd128cd1819cf34ad1f409eb4b41cbdbc73b0646dd30bd9eb3cd2f3cd031cc4747
  | 8, 18 => 0xd0f469eb4ca316806711d1b412f419cfb4ad1f40518bda374bd2b45d1f48d0491cef3da3107a6e7a
  | 8, 19 => 0x2f746d2b474ab11d274324507d0f4da33412f73fcfb411b68b2f73f7f28cc71462f74ad1ee5a6f4c
  | 8, 20 => 0x13b4da3347cff4041dfcd1a7ad368cd0743c70bdcfc6da6f4c2f711cfb3ca868cc73112f68cd1f40
  | 8, 21 => 0x13a9bd246d06419a2dfccf33ea368ccf742d0677cf019d10910669bd06f17f341d2c4e064bdd2e9b
  | 8, 22 => 0xcec91cf34da6f4d2474ccfc192f68da333ed0344d034d0652a1b67acf74c
  | 9, 0 => 0x2f491244912446d2446d244912446d2f46d1b4911b4911b4bd1b46d2f46d1b46d1b491
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 5 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 6 => checkCutEntry dom_53 roots_53 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 185 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 185 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1468 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 1456 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1468 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432))) (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split z6_496 (range_split z6_512 z6_528)))) (range_split (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split z6_592 (range_split z6_608 z6_624))) (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split z6_688 (range_split z6_704 z6_720)))))) (range_split (range_split (range_split (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800))) (range_split (range_split z6_816 (range_split z6_832 z6_848)) (range_split z6_864 (range_split z6_880 z6_896)))) (range_split (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992))) (range_split (range_split z6_1008 (range_split z6_1024 z6_1040)) (range_split z6_1056 (range_split z6_1072 z6_1088))))) (range_split (range_split (range_split (range_split z6_1104 z6_1120) (range_split z6_1136 (range_split z6_1152 z6_1168))) (range_split (range_split z6_1184 (range_split z6_1200 z6_1216)) (range_split z6_1232 (range_split z6_1248 z6_1264)))) (range_split (range_split (range_split z6_1280 (range_split z6_1296 z6_1312)) (range_split z6_1328 (range_split z6_1344 z6_1360))) (range_split (range_split z6_1376 (range_split z6_1392 z6_1408)) (range_split z6_1424 (range_split z6_1440 z6_1456)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1498 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 1488 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1498 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736)))))) (range_split (range_split (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 (range_split z7_848 z7_864)) (range_split z7_880 (range_split z7_896 z7_912)))) (range_split (range_split (range_split z7_928 (range_split z7_944 z7_960)) (range_split z7_976 (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 (range_split z7_1040 z7_1056)) (range_split z7_1072 (range_split z7_1088 z7_1104))))) (range_split (range_split (range_split (range_split z7_1120 (range_split z7_1136 z7_1152)) (range_split z7_1168 (range_split z7_1184 z7_1200))) (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split z7_1264 (range_split z7_1280 z7_1296)))) (range_split (range_split (range_split z7_1312 (range_split z7_1328 z7_1344)) (range_split z7_1360 (range_split z7_1376 z7_1392))) (range_split (range_split z7_1408 (range_split z7_1424 z7_1440)) (range_split z7_1456 (range_split z7_1472 z7_1488)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 274 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 272 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 274 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 19 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 19 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (57473882254880800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126389__k11_aux

theorem PEqualNP.Outside.V_meta_126389__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57473882254880800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57473882254880800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126389__k11_aux.upper, PEqualNP.Outside.V_meta_126389__k11_aux.lower⟩
