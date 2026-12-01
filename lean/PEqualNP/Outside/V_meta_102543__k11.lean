import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102543__k11_aux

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

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xecc0ecc000000000ecc0ecc000000000ecc0ecc000000000ecc0ecc000000000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xffa0ffa0ffa0ffa0a000a00000000000ffa0ffa0ffa0ffa0a000a00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffecc000000000ffffecc000000000ffffecc000000000ffffecc000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffe0ffe0ffa0ffa0ecc0ecc000000000ffe0ffe0ffa0ffa0ecc0ecc000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffe0e0ffffa0a0ffffc0c000000000ffffe0e0ffffa0a0ffffc0c000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffa0ffffffa0ffffa00000000000ffffffa0ffffffa0ffffa00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffc0ffffff00ffffccc000000000ffffffc0ffffff00ffffccc000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffe0ffffffa0ffffecc000000000ffffffe0ffffffa0ffffecc000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_47
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (10, 42), (11, 43), (13, 45), (14, 46), (15, 47), (34, 38), (34, 42), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46)]
def r1sG : List Nat := [6, 7, 10, 11, 13, 14, 15, 34, 34, 35, 35, 36, 37, 37, 40, 41, 41, 44, 44]
def r2sG : List Nat := [38, 39, 42, 43, 45, 46, 47, 38, 42, 39, 43, 38, 39, 45, 42, 43, 45, 45, 46]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [40832944908838, 45230924310058]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff000000ff00f0f00000f0f0cccc0000ccccaaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80f80f98e1cc03f79b65a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffcaf9cebce6ff7bb65a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_109
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 76), (13, 45), (13, 77), (37, 45), (37, 101), (40, 104), (41, 45), (41, 105), (44, 45), (44, 108), (64, 72), (65, 69), (65, 73), (68, 69), (68, 76), (96, 104), (97, 101), (97, 105), (100, 101), (100, 108)]
def r1sG : List Nat := [5, 8, 9, 12, 13, 13, 37, 37, 40, 41, 41, 44, 44, 64, 65, 65, 68, 68, 96, 97, 97, 100, 100]
def r2sG : List Nat := [69, 72, 73, 76, 45, 77, 45, 101, 104, 45, 105, 45, 108, 72, 69, 73, 69, 76, 104, 101, 105, 101, 108]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [106829345277256, 106709153302597]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa846655c
  | 5, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c2222000022220000222200002222cccc000000000000cccc000000033000000330000003300000033008080000080800000808000008083333000033330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x318c7c98c6f5f83f80007cf800078ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ad7cb9cef5f83fa15afdf94a578fff5af
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 6 := S_109.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 32, 48)] (by decide +kernel) (by decide +kernel) low_47

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (34, 38), (34, 42), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (37, 101), (40, 42), (40, 104), (41, 43), (41, 45), (41, 105), (44, 45), (44, 46), (44, 108), (64, 72), (65, 69), (65, 73), (66, 74), (67, 71), (67, 75), (68, 69), (68, 76), (70, 71), (70, 78), (70, 102), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107), (100, 101), (100, 102), (100, 108)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 34, 34, 35, 35, 36, 37, 37, 37, 40, 40, 41, 41, 41, 44, 44, 44, 64, 65, 65, 66, 67, 67, 68, 68, 70, 70, 70, 96, 97, 97, 98, 98, 99, 99, 100, 100, 100]
def r2sG : List Nat := [69, 38, 39, 71, 72, 73, 42, 74, 43, 75, 76, 45, 77, 46, 78, 47, 79, 38, 42, 39, 43, 38, 39, 45, 101, 42, 104, 43, 45, 105, 45, 46, 108, 72, 69, 73, 74, 71, 75, 69, 76, 71, 78, 102, 104, 101, 105, 102, 106, 103, 107, 101, 102, 108]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [45505802217002, 77030979618885, 108917252573226, 48804404210470, 45240553981997, 77030862177608, 48444115068461]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 6
  | 6 => 65
  | 7 => 34
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd8d1556aa364bf225a348f5e3d57389635997e8603a65836
  | 6, 0 => 0xf64668b1f51cb83ff0db5112ed55185de7ae1ed4e6bb5d6cdffc7207dea63e87d4bb51d0d3ebc1ead2a9f7f4d28dd89ccf9f697ec5c33eadc522ccacc0ae6bb0c03ef3ceb187ec04b0028674af90dfbead1638eda7de80e09d880c339cc53eab9bce82d49a9053da9a70998698c8abe88e5fe969887b281587f61f4582a6b87178edba6975e6d6c4716b2c8a704ef00d6bd497416b3a1d105e5363c95c8c93235b2ea9d557fb54d9568801c55619d6d84f1df9b84a9106df4a0926bb4a018b9749331d9141f785613de918e43d226d7435f5d5c82c92a7902c116111268357e71a971b4c1700baa211ebe7a511d6fcd10f7534950ac5d45908037a6b05052e5e
  | 6, 1 => 0xfa746c4a
  | 7, 0 => 0xee17d85bebaa5577c63cd4e3c522ccacc224757bb1606fc2b0028674ad042f43acb924e5a54a46d9a3f1d6579ce335268425b93b825c72ab8166842f7ef30aa07974cc85796ac1ab6f7009996bd4974164cd913457a7aa6b552177dd4ec968ed4d5615d9459ad36639b575da36d61ca92c92a79027bad6fd277dd4931a971b4c0ff5fcaa0bb7c113
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccc00000ccc00000ccc00000ccc0f0f00000f0f00000f0f000000000aaaa0000aaaa0000aaaa0000aaaaff000000ff000000ff000000ff00f0f0000000000000f0f000000000cccc000000000000cccc00000000a0a00000a0a00000a0a00000a0a0ffff0000ffff0000000000000000
  | 0, 1 => 0xf0f00000f0f00000f0f00000f0f00000000ffff000000000000fffffff0000000000000fff000000000cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa00000000ff000000ff000000ff0000000000f0f00000f0f00000f0f00000f0f0ffff000000000000ffff00000000
  | 0, 2 => 0xafaf0000afaf0000afaf0000afafff00000000000000ff0000000000ffcc000000000000ffcc0000000000ff000000ff000000ff000000ffffff0000f0f00000ffff0000f0f0a8a80000a8a80000a8a80000a8a8ffa00000ffa00000ffa00000ffa0fcfc000000000000fcfc00000000
  | 0, 3 => 0x5050000050500000505000005050fafa0000fafa0000fafa0000fafa3333000033330000333300003333aaaa000000000000aaaa000000005555000055550000555500005555aaaa0000aaaa0000a0a00000a0a05f5f00005f5f00005f5f00005f5f0000000000000000ffff0000ffff
  | 0, 4 => 0xffff0000aaaa0000ffff0000aaaaffaa0000ffaa0000ffaa0000ffaaaa000000aa000000aa000000aa00ffff0000ffff0000ffff00000000cccc0000ffff0000cccc0000ffffaaa00000aaa00000aaa00000aaa0fff00000fff00000fff00000fff0f0000000f0000000f0000000f000
  | 0, 5 => 0xffff0000cccc0000ffff0000ccccaaaa0000a0a00000aaaa0000a0a0eeee000000000000eeee00000000aaaa0000aaaa0000aa000000aa00f0f00000a0a00000f0f00000a0a0ffff0000ff000000ffff0000ff00e0e00000e0e00000e0e00000e0e03333000000000000333300000000
  | 0, 6 => 0xffff0000ffff0000cccc0000ccccffcc0000ffcc0000ffcc0000ffccffff0000ffff0000f0f00000f0f0eeee0000eeee0000eeee0000eeeeffff0000ffff0000ff000000ff00ffff0000ffff0000aaaa0000aaaafcfc0000fcfc0000fcfc0000fcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x34430101442422c052890850148107040510608501440c20405
  | 6, 0, 0 => 0x810c6cf018020424c6806008109319018060810c14f600810c5cf01802093055006004589085018054424c140600810c14f018024c154380600424214e01804c40cc1406008109312018844424c0407004409305018010c14f3806
  | 6, 0, 1 => 0x8109322018022180c140600810931f0180209301500600424c14e0180204242040600810c04f018020915d500600824c6d4018020478c040600810330101802042426c06018209305518020415d3c0601820424215801090857006
  | 6, 0, 2 => 0x81293050180204245a00600810931b0180109301380600828930501809c424c70060081098c5018020424c5c0600424574e018022624c940600424c6ce01809042421406018109305398020418c140600426314e018022110c0406
  | 6, 0, 3 => 0x810930b0180204241740600810932e0180109b4c140601820424c058020424cb0060081096dd0180204acc140602a589305018060810915d6008242154018060810931b600d109305018020c14f500600810930101802040853c06
  | 6, 0, 4 => 0x1090c21406
  | 7, 0, 0 => 0x23210930501c0109305380620424c14e01c8109331140720424c14f01c811e24c140720424330501c813024c140722610930501c8109305940700824c15401aa20424c140700810908501802043053c0620426030501ef20424c1407
  | 7, 0, 1 => 0x23510930501c020424c040620424c14101c0204245740600810931b01881093056c07204d0930501c8109ccc140701820424c1588109305700720424c15401e720424c1407008109305018811624c140722110930501d320424c1407
  | 7, 0, 2 => 0x20427630501e420424c1407
  | 8, 0, 0 => 0x20424c1406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x380000078f3b80f81c1e000001981b0e7666cb400001fe01fff0e000070780000078000001e000000000007066037ffffe00000000
  | 0, 1 => 0x1fc1f8f8780fc000ffe0001ffffe00007ff80000078e70001fe3ce1981b0e760000000001fe000000e03e070787f03fff001fffe0000
  | 0, 2 => 0x1fc1f8ff7e6ff400001fe0000001e0007f8780003ffffe01fe000ffffe07fffff03c6006001d99b0d000007ff07fff7f8001c1fe0000
  | 0, 3 => 0xe03e070081900be6fedf9f9ff2fe1c63fff8070c46600039d80000e67e4f189993486606c01c1980dfffffff8f99fc800001ffffffff
  | 0, 4 => 0xffc1b7fffe6cb46606dffd9fffd000000e0066c83ffffffffe00001e3ff8007ffffc0000039c19b2de03e07ff87fffc00001c001fc00
  | 0, 5 => 0xfff9c7ffff8f386600039d9980d1f8000e77800006606c38019b20e0000707866037ff001fffffff00038000707e03f87001ffe00000
  | 0, 6 => 0x3ffffe001fe3ce1e39c7f87ffffbfffffc1e1fc0f1fb9f0e77fefbfffffffe01fff0fffff8e7666cb7f8ff1c1ffffcf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5e39c229ff8f3baafa5d1ebfc0f398bb1e7666cb65555bfe95fff0eaa00747aaa019788008a7ea146288a9147266037fffff250156b9
  | 0, 1 => 0x154168b8500fc0007fe000156b9ffe007fffaa51978e708a7fe3ce398bb1e7666cb65555bfe95fff0eabe9747aff03fff801fffea946
  | 0, 2 => 0x3dcbf9ff766ff655001fe94a940df6007fbfaa519aaaa4016a000ffffe97fffff53ce22e459d99b0dbddfffff77fff7fa801dbfea946
  | 0, 3 => 0xc234060089900beefedf9fbff2fa1c63dd60070c4e600079d88904c6744e18999348e62ec71c99a2dd7756eb8d99fc800000dafea946
  | 0, 4 => 0xffebb7fffeedbef77ffffddfffd110121e2466c83fffffffffffff5e3ffa29ffdffce62ec79d99b2dfffffffffffffe00501d081fc00
  | 0, 5 => 0xfff9c7ffffaf38e62a479d9990d7fa003effaa518e62ec79919b29eaaa9747aee03fffd5bfffffff66aba9347afe03e8700175800800
  | 0, 6 => 0x3fffffaf7ff7ffdf7deffbfffffbffffff5ebfebf7fbbf3efffefbffffffff95fff9fffffdf7677ef7faff5dbffffcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 55 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 55 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 55 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 55 then wireAt i else 0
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
  | 6 => 24
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe7b38d80e5f9c30fb8d61784b1606fc2a5a6347da3f1d6579fea3988995f5a8e8166842f71347ed76c4e00b05cd0be0a4f1066ed4b6feba8468b0630459a9f6644fa0ee93bb6c6f534254caa277dd493180cbea81762f54805d6469303679b17
  | 7, 0 => 0xfca45aa7e50ac2afd9e66a7cc853e5fac742b86298d72b3f96692c988d034d132e54f183204bc7c71c7fdeee
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2008000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0xa8aa08aaaa4
  | 7, 0 => 0x20a288
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 65 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 65 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 34 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 34 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 9 := S_111.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 48), (33, 49), (34, 38), (34, 50), (35, 39), (35, 51), (36, 38), (36, 52), (37, 39), (37, 53), (37, 101), (64, 80), (65, 69), (65, 81), (66, 82), (67, 71), (67, 83), (68, 69), (68, 84), (70, 71), (70, 86), (70, 102), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115), (100, 101), (100, 102), (100, 116)]
def r1sG : List Nat := [5, 6, 7, 7, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 37, 64, 65, 65, 66, 67, 67, 68, 68, 70, 70, 70, 96, 97, 97, 98, 98, 99, 99, 100, 100, 100]
def r2sG : List Nat := [69, 38, 39, 71, 48, 80, 49, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 48, 49, 38, 50, 39, 51, 38, 52, 39, 53, 101, 80, 69, 81, 82, 71, 83, 69, 84, 71, 86, 102, 112, 101, 113, 102, 114, 103, 115, 101, 102, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [108951612313648, 108951060688976, 40781891391536]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc007ff0000000000000ffff0e03e07c0ff00f1e39c03cf0f0e1981b732ccccdfffff80000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe007ff5555695556aabffff0eabe97d4ff00f5e39c17cf0f0e398bb732ccccdfffffc00aaaa9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 76), (13, 45), (13, 77), (16, 48), (16, 80), (17, 49), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 48), (33, 49), (36, 52), (37, 45), (37, 53), (37, 101), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (44, 45), (44, 60), (44, 108), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (68, 69), (68, 76), (68, 84), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (100, 101), (100, 108), (100, 116)]
def r1sG : List Nat := [5, 8, 9, 12, 13, 13, 16, 16, 17, 17, 20, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 37, 37, 37, 40, 40, 41, 41, 41, 44, 44, 44, 64, 64, 65, 65, 65, 68, 68, 68, 96, 96, 97, 97, 97, 100, 100, 100]
def r2sG : List Nat := [69, 72, 73, 76, 45, 77, 48, 80, 49, 81, 52, 84, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 48, 49, 52, 45, 53, 101, 56, 104, 45, 57, 105, 45, 60, 108, 72, 80, 69, 73, 81, 69, 76, 84, 104, 112, 101, 105, 113, 101, 108, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [106829345277256, 106777874542672, 106777807237200, 71593500698693, 110072045585736, 45240522459181]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 5
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x6a98d734564c64574812b41b350271b327e37cc4
  | 6, 0 => 0xce189fc0ab927ca798823a3f8b634550606071c43d85d3a8328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccf3333333333333333333333300000000cc00cc00cc00cc00cc00cc00cc00cc033333333000000003333333300000000cccc0000cccc0000cccc0000cccc0002020202020202020202020202020202000cc00cc00cc00cc00cc00cc00cc00cf3333333333333330000000000000000
  | 0, 1 => 0x22222222222222222222222222222222c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c1111111111111111111111111111111100000000cccccccc00000000cccccccd3131313131313131313131313131313
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x352905435805743525635205432105
  | 6, 0, 0 => 0x35bc9067435bc6635bc0643bc1060435205435c206435ba06
  | 7, 0, 0 => 0x435bc06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffffc000000000ff03fc03eff00fffc0000000000003fffc0000000e303031ffff00fc03fc1ffff000000000
  | 0, 1 => 0x1c1c1ceb33335e0e0e0f3c3c39e3e3e314cccca00ff0003fffffffffff1cfcfce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d7d55550fffffffffffff4949ff23fc03eff00fffd555509292495ffffc0242424e303031b6b600dc03fc1ffff9282aaaaf
  | 0, 1 => 0x3c3c3ceb33335e4e4e4f3c3c39c3c3c314cccca00ff0002aaaafdbdbdb1cfcfce
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 5 => 3
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7292593128ea9ddf1815b1b2
  | 6, 0 => 0xd61221bdc3e03a508c6a666b159f1e9e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 38), (8, 72), (10, 42), (10, 74), (12, 76), (14, 46), (14, 78), (16, 48), (16, 80), (18, 50), (18, 82), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (34, 38), (34, 42), (34, 50), (36, 38), (36, 52), (40, 42), (40, 56), (40, 104), (44, 46), (44, 60), (44, 108), (64, 72), (64, 80), (66, 74), (66, 82), (68, 76), (68, 84), (70, 78), (70, 86), (70, 102), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [6, 8, 10, 10, 12, 14, 14, 16, 16, 18, 18, 20, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 34, 34, 36, 36, 40, 40, 40, 44, 44, 44, 64, 64, 66, 66, 68, 68, 70, 70, 70, 96, 96, 98, 98, 98, 100, 100, 100]
def r2sG : List Nat := [38, 72, 42, 74, 76, 46, 78, 48, 80, 50, 82, 52, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 48, 38, 42, 50, 38, 52, 42, 56, 104, 46, 60, 108, 72, 80, 74, 82, 76, 84, 78, 86, 102, 104, 112, 102, 106, 114, 102, 108, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [77095405891664, 107882165454890]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff007ff80000000000007fff8000007e07f807ee0f87187878711ce600766666dffff800000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff807ffaaaaa59255254ffff80492afe27f807ee4f87197878713ce612f66666dffffc8055555a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 52), (37, 39), (37, 45), (37, 53), (37, 101), (40, 42), (40, 56), (40, 104), (41, 43), (41, 45), (41, 57), (41, 105), (44, 45), (44, 46), (44, 60), (44, 108), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (68, 69), (68, 76), (68, 84), (70, 71), (70, 78), (70, 86), (70, 102), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 34, 35, 35, 35, 36, 36, 37, 37, 37, 37, 40, 40, 40, 41, 41, 41, 41, 44, 44, 44, 44, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 68, 68, 68, 70, 70, 70, 70, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99, 100, 100, 100, 100]
def r2sG : List Nat := [69, 38, 39, 71, 72, 73, 42, 74, 43, 75, 76, 45, 77, 46, 78, 47, 79, 48, 80, 49, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 49, 38, 42, 50, 39, 43, 51, 38, 52, 39, 45, 53, 101, 42, 56, 104, 43, 45, 57, 105, 45, 46, 60, 108, 72, 80, 69, 73, 81, 74, 82, 71, 75, 83, 69, 76, 84, 71, 78, 86, 102, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115, 101, 102, 108, 116]
def mpG : Nat := 0x3ffffffffffffffffffffffffff
def pool6G : List Nat := [45505805888872, 107847805718576, 77099699095623, 40832944908838, 108985420427344, 48538604357677, 48512834545197, 45506858731562, 107941808909094, 45240553981997, 110127880160584, 48499950495280, 108985972049962]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 21
  | 7 => 457
  | 8 => 460
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf8db7719
  | 6, 0 => 0xfa25388df71a9564df4548b4dc5615ced45c0f89d12d4ba0c702c11fb96108cf8b72df237e6888d86381bdd35e0cd01e591270ca55a9dadd50eb79114dbc22b94a219f00386e5ce630d6b87e2c0753bf17f6bf5a
  | 7, 0 => 0x252993fe24f5f74b23dc85f72304fb0d22ee04ba2273fc40226f8be62169b05720ae554020a9d5a3208cfc252014f6c61f53d4e01f055ef91ed15e401df8bd821d9d66c01d0e8a871cadccc41b41a32a1aa030a61a8ed1bd19edad7f1874ded0179f56e0175808f016954539166030cc165248d91605137715e1007b153e33c314e9bf2214bc4ede14a2713214039190137d159a1105c6a51101aadf10c2f5050fd4a5750e41ea2f0bda75390b37ca880a43a2c809e8b8d7090bc326089a90f1080ed280080399df07b3f6a5077c0398076ca8b507689f9506702c4b0650a42c04c274a203afe77802d6b59702af43b60218019b01d9bbc600e34541008cadbf
  | 7, 1 => 0x496638ed495d7fa1492d725748eba98648d1af4746dbfe3246a3a0ee463433174574402344a83e89446036eb43f9addb434e2aa4428bfec140c821be4062af3140383abf3f61959f3f0ca2f23c323fe83c2e3a943b56b80b3a67699539b52a9d3853108736ae23583675ac15366f70bd3652973f35e429ae352f18a333a2557d32efd1de321b92e73204fa4d31cb1f3230c187483056d5992fce003c2f2ce4cc2dcef4e22d9f33e42d62ead42cc663a72c5b9b5e2be875e42b4fb9e82a9d14172a994cca2a96d1fd29e3487529872c7129689b0728e7344628727a4428124cda27c49a3a274327e326bde4b62650a4c82604191425c807b9254d36b025463403
  | 7, 2 => 0x705096566dbdcfcb6cf2899a6cdea6076bdbbe3f6bc734426b828e3b6b34f9f169840b4f67f50e07678286006566451d6522b22b64d2b61a647e4f74642b931f63794d0762d1bbfe61d13c4460ad96c65f7e12cc5ef28c9d5e849fe05e0501665de5ef405d6411ef5c9bc5635c8581a55bf9ce315bb1c78d5bac8a5f5b5bdba75b0e71645a5319465a25d20557896fd0577cac4656d087e556b3e7e0563011c75627727b55e5b3735566d9d9546c810053fe5022533d8a495283bea7522f72ed51f7db0251f3d5ae51bceae6512fad3350ffbcde50163bdf4f27baa24e50438c4d3320ad4cdeec904c8d340f4ba9c4c84b95ee124af6c6034add0e754abd1714
  | 7, 3 => 0x9a63a1d99a3d755e9a091a5599f0740999d39a8b993a6305980233ce97bb0c79979656a293dbdd18928f374991d10b01910866ae90faa9728f1c361b8d55ab458cd964bb8c31d0388bb347378b7232308abe55c88ab5742a89e3b782884a06e787e6404787629a4686a57798868e9052860a47fc8493198883fff40483fc51d983d55b4e8395fa128338b34d82af60f17f7740317ebd748f7eb5b3787e61588b7e5e499c7e36f1407e1641fe7e0913087ded75287bf5e21c7b3cfa317b205a2c7acfe91f78975718786ac26e7713c9a1768628ac76547652760eb67b758401bd7567283f750cc31e7217918371b63866719cff2c70dfdc7e70d40c7e708c04e0
  | 7, 4 => 0xbf7ad17dbf3e9b05bda6d551bd816734bd2f0dafbcf52ed7bb8b5491baa00935b90213d8b9012b50b7abe818b72f2cf1b7103733b62f0854b61d94e1b578de4eb574d8fab56d9259b33107d2b3296dc5b2df2d80b2de4f3db2ab907ab2a1d77eb1d82ae6b18082f6b10fec96b03607c1afe89d7eafa095e0af7c2f46af48b1b9af2f0684af2ac814aec2a81dad3a037dac65e7a8ac52b293aafa63baaa95e791aa1d5a1ca9be5ca7a9497ebba8375a8ea73ee2d2a6c8dad4a6971700a5ecd2b1a5df2d46a586cc79a458f83ba2cdcad7a249654ba0aa04589e57715f9d805d989d1992669d0baa739cc33aea9c542b6c9b875ffd9b0e5f319a9a9c9d9a8db0ae
  | 7, 5 => 0xdd23b78ddc3e8f5edc203b73dc198727dc185a64db8b9fa6db8828b0db424db0db12bdacdb125583dae8fa02da89dfb6da600f6bd9c529f5d7d4ee3dd74b9fccd72631afd6e6c563d6cf9d79d69e9c4fd69cffafd67945fdd4a27a0dd4550fcad40d082cd3984e2ad2f4a8c9d2f06e18d25ed2d9d1b788efd17678aed14c61b5d0a2f2eccfb91ec9cd88a925cd2dcdf1ccd5d24dccab5ddbcc88d239cbedf5bbcb761153cb03894cc952a32ec945605bc8ef08dfc8a7baefc8677298c861f688c5c6048cc5ba0898c56630fac506b13dc43be9b6c3d239f0c2dfd697c1ef4465c1e6d52bc18604b2c16ce0f6c1609695c0c99b53c05b82abbffdfc29bf83f7c1
  | 7, 6 => 0xfb44f4a7fb3c0fc5fa25388df905cab7f8b68fc1f87651b8f85763bff75ce064f6819ca5f66e5f27f638aeeaf5ef30d3f5c63c0bf48dc47df3e928d1f3d228a1f2a5904bf256d183f25253aef20090f0f1ee5b8bf1e5d68df1cc1a80f19ff405f0e53804f0af8180f05a6807eefdf988ee667abeee5c41c7ee0f2c2aedb1d2a7ed8889f2ec953893eb9028f0eb7388ebeae39d92eab89a10ea267ae4ea010cc7e9d2a346e95de944e8bdf12de8b96856e8a85c02e89b55bce8975068e825346ae79ea438e73c13c8e603d098e5abbc3ae4b06ecde485ba91e42b15fce3fe676ce3e75bade2f3959fe24d3f82dfc005fcdfb0ad65dedfcd84de50faa1dd3a5e15
  | 7, 7 => 0xffd52eb8ff7013abfed01455fe9888c1fe172c6afc6a6169fc558119fc38c45cfb7b65c8
  | 8, 0 => 0x216a7a5e20d44a152073dbac20413c611f6c42e51f1de2f31e0615001dedaf2f1d48f2521d29cf891cf51ab41cca14431cb620801c92f1f71bcad3701b5837d81b23c16819adf71319056fde15ecdf7b14e4c638143b447a13e03d4013b9b2991398ef50137f559c13172ba7127e08431203cd3d11aa665d100673930fd78a7a0fc3b1df0f3ad1d20e5a47ce0e0815b50dac57240d82bce40d7d6c860c7be21b0c5d09e50ab35a530a6e173a0a1fa6d609de22d109d68ccf09b19a3509362f25090539cd07db97c807c4f17b078c230207778738072f7f9a072b442104c0635403b7b653039fa6b5029f3d0302073845012c952501203cb500ddf2a300274461
  | 8, 1 => 0x4c197ce34beff0934b7de2204982a83a4979bcf24974c04748729a87479eb2bf466ebc01460f7327454ab35b451c491b44fac7644424224d4273a13c4210a9cf416b83fa4129e34b40fbaa5140bb73743f6bf1183ea9d6383e95daab3d6e44253d5b38783ceb48163c5548163bef7fd43ac240543a93fdb63a5d6d8d392c4c5d38b5980337839df33758d8c136703f89360b2631351a71ab3517af4534fa3e9534f2412833af252d32f7a6262ee480802ecb0af82e5e87332e5ad0f42b1fd4852a7f57d22a709c152a4383fa292cd5a028e43b1e28c7ba932770017726bb18582629e4ba2603f20d254a64ef25050bbd2406283b23771c99224ab55921fceae3
  | 8, 2 => 0x6efb5b9c6ecdba586ecbe70b6e9f6f316def1a866deb298d6ddf9bf86ddf391b6dc9ac696d7021b16ccba2d86c2af9786c21c35c6bdfc991699823836990f250698745fb689a8b93670c27f9668492776633c4bb658d4dec6589e6d063794d07632cf8986256236e61aab76f619d587e61437d3a606bdc575fe8db155f9283995f42f66a5f0aed525f0070025efc72495e76f40d5df314645d220a4f5cf92bd15ccd19515c09abb45b104e755a659f51582c6ced5709eed656fefd6556f6dacc5627727b5531749d54faa4b6547a381d52f4ce4052c743405259d3f651b693ab5184b1505169f3c24fd860234f23b3f54ef8d9b44eca5aec4ea4dd984c341356
  | 8, 3 => 0x924c0e4492251e76920cf37f916cbbed90bff9e990bb5efa9016997d8fac9e2b8e2a5d028d8d8c8c8d7050208cf9d90f8bf8ef468b313f378af699a08af104c38a59084f88d9bf0888895147887fc317878f7c00873a78128679d8ee85a5fba685096e75848e733984554d618338b34d82912c5381825f16817a4a4980761e008059a252800163fe7f4e6f717f3218677e66cd0b7e439ce07ddf8e827dbe67387c9d6db97c29ac4f7bf5a68f7be06ce07b4f81ea7b0689127b0410d47a72d59579fe75a079eac4a4796de2c778bbf1df781bbe887761408c7703944875ae762f75a33844757c98e9741e585273f2d574722f1a606ffb47d66fe72bac6fbcfbd8
  | 8, 4 => 0xb0ba412eafe6373aafb0ccd5af18598aaedf1bd4ae5f719fae0204a9adeac070adb40031ada8e087ad3efc7bacf5c393acd12ef0ac857047ac0707d9ac03c689aba938e9ab8d39dcaae6729ea8be96eda8b166afa854886da8249728a7d6ccb2a7a52599a787170ba7451c10a7325707a707e295a6c36e48a6b6a45ca69ea38aa641cd3da5e1048ba5b90342a595d4a4a22ad984a0580e3aa01ea3699ff6a0259fe86e8d9f7083209f665d639ed6f20d9e57715f9e3da5289e2ebeaa9ddc40279d7dd3be9d74f3089af4a6149a24df759a1ae87b99f3538199a889eb9980045f988a940b9856c76d980b9786971576b396bfd52d961097e393bd7363936e5d7d
  | 8, 5 => 0xd4029aa7d3360f72d3261dd9d2ef6187d220727dd18f0176d0cad57cd0a04b2ccf2bfc21cee4c0d7cdfdc547cd75390eccf611f9ccaea0ebcb4cccc0cb0bf4d2caff024acaa8a944c95ae30ec78ef939c6d80480c5abd254c57e8c6bc3cac511c3c94e1ec397ce49c3951c46c31a71ffc24a4dcbc1c961a3c05ae385bf043721be9151c1be46a967be447e4cbe3cff8dbe33af47bd501a59bd29a123bca76cc7bbe65413ba6412eaba5dd02cba193071ba0fad65ba0d321fb9797ea2b94a71c2b873dd03b7304f88b6c6f64cb6b87180b6ad522db64c94f2b63c66bbb5f3d32ab574d8fab4bc9425b428e0a8b2f97e81b295fdaab2840b19b270e6dfb12b8a76
  | 8, 6 => 0xf7cc7253f4e5aef1f4d26aa8f4a87c20f43ab31cf3f7ad9df2301733f16dda4df1585dc2f0c94cbfefced22eef602a22ef463ff4ec49cb77eb9a0147e9c11186e98519f3e955a311e89b55bce8975068e815afe5e7b46f4be6dd75bfe6b6c017e646e807e5ca1755e5b9d19ce5b3348ae4fa4eb6e4f1973be48b24f7e3db6be9e2b31bb3e24d3f82e1daa23be18cd7c5e145aa89e0ad28e6e079795be052c65fdffc3c88df752a01df333469df3041e7ded08536de2301cddd836026db9cc1d4da67937eda3e4308da3bba91d980a4dad92f797bd8a058a1d886ad6cd76b586dd744e4e4d7202886d70629ebd6d9413cd64c5e49d5f04245d5615f69d4a43cbb
  | 8, 7 => 0xff1600c5fea82cddfe9888c1fe1aa226fcfd74c7fcd07d12fc481500fbd7cab9fb8c9ad2fb7f6cb6fb443382fa3b72c5
  | 9, 0 => 0xf7e6f7f4f1b3c92fe0183b01dac79d07d54d50f2d292fa8ecd3d5fe9c56e85b2be137c31b777c4cfb398956eac905a35aa83b7faa11191f49222e770904481bd85e9baae7b9511f56aa615616992b6f75c4f4d0e586cdc5d475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf124019d9378515d5932113753dcd11f2fca40ebf39420c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ffffccc0ffffcc00ffffccc0ffffcc00ff00ff00ff00ff00ff00ff00ff00ff00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000
  | 0, 1 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc000ff00ff00ff00ff00ff00ff00ff00fff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0aa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffff0000ffff0000ffff0000ffff0000ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 2 => 0xaaaaaaaaaaaaaaaa55555555555555555f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f0000000000000000ffffffffffffffffaaaaaaaa55555555aaaaaaaa55555555f00ff00ff00ff00ff00ff00ff00ff00fccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0eeeeeeeeaaaaaaaacccccccc00000000ffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 3 => 0xffffffffaaaaaaaaffffffff00000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ffffffff0000000000000000ffffffffccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc0ccc0cc00cc00ccc0ccc0cc00cc00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00000000ffffffff00000000ffffffffff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 4 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000cccccccccccccccccccccccc00000000fffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333f0f0f0f0f0f0f0f00000000000000000cccccccc00000000cccccccc00000000
  | 0, 5 => 0xfff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeff00ff00ffffffff00000000ffffffffffffffffffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff000000000000000000
  | 0, 6 => 0xccccccccffffffffccccccccffffffffaaaaaaaaafafafafaaaaaaaaafafafaffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 7 => 0xffffffff000000000000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0cccccccceeeeeeeecccccccceeeeeeee55505550555055505550555055505550ccccccccccccccccccccccccffffffffcccccccc88888888cccccccc8888888855555555555555555555555555555555aaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 0, 8 => 0xcccccccccc00cc00cccccccccc00cc00f0f0f0f0a0a0a0a0f0f0f0f000000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f00f0f0f0f0f0f0f0f0f0f0f0f00000000ffff0000ffffff00ffff0000ffffff00ff00ff00ff00ff00ff00ff0000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 9 => 0xffccffccffccffccccccccccccccccccffccffccff00ff00cccccccc00000000cccccccc0c0c0c0ccccccccc0c0c0c0ccccccccccc00cc00cccccccc00000000ffffffffff00ff00ffffffff00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffccccccccccccccccaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 0, 10 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a805050505050505050505050505050505ffffff00ffffff00ffff0000ffff0000afafafafafafafafafafafafafafafaf
  | 0, 11 => 0x1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f50505050505050505050505050505050000000000000000000ff00ff00ff00ffffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa0055555555505050505555555550505050ccccccccddddddddccccccccddddddddeeeeeeeeeeeeeeeecccccccccccccccc
  | 0, 12 => 0xfafafafa00000000fafafafa0000000033333333000000003333333300000000aaaaaaaaaaaaaaaaaaffaaffaaffaafff1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1005500550055005555555555555555551111111111111111333333333333333355555555555555555500550055005500ffffffff00000000cccccccc00000000
  | 0, 13 => 0xcccccccc80808080cccccccc80808080a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaf0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ccccccccccffccffccccccccccffccff00000000000000005555555555555555aaaaaaaaaaaaaaaa0000000000000000fff0fff000000000fff0fff000000000
  | 0, 14 => 0xafafafafaaaaaaaaafafafafaaaaaaaaeeeeeeee00000000eeeeeeee00000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffa0a0a0a0ffffffffa0a0a0a000f000f000f000f000f000f000f000f0000f000f000f000f0f0f0f0f0f0f0f0fafafafafafafafafaaaaaaaaaaaaaaaaeeeeeeee00000000cccccccc00000000
  | 0, 15 => 0xf0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f000f000f0f0f0f0f000f0000000000000000000ffffffff00000000fffffffff0f0f0f0ffffffff00000000000000000000000000000000fffffffff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 1, 0 => 0xff0fff0fff0fff0f0f0f0f0f0f0f0f0faaafaaafaaafaaafaaafaaafaaafaaafaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0003300330033003333333333333333330a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afafafafafafafafafafafafafafafafaccccccccfcfcfcfcccccccccfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 1, 1 => 0xaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa333333333300330033333333330033000f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0f0f0f0f0fffffffff0f0f0f0ffffffffffff0fff0ff00ff00fff0fff0ff00ff00
  | 1, 2 => 0x55555555555555555050505050505050afaaafaaafaaafaaafaaafaaafaaafaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000cccccccccfcfcfcfcccccccccfcfcfcff0f0f0f0fff0fff0f0f0f0f0fff0fff00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affccffcc00000000cccccccc00000000
  | 1, 3 => 0xff00ff00ff00ff00ff00ff00fffffffffffafffafffafffafffafffafffafffaffffffff0f0f0f0fffffffff00000000a0a0a0a0a0a0a0a0a0a0a0a000000000ccccccccffffffffcccccccccccccccc000000005555555500000000ffffffff000000005555555500000000555555550000000000ff00ff00000000ffffffff
  | 1, 4 => 0xf000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0
  | 1, 5 => 0xcccccccc88888888cccccccc00000000545454545454545454545454545454543333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0ffafafafaaaaaaaaafafafafaaaaaaaaa33333333222222223333333322222222cfcfcfcfcfcfcfcfccccccccccccccccff0fff0fff0fff0fff0fff0fff0fff0f
  | 1, 6 => 0xf0f0f0f5f5f5f5f0f0f0f0f5f5f5f5faaaaaaaaffffffff00000000ffffffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ffabababababababababababababababab00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffffffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0
  | 1, 7 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0cccfcccfcccfcccfcccfcccfcccfcccf00550055005500550055005500550055f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c03330333033303330333033303330333000ff00ff00ff00ff00ff00ff00000000
  | 1, 8 => 0xffffffffccccccccffffffffccccccccccccccccffccffccccccccccffccffccf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00
  | 1, 9 => 0xffccffccffccffccffccffccffccffccffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfccc00ff00ff0000000000ff00ff00000000ffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f000f000f000f000eecceecceecceecceecceecceecceecc
  | 1, 10 => 0xececececececececececececececececfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000333333330000000033333333ffffffffffffffffeeeeeeeeeeeeeeeeffffffffcccccccccccccccccccccccc55555555555555550000000000000000faaafaaafaaafaaafaaafaaafaaafaaafafafafaf0f0f0f0fafafafaf0f0f0f0
  | 1, 11 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffccffccffffffffffccffcccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffee0000000000000000f0f0f0f0f0f0f0f0
  | 1, 12 => 0xffffffffffffffffa0a0a0a0a0a0a0a000aa00aa00aa00aa00aa00aa00aa00aaffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafa
  | 1, 13 => 0xffffffffffffffffffaaffaaffaaffaa00330033003300330033003300330033ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffff00000000f0f0f0f000000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fcfcfcfcccccccccfcfcfcfccccccccc0303030303030303030303030303030300000000000000003333333333333333
  | 1, 14 => 0xfcfcfcfc00000000fcfcfcfc000000000000000000000000ff00ff00ff00ff00ffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa
  | 1, 15 => 0xaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffcc00ff00ff00ff00ff0000000000000000fffffffff000f000fffffffff000f000
  | 2, 0 => 0xfffffffffffffffffff0fff0fff0fff0fafafafafafafafaf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a055555555000000005555555500000000ffaaffaaff00ff00ffaaffaaff00ff0011111111111111111111111111111111eeeeeeeecccccccceeeeeeeeccccccccffffffffffffffffaa00aa00aa00aa00
  | 2, 1 => 0xffaaffaa00000000ffaaffaa00000000ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000fffffffffffffffff000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfc55005500550055005500550055005500faf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 2, 2 => 0xffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x2024040602869812020780432006020240e0602861808090101c0c17602024040f0b00182a04048081e016048080e060a00180809098180a00602024041200801808090101c22106020241e010700181202068180a006048080c05060018080903818160060202404060500181208038180a006
  | 6, 0, 1 => 0x8090103c020060f824041e0300181202038180a1d602024041c00801808090106c02006
  | 7, 0, 0 => 0x1a82404341981400e3204808400514801c2a0404808620602b81012020305852007020240431030c000e26048940e2002801c0809178b80a220038101202168b00c0070202446060283842e090101c0c0515801c0809150180a2914381012070309c1c007130244a070300400e040481c480507001c08090108c0a2210b8240e200283832007
  | 7, 0, 1 => 0xa8101242038180ae430101c0c050c801c08092101c0c3000381012022081802007190240407030e47ee04048080c4000801c2a090101c0c010cb8c81202188180a3f7020247c020300400e090101c7a050c801c08090101c0c3c0038101202038ec0a0070202404071d0e400e090101c0c380c801c12071b8141c190038101202038186c007
  | 7, 0, 2 => 0x2582404070300400e04048bc040625001c08090101c602200381012020f1240a007020240406240a400e0404808622002801c4c091281c8e0500385408090101c0c2770a8101202038900ae04048080e2418001c3e09011180c0500382404061c8a4320070a82404071001432e04048088a061c801c0809010180a4400381012021881802007
  | 7, 0, 3 => 0x202404071200400e1f048080e2002801c1202038800219003824040703140320072582404071001400e04049080e0600801c08090113c0a290038101202039380a007190240407120147ee040481c740507001c080903818600e0038540809178b80c05702024044d028a400e4b048080e4c02801c2a090101c6e050cb8c81242038180a3f7
  | 7, 0, 4 => 0x202404072c81400e04288080e2002801c6409038180a0e1fb81012072c0141c0070202404570301400e090101444290c801c080901018ac29003810120211818022170202484071001400e091501c0c050c8a1caa090101ca82200381012020314c52007190240407028887ee04048080e371c801c0809010180252003810a2020381802007
  | 7, 0, 5 => 0x20245e2e1001400e04048080c052f801c08090101cbc2200381012020383c90007020240e060297450e09010b40c050c801c08090101c8e39003810125c0396c440070202404070316800e04048bc5c0600801c08090108c400510b8240c051483832007048080e370086400e090101c0c160c801c08090101c40270039541207031501c007
  | 7, 0, 6 => 0x2a82404071d15000e32048080e06180fdc1202038189019003810122f030041c007020240e370283800e04048080e331c801c08090101c0c63003810120203814c4007020245e020088800e04048080e0630801c12020f0180a1900385408090101c740570a81012020381860e040481c0c5e07001c64090101c0c6002b89812250301452007
  | 7, 0, 7 => 0x202404073581400e04048080e3313801c08090101c4030003810120203818d46970a810125c03818b6e090101c9e050c801c0809340080c010038101207238141c0070202404670300400e04048080e3933001c0809038e4440e0038101202038e8020070202404070319400e15048080c0514865c0809011900c05003854aa090101c0c547
  | 7, 0, 8 => 0xa810122f0101802e150202404071b815c0809038cc0a0e00387c12020301452007048080e063706400e090101802290c801c9609010180a2900381012022808852007190240407030047ee090101c0c560c801c64090101c740500385408090101c0c5e70f82404071601800e04048080e0636801c0809011b00c3900382404070314c32007
  | 7, 0, 9 => 0x20240e053303800e04048080c0539001c2a04048080e3911381012020309c5200702024040708088d2e04288080c0514801c0809010900a290038101202031c4520070202404070314000e04048080e7002801c12021001452190038101202039bc02007020248406028a400e55048080e202a001c64090101c40051fb8101206280a41c007
  | 7, 0, 10 => 0x2024042d0301400e040481c0c4a07001c0809010780c0034b81012020383c720070202404071b80400e04048080e4a11001c08090101c405e003854080903818720e7048086e051486400e0404808d80511001c08090101c2205003810120211818942170a81012020391c0ae04048080c0139801c08092e01c405b0038101207030401c697
  | 7, 0, 11 => 0x3e02404340301400e0404808680111001c1202038180a7b1fb810122f010182c00702024047a0301400e0404808f20602885c08090101cf022003824043103014320070202404072380400e15020240406280a5c2a04048080e3302b8101202031dc520072a82404073b01800e04048bc042000801c0809011d40c050039d012021a0180a007
  | 7, 0, 12 => 0x20240420280a400e1502024040703129c1242038180a190038101207078141c0070202454070315850e04048bc5c0f02801c0809011f80c0100381012021d01452007020240406180a400e04048080e3300801c64090101c8e050039f41202038800a0070202468060083800e040481c403907001c2a04048080e05333854080903814440e7
  | 7, 0, 13 => 0x202404062820c00e09178b80c050c801c0809010180229003810120241004440072a82404062a0a400e32048080c05148fdc120203a040a1900381012022c014520070202404070099800e0404809000602801c080903804440e0038240423030143221704808fe060086400e090101c0c270c801ca202038180a1900382404071201432007
  | 7, 0, 14 => 0xa81012020383c0ae5502024041e03001c0809178080c53003810120203880940070202404062f0a400e04048080c0543801c0809011b040050038101202038190c00702024b8062d8a400e1502024043403005c2a04048080e201cb8101282030041c00702024046c0321400e0404808d80600801c08090101c0a8400381012020388020697
  | 7, 0, 15 => 0x202404070780400e0404808682000801c6409010c4400500382404071d01432007048080e061806400e0404808722214801c08090101c4078003854080903818020e7020245407030e450e1502024040700889c0809010180a8c0038111602038180a007020240437028a400e09010d00c0545001c080901018028900381012880101802007
  | 7, 1, 0 => 0x202404072808800e09012480c050c801c0809010180a9100382404072c014320070202404340305800e04048085a061c801c0809010c40c050038c812021a01802007020240c391483800e15020240e2002839c64090101c40390038540809012080c0170202404074801400e04048088e0514801c1202038191e8e0038101202038151a007
  | 7, 1, 1 => 0x202404821000400e090101c0c5e0c801c08090101c2c2200381012020325852007048080e0602a5528e092e01c0c5b0c801c6a09010d00c390038101207100041c0070202454070288850e040481c0c5007001cf8090101c4005003810122f0103c020071902484071001400e04048083c061c801c0809010cc0a29003810120203a4c0a007
  | 7, 1, 2 => 0x48080e370286400e0404808680624001c0809010b40a220038c81207100141c0070a8101202030e452e090101c0c544c801c1202038180a980038101207030581c0070202404074081400e04048081e0500801c0809011fc0c0100381012020304052697020240405330a400e0404814442907001c08090101c0c97003810120600838e6007
  | 7, 1, 3 => 0x48080e470286400e9d048080c0514801c1202038e444190038d412021a01444007020243c060283800e04048080e063b801c0809010c40c9c00382404074d8143200702024b8020f01800e3504808680613801c080901018942900381012020393c72007020245a060283800e090101c40054a801c1202038180a9a0038245e020300432007
  | 7, 1, 4 => 0x20240e062403800e0404808403914801c2a04048080a2214b810122f17018900070202404063c0a400e04048085a062a001c0809010180aa2003810122e03015420070202404072408800e0903818720e0c801c0809012800c050038d41234030141c007020253e070301400e1502024040710005c08094f0080c0100385408090101c0c507
  | 7, 1, 5 => 0x202404a9028a400e04048080e5611001c0809540180aa70038101202530180a0070a8101202168180ae04048085a3a02801c08090101c0ca500381012020781452007048080c501486400e090101c66050c801d4809010180aa3003854080903014520e70a8c81202038800ae32048080e2018001c2a04048080e060b389812250381872007
  | 7, 1, 6 => 0xa8d412021a0180ae04048080e0555001c080903004520e003954120216818a80070202454071001450e32048080e2000801c120203818201934b824040702998320070481c0a220706400e040481c0c5607001c2a04048083c0602b810120200888520070202404071014000e04048088c0602801c080903818a60e003810122a0381802287
  | 7, 1, 7 => 0xf82404075781400e04048080e0657001c080910014520e0038101202038155a007048080e062506400e1502024040703121c0809010c40c390038101202038802c0070a9f41202038800ae7404808680600801c4c091281c0a22003824046c030143200702024042d0300400e04048080c0556085c0809012ac0c0100385412020381872197
  | 7, 1, 8 => 0x48080e0602ad800e150202404070314dc0809210c40c050038101202038196a0071a82404340300400e091281c0c055a001c080901018a00100381012020381966007258240407030e400e32048085a0602801c08090101c0c5e003824047f030156400702024042d1001400e35048080c0544801c08090101c0cb100381012020381960007
  | 7, 1, 9 => 0x2024040702ae400e15020240406008a5c08510101c0c39003810120203890720070480868060086400e040481c0c055c001c12020388072190038d412021a0800a0070a82404070288832e1502024040703159c08092101c0c390038101202188900a007048080e063c06400e04048bc040600801c08090101c6e050038101202030156e007
  | 7, 1, 10 => 0x48080e371c86400e0404808680613801c0809012f80c0500381012a801018020070202462060283800e15020240420028a5c0809012f40c01003810120203af00a0070202404072780400e040481c0c5b5d801c12020383c0a1900381012025d0180a0070202404071012000e040480846061c885c0809010c40a220038541207030141c197
  | 7, 1, 11 => 0x202484070288800e0903818020e0c801c0004048081e0100301012020301588c3702024040702b0800e1f048080e0511001c12c1038180ac0003824040700888320070202404bf0301400e4b048080e0511001c1202038800a7b0038101242038900a00702024040600a8c00e15130244a0703015c0809178b80c3900381012020300542007
  | 7, 1, 12 => 0x2404820300432007020240420008a400e04048080e2711001c080901018a029003810a2020381444007048080ec60286400e1f0481c0c0507001c08090101c40560038101202628180a007
  | 8, 0, 0 => 0x202404ca038180a008020240407648180a0080001012020381820697020240407640180a00800010120203814cc007000101207028881c0070a810120203818020080202404820301452008020240407168180a008130240407030143200863810120203818720080202404071b8180a0080202404ab038180a008020240407030152a008020240406028e452008020240e06028a41c008
  | 8, 0, 1 => 0x202404070304072008000101202038189400702024040710014020081a82404071a0180a008000101202360180a007020240407031400a00802024b802038b00c0080a8101202038800a008020259a02038180a0082a824040703014320080005408090101c0c397048080e0602838320080202404cc038180a0080202404070f0180a0080202404073b0180a0080202404070301596008
  | 8, 0, 2 => 0x202404075e8180a0080202404070301532008638101207030141c0080a8101202038180a2980202404070301514008048080e3403014320080a8c808090101c0c05802024040703014d400819010120203818600080202404d0038180a00802024b80203014520080202454020381872008020240406028a400218020240e2c030141c00804b3c04070301432008670101202038180a008
  | 8, 0, 3 => 0x1901012020381802008000540809038180a0e7020240407698180a008020245e0203818900080202404070323c0a00802024040703015460080001012021a018020075201012020301452008000101202038807200702024040703015420080005408090101c0a227020240407030e400d280202404d1038180a008020245e02118180a00800010120203818f0007020255002038180a008
  | 8, 0, 4 => 0x1012020380444007048080e06028651c0080202404076a0180a0080480904070301432008020245407030141c00802024040710014520080a8101202038b00c058190101202038800a008020240e06080141c0080a810fa090101c0c058048080e06028e432008020245402038144400802024040602950520080202404070300452008020240407080144400802024b8020381820008
  | 8, 0, 5 => 0xa8101202030145200804970040703014320080202404070301558008048080e0602864002180a810120203b600c0580202404076b81802008020240407030e43200802024040716018020081a81012021a0180a008000101207100141c00700010120241018020071a810120203818720080ab1c08090101c0c058000101207030041c0070202404d6030145200802024040703015aa008
  | 8, 0, 6 => 0x1a8101202038144400802024040703014f60080202404dc03014520086d8101202038180a00802025b402038180a0080a810122a0101c0c058020240407188180a0082a8101202168180a008020240407208180a0081a8101202038184e00863810120203818020080a8101202038182005802025b202038180a0080202404060280452008020240407031000a008020247c02038180a008
  | 8, 0, 7 => 0x202404e2038180a0080202404230381872008020240e060283832008000101202030e45200702024040703040020080005408090101c40057048080e0602950320080202404070288832008708101202038180a0080202404e0038180a0081a8101207030141c0080202404df038180a00802024040703015bc0080005408090101c0c01702024042503818720086e8101202038180a008
  | 8, 0, 8 => 0x10120203818a0007020245e021a0180a0080202404250381444008020240e0602839cc008190101202030145200804809ac070301432008130101225038180a0080202404e5038180a008020245402038800a008020240423038180a218720101202038180a008020245e020381872008718101202038180a008020240407100400a00802024040703014a40080202454020381802008
  | 8, 0, 9 => 0x202404ea038180a008000101202038182c007048080e0602804320083a01012020381802008020240423038144400802024040703015d20080a8240407030143200802024040703015d0008020240e06028399600800010120202888520070a8d408090101c0c05800010122a038180a2870202404070339c02008020240407030e4003f80001012020388002007020245e07170180a008
  | 8, 0, 10 => 0x20240406028a400c381a81012020381802008020240e06028380069802024042c0301452008048080e0602864009480202404070296c44008020245e07030141c008000101202168180a0070202404070288800698020244607030141c008020245e020381444008020240407760180a0080a8101202038180a19802025d6020381802008000101206028a41c007000c81202038800a007
  | 8, 0, 11 => 0x20240407030e4002880202404070300432008020240467038180a0080a81012021281c0c058000240407030e4320071a8101202038800a0086381012020301452008258101202038180a008000d412021a0180a007020240e0602838003f802024040703015dc008020240407248187200802025da02038180a00802024040717018720080001012020f0180a00702024040702888003f8
  | 8, 0, 12 => 0x1012020393c0a007788101202038180a008048080e06028a432008020240407031800a0080a81012021181c0c0581902404070301432008780101202038180a008000540809010180a29702025de02038180a008520101202038180a00802024040710014320081301012020381872008000101202038189000702024d002038180a0080f8101202038180a008020240407161240a008
  | 8, 0, 13 => 0x20259e02038187200800010120203818ac00704b04040703014320080a8101202038180a5b802024040717014440080202404f3038180a00800010120203818a600702024540203014520080202404071b81432008020240425038180200802025e402038180a00802024040703015760080a810122f0101c0c0582a810120203818720080202404060801452008020240407030e41c008
  | 8, 0, 14 => 0x130101207030141c008020245e02038180200800010120210014520070a81012027b01c0c0587a8101202038180a00802025e802038180a0081301012020381444008020240423038180200802024040703014e60080202404071a01872008000240e0602838320070001012020300452007020240e49030141c0080202404070288800288020240425038800a0080002404070288832007
  | 8, 0, 15 => 0x6382404070301432008020240e060283800f9802024040710014b60082a8101207030141c00802024040703004003f87c0101202038180a00802024040703015680080202404071001400698020245e02038800a0082a810120203814440080202404f7038180a008020240407028881c0081a8101202038cc0a008000981225038180a007020240423038800a008048080e2c0301432008
  | 8, 1, 0 => 0x48080e060286564008190101202038180a3f8020240e34030141c0081a81012020301452008000541202038180a19702025f402038180a00802024040703014bc00802024048203818720080202404076e0180a0080a8101202039240c0580a8101202038b80c0580202404071a01444008020259e07030141c00802024040710014003f8020245e026b0180a008020240407278180a008
  | 8, 1, 1 => 0x20240407033f80a008020240407248180200802024040703015fa0080202404071701802008048a804070301432008020240406028a4320080a89808090101c0c058020245e0203014020080202404d603818a6008048080e0608014320080202404073f0180a0080202404070314052008000101202188180a00702025f802038180a0082a810120203818a80080202404077d8180a008
  | 8, 1, 2 => 0x2024040703014ba008000101242038180a007020240407170800a0080007c1202038180a00702024040703004002880a8101202038180aff8020240407028e44400802024b8020381872008000240407030043200702024040602b105200804808fe0703014320080a95408090101c0c0582a8101202038e80a008020240407030e4002180012c1202038180a0070a8101202038180a0e8
  | 8, 1, 3 => 0xa8101202038d00c058020250407030141c0080202404070301604008000101202038184e007020240407808180a00800010a202038180a007020240407100140028802024046c038180a008020240425030145200813010120203818020080202404070301600008000240407100143200702024043403014002180a81012cf0101c0c0580202404820381444008020240e06028e41c008
  | 8, 1, 4 => 0x2024040703015120080202404230301452008020240407030160800800010122f170180a007020251002038180a0080202404071601800698130c81202038180a00802024040628014520080002404071b814320072a81012020381802008020240407030041c008130101202038800a008190101202039240c058020260602038180a008020258202038180a008000101202118180a217
  | 8, 1, 5 => 0x1a824040703014320080202404060296c520080202404071a0180200802024b807030141c0080202404076b8180a0082a8c81202038180a008020240e060283800218021f41202038180a008020240406028a400698020245e02030145200802024b80203814440080202404230381894008020259e0203818020082a8101202038800a008020240407100141c0080202404070288800218
  | 8, 1, 6 => 0x2024b80203818a8008020260e02038180a0080202404073c8180a008020240406028a5460081902404071a0180a0080a81012024101c0c0581301012020391c0a00802024042c0f0180a0080202550020301452008048080e0602865800080202404071a0800a0080202404d60381872008020240406028a4003f80a8101202038180a398020240506038180a008020240407828180a008
  | 8, 1, 7 => 0xa810125c0101c0c0580202404820381802008020240407031e00a008020240407030e614008048084a070301432008020245e020383c0a008020240509038180a0080202404070301564008020240e06029501c008048080e370301432008048080e0602a54320080a8101202038187200800010120203818600070202404076c0180a0080202404070295044008020240407034200a008
  | 8, 1, 8 => 0x2024047f038180a008020240406028a506008020240406028a40028802025ac07030141c008000240406028a432007020240e0602838e6008020240482038800a0080202404490301452008858101202038180a00802024042e030145200800154120203818a8007020240407030e4bc008000c81202038180a3f7000101202039600a00702024043403014020080202404071001472008
  | 8, 1, 9 => 0x48080e060296c3200800010120203818bc007020240407028044400802024b802038180200802024040703015ce0082a8101202038b00c0080202404070300400218048080e0602864006980a8101202038144400800010125c03818b60071301012020301452008020261c02038180a008048bc04070301432008020240407030161a008020240407860180a0080480846070301432008
  | 8, 1, 10 => 0x2025d602038180a008020253c02038180a00800010122f0101802007000101202038dc0a0073a0101202038180a008190101202038187200802024b802038800a008048080e0602864003f82a810120203014520080202404071001400218020240e06028041c008020240406028a41c008190101202188180a0080a8101202038180a548020240406028a54e0080a8101207030141c008
  | 8, 1, 11 => 0x2024040710014a8008190101202038900a008020259e02039240a008000101207030e41c0073e0101202038180a008020240407030e608008190101242038180a00802024540203818ac008020261e02038180a008000101202038e44400702024043403014520080202404072c0180a0080a81012026b01c0c058048080e064781432008020259e020301452008020240407030e452008
  | 8, 1, 12 => 0x202404070301588008048080e0602864002880001012020314052007190101207030141c008880101202038180a0080202404d603818020080202404070288852008048080e490301432008048080e2e03014320080a8101202038180a01802024040716018720081901012020381444008
  | 9, 0, 0 => 0x202404071a0180a008020259e02038180a0082a8101202038180a008020240407030141c008130101202038180a00802024040703014002880002404070301432007020240407248180a008020240407170180a00802024040703014003f802024040703014b60080202404070301400698020245e02038180a008020240423038180a0080001012020301452007020240425038180a008
  | 9, 0, 1 => 0x5408090101c0c057638101202038180a008020240407160180a008000101207030141c00700010120203814440070202404070301452008190101202038180a008000101202038187200702024040703014020080a8101202038180a0080202404d6038180a00802024040703014a800802024b802038180a0080202404070301400218020240482038180a0080202404070301472008
  | 9, 0, 2 => 0x2024040703014320081a8101202038180a008000101202038800a0070001012020381802007020245402038180a008020240407030400a008
  | 10, 0, 0 => 0x101202038180a007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf001fc00f01f807f807f807f03c3f078f800001f9e1e1e1e1e3ce0e38039c0f1e716666666666cb7fff80003fffffe000000000000000000000000007ffffffff8f0000000003ff8001fffe0001fff000000000001e006600660066037fffffffc000000000000000000
  | 0, 1 => 0x1e0000000007878780078f3bfffffffc007ffe0001fffe000ff00003fff01f80007f807f80fc03ffff0003f81fffe01fe01fc0ff1c7fc630f018ee6661999e6c880718018c03f83b9867986798dd000000000000007fffffff800000007ffffff80000001fffe000f
  | 0, 2 => 0xe38039cf0e18e999999999934bffffffffff87fe67fe67fe67f200000000ffffffffffffffffffc38e7f18c3c79c46666666664d20ffe03fff0007fff80007fff00000078000000001e001e001e00e0ff8039c00007e0000000000003fffffffc3c79c5999999999b2d
  | 0, 3 => 0xfffe039cffffff800000000000000078000007801f801f801f80ffffe00000000007fffffffffffc38078e000001c1e1e1e181e3ce000000000000007878000078f03c007f0003f81fe01fe01fe03f00001ffff0000007fffffffffffc00000000007ffe0001fffe000f
  | 0, 4 => 0xe3800000f1e716600660066037fff80003fffffffffe0001fff000000000ffe00000000000000003f078f800001f8000000000000fffffffff01f807f807f807f03fc0f8707ffffe061e1e1e1e1c31f001fc0000000000000000000003f0000000001f8000000000000
  | 0, 5 => 0xf001fc00ffff807fffff807fffc00000003c00001fe000001fc00f0000000f01f8066006600660343fe78ff03c79fdf9f9f9f9fbef0001ffff0000007ffffffffffffffffffffff8001fffe0001fff00ffe03ff0fe07f807f807f80fc000000000000000000000000000
  | 0, 6 => 0xfc1ffff00007e7fffffffffffc38e00ffc3c79c599ff99ff9bfdfffffc00ffffffff807f807f03fc0000003c07e000000000000000fc1e00000007e780078007803bfffffffffffffe000000000000f001fc00f01f80000000000000038e00e703c79c4000000000000
  | 0, 7 => 0xfffe00000000000000000000003c007f003fffe01fe01fe01fc0f0fc1e3fc00007e7e7e7e7e7efbfc007f003c386006666660064d20fc1e3e000007e7fffffffffffc3f000e000001f981818181830cf1c7fc63f0e18e999999999934838e00e703c79c5ffff9999fffd
  | 0, 8 => 0xfc0000000007e7878000078f03c0000003c07e00000000000000f001fc00f0ff807f99ff807f37c3ff80ffc3f81fe000000000000000000000000007ffffffffffc000000003ff80000000000000000001e000f000007f8078007f03bc007f000000001e001e001e00e
  | 0, 9 => 0xfc1e3e000007e7878787878f383f0000000001f80000000000000fc003e000007e0078007800f003f0000000001f8000000000000fffe0000ffffff800000000000038e00e7000780198019801980dffffffff00007e7878787878f38000000003c7801999998019b2d
  | 0, 10 => 0xf001e000f01f807e007e007e03c38e00e703c0001999800019b20fffe039cffffffe666666666cb438e000003c79c40000000000000e000380001e706660666066c340718018c03803a0066006600d0000000000000007fffffff800003ff80ffc3ff9ff99ff99ff9bfd
  | 0, 11 => 0xfffe1fffffe1ff81ff81ff81fc3c007f003c0060066006600640200000000001fff80007fff8003c38e00e73fff9c5ffff9999fffd000000000f00006666000066c83c71ff003c3863a6600660064020fc1ffe300007e79f9f9f9f9f783fe78ff00001f9e1e1e1e1e3ce
  | 0, 12 => 0xfe380000ff1ff10000000000003c0f80003fffe060000000000000e38039c0f1fffe6667fffe6cbfc01ff00fc3fe03fe07fe07fc1ff1c7fc63f0e18e999999999934bc018700ffffe061e1e1e1e1c31f1c7fc63f0e0001999800019343fff800000001f8000000000000
  | 0, 13 => 0xfc0000000007e600060006003000000e70007801999999999b2d00000000001e006600660066037c007f003c07e01fe01fe01fc0f0fc1ffff00007e78787ffff8f3c00000003c3863a6666666664d20e38039c0000000000000000003c0000003fffe00000000000000
  | 0, 14 => 0xffe039c0ffe7fe666666666cb43fe000003c79fc0000000000000001e000f01e007f807e007f03ffff80003ffffff98019801980df001fc00001f8000007f800003c3ff80ffc3f81fe01fe01fe03f00ffe03ff0f1e716666666666cb43fe000000001f8000000000000
  | 0, 15 => 0xf001fffff01f807ffffffffffffc0000003c07e01fe000001fc0000000000ffffff8000000000003fffff003fffffe000000000000000000000000007ffffffffffffc0000003c07e01fe019801fc0dfffffffff01f80000000000000038e00e703c79c5999999999b2d
  | 1, 0 => 0xffe03ff0fe07f807f807f80fc03ff80ffc3c79ff999999ff9b2d00000000001e006600660066037c0f8707ffffe061e1e1e1e1c310e38039c0f00710066006600c83f8e7fe73fc7fc5ff99ff99ff2f0fc1ffe000007e7ff87ff87ff3fc007f003c07e01fe000001fc00
  | 1, 1 => 0xe39ffff0f1e717fffffffffffc00000e70000001999999999b2df03e0000ffff8187878000070c03ff80ffc3f81ffffffffffffff000000000000007fffffffffffc00000ffc00000001fe01fe03f00fffffff0fe07ffffffffffffffc0000003fffe01fffe0001fff0
  | 1, 2 => 0xf1c7fc63f00180198019801900838e00e703ff9c599ff99999bfdffffffff0000007fffffffffffc0007fffc0000000000000000000fc1e3ff00007e787ff87ff8ffbc007f003c07e01fffffe01ffff0ffe039c0fe07f8066006600c803f0000000001f8000000000000
  | 1, 3 => 0xffe0007fffffffffffff8e7fe73ffffc5ffffff99fffffffe03ffffffff8000000000000000000000078000000000000000fc1ffff00007e7878787878f380007f18c000001ffffffffffff0001fc6300000019999999993480007fffc000001ffffffffffff
  | 1, 4 => 0xfe000007f800000fc3c007f003c07e01fffffffffffff1c7fc63f0e18e8000000000003fff80ffffffffe01fe01fe03f00ffe00000fe07f80000000000003fe00ff03c01fc01f801f803e00ffe03ff00007f8000007f80003c007f000007801f801f801f80f
  | 1, 5 => 0xfc0038000007e0000000000003c707f183c006386660666064c2f03e1c1fffff818000000000000000000003f81fe01fe01fe03f0fe38039cff1ff16666666666cb7c0f80073fffe061818181818210fffe3ff00007e7878787878f383ff80fffff81fffffe01fffff0
  | 1, 6 => 0xfffffff0fe07f99ff99ff99fc838e7fffc000001ffffffffffff0e38039c0ffe7fe67fe67fe6ff40007fffc0000000001fffe000f0e3e039f0ffe71e667e667e6cf40007f000000001fe01fe01fc0f0e38039c0f1e717fffffffffffc0000000000780198019801980d
  | 1, 7 => 0xf001fc00f000007f8078007f03bc007f18fc07e01fe67fe67fcdff001e000f01f8078007800780383fff8ffc0001ffe1e1e1ffe3cef1c7fc6300018e800019998000bc007f003c07e01e001e001e00ef0001c00ffff8007878780070c7fffffffc007ffe000000000000
  | 1, 8 => 0xffffe3e0fffffff878787878f383f078f800001f9ffffe1e1fffef001fc00f01f806600660066037fffffffc3f81fe01fe01fe03f00ffe03ff0000000000000000003c0f87003fffe061e001e001c010001ffffffe0007fffffffffffc00000000000001fffe0001fff0
  | 1, 9 => 0xfc1e3e0ffe07e7ffff8787fffbffff8ff3fffffff9f9f9f9fbefffc1ffe0fffffe7ffffff87fffc3f078f83c001f9ffe1e1e1ffcefffe0000001fff8000000000003fff80003ff8000000000000000f001fc00f000007f8000007f0003f078f803c01f9f9f9e1e1fbee
  | 1, 10 => 0xfc1e3e0001e7e7e787e787ef3fff07ff83c07ff9ffe1ffe1ffcf00001c1f00000007878787870c7fffffffc3c79fdf9f9f9f9fbefffffe3e000007e7878787878f3bc71ff18c0000000000000000000e38039cff1e717fe666667fcb7f8e7f003fc7fc5fe01fe01fc0f
  | 1, 11 => 0xfffffc00f01f807f807f807f03fc007f00000780198019801980dffffe3e0fffffffffff8787fff83fff8ffc3f81ffe1ffe1ffe3fefffffc00ffffffffffff807ffffc007f003ff8001fffe0001fff00ff9e3fcfffe7f7ffffe7e7fffc00000003c07e01fe01fe01fc0f
  | 1, 12 => 0xffffffff001e00660066006603438e00e700079c400019998000dffffffffffe0000000000000003fffffffffffffffe01fe01fc0fffffffffffffffffff80007ffc3ffe7fff3fc7ffdfff9fff9ffeffffe0000ffffffe666000066c83fffffffffc7fc5ff99ff99ff2f
  | 1, 13 => 0xfffffffffffe717fffe6667fff7c0f8707c007e0600001e1e00010e38039cfffe716666666666cb7fff80003c07e0000000000000000000000fffe007fffe6007fff7ff078f83c07ff9e1e1e1e1e3ce003e001f0fe00180078007800c000000003fffe061e1e1e1e1c31
  | 1, 14 => 0xffc00000f01ffe000000000000000000003ff8001fffe0001fff0ffffffffffffffe666666666cb7fff80003ff8001fffe0001fff0fffffffff01ffe7ff87ff87ff3c3f000003ff81f8000000000000fffe039cffffffffffe6667fff7fffffe73ffffffff99ff99ff2f
  | 1, 15 => 0xf1e716666666666cb7f8e7fe703c79c5999999999b2dffffffff0f1e71000000000000038e00e73ff8001fffe0001fff0ffc1ffe000007e7878787878f3bffffffffff81f9ffffe1e1fffeffffffff0000000000000000003fff80003fffffffe000001fc00
  | 2, 0 => 0xffffffffffff807fffff807fffff8e7fe73c07e01fe01fe01fc0f00000000f01e007f8066007f037c7180003c3863a0000000000000e380000fffe717fff80007ffc3c018700fc386020606060604100ff9e3e00f1e7f7878787878f3bfffffffc3c0001999800019b20
  | 2, 1 => 0xe380000fffe7100000000000003f078f83ff81f9e1e1e1e1e3cefffe00000f1e710000000000003ffffffffc00001fe000001fc00ffffffe0fffffffff87ff87ff3c00000003c380006666000064d0f001fc00ff1f807fe67f807fcbffff80e703c79c5999999999b2d
  | 2, 2 => 0x3ffffffffffffffe1e1e1e1e3ce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf249fc84f21f927f807f807f03cbf078f80848bf9e1e1e1e1e3ce1e38279c1f1e716666666666cb7fffc0003fffffeaaaaaaaaa946afe5d372656bfffffffffff8f19124924a7ff9091fffe0001fff012082484121e106600660066037fffffffe2240015555555556b9
  | 0, 1 => 0x26c1e1a02122b67878780078f3aedb6db58006f6e0001fffe000ff249037bf21f922ad52ad52aad836dbf2103781b754ab54ab5549a555914a1f05aae6661999e6c884e38939c4bf8739867986798dd89249252444949ffffffff80001124adb5bff9090aaab5554a949
  | 0, 2 => 0x1e38279c68718ecccccccccc9afb7df6defb787be67fe67fe67f200000000776fffaaaaaaaaaa51878e3618c7c79c4cccccccccd9449244a52f20449ff80007fff0009b078200848ad9e0a1e001e14e3ff9279c2932fe6c6c6c6c6cdbffffffffe7e79c5dddddddddfbd
  | 0, 3 => 0xffff279cffffffeeeeeeeeeedbcc9279210c87a49f801f801f80fffff00008890000000000000000bb078e80848bd9e1e1e181e3ce26c141202122b67878280078f1bc927f21215c1b754ab54ab55490000ffff0000005555555555ae5124924a6222f6f5554aaab56b6
  | 0, 4 => 0x1e3824841f1e716622662266437fffd24a7fffffffffeaaabfff644920000ffe4242aaa80002a500bf078f80848bf9e1e1e1e1e3cefffffffffa9f927fd57fd57faff40f8707f7b74061e1e1e1e1c31f249fc848010005500550055024bf040000848bf8a0a0a0a0a146
  | 0, 5 => 0xf6dbfdadffffb67fffff807fffd00012003c81001fe000001fc00f2492484f21f926e806e806e03cffe79ff0fcfbfdf9f9f9f9fbef4492ffff8880005555555555ae7ffffffffffd091ffff5555fff90db6037b0de06d807f807f80fc1124924a62200015554000156b0
  | 0, 6 => 0x2fc1ffff2122fe7d7d7d7d7dffc78e09ffc7c79c599dd99dd9bbdfffffc84ffffffffaaffaaff53fc9240003c87e48aa00aa00a8062fc1e0802122fe782878287853bfffffffffffffffffffffffffff249fc84f21f927f807f807f03c78e09e707c79c5999999999b2d
  | 0, 7 => 0xffff00008890000000000000003db6ff213fffed9feabfe01fd4f2fc1e7fc2122fe7c7c7c7c7cfbf830f60878386186666660064d22fc1e3e02122fe7878787878f38bf048e00848bf9a1a1a1a1a34ee1c7d863e0e18e999999999934878e1bef47c79c5dddd9999dfbd
  | 0, 8 => 0x2fc141202122fe7878282878f1bc9249213c87e49ba01ba01b80ff2cbfca5f2ff967f99ff807f37c36d80dec3781b601fe01fe03f08924db7b444949ffffffffd5ac1124924a7ff9091fffe0001fff06241e880f206927f8078007f03bc927f212804a49f401f401f40f
  | 0, 9 => 0x6fd3ebe9a9a2fe7d7d78787dff9bf4d24a6a68bf9f5f4a0a1f7f62fc103602122fe2878287828f18bf050480848bf9e1e0a0a1e3c6ffff4929ffffffffffaaaafffd878e09e70687841991199119a2dffffffffa9b2fe7d7d7d7d7dffc586096307c78c1999998019b2d
  | 0, 10 => 0xf249e484f21f927e807e807e03c78e09e707c5081999911119b29ffff279cffffffeeeeeeeeeedbc78e000007c79c48888888889041e082784131e706660666066c340618018c0380320066006600d0cdb6db7bccc949ffffffffd5ac07ef89ffc7ff9f799ff99ff9bfd
  | 0, 11 => 0xcdb61b7bcde16d81ff81ff81fc38107600380060866006600640200000000000bdb80002aaa800197ae9bef7fff9d5ffff9999fffd041001081f04206666000066c83871f600383863a6622662264422fc1fbe32122fe7979797979f78ffe79ff0a4cbf9f1f1f1f1f3ef
  | 0, 12 => 0xfe790000ff1ff32aa22aa22a41b40f800037b74060a0a0a0a08001e38279c1f1ffbe6666eeee6cbfc93ff21fcb7e4bfe07fe07fc1fa145904260618e888899998810b0018600f5b34060e0e0e0e0c10e1c7d863e0e0041999911119343fffc0002a6cbf8a0a0a0a0a146
  | 0, 13 => 0x2fc120802122fe682868286853848209e70487841991199119a2d52086c84921e107700660077037db6ff6b7ea7e49ff55fe01febf2fc1f7f62122fe78787d7d78f3c0000000181863a2222222220421e38279c08100044444444448a7db6c0003fffed8aaaaaa00a946
  | 0, 14 => 0x1fbe279c1ffe7de66ee66ee6db4ffe40000fcfbfca8a8a8a8a9467249ec84f21e927f807e007f03ffffc9213ffffffbaabbaabb94fb249b484001b9200007f800003c249009481581b600aa01fe01401fbe27ff1f9e716677667766ef4ffe40000a4cbf8a0a0a0a0a146
  | 0, 15 => 0xf249fffff21f927fd57fd57faffc9252003c87e49fe00aa01fc0600000000776fffaaaaaaaaaa51bfffff213fffffffeabfeabfd4f000000000000000000000000003c925b213c87e49fe01ba01fc0ffffffffffa9f927fd57fd57fafd7ae9bef67e79c5dddd9999dfbd
  | 1, 0 => 0x4db64b7b8de06dd57f807fd5fc07cf09f787c79e7999999ff9b2d1618258c1a1e1066446600668b640b050595974060a0a1e1e08010c3003180d00610066006600c83f9e7fe73fc7fcdff99ff99ff2f2fc1ffe42122fe7d787d787df3fc927f213c87e49fe01fe01fc0f
  | 1, 1 => 0x1e38ffff1f1e717777777777ef400009e70000001111111111229d03e0809dedd0187878282870c036d80dec3781b601fe01fe03f089249252444949ffffffff8000000000dec0000000154015402b00db6ffff0de06dd57fd57fd5fe7db6d24a7fffed9fffeaa01fff6
  | 1, 2 => 0xe1c7d863e0818219911991192487ae89ef47ff9d599ff99999bfdffffffff8890005555555555ae40003fffc0000015555555556b92fc1e3fb2122fe787d787d78ffbc927f6b7c87e49ff55fe01febf0db603180de06d806e806e80d81bf4c0002a68bf8a0a0a0a0a146
  | 1, 3 => 0x44924929ffe4247fff80007ffc3fbeffef7ffffddffffff99ffffffff037bffffffaaffaaffaafd84820921048784198019801980d2fc1ffff2122fe7d7d7d7d7dffc0003618c0000004444444444900000d86300000011111111112400002db58000000000155540009
  | 1, 4 => 0x49201290de024007f800000fc3c927f213c87e49fe01fe01fc0fe1c7d863e0e18e999999999934bfffc0deffffffeabfeabfeabf60db600000de06d802a802a8050036c00de03481b401f801f803e0092402520000498000007f80003c927f212c87a49fc01fc01fc0f
  | 1, 5 => 0x2fc123802122fe6868686868d3b870761838086386660666064c2d03e1c1fdedd0187878787870c4000000001581b600aa00aa0140fe79279cff1ff36ee66ee66ecbf40f810737b74061a1a1a1a18212ff7e3fb29a2fe787d787d78ff936d92defff91b7fffe01fffff0
  | 1, 6 => 0xdb6db7b0de06d917f917f91fc078e3fffc2040015555555556b91e38279c1f7e7de66ee66ee6db40002db580000000001555400091e3e279f1fde71e667e667e6cf40003f2100000015401540154091e38279c1f1e716666666666cb55a69b6b66a7841dd559801debd
  | 1, 7 => 0xf249fc84f216927f807d007f03fc927f39fc87e49fe45fe45fc9ff249e080f21f927a807a807a038bf978fc8848bffe1e1e1ffe3cea145904200018a800019998000bc927f213c87e49fe01fe01fc0fd01a1c0ddedd0007878780070c6edb6db58006f6e0001fffe000f
  | 1, 8 => 0xffffe3e0fffffffafafafafaf38bf07afa4848bf9f5f5e1e1f7fef249fc84f21f927f807f807f03ffffffffe37c1b755ff55ff57f90db6037b0880000055005500ac340f870137b74061e0a1e0a1c014492ffffffe4247fffd5557ffe4000124a40000015554000156b0
  | 1, 9 => 0x6fd3ebe9ffe6fe7ffff8787fffbffff9ff3fffffffbfbfbfbfbefffdbffedfffffe7ffffff87fffdbf07af83cc9bf9ffe1e1e1ffcebb6d0000001bdb80002aaa8001bfffc0003ffd090aaaa0000a940f249fc84f214007f8055007f024bf478fa0fc9bf9f9f9e1e1fbee
  | 1, 10 => 0x3fc9e7e4333efe7e787e787ef3fff27ff93ccfff9ffe1ffe1ffcf00001c1f00000005050505050c7fffffffefefbfdfdfdfdfdffffffffe3e0a9b2fe7878787878f3b871f618e0200004444444444905e386f9cff1e717fe666667fcb7f9e7f213fc7fcdfe89fe89fd0f
  | 1, 11 => 0xfffffc84fa9f927f807f807f03fc927f212487841dc01dc01dc0dffffebe9fffffffffffafaffff8bfdf8fecb78bffe1ffe1ffe3fefffffdadffffffffffffaafffffdb6ff6b7ffd091ffff5401fff97ffbeffdfffeff7ffffe7e7fffc00000001c83e48aa00aa00a806
  | 1, 12 => 0xffffffff9a9e107755775577af468a09a5000694400019998000dfffffffffff4247fffd5557ffe7fffffffffffffffffffffffffffffffffffffffffffffffffffffffe7fff3fcfffdfff9fff9ffefffff0108ffffffeeeeaaaaeed9bfffffffffe7fcdffddffddffbf
  | 1, 13 => 0xfffffffffffe757ffff7777fff640b0505800640600001e1e00015eba279cfffe756eeee6666edb7fffc0003ea7e48aa00aa00a806569a6dadfffe347fffe6007fff7ff278f83ccfff9ebe1ebe1ebce0036001b0cc00180078007800c0000000015934060a0a0a0a0800
  | 1, 14 => 0xffc90000f33ffe2aa82aa82a51800000001dd9090aaaa0000a940ffffffffffffffffffffffffffffffd24a7ffd091fffe0001fff0fffffffffbbffe7ffd7ffd7fffdbf4c0003ff9bf8aaaaa0a0a946ffff6fbdffffffffffeeeeffffffffffe73ffffffffbbffbbff6f
  | 1, 15 => 0x170e712222222222413f9e7fe727c79c5dd99dd99df2dffffffff9f9e717777777777ef57ae9bef7ffd091ffff1111fff9ffc9ffe4a132fe7d787d787df3fffffffffffdbf9fffff5f5ffffbb6db6d60010000000555500027fffd2003fffffffeaaaaabfd46
  | 2, 0 => 0xffffffffffffb67fffffd57fffff9e7fe73e87e49ff11ff11fe2f52086c84f21e107f8066007f037871c000383863a2222222220425eba4929fffe757fffa2227ffd30018600f0304020606060604103ff9e3e03f3eff7a7a7a7a7af3bfffffffe7e5081dddd5555dfb9
  | 2, 1 => 0x5eba0000fffe752aaaa2222a511bf4f8f83ff9bf9ebebe1e1ebceffff00009f9e712222222222413ffffffffea5001ff555555feb9ffffffe4fffffffffafffafff3d020920878380106666000064d0f659fd8cff1fb27fe67f807fcbffffc9e727e79c5999999999b2d
  | 2, 2 => 0x3ffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 106 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 106 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 273 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 273 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 273 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 273 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 13
  | 7 => 579
  | 8 => 628
  | 9 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc4cb84b0ac75b2bfa8516d289d3d2a088f7b73908b0cdaa27dd712257b5d23ba3b0cd059391817f21b6ee9ee1b5f297e1052c6a8
  | 7, 0 => 0x1677a176166259e615684f45150382cc146ac20b13ffcb9c1395206a133bc21e132f3bae1320f996130cb9c8124f981e121b1c331202920311d3ce4311a83f7a11a581a2115ba47c10cb24df106f59aa1019022e101329a20f9bb3750f950e8e0f3ad1d20eda3acc0e150fb00ddda9c50dbeb8340dac57240da73adf0d69f8b30d576ba70d3721ed0cebf57e0c902a490c51f0e90c09eee00aec1de60a8910280a35e04f093b4bf109380fd4092e377c091783d608c81e480891d3ec0821da9d077787380733596005adbcb60538722e052b3200046c56c70453a71604311bd2040ef03503b6601302f837d30247ab3101f65bcb014f1671013e243700bd3370
  | 7, 1 => 0x31b0e48b3164e7e830fdb59830fc9c9530f7131730e893b330be63352f6b9e072ea2529b2e51cea52e2d98992df7d7e62d72c6fd2d3c4e342c0bc31d2bb9876f2b6264c42aff62512a97ccdf2a84f4352982ed88297ee83428e171ee282aaa3b2822d25f278a8ea826cf67d32690bff9265d76572634f4c42616ccf425efbf8323daaaca236cd5f9235fd2db2334d74e22ee679722a62f72228d49a2207271d8205b4efb1fb8a6361fa559511f5c8a321e502afe1ce49a8d1cbc460c1c71e4881c70dd7c1c530fd81c1b4f211bf5e1041bcad3701a7523101a1ea2181a17114719a3723617edc1b717c4581e17bbf6e5173526841733f61516d7da11169e87ee
  | 7, 2 => 0x5131396850e3cf25509bc7875022699e4eddeff44e93eef04e898dde4e04f6154cd704a94cc6422d4ca2adc54c83a5fa4c1276ec4b55af064aa6d8864aa1671049632c644925344149180ac04910688248ac8947485f1f04485aadf048471d1647a1cc1a4658817c460049f444b8afa1448c154e4410d9a14324562142d1484942c9f486421dfd194211d0224128b85840ace5ed3ff1df053f80208d3f4cc78b3e14c40d3dc4fb483c7aba583c1464d73bb7bdcc3bb55a9d3b338adf3a52722a3a3594ac39ac2e7f3976f41c396b9b11395d73d2390fcfdc386bca8c3782deef36c9134d36c2c61036b585e234dbcbf63433a31b328181fc32607e9c32039855
  | 7, 3 => 0x67a4c949673ef015672a9d2f66b53a3f666162a165fb578f65a550f965371b5d64e4a61b64b2fce363e0daa363a10d956370652b628166f9626fbeda6234334b61b2090b6143415060fd27c85fc5e48b5fc444005f9283995f57bf115f153dc55f0aed525eedaccc5ebee4765e5e75555e542e935e308a1e5ddcb2805d81b6995d7c42285d448e255d2738d75cecb17c5cb26b3c5ca815a85ca274f65c539b3d5c13b8715beb439a5bc1c96e5b4549cd5b2f385c5b21f82e5ae54a305a51b06859b96e7759b50b985945158258a719bf573d22f156eacb8856b5173b569c25a2569aa5a055d15a345525312454e2d8f75476faa353da5f2752d7e4e851b27c0b
  | 7, 4 => 0x8824f982875bae1686edd94586d2dcde8698f6258676c0da85325e86852758b6850bba19847892e4846045eb8422344c841c76e0840254fe8159c9f08150ff198146080f8114bdd580237b1f800163fe7feaedc87f16c98d7f0181c57e82ca047e09bf007ddf8e827d1b6d1a7c4788747b2df68d7b22469479fe75a079d4591d79a807f87984b05677cacf2077805b8c7708dc6a76e2be9a76996a72758fe13d7570c6d27550630f746f70fc73eb9fbf73df3df27352e457722f1a6070833a4e7050e3036fea429c6fb786d66f73b4f66f61bd9c6f4f4f2a6e290c286d2c8b806ba5a53a6b7f01cc6b66ef9e6af397156aeacc3e6a409202699823836841a67f
  | 7, 5 => 0xa8be96eda890d603a877353fa84c7657a7732e94a6b6a45ca5b7b460a5b70c88a5475634a4e4364da4a9a228a4a0d751a460e4d3a3d1e73ea2d4b0bba1537423a13bc272a11191f4a07a1b65a06b4552a0451ab59ff2851e9f93ba689f365de99ef5815a9ee8402f9dede79d9dbfc3e49d693aad9d3b690a9cf143809c54ffba9bf35a899beccdd89a018e79996641689930eee7991dcefd9876011e9845fb4397e69531970f0a4797033c9d96c78a5796c3850396a2bc8f93bbc17693745b2a92e1083491c5569d9079741d8ff1716e8edb3c378e9fe9448e8f709d8da787ef8da15e9c8d906a3a8a6a40068a5c58138a11c3458a0358c089b5f81089187f71
  | 7, 6 => 0xc4204b19c40f28ddc3f6020bc36abd8dc24e5a2fc15db5ccc0e8fbcac0659019c03691f8bfa908e1bf87a256bec7264ebe32d5b9be31eb63bdd2b3b4bd67066dbc7c18cebbd88bbfbb9b624dbae60d6cbae25455bace1b3bb94fde4eb9279b05b89a4bd5b7fe05cdb7b5fe2fb7ae08a2b7a1f54db777c4cfb75b6273b7599c14b745e89db73af671b71603e4b6bf8d3bb6a4277fb6960dfbb655174ab5f12616b5c738d6b5a4d64fb5a3bbd3b55bb435b398956eb316b22cb30d6536b20c4066b1bad7c1b17be717af18598aaedc33f9aed6b252aeb14435ae457934acf5c393acc4bd5cac916bceac013418abd70eb2ab8d39dcaa7fbb4fa9ff5d3ea8fecb86
  | 7, 7 => 0xe0183b01dfc27458df3f092bdebad3e1de5c4386de096a95dda7b50cdd85be9cdd23eededc8abbcedc3ecb7bdc2f9540db640746db17a115db126aabdb028047daf1cd85daeafa2fdac79d07dabf9265d8c49050d8b3a6c1d8ab8c6dd6cee20ad633f60ad62b2b33d5fe0f03d5f04245d49d8724d3e96be5d2abcf64d22c0c31d1817556d15ac8aacfd87c68cf121335cf007eb0ceb9b6ddce6bcf8ace46616dce143b7dcdc1954ecd97494dcd955fcccd7b9949cd679067cd3d5fe9ccf611f9cc32499bcb82671bcb7526edcb214f4fca6f4a3bca14d887c9f72772c9f7080bc9f06b21c9e265edc970e913c96dabebc8c84686c74bd66fc61e73d1c4a1cf13
  | 7, 8 => 0xfdb3b671fcef2995fc792c06fb762a92fb4c067bfb48ea22fb3de12afaa06856fa979d7ffa4d8e88fa16eee0f9fb3edcf884a177f7aedcd5f7ae3510f7a0f4e2f766e720f7410804f6620b80f65c70c6f55246cef4f981c9f494334ef477ebd1f25056e8f22adedaf2132242f16413b5f1116d86f0efa983f022ec49effff156ef47096bee9f484bee630395ee587d50eddd5b5fec9982bdec3446d8ebadf43beb31f22aea27aeb4e9a62eb9e88cbd65e79e3c28e618b202e5ef4e3ee5cf83e1e5784610e4d20265e4cb9d88e435a3c2e3d9d697e3b56851e3873068e35afae6e2989782e270f368e1e899f6e1db59c8e123dac1e07ee5e7e07e1902e02ea024
  | 7, 9 => 0xfee120e7fed42663fec8e3d7
  | 8, 0 => 0x1baf34d31b7a5e6c1b2c93f61afe2ed51aea0a4d1a8a871e1a69146e1a19358c1a017ca4194af0fa18d249fc17f479d317beeb921795e89716a9a7d6168f19c1166637bb165c07191634e8be15c9f8f41526407d137a925a13741cbf12afea601207000812034bf411f56dd81134d98b1133706110fb98ac0f3fa5900edacd9f0e24f7b50e0eabe20dd52f760dcb36fc0d0d0f390cd5cba30c773f860c0d30c80bfe0a830b006cfe0a7c280e0a7b81a90a39349c09cffd8208f35af2089092cb0833f081077fc41e069910f8068a022606561d7e053879fc0449746d0335e21d02211b0c018e46f8011ae94c00e490f200e40cbc00e34df100cfb35b0028e6e6
  | 8, 1 => 0x3958a0f3394fb8b438e1339038ce8fc0375cae6736b8da2f36749073367039433665029135ca05f6353ad8eb351f28e73415ef49340a2dc33380ffa7330faf92329b60fb326090e2321af59831e4c1ee31cd2cc2316461b0315793512e8161812e4d59812de250752dc2dfc42dbc729b2dba14ed2c54b4db2c1b908a2b7606152b6edaf12b61d0852adb030f29d9da5e29c14690298a64c9298482ee28c93b4a2788a41f263c19f425eb3ab624ebbc0224582c842433e4f423c8f7f1237cdf752337f35b20ffd2cd20fe59dd20d53b2f209f67771fbbfa2b1f598dcd1f521a9e1f3737ef1f233dd11eb998df1e9031351d6cc1251c4f9d401bff427b1bfa5e07
  | 8, 2 => 0x55ca6f1f55b0691a54b439e8545cd59953064a7252da947052d9dbb35288adbf52307e3350a5f51e50a4bc874fb656414fa6d10e4f47666b4f3dc68f4eaf31d84d654bd94d625a1e4d3988b54d1f0d0a4b8bd0864999d4f848c49ed048812873485d335648262bfc47fa03ff47e83f4847aa86504732c7a14729fcca4719203d46710d20462a81b744a1f91243ef3faf43007ac442a96605426ce24241bedf3841a5e61041579f7d41533fe140cb005240c7e707404f1c0b404bf1993ff68f7c3f3c68383f2f8ff33ef803273ebff62d3e8e344a3e70b6583d421e443cecc7523c82caf53c5a87423c1a0eb13b6409d33b44520b3b20111c3a4adc8f39def1f9
  | 8, 3 => 0x6db13d6a6ce1db266ccea5ed6c7230226c3fb0cc6bd100ab6b6945db6aad1ab5696c7d4d68cac957687be4eb686b79bd67fe436467c383356673a3f3661c891c65bf9eef65a9e55465a3f96a657e3cb1653f8376650d018564fe0ced648b31c7641f1403640b0b2163e0daa363457f7262e4a82462c0d36d623d59bb61c4ca09615fcb7160de9ed75ffebdc45faa0f485f41db0e5ec4e5225e46c38d5e10b92b5dfdfb1f5d9313835d16d8ca5ce185ba5b642e405b5f44915b4549cd5b0a368f5b0107145ac0cf515abc8ed05a3189ca5985c23758d9d41758d4d8b158afec95586cdc5d5863acf85852fa17582b812f57071c3856cab36256bd2aed56bc14ea
  | 8, 4 => 0x80bf2f29802e66107fd0a08c7ebd698d7eb1fcf27e6dab6a7e29b6107df89e587dc3de7e7d7af2fe7cd1c3137c5139427c493b477be224367ba151157b6994847b36ec387a915ed17a7d51517a73dcc57a55ec897a4a86af7a2aab2279026b76789c2ad678668a14781b5a2d77cb535677a9b5ef775fe21d76f5200b765248257610422375f5044775835276757993917506df3b74a06e04748f851c744b2fc67433b9e77432ac4a73f1f2d173d6544573ce2ab673c806ee739aba4d72b23c1772973ea3726fb1a8723112c271a5fb01716e180b712eded371219ea5709f29e0706ee5426ffad12e6ff842d26fe1d9f36fdeeb236f96aa0c6f3bee466e99fac6
  | 8, 5 => 0x95beaa369575775e93ef512a93ed392e92e93b1e92e0a5cc92b76c1d9247594f92271bc391e15be4913ca0a8913b183990ca03d590bdf752909eb996904481bd8fd5b8278f76f72b8f2bc7448ebcff4e8e6174548e51afca8e446f9c8e158a828dbb17a38d7d2b808d6ad0bf8d4cfa1f8cbc55858c9532ee8bfe1f158bd5dd3d8abc432d8a80765f8a5c00318a31c07589e55ab889b41fc0896c6154891d8b7388f3d1a2884553b487d44ae6878bfb77874219ae873abcfc86ca8c4986b12f5d86ae6631869920c3866a8faf863e8dca85d3cf878584a56f85618e778552cf17847d64f584515c62841082cd8379858d8335bccb831979238245fc6c81609163
  | 8, 6 => 0xb4125d4eb3a73663b36f1e86b2fefee4b2eae545b1c03c6db1b9b89caec60e88ae42d19aad5b52d7ad59fbe6ad2b887fac905a35aba72f48ab8dad2dab8343f3ab31a285ab24231eaaab0016aa8f5ebaaa7a4ec3a87d0737a86d7689a850758ba7da70eca6ca2c42a6132c8fa5bb94fba4219285a3a5a005a2dc573ea23a47c4a1f93924a1d9244aa1798e48a1227608a02f27be9fdffdca9eb0b8559ea809f79e7fde839e5286c59dbed3489d99e6009d5b548d9d4346a79d36e4da9cc887c49c2db8489b2729919a6fb15599e605dd99601a5b99563c29995474299953801d98a02c33973ed5bb973ed327971b78fa96f806e596d0746a95f6170295cf9faa
  | 8, 7 => 0xcbf8a2e1cb9ed109cb56f0a8cb22ca65caea6e3dcad798a1cacc134fcaada87dca5fb61aca247a61ca0f6bfbc9c2ec3ac93813c2c88e04d1c8056c20c7b2b977c6de38e4c6d1527ac6961c3bc665ab70c65c11b6c5d12534c50159e2c4fea445c4c3a943c4724e40c401c7bcc3fbbc62c35c2706c28895cfc2838668c2797b39c2054b3fc1c7c6d9c1a17268c1162fb5c01f313fbffa6377bf932072bf604b5fbf45b7d7bf203be4bd343ab3bceb6dddbcd86f7ebccc0212bc7ca9c1bc61b383bc493651baf6b536bac7e909ba7e2584ba1050b3b917cd8fb91526ddb8e99161b8d96746b8c5c946b7f3667ab6e81122b6074455b5c96880b54ee1f2b5416367
  | 8, 8 => 0xea6b2033ea52f08fe9b49d18e9b0e5b2e98d012ee90c618ae7919837e7489cb8e7484ecae6c9add1e6c5ad87e682d354e6666fb2e5439b84e4ee52bee3e7eb29e39c45fae25122e0e1f929c0e144e1cae04b7191e02ff8c6dff6d8e6dfdc66f4dfb3e33cdf995cf2df80c0bcdf632782df3590d5def13f23deea97d0dd4e61d9dd2676c2dcdb46dbdcae7700dc11c6f9dbe4cf51db9620ccdb8f2f5ddb22e5a3d9ce1a0cd9b0c9aad8a178c2d85ec19bd7575791d5a17579d5785759d56e1b5dd4f48d21d4950c5cd30a7f3cd303e22ad2ef3c3dd258d557d170931fd134612bd12c1989cf7e006acf56029bcf539ec1cf0f4546ce88a557cd12eb77cd087d4b
  | 8, 9 => 0xff42f187fefb13fdfe2600bafdcbb131fdae81a5fd04dd5bfba678c4fb615ed6fad91c3efa8ae9a3fa15893bf81e769cf7e6f7f4f7e43a7df7705476f6ba45b7f6b1a46cf5fca222f5d284e5f589f083f50052a3f4802d3af3efffe7f3b5d1abf3af6996f3481209f2d80fa1f2d2750bf2cdd8a2f29f9c74f29d48ebf27bd459f2721ab8f1551f9cf11ca230f110d2ecf0f52b22f0ec9208f0cb414af0ca0198f0c136c1f08bbb4af023cf4bef56e089ee5c5056edc89cd9ed77f201ed407379ec02065ceb6e52dfeb6b4fc6ea7dd9e1
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47dec9a6b6ddcd7784cd087d4bcbc2a3a1c45d8fa7c2f82f95b2f317faad4d2290aa179779a4c8726fa31aba407be7163e63e0daa34d8b8bdc3f2081f1343d60ba2a92cbe4227957f71467593812859ef0120d0f3e0a79ceff
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x344010080002018804000502440200631152010022a8210080006028804008c8284020000012100003008a90080000000008006a9a84020020012201002326a10080000000000008a900402004108020100000000020001902880400000042000000006100000b26a1008000000000c000008020000000000050022a8a100c1180454c07988aa08603c8455043010010220100000851008000080880401c432480301
  | 1 => 0x22a05100801040288040084100402002000a20100100031008000e048804000302440200600d52010030042900800c9200804002c82440200304c02010002c0110080040028800000b01440200058062010030064900800020488040084a10402000000a1000020280100800981048040064990402000001610000130011008009525080400c4202402000080e20100300849008000a038804000301c4020016414201
  | 2 => 0x6a08080115038804008a80c4020061115201000822010000115008804002002440000410402000002c82100800d9200804002000c400000080a20100208071008011504880400820244020005880201000342010000180254804004c9a84020062115201001024010080016038804000a8284020046006201000000000080016048804000022a200002000e201000326a100800161008000082004402004350c201
  | 3 => 0x868808000015440400002102020000101101000008a0808000005040400001922020000095101000008608080000214404000021220200001001010000064080800004104040000024202000008010100000608808000025040400001aa202000001510100000030808000031440400000142020000016101000008a880800002044040000082202000010510100000070808000030040400000042020005915201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x20c001010a101800404000
  | 7, 0 => 0x407cf1a3a70a9b3464c172c40a94244c911203c70a1a3050b1424407
  | 7, 1 => 0x2c5c4a714941091e58b0a1e38b264a6d222363c7232c3d117362908f
  | 7, 2 => 0x62c06a718b0b2b5e1cb205a9060f129572d14b151d18ad50f521d028
  | 7, 3 => 0x3cf09397661d217259c0d2e49ba71e2890b6cd5a0b3058b331ec4932
  | 7, 4 => 0x4e5849876d070f482448c8109ebe3c74b4180f942b0efdf3a7ae8935
  | 7, 5 => 0x93210ce99362c72c20b4c12cc9462d2db4a93223c65314f92890cd8a
  | 7, 6 => 0xa28cb54862a60f394d412a545bd03858cce26663cf885121314cc912
  | 7, 7 => 0x8aa474160d6a43525a3b5466892a4c28b4b2d1530e2cf68962d0580a
  | 7, 8 => 0x14da20c1e4ab16135453b9688b0a2c4a71a1432690151dd8d67284c9
  | 7, 9 => 0x4475c87148158fa01cb16402564a2c5ab166a4893d12269c32c5c516
  | 7, 10 => 0x7c607bcb0d46922038b366af0c4baf213ac88584076942a575c6ceb1
  | 7, 11 => 0x2c58f922c2852824284d04a552561ab8d90687c7593c5960a2c28d09
  | 7, 12 => 0x1458c4d1cc4949242a42172bdac52c34b2c5cb54981ce891214aaa1b
  | 7, 13 => 0x787128b14e5c222c3cfb79a58a4e713578b2a3c488672108d58e9716
  | 7, 14 => 0xb728941945972d58e848a60a23167b6a0b068a854312e5f3898dcc28
  | 7, 15 => 0xa25a6166f754129d10b122c48b461258a451571d8a18c4e168049789
  | 7, 16 => 0xbe2850aa274b401258c94263cb09a6e865350f230f2c5af539625c18
  | 7, 17 => 0x24587965e5ab988c284d747530572e7a8b51470b16a06530928589a3
  | 7, 18 => 0xd6636
  | 8, 0 => 0xd058912d39b412319e3e61a2709225970acc85890f2584c16c65b161
  | 8, 1 => 0xe1af7e12c3f8eee02b7e3dc4b4632d1f68f25b346b25a890f2428964
  | 8, 2 => 0x8fa3609e85b947e5cf216d3c0512d7cb80f59a71f2e02b6e51ea3661
  | 8, 3 => 0x15c46f12c34b7651b4b68ec3f46ceb8f0c72d8c56b1a3c916d1a3a6f
  | 8, 4 => 0x25df58915c23c7251f8e82dc358a8fc8b121fa31921448577e1d4970
  | 8, 5 => 0x25c387a2de4569ea58961f0b30f78e2b4acd25b8e31fa390ac24b40c
  | 8, 6 => 0x15907e1c5f3463145b4fa19e4967e5ef4eb242b867c3c4b78251f10f
  | 8, 7 => 0x1e2b4c7cbc34f6151cb69c784b63ee2b1e314a23fdd64a3fb505b5eb
  | 8, 8 => 0xc790b0c142b092d23fd682da725f13e75f11b1f912125b8fe2dcfc65
  | 8, 9 => 0xd9fcc7c25cb196d04878d15a23e8be3c947f7af8c551fb996fe2b8e2
  | 8, 10 => 0xc31cb0f2427866e1f5612f9a4b72c7f8969da585162c5b56d1fb0570
  | 8, 11 => 0x142b412244965f1fcaff1fa4b968e3fb9f22d1f96725d09162daa3e8
  | 8, 12 => 0x198786315d79121ff31a8d3af37a243c518e03f08fe23ffff2458512
  | 8, 13 => 0xdfc7beed3847c72458916d3c778a24278c7dca38f0fbcb8e619abcf5
  | 8, 14 => 0xd1c7d0ff3a4912f05b0f8d39ba631fa4569d7871e1245bc6813de3c7
  | 8, 15 => 0x25ae3efd24878ff71f7721e63d9225d8b18c43fa12cfc317aca48b79
  | 8, 16 => 0xfdcc674e02b82c8fa2392e248518ce3f8691e263fbd18fb16242896b
  | 8, 17 => 0x2c58547142867fc3c4b12eda3f8f157f0f1c22af8ac63ff71e65b892
  | 8, 18 => 0x25af392d44baebe1c0916c3a8916e04a392d0586f1f98f492f98f3e1
  | 8, 19 => 0x1594912c7af7672448972e3f788ac7a76fd
  | 9, 0 => 0x12251e3c7251e3c7251e3c78f1e3c7244a3c78f1e3c7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 4 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 21 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 21 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 457 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 457 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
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
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 460 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 460 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282364464865423768739433863899512832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_102543__k11_aux

theorem PEqualNP.Outside.V_meta_102543__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464865423768739433863899512832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282364464865423768739433863899512832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102543__k11_aux.upper, PEqualNP.Outside.V_meta_102543__k11_aux.lower⟩
