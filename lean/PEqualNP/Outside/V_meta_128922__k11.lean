import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128922__k11_aux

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

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x6666222266662222666622226666222266662222666622226666222266662222
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xea02ea02ea02ea02ea02ea02ea02ea02ea02ea02ea02ea02ea02ea02ea02ea02
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x606020206060202060602020606020206060202060602020606020206060202
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xee66aa22ee66aa22ee66aa22ee66aa22ee66aa22ee66aa22ee66aa22ee66aa22
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xcc0cc000cc0cc000cc0cc000cc0cc000cc0cc000cc0cc000cc0cc000cc0cc000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x222266662222000022226666222200002222666622220000222266662222
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xee06ea02ee06ea02ee06ea02ee06ea02ee06ea02ee06ea02ee06ea02ee06ea02
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x20206060202000002020606020200000202060602020000020206060202
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaa22ee66aa220000aa22ee66aa220000aa22ee66aa220000aa22ee66aa22
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaa0aaa0aaa0a0000aa0aaa0aaa0a0000aa0aaa0aaa0a0000aa0aaa0aaa0a
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xc000cc0cc0000000c000cc0cc0000000c000cc0cc0000000c000cc0cc000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xea02ee06ea020000ea02ee06ea020000ea02ee06ea020000ea02ee06ea02
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_19
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (2, 18), (16, 17), (16, 18), (19, 17), (19, 18)]
def r1sG : List Nat := [0, 3, 2, 16, 16, 19, 19]
def r2sG : List Nat := [1, 1, 18, 17, 18, 17, 18]
def mpG : Nat := 0x7f
def pool6G : List Nat := [20972644139265]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb765333e
  | 3, 0 => 0xee7bbcbbd7993b247b147c0a41fae47f2468194f1d57fae2
  | 4, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000a30003c0000f0000c000c0000fc0008a000a
  | 0, 1 => 0x50005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x438373034063350343033023
  | 4, 0, 0 => 0x4303
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf467078cc1f162
  | 0, 1 => 0x1d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfeaea7ca80ea2b
  | 0, 1 => 0x54
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 5 := S_19.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (5, 1), (3, 11), (5, 13), (6, 14), (7, 15), (8, 9), (10, 11), (10, 14), (12, 13), (12, 14)]
def r1sG : List Nat := [0, 3, 5, 3, 5, 6, 7, 8, 10, 10, 12, 12]
def r2sG : List Nat := [1, 1, 1, 11, 13, 14, 15, 9, 11, 14, 13, 14]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdb2daeb8d5ebc12657e3d3b016bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f5555ff00f0f0ccccaaaa00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x88e48d548d146884
  | 5, 0, 0 => 0x8d14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38bfa1f80c7436a05e07f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x18fa20ff8e70b685df007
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

theorem low_23 : Lower dom_23 roots_23 goal_23 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_19

theorem low_27 : Lower dom_27 roots_27 goal_27 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f00, 3, 11)] (by decide +kernel) (by decide +kernel) low_19

namespace S_30
def pairsG : List (Nat × Nat) := [(2, 18), (6, 14), (10, 14), (10, 26), (12, 14), (16, 18), (22, 18), (22, 30), (24, 26), (28, 30)]
def r1sG : List Nat := [2, 6, 10, 10, 12, 16, 22, 22, 24, 28]
def r2sG : List Nat := [18, 14, 14, 26, 14, 18, 18, 30, 26, 30]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [24284115374610]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000154015402828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831cb48cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa79ea5bff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (2, 18), (16, 17), (16, 18), (19, 17), (49, 17), (19, 18), (50, 18), (32, 33), (35, 33), (49, 33)]
def r1sG : List Nat := [0, 3, 2, 16, 16, 19, 49, 19, 50, 32, 35, 49]
def r2sG : List Nat := [1, 1, 18, 17, 18, 17, 17, 18, 18, 33, 33, 33]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972644139265]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 12
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xde6ded5fdcde0887d9ab9915cd273415cc90d529b6e75c00983bd00a7316d6a0564b80b03bb6269238483f671ffa3c38
  | 5, 0 => 0xdc4a32a1a20b34f19e9958d19c3a668157b2db944b5405dd459eb59a4213af592e5ade2926366b082368236309277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0000000e0000f000f0000000050005000500050000f0000000ff000f0000000ff0000000f0000c000c000c000ca000a000a000a
  | 0, 1 => 0xf000c000f000cc0000000c0000f0008000f0008f000a000f000aa0000000a00003000300030003e000e000e000e8000800080008
  | 0, 2 => 0xc0008000c0008f000f00080008
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30a20480820433dc043342043302b4301444308aa430928431c204304a44184044188204
  | 5, 0, 0 => 0x330410298410154061014861040b5308204298417014c20808a0304044309210299e2081406104a861040a5
  | 6, 0, 0 => 0x308204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9e0f4031d607f479f85a6ce2
  | 0, 1 => 0xdfe1a0dfadfa8e0a59de64a2
  | 0, 2 => 0x5a2fe2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fce00194e03e031fc194e6b
  | 0, 1 => 0x1fc1941fcfff068e6bfff000
  | 0, 2 => 0x194e00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
  | 3 => 1
  | 4 => 12
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xec022e66
  | 4, 0 => 0xe9de73a8e48ad369c68e4ed4c5df4773afb8a0195b724b8458e846e45332f6a141107ce134876aab29c5ac2a0d0f8b7c
  | 5, 0 => 0xe49a92e5cc3cd03a9e4f78d67edf20c877ee62684ae3d7b63ae4f37229c5ac2a18e3986409463f30
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8110000210400000a100000184000002100000000031081200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xd0a66c689
  | 5, 0 => 0x9249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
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

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (5, 1), (2, 18), (3, 11), (5, 13), (6, 14), (7, 15), (8, 9), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (16, 17), (16, 18), (19, 17), (21, 17), (19, 18), (22, 18), (19, 27), (21, 29), (22, 30), (23, 31), (24, 25), (24, 26), (28, 29), (28, 30)]
def r1sG : List Nat := [0, 3, 5, 2, 3, 5, 6, 7, 8, 10, 10, 10, 12, 12, 16, 16, 19, 21, 19, 22, 19, 21, 22, 23, 24, 24, 28, 28]
def r2sG : List Nat := [1, 1, 1, 18, 11, 13, 14, 15, 9, 11, 14, 26, 13, 14, 17, 18, 17, 17, 18, 18, 27, 29, 30, 31, 25, 26, 29, 30]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 6
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8f7434a4887f5fa97e5120315877a65c4bc250a0031214e2
  | 6, 0 => 0x92b4184b7f5dffb914e17f6b0d59fc0a0ab33ff3
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555cccccccccccc8888ffff3333ff00ff00f0f0f0f0aaaaaaaa33333333
  | 0, 1 => 0xeeeeeeeeffff000055555555ffffaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432615a32905832105326175326515432105
  | 6, 0, 0 => 0xa32105a3261060a32695a32b6160832615
  | 7, 0, 0 => 0xa32615
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f490dd0eda0dd0092ffff125f003f00cea30e40b700b6f22f125
  | 0, 1 => 0xff0efefffc000f48ff49fffc0b6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2440adcaed8adc8a98fffd92fff03ff0ce034e05b353b75235127
  | 0, 1 => 0xffffffffffc808a4cac48fffdbbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
  | 5 => 20
  | 6 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xee7f0edfe2ec858ae0c3f1ace05b7550d759c815d62d35d8cd39c9f0a9e727017f482aa16c51a7bf6519ecaa5e2e0e304f673110466d415d4538f1983f47ba2427b9bfe11f16380d0bcaea21007e8751
  | 6, 0 => 0xf8b3c781ea902df2e39fa026e269044ad5d7a2ceceef2316c3e14ac6b98e8086b762f0afb41bdfa3aacb8ff0a78f08149dcd98c6974979bd8fd54a876f4ea54c62f72036599be9b2569c8b90564c935634b0cb8f2c356191258c480e21a8620b202fbf561f16380d1e29e5df09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x102101c110106100021030610102100000030610300000c110000002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x53ba7987087652143210
  | 6, 0 => 0x2b42bb2404b2b2444222b2b2024b2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_51

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (2, 18), (3, 11), (8, 9), (10, 11), (10, 26), (16, 17), (16, 18), (19, 17), (49, 17), (19, 18), (50, 18), (19, 27), (24, 25), (24, 26), (57, 25), (58, 26), (59, 27), (32, 33), (35, 33), (49, 33), (35, 43), (40, 41), (57, 41), (42, 43), (59, 43)]
def r1sG : List Nat := [0, 3, 2, 3, 8, 10, 10, 16, 16, 19, 49, 19, 50, 19, 24, 24, 57, 58, 59, 32, 35, 49, 35, 40, 57, 42, 59]
def r2sG : List Nat := [1, 1, 18, 11, 9, 11, 26, 17, 18, 17, 17, 18, 18, 27, 25, 26, 25, 26, 27, 33, 33, 33, 43, 41, 41, 43, 43]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 15
  | 5 => 163
  | 6 => 155
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdbeb3770d7c05570d4cd35d7d27b93ffd0e0db09cf0bce69b85f676c61b1db0360b9b1395fd52c425e97d676313d80922373db4a1c9d517e0e8fe915
  | 5, 0 => 0x4fd137024f76ff444ca6f86a4c1250dc4a3e69ec48eb3d95480b13b744c080724409e564430ffc75421f50a93cebe3cb39fa833739ce784a37f8630f37f02343372a7c5d36592b573440e58e2f6ecb622dec53182cf183872b49df182a971f512a63c2a8262a14db25f5373e25c998632551b65024f1a4982348de19230ab1c321bc0f79201f63de1ef732a61ed0a65a1b616a0d19133cbf17cbe56315c7fb38156102e914f062e413c649f3139155721145c8b110ea060d0ea00dc20e8fe9150dcc620c0c0059830bd44e960a3946ef0a21b201093052a90886f90b06ada57b05bb7c08053ff4f804ac3d3b0401544503f3e906038be1c90323eb300264ab25
  | 5, 1 => 0xb73768a7b6bc4bceb3aed837b14649b9b0c9d09db02e15d3af2d6904aefe2c57aec7bfd4aead4d80a7d46140a6125f37a444a07aa1baec9aa1366c63a07b4c549fc2bbf09e391b919e325c2a9c244b169b7d850199fdc88a999831e599040e1698efb2e297eb23519653187f9644849995dfbc9394b85f8992e3088391715b76889fc2ef878a013f86a7cf0986592fb584e5d0f27ecabef37daeae6a7cfb2a737c1c17347bf4df697b6127ac7b360c1d7a16962378d9023f76ae970974f50788728a884f70a9fb27704288986eecf4856ce2e3cc6a0efffc699167cb61fc3ff660784b955b794efd5ae584b958ada555586708a555d9ab8c54747d90535eedd7
  | 5, 2 => 0xfbab7829f69e406bf5f2efcbf223f341f0365eecef5321c2ef2fc12ee778ff23e5cff3aee59679e3e266222de237f4cde1813b6be0ff092fe0452f9edd7ec477da8ccf57d947eb6cd93507a3d91c4c91d91be07fd6b3be13d677e492d6146af8d5cad978d4374d11cf1bf316cbf7c864cbc8bb1ac8d85f2dc429c98dc3e5d254c39fd084c24164b4bac1e657
  | 6, 0 => 0x5dd032dd5d0e41fb5d06a59a5cf4d2525b7c3a935af908cd5a1c091958550ce056132c0154a8fd2553f08e06536603795315701e519c681a50fd74fb4faa48a44ee5c86d4ee0f1de4db5d9b24db527d74bbcd94549a5ccad495a244b48d48d6a480b13b747e107764677704444c40fa44446364142ab7d4b41a37f503f6479383de9876c3cfbeaba3c55fb053be970a934c550773416765831a80ded2f4793972c4877812c18e56929dfe903249d610822e0944b1f67255c1c2d5a561c2b91e01c2883c71afd6b9b15502880154ef42414fef9e0134e83c4125ffa720fef5db80fd568ce0e310d2b093102920911589f090c821007e169e40657c9850323eb30
  | 6, 1 => 0xd0c36bd4d0b1d339cfd7de03cdef792acdeaa29bca1aedeac9193029c75c9e4cc62be9b5c1f2c1f0bb78fa15b32afe92b1857134b0895a51a7d25f8ca62f7472a60b8ae6a576a76fa30732c0a15648f7a01711039ff078e79f150c9a9dae82859d1f6fec9c1bdd46961dd61192cc13e3925c6e2e9257979f912c7f73903d756d8ec3f0f58b8e71108a001e73883e11d28715e09a86ef544e826ea74481729c497f60166a7cdff2217bb00366797e9de3795292f6777c7dbb76ae970975b96b5373f2fc8a7361c2ea734caeea721ce74f6fb458d16f4f97746d380ad06b26dd0e69e39a5d696d0a13690f83c5641c84cb620001ae5f90f1ee5ebcee5f5e119dbf
  | 6, 2 => 0xfdd207b7fab971d8f61500dbf1474e22f1098be0efa8af33ee31682cec490353ea01995be8c92918e63fe7e1e519d867e3d75963e3671ea8e021f484ddb676d6dd36efa1dceac13fdc502ae6dc3b20a1da90f8f0d929f383d91c4c91d7f7b97cd3bcb625d2dbdfc6d2502e8f
  | 7, 0 => 0xe4fac21bdf9b2bafdd329d31cf7e460ebc640ccdbc5f363ebb341e12a967b509a1841c5a9d544d899374a8b27d6da2186ecbae435bafac8c3d562263104786800d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000a0a05050a0a0505f0f050500000505c0c0c0c0c0c0c0cf0f000000000000f000f000f000f00c0c08080c0c0808a0a0a0a0a0a0a0a
  | 0, 1 => 0x909090909090909b0b0b0b0b0b0b0ba020a020a020a02303070703030707f0f00000f0f00006060606060606065050a0a05050a0a3030c0c03030c0c
  | 0, 2 => 0xc0c00000c0c0000c0c03030c0c0303e0e0a0a0e0e0a0a808080808080808f0f00000c0c0000f030f030f030f03e0e00000e0e0000505050505050505
  | 0, 3 => 0xf0f0c0c000000000000f0f00000f0ff0f08080f0f0808a0a0f0f0a0a0f0f0000a0a00000a0af050f000f050f00f0f0f0f00000f0ff0f0c0c0f0f0c0c
  | 0, 4 => 0xf0f00000a0a0000f050f050f050f05303030303030303e0e0e0e00000000f0f0f0f00000c0cf0f0f0f00000505f0f01010f0f010100000000f0f0f0f
  | 0, 5 => 0x1010f0f01010f0f000050500000505f040f040f040f04e0e0c0c0e0e0c0cc0c0f0f0c0c0f0f0000c0c00000c0c0000f0f03030f0ff0f0a0a0f0f0a0a
  | 0, 6 => 0xf020f020f020f02f0f0a0a00000000a0a08080a0a08080000e0e00000e0e00000000f0f0000f0f0f0f0c0c0c0ce0e0e0e0e0e0e0e303000003030000
  | 0, 7 => 0x50500000505000000000000e0e0e0e000030300000303f000f030f000f03f0f00000505000030302020303020200000000f0f0c0ca0a00000a0a0000
  | 0, 8 => 0xf070f070f070f07f0f030300000000f0f0f0f01010101f000f000f030f03c040c040c040c04f0f00000f0f0303f030f000f030f00f0f05050f0f0505
  | 0, 9 => 0xe0e000000000000c0c0d0d0c0c0d0d0000f0f00000c0cf000f000f050f05f0f03030f0f0303101010101010101c0c0c0c0c0c080800000000f0f0a0a
  | 0, 10 => 0xf0f0f0f00000303f0f0f0f030303037070707070707073030f0f03030f0ff0f0f0f00000a0af000f050f000f05f0f050500000000f0f00000e0e0000
  | 0, 11 => 0xc0c0c0c08080808f0f0f0f0a0a0a0a000000003030303f010f010f010f01202020202020202d0d0d0d0d0d0d0d4040404040404045050f0f05050f0f
  | 0, 12 => 0xf0f0f0f05050505f0f0f0f0f0f0000000000000000f0fa0a0a0a0a0a0000c0c0c0c0c0c0000f0f0f0f0a0a0000a0a0a0a08080808f0f0f0f0f0f0c0c
  | 0, 13 => 0xf0f0f0f0c0c0000000000005050505f0f0f0f08080808f0f0f0f0e0e0e0ef0f0f0f0f0f0a0a808000008080000f0f0e0e0f0f0e0e
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x648b8040e08b0040608a9440e4c90040e488804060809040e2c10f40e2c70d4060800c40e2c10a40e0820940e0800840e0820640a08200406080804
  | 5, 0, 0 => 0x160920420a2c19208014c03045c02a3041001e50e4c10420a2c18202014382221082a2160820050e8410400a082103c814f820800f2873a08b8050e0821c36a1c59a08414c8b04100287304c1005
  | 5, 0, 1 => 0x169820040a0c10400b9418208700283045c01450e2d68420a1c5921c014382585c028704ac02a50e4c10028a2c1a6084143822200a2830410b9050e0820052a1d4270411438b4c012a8006080804
  | 5, 0, 2 => 0xe2c10120aa1b0208e1518b0410028716dc20056c2c1004aa1c11700d543820801a28b04c52145160802566ac838b2401459200950299040129e50e0989128a1c59200c141240800f287041002f5
  | 5, 0, 3 => 0x322c1004aa1c904007943820200f28b04c4a2050e0808070ad85820201438222100287045423850e2c91700a1c59a0801438b0401d2871608a9450e2c90420a1cc022e4141820840f28b04100395
  | 5, 0, 4 => 0xe2e20400a1c584864143c2041002870411c2e5320820036a1c5c1080143c00411faa80608025516082007ca1c11700f5438b5a10028b064802550e982103ca1c5bc080145834c10028776082105
  | 5, 0, 5 => 0xe2e60400b2c1820801438b24412a82484420050e2c11494a2c1826251438b052402a8060808050e2db804aa2c1104a814f8b04012a8b041004850e2e38400b185820095438b040402c516082005
  | 5, 0, 6 => 0x608b804aa0c10400a9458208419a87240129e5044678400a2c12400954c820840f2983e08b8050e2c14e00a1d3040079439304012a87164988050e082009aa1c111009543bb041002820094f205
  | 5, 0, 7 => 0x6c082003ca1c5c10095410400799a820801c3350ea01384aa1c584860169820800f287161000d50e2e90400a2c1822095411108010283041083f5a22c10420ad8582084143d00410028796080305
  | 5, 0, 8 => 0x32082003ca6011700814c820801c28b040402050e2c131aaaa01820841658304012a87169882553a0c10400a1d40202e1438b04006283040129e5500823840a64582084143826250f28304100545
  | 5, 0, 9 => 0xe088253ca0c1040201438bb810029f160821050e2c10eb6a1c582b56541820801fa8750082585169821040b5c582080143980402a29f0410b805ac1c59200a0c11108014592080102d316082005
  | 5, 0, 10 => 0x1c5801a9554030411c28304542005
  | 6, 0, 0 => 0x160820020818582085c02060e2c104be01802806082005bc1d40b04118382080129e60f005820801940b060820060e2c1040175838b041083f6302c1040081838b0400a2560e2c1002095838b045c02560e2c10400a9801916082005
  | 6, 0, 1 => 0xea0582084185820801c2060f2c58200958c0b060820060e2c104016d839d16082006001c1004a79400b041082050e2c1004a79b107160820060e2c1007095838b041006160e2c1040151b0071608200616082002881800716088255
  | 6, 0, 2 => 0x160c1040051858304100106160c1042e01838b041003f616098a408018007260820050e082003c6d838b04100646001c1110801438b04b020060e09891080180020800f2050e2c9820801838b044420060e2c104c60185820800f206
  | 6, 0, 3 => 0x641c58208418382087001e60e2c10400d5b307160802560e2c104016183980410b8060e2c1310095838b04100806641cc0b0401ab0716082006bc1c582084183a8041001e6000c1042e01438b041006560ea010400e1943616082006
  | 6, 0, 4 => 0xe605822e01838b041001b6641c10400798583041001e6160c10400e1838b4c1001061609884008183e8160820060e605820841af07041001e6641c5820051800750082385002c18208417387160821060ea058208e1838b04542006
  | 6, 0, 5 => 0xe0821700e1838b041003d60e2d3820801838b041002e60e2c1043801838b045c0146001c5a60841438b04012db60e601040079838b0410a1060e2c1042e41800716482005001cc022e014003041001e5001c5820201438b04100696
  | 6, 0, 6 => 0xe2c10401298007041081e5d61c5820801ab07160802560e2c1042079858304c42006ce1c5820801838b0411c10616082004a81838b04100306d41c5820801838b056821060e0820028798382080081e60e082170079838b04107006
  | 6, 0, 7 => 0xcc1c58208418382561001e6160c1040095838b04c421460e2c131084183a816080256307c5820801b60716082006001c5920095400716982005002c1004a8143820801c1e60e2c10421658c87041001e60e2c9040095838b04100556
  | 6, 0, 8 => 0xea05820201b307041003860e098840079af0716080256002c10400cd540b041002060e2c10e009583820800f2a60e2c10401b58c87160820060e2c13100518019041001e5641c98208018c8b041001e60f005820841838b05682006
  | 6, 0, 9 => 0x38b041082560e2c12b0801839816080256dc1c5820801838b041005960f2c5820801800b06080255001c58262515907160802560e2c1004ac1b307041001e6
  | 7, 0, 0 => 0xe2c1040079838b04100386001c5820841438b041001460e2c1040041838b0410b8060e605820801800b06082005641c5820801af07160820060ea05820801800b04100205001c5820095438b04100256cc1c5820801838b04c42006
  | 7, 0, 1 => 0x7041001e5
  | 8, 0, 0 => 0x716082005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe2801eb4b9d7d78a3ae563a6ea4e2801e1f01c22b1d055752e0a
  | 0, 1 => 0x9b9d7377f7be6e9282003a9c5f5a4fff00c8c51902968c5371c5ee
  | 0, 2 => 0x80c7401238e846bb9f054542a0aa4e7c01ebf17c6939f0028ad1f5
  | 0, 3 => 0xeee2800b6001febbffc57fd2e7f0a00015e1f47c3ff8a3ff77ffee
  | 0, 4 => 0xa4e7c01e3f47d4d4e2c8f771400ffe28ddffc51d6d7ffc8800ebff
  | 0, 5 => 0x5b183fea2001d7c3e83a7773e6edbc74fe94001b96c60ffd77ff8a
  | 0, 6 => 0xf4f88e15dc5002ba9705250006e001d701ffcf9bbbb9f37121c580
  | 0, 7 => 0x5a300000a9b8440008f8fc071a4fab0048716000075f75252e00
  | 0, 8 => 0xf5fabeb6bc5003ffeac8f87c1f1c0c20c949ffe47d3e2f87affff5
  | 0, 9 => 0xa4e2801b78e9fd6c0037787c1f5b5fff2222306472b1d05000eb8a
  | 0, 10 => 0xffe2823fff5645d5eafabf9c5ffffe2815e3f01d7d78a005273e00
  | 0, 11 => 0xcac7415ffcf8280060c8f8fc1f12420801b7beffd0108322dad1ff
  | 0, 12 => 0xfffabebffffe0000003fd752e00cac7401ffcf802ba97057ffffee
  | 0, 13 => 0x1ffcf8000060fafff3e0affe7cddffffe2a021500777ffee
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff000000159a00000000646b96c0000001f1f81e3235cb67fd66bb
  | 0, 1 => 0xc884051ff59aeffeb35d9b9469300fff886ef7f5ffd4cbfe4146a8
  | 0, 2 => 0xd72886fae55fffffffe44202800d7289fff9bec03ffe20029944
  | 0, 3 => 0xc800001fe000ef23fff67fd66bbff00077f1fe5f3fc001de47ffec
  | 0, 4 => 0xacd01f1fe5f0dca349ff80000ff00051fe0000003ffe2007ffff
  | 0, 5 => 0xff000760000003e3fcbe647ffecffd72ff90000a3fca35dfffffff
  | 0, 6 => 0xfffcdf7fe0000322b3547f8003b00fff89ffae5b3ffffff8014680
  | 0, 7 => 0x5328801ffffcdc0009fffe07b00532886e51a4c03fff60056680
  | 0, 8 => 0xffffffe6e00003fc00007c7e6fbc8d72d801fff5fe3f37c007ffc4
  | 0, 9 => 0x191ae5b3fc00147c7f97c37fffae0000003235cb6007ffff
  | 0, 10 => 0xff00027fe51a4cddefebff946bbff00077f1f81e0000000007ffc4
  | 0, 11 => 0xc884051ff59aec00a349fc7e0783728d2791ae5b0014ca27fa997f
  | 0, 12 => 0xff53289fffff1000001dffd6680c8d7289ff59a03fe10147ffffec
  | 0, 13 => 0x1ffae510014ca27fc2028fffffffffffffc0210007ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 111 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 111 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 111 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 111 then wireAt i else 0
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
  | 4 => 11
  | 5 => 200
  | 6 => 204
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xef83dfdfe57ec7f1d4ec01efd01072cdc342dc8aacdbd35b9557345290a16d9e8a0093da159000760b4314a0
  | 5, 0 => 0x4fbfa50d4e9fa99d4e6b5c9749a5ccad4658f838464c71d245107b9544be3f4241773b2f416532823faeabd03f280e543efe309a3dd896953d8a7e9e3d0aafe33d0786323ca3a35638eee08a382f20c1360da727359ae65f30720a492f91c9742e5b39782dff281d2c2f71302c2bb66d2bfabf222a789da52a044efa2981b48d28a5e313285c1a88278b0a2527882bf82139bd9e20a57fe920912b1a201e6a521fc687291f37eee91e682a6a197188f818debd6b185d57ef16b2f523154ef42412021faf11a6998a1001e5870f0260ba0eedb47e0ec24c770e672c910d52fb880cef0a220bb58c450b2302c00b20287e09db6df90836f61907c8639302f8d6f6
  | 5, 1 => 0xb32a4245b2a51c2db1591820b0723cd8ace04becac4fd0d0ab4b065ba96f1a36a5f5d5cea440a3cba4128fb0a2e45ba1a229d2faa1841c5a9f78656b9eedcefd9e3d16699d02cd0c976078ad967b719a95da5ee892949db790bf9ee98bc1a5578a730b7f8928a02e86c09ff185356fb982781324826ea74481d512ef81d2e59e80e94d2e797e9de378d05f0e777c7dbb7605be817489392c742fa946736d57097361c29472724afc7042ecb56ecbae436e5a87dc6bd2c0496b9a0ca06b6a66e269a212f168a4bde0641c25aa6274d20460cfb0565fc7fb5f5f26cc2d5eb32d395d15bada5bafac8c5b2dd11a5862d81757d04e9257a28dd356370fcf4fc89ba9
  | 5, 2 => 0xf80426c7f642eaeef630f00ff5a3ac71f4d6245ef452b6d3f2ed2880eded11d2ec3dd300eae493b7ea0025f7e97dba26e8fc2edee62e0954e5fcf6d5e4fac21be4118637e3c8bb26e2e76b83e287aabadfb3d43dddb676d6dc27884ddbab0cfedb5f52d2dad1101bda69a261d984d15cd5dc3eedd5cf781cd55e7994d526f4a7d3e01d90d15f570dd082ea72cf7e460ece861ae3cd938a26cc71e047cbb75136ca1c9840ca01e799c980040ac8d7c408c8cf1cc2c7790d20c72c7746c6d8725ac6d5942dc6c1e011c62be9b5c5eeb8e5c5204708c372770dc232fe10c1f2c1f0bca178e8b9bd1fd8b8475872b82c25a0b5b31b0bb48d8106b3bc70a3b3b99276
  | 5, 3 => 0xffe3dd8cffd716bbfb878ad9fb64177ff990e071f98e0244f945d06af8c01b92
  | 6, 0 => 0x41bbbb9d3e7591563e70bac73d5622633d45a29b3ce606333aeb8cb53a9ef4f83a094dee3983e33f396d0f6e38c9eb16385ec8e5378eeb7936af15f83527c71d34996d143483af6e3060454f305ed37a2fd609292eb3dbda2d2ec19c2cc19fda2c72e1272b7939922b11d46e2a827dde25f6645224bd8a782476f5f6240767322395a0e3226cfde9220bc566213b33881f65d2121cf4c71f1c311d641bc5544f1a7060ed19c45e5416677b4c15ba0beb15862d3b14ecd21f1036f8d60f0260ba0e6d31dd0e5af45c0cfab20b0ca4cb440a21e8d209d5b74f0994c1c506b4a15706a72c5f068985ba0620e99a0447e24703b23b3d02ba013b029e0a3401747920
  | 6, 1 => 0x8feb42498f8041d08e23c4498c9020d68be91fc3895ee1208902944a82c025a782bb4f18819036ec8114018c807c05e37f95e64c7eb9f2877a20cda37872fb36766ca3b67493c4e07216ab467010d4096fc3cde36b7ed9ce6905cf396842039367e03534670f24d1670c46a4640fd9c663b06663629c355a61acb038601545c65fa284fe5fa23d215f5742815f4ab62b5f4421ba5edd3ff35e63dae35e6198e25d6d0d2359d0c18c58f63c655862d81756370fcf53de0391523241d6518fca97501b71054ee98b7b4d507cb84d0b67864c2eb4744bc13e3c4a25c1144a002b7b49ce25c8494e4b3548727a024638bc0343e5a6ea43c9baf24370c8e142ab3da9
  | 6, 2 => 0xe414ccf6e3c4be77e1adeda6e13f0746df9b2bafddc13115dc4e573ad9ec5d2dd9e5c8bcd7735298d6dc53aed6a39f5ad6572792d64db893d57ca830d579ca03d50c53cbd3d117a3d3cad621d2b6a518ce10085dcdf7ec3ecc317199c6d05b76c59e75ecc3c051f7c2e08f1ac1a9de74c0b515ecc025d92fbffd4df6bf8fd7bebf67a6ecbc5f363eb960281ab9173858b91261c9b8ac1506b7e7499db3e83135b038cdb0ac2d6267ab56daf5aa1a58f5a9833453a828d88ca61ae094a5f74489a5a38837a4a5e337a3f04d9fa3954a7ca38eb60ba2c942209e3747e59a07791495da5ee893621e3d92e607d592590b09920324429195ae0a907948c59027d43d
  | 6, 3 => 0xff7f26a1fd61eb87fd1d9b12fc9147a8f33df63bf0dd32ccf0dc2aa3eff65784ef6113a7ecbc01e4e7ec2142e6e07e95
  | 7, 0 => 0xff8168a2ff13f26aebb17d13d55e7994b5f0be629113e54389a9dbc07a230fa478f12a1a771306257407ca1a6cb2dc48638b81de4638bc0343cbfcf30f0260ba0bb58c45
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2140a20100204062010041081201003040a2010031406201000180a2010000000000000080e2010020480201001000220100320022010021402201000080a2010032041201003040220100008062010032084201000000210000000c110000204c820100420c5201000000e10000240412010000000001000280e2010000002101000004c10000000c41000000006101004000620100410c1200c841081301
  | 1 => 0x3204020100214c8201001040e201000440a2010010406201001440a2010034041201001000e201002140e201002040a2010034081201003140a201000440620100100062010021406201002040220100304062010031402201003408520100320062010000006100001040a201002400e201003440a201002040e2010010402201001044020100144022010021484201001000a201003200a201000180e201
  | 2 => 0x811010000084101000008010100000c51010000040101000000e10100000c110100000c9101000004110100000c8101000000a1010000085101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8000041010004080
  | 5, 0 => 0x1054a131048711142058f203c70d1810588162848910204070c14203
  | 5, 1 => 0x4e985041694b890e91188448501d3e7871d1470d883434519305c216
  | 5, 2 => 0x100cc8a46210853a296074a4c42556395192ea471532814030674c8f
  | 5, 3 => 0x1094c301abd58556b94ab2685419202062b0c3868832116a81819019
  | 5, 4 => 0x1a8c4180865c8b123540870284b70e141b65621a861cd19a064b189a
  | 5, 5 => 0x3430418566453d1ab158a4a5c0872a65e100c6420c32ed48474a040f
  | 5, 6 => 0x10a1fa37c8471d
  | 6, 0 => 0x8464199906454533063c68a64c88330e242866610e8108c8607041c0
  | 6, 1 => 0x331c303942248606287190618cc6061831932643088900c84326638e
  | 6, 2 => 0x102a0c6931844b331440332384068228cc1060c7413222146912e341
  | 6, 3 => 0x330c4438304cc70d2a34a32665990d2e419811840884220ca9122099
  | 6, 4 => 0x6181c70c66519561a0ab8466041062054692661480c655c485081c5
  | 6, 5 => 0x8a22099820e0c692223445708441831a1c31064303560ccc10664306
  | 6, 6 => 0x9618c88331830832341c2
  | 7, 0 => 0x81020408106441910204193220408
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 163 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 163 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 155 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 155 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (5, 13), (8, 9), (12, 13), (16, 17), (21, 17), (49, 17), (21, 29), (24, 25), (57, 25), (28, 29), (61, 29), (32, 33), (37, 33), (49, 33), (37, 45), (40, 41), (57, 41), (44, 45), (61, 45)]
def r1sG : List Nat := [0, 5, 5, 8, 12, 16, 21, 49, 21, 24, 57, 28, 61, 32, 37, 49, 37, 40, 57, 44, 61]
def r2sG : List Nat := [1, 1, 13, 9, 13, 17, 17, 17, 29, 25, 25, 29, 29, 33, 33, 33, 45, 41, 41, 45, 45]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x55a4174
  | 5, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000003333000033330000cccc000000000003300330033003300c0c0c0c0c0c0c0c2222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fe90149fe0a4a407878632b2ad5d5c6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fc00001fe0000007c7c7323229fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 21 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 21 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 6 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 18), (6, 14), (10, 14), (10, 26), (12, 14), (16, 18), (22, 18), (50, 18), (22, 30), (24, 26), (58, 26), (28, 30), (62, 30), (38, 46), (42, 46), (44, 46), (62, 46)]
def r1sG : List Nat := [2, 6, 10, 10, 12, 16, 22, 50, 22, 24, 58, 28, 62, 38, 42, 44, 62]
def r2sG : List Nat := [18, 14, 14, 26, 14, 18, 18, 18, 30, 26, 26, 30, 30, 46, 46, 46, 46]
def mpG : Nat := 0x1ffff
def pool6G : List Nat := [68437050266130]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 40
  | 5 => 113
  | 6 => 32
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfffea44dff97a078f8c19f41f3a33725ed0d38a3e677c6cfe18a3296d595c943d23d2371cc39b780cbfdebc1b2289e1da5f5be44a0ac57519f5e92f99c37c83099a834c4929d077b847f17e5818b2fd8750ae3827228275d70c6e20470b6141b69f27dfb6443a80c607be2f64ebc58954117d20e3a73b57937bbc04b33dc8a2e2b6fc9e3271afeb0262a3b4820a504ed1ca0f5ab18fd0f1a119d419c052a3d8f
  | 5, 0 => 0x9fcf63619ec973069e7b792b9c421e9a9a44a59197873abf951f676893787a5491c85d2091954e3a8d23d72d85d3f3cd81a0d1207dc0ceb27c77e20a7c4ebb7077754fde7310d2b97205c5896d3499896c148a4b6bc2d2fe6a12b5ca681247636735fba761e456b15d624b6a5d56de885cd684815900de275520dbb951e249784f7f01074a70dfc0499dd5ac483c9053466c73ce460c5cce44bac60c41682c4a4117d20e3f7531833eedd9b33b0dd74539b2d1a633476a3b32b3a60531c95a622a695cf526465455263206e42495b66f226651e71d051eb61cc3027f1a3d9d91188d805d17b655ee10e18bce0f316e9a0d4f1233045a469602e5783200ec874e
  | 5, 1 => 0xff16fbaafe90acfffdf6ec6cfddc0404fab0aa91f8cae8c6f6624de6f487864cf416a3faf1d4d5bdf0e41255f000ae98eed2f71fed22d9ebe48dcfade276f2b0e12e7098ddd5cac6d84ed5efd7d25ed5d774529cd759293ad70d4ec7d595c943cf78fdf7cb7fe949cb18e574ca011d10c6330426c492eaf1c482e6f2c223d786c0442667bcda4e93b916002eb8ffe0e5b6cffbabb4e09519b043a77dad0b7792ac1fffb2aa6fe27ea92b7524a7d06f85a62866bfa540dc19a3af65cfa0d445b4a01542d7
  | 6, 0 => 0xfd6d7d12f438b0cee96adfeae12e7098d1229a47cb7fe949c872f5e8b9f5ec8eb88e7d9fb0c2758fad0b7792a92b7524a21300479e7b792b9c08994085d3f3cd8159b5297d2307bf616ad6cd5f32b75e5e1e4c774a8681083ee011902957f7c71a3d9d911a38d814188d805d12ad22850c99170a033d054702274ca801faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088008800880155540001555400022022202220222020505050505050505aaaaaaaa000000015554000111100002a802a802a802a804040404040404040
  | 0, 1 => 0xaaaa0000000000011111010111110102aaaaaaa88888888d555111155551111a0a08080a0a080811110000111100002a2a00002a2a00005050505050505050
  | 0, 2 => 0xaa880000aa8800015401100154011000888aaaa8888aaaa8055005500550055888800000000000111111110000000000000000222222221515151515151515
  | 0, 3 => 0xaaaa2222222222221010101010101012a8000002a8000004444440044444400a0a00000a0a00001454545454545454400000002aaaaaaa9155115511551155
  | 0, 4 => 0xaaa0aaa0aaa0aaa44444444444444440002aaa80002aaad550555055505550a0a0a0a08080808111111111111111128002800280028004000400040004000
  | 0, 5 => 0xaaaa000155555554000155568282800282828005555555544444444aa0aaa0aaa0aaa0b5555414155554142a88aa88aa88aa88d454545454545454
  | 0, 6 => 0xaaaa8888aaaa88895511551155115512a002a002a002a005500550050005000aaaaaaaaa0a0a0a00110011001100112aa828282aa828285500500055005000
  | 0, 7 => 0x15555555554015402aaaaaaaaaaa8000550055004400440000008888000088894101410141014102aaaaa802aaaaa800050005000500050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd620a40c1015434620740ca01440c1280420a4c7405228041881d140c129043c828743c120e434c04840c12ca40c920740c614440c20404
  | 4, 0, 1 => 0xc61de4212287434604040dd21c404a4c040c16ce418101140c668740c220743c128040c1240420a1d940c620540ca1c440c829840d72074
  | 4, 0, 2 => 0xe128040ca02040c81d540c82a0404a01947c604840ca1c040c82874
  | 5, 0, 0 => 0xc62229d432221e550c6880514304922250c188495463c886250c120a1d4318889450c606201430489a55188892514606248050c6921894304889550c606241431818e25
  | 5, 0, 1 => 0xa8f048894604899950c6887114318889850c6a48894122229350c88629543196222500304a010604889150c6207994318198450c605a99431a820753c122229412229595
  | 5, 0, 2 => 0x18886265430482a65b812229543301222534604889463c8894518f06201431a188450c606d896c0c604050c6221994318128050c6ae211462221d9518188465430482805
  | 5, 0, 3 => 0x1818921143181a0050c604899431b106250c6c08894319b8625181212994322252550c188095460488af504888a65430488a550c888a1d43062284504889295435c12225
  | 5, 0, 4 => 0xc6d881d431b522250c688701431a211450c6d0889730c686250c62221d4318899450c6040994318188450c605a89431888b250c2048894622248750c6048714322188a5
  | 5, 0, 5 => 0xc606279431a9226504889229431a188053c122295431a2020500320a1d031888b850c622189431888a050ea05b894622251950f70482946062019518886249431ab2225
  | 5, 0, 6 => 0x18f2221d4d18122650c6f0889463c18845b86048896c0c620750c1222ed431812e250c620a1d4318120e518f048994322229450c188a0143181ea250f9748894304888a5
  | 5, 0, 7 => 0x33012265
  | 6, 0, 0 => 0xc605d2226f4318122260c604889460c690122260063c122250c60488a660c606822260c6048880600318889450ea181222600318188050c6048862600318122250060488925cc31812226b031812226
  | 6, 0, 1 => 0xc604888a60c604888760c60486e2600304888a50f9181222600318886250c6d8122260c604888460060488995f831812226003188887500318188450c60488a5600318122650f718122260030488a55
  | 7, 0, 0 => 0x31812225
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaa0647f82a91a46adfa4045703bc393142
  | 0, 1 => 0x8a404d70bfd619ff09ca1457023b81b952
  | 0, 2 => 0x8fe057831d47e21e38a405d200029ecebd
  | 0, 3 => 0xcf58112363c0155cc8ca06edc816feabf3
  | 0, 4 => 0x33f7a28c1c03fff5ed8a15d73f30211000
  | 0, 5 => 0x5b07d27f32a1f5cfef5eeffcbbc79fddf
  | 0, 6 => 0xbff7fff7fb839dc10fee90870f7ea59e10
  | 0, 7 => 0x7fa73ffc1d40c3007ee54bbff82142
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff8f07fa7fffe06e9f00007fa7fe3df916
  | 0, 1 => 0x7ffffc0001fe9fc8b07fa43fd3f916
  | 0, 2 => 0xff4ffc7bc02c00e10000780003ffe06e9
  | 0, 3 => 0x1ba43e11ffff0c807e4583ffe00e1
  | 0, 4 => 0x37480003c02dff1efc8b7fffff22df916
  | 0, 5 => 0xff4f805bf22dffffffffffffffe3dffff
  | 0, 6 => 0xffffffffffe3df916fc8b00387fe3dff1e
  | 0, 7 => 0x7fc7bffd3ff1ef00b7e45bfffe0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 17 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 17 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 63 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 63 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 63 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 63 then wireAt i else 0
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
  | 5 => 19
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfb7cee0bf18e07f4b88e7d9fb26930b2ad54f17babab4b529dd492579bb4f687915cd8778e525c5e7177034062865e7d5e1e4c775bfc8bb44c93db9b473ad30842cf0c200c99170a033d0547
  | 6, 0 => 0xf9219bcdef945754a4e5cfac4a759e8420b8053b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 40 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 113 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 113 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (5, 1), (2, 18), (3, 11), (5, 13), (6, 14), (7, 15), (8, 9), (10, 11), (10, 14), (10, 26), (12, 13), (12, 14), (16, 17), (16, 18), (19, 17), (21, 17), (49, 17), (19, 18), (22, 18), (50, 18), (19, 27), (21, 29), (22, 30), (23, 31), (24, 25), (24, 26), (57, 25), (58, 26), (59, 27), (28, 29), (28, 30), (61, 29), (62, 30), (63, 31), (32, 33), (35, 33), (37, 33), (49, 33), (35, 43), (37, 45), (38, 46), (39, 47), (40, 41), (57, 41), (42, 43), (42, 46), (59, 43), (44, 45), (44, 46), (61, 45), (62, 46), (63, 47)]
def r1sG : List Nat := [0, 3, 5, 2, 3, 5, 6, 7, 8, 10, 10, 10, 12, 12, 16, 16, 19, 21, 49, 19, 22, 50, 19, 21, 22, 23, 24, 24, 57, 58, 59, 28, 28, 61, 62, 63, 32, 35, 37, 49, 35, 37, 38, 39, 40, 57, 42, 42, 59, 44, 44, 61, 62, 63]
def r2sG : List Nat := [1, 1, 1, 18, 11, 13, 14, 15, 9, 11, 14, 26, 13, 14, 17, 18, 17, 17, 17, 18, 18, 18, 27, 29, 30, 31, 25, 26, 25, 26, 27, 29, 30, 29, 30, 31, 33, 33, 33, 33, 43, 45, 46, 47, 41, 41, 43, 46, 43, 45, 46, 45, 46, 47]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 5
  | 6 => 265
  | 7 => 541
  | 8 => 202
  | 9 => 19
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe1e2ea60cfef310799a73606917cb3941f314d9a
  | 6, 0 => 0x3d8045ad3b6c5d693a73821239562719383ef5c937c80036377e5c103656c1143462eab933671c9633337a0f3308eb3632951f293127429830e5f21a3002f9cf2f7ad77c2dfa56b02b83a60f2b533c942b36f6762a39884f29f473a129b6793629aabd4a299109a4292248b228638cdd26e205fd2582335c253e0ff12373e1a2230caaff22a6522222649c5e212acd6b20eca7c21e5d01b71e1608841d2538f01abc21a51a8610df1a655715196ca7cb17e9672d165701d0157c77fb14d9595913ad68fa1344276f1123dc55110c79011004b54c0f8aac2a0efd143c0d213aee0c8d048a08265c8d05e376d104cdba920363a2ba024209c001f8881c014ae29b
  | 6, 1 => 0x73f898ac73bf063b7372aad07140c3fa70fa58cb709f41377076f8057048b57b702be2876f91a6b86ea3ed1e6e4d12356e474c536daed7776be933226b6a6b4a6b2ed6a86ae8b0e96995a67d69511fb868c0e8786882ee0d684d89c867d59b01667b89e265ae7ad464ba1bf664a22c5e64201dfd640a84c86286edd26240567961d91fd661a85c2561a210065fc0989a5f3c4d2a5e7a51eb5afe37d9595285b6592c1923581e0aa657c0fe855738c8965645227854761e8b521c677651c266e0506210e74f6b3f0c4f2ff3c24cc706e34b5979614afec05949ab80a749149a1f479893a0474fc30545b84e38456d4dbb45624755445c3f50421260af40c4fcf3
  | 6, 2 => 0xba6ed4b9b88005dbb5b72fb0b49e51aeb4171ef3b2fa2c5db0893e22b02a71e3af6bb60eaef8575eaeb48a3aadb0c883ac637b96aabd402daa56ac9faa45d825aa36e021aa14d430a99a58eda9550891a618ed39a4a14780a2372056a0c02c2ea0bb7de5a0475c74a01207849f73f7109efdaaf79ebc5f909eb0fb5e9d7fcc319d13f6189cb7706299e47e9198789285986b00499754d74d9700bb91968d735c96053d6d90e8dc4d8fd22eca8e2e38be8d42e7fa8b937bba89d05b2380f8b05f7f31549b7e92756e7dbc80107cc86c177c4cba847ba061757b40b9687a129b1479b3a7307962f6f278f07cb7782415f1772dd00776adc765769a211c7452eaad
  | 6, 3 => 0xf60fd2ddf5e29066f43c765ff30e492cf30184faf2bc0c90f275fa9cf272947bf0b9267cf0986dafef96949cef2de1d9ef267d9fee953844ecb73138eb6741f1eafe0066ea389ac9e989b504e829bc25e7302475e659e571e283b555e22032ebe1b8bf47e17ac4dcdf193160dd4d4ba9db382d48db1e79a0d92490a7d7d47c79d6b00324d5cd3068d3c8933bd3ba897fd24a5c85d12fc961d0bc9dfacf2569d9cdfd02b4cdc9abd4cd20e4fccd0a2ee1ccffcc27c9c0c485c959e7b6c8cbfde4c7f6f96fc672cac1c4f3ab3cc4515030c37339adc24b2f0bc20c70eec12c3111c0b12752c05fca4bbf124768be22ecfcbde4f291bd7bb106bbb4bfc9baa36642
  | 6, 4 => 0xfff0e45eff0d80a2fdae2d85fc8e4499fb679319fa1d01d7f8fb8b5ff8855928f7340bb8
  | 7, 0 => 0x1db0e5091d6c46091d64beba1cbc6c011bd07d241b01564c19f12749197293191954cdfe19524f0519324a8918917f9417e17fa417340f39167616ca156235b0148f3e3a1425a52613e889c5138b29e312d6319e125ba482122391de1185825a1182c6e9113c00b6112ec5f5108dfb001082e40b105c4fa70fcf05c80f713d840f5e8c8c0dff4d740de050250dcca99c0d5e83790d2f75e70d16ec7b0cfdf2310c1b94cd0ae4e73e097f425508c0717608c04d1d08198c9907b0971c072330e406d1977a0620bd3c050cdc2204f6544a04f49b1c04e90f2c04e3ea020462e135037feef9031029e102714fc401dfe0b301b60d1500918f1c005394b100252651
  | 7, 1 => 0x3fcfecc43efbbcfe3e3948983d68e4823d35d18c3cd565433b388d2d3ac921463a7c283e3a7a6f103a046aa1393591f538f9f1d038879a073865c14c380acf4537cb5518374100aa37223166364f25383631463d35d968a53592eb573532e67c34779434346473883403b3df33e9102333d8322e338b145732f5b1f6327951d13278a3aa3276ea7c3098c381303247ff302a880b2ff39f242ee6a1a12dd5e4112cf755ea2c002f4b2b77caf02ae3339f29dfd22b283bdc1f25c537292565128124bff0952414ac9723b0b5072304dae022e5baf62278eb6c22725c4621d82077213b8299212acd6b20814bc42038101b1ff483da1de93ccb1dd645d51db9edd3
  | 7, 2 => 0x57f295f2565e118d56572be5560a5f2a5539a68b5532c42f5522f61054f4c9c4544656545438ec1953be5018539fb7ea52f219fd52ae215d51ccfdab51affe5e5102dbdc50c083ea5008758d4ffb3acc4fc4d3114f968dac4f79f3ad4f5a6fd74eb232304eabf50f4cd1a6274cc3be474c3bfec74c2af8504b9c124d4b59e9114aee95694a4d8f334a0a944549c16cfa49b6faac499b52454947355048dcf39548c22d9b4887d501486b9cc54860daab4819470e473c5cb246da15bd462ec23345c4616d444e189143f8662a43e06de543bdd2474390a2fa4362abf2435368dd434b0b8442e485104258c7cf424c63d0423d3c4e41b7690440c8eea33fe0c39e
  | 7, 3 => 0x780206cc77c666a77697c9ef765f42f57452eaad73e5a4f873b11193739c80e87334bc72732b86d671faf0d171e21fda71c312f171c2cc627162bd4570cd5ae470be61217072aa476f987e2f6f6ddda66e2ca2d66df384186dc766ec6d7b8cdc6ce2ddcd6c9372ab6c4406466b5844706b35c0426ab49fc66a41b07368badc8d68832f4966e4cb6d667b89e265dc2b35652bc5bd649fdc346412729762e1216e62cc084362a0828761db2acb6184e8be616dfee3614251e6610981d0601d50b95f1837695f014e9d5e2767d55dd47c0b5d26ffb55c8cb3dc5bc6de3d5abecab35a9cf1fb5a79a54a5a5f46385997d10e58c718515852a2d85830905d58304ff0
  | 7, 4 => 0x93c13e9b92ce46f59238ce4391d7069f91b901cf8f6ded998f295bc48ead3fb68e6a768d8e6302838e29d7d78d7869e68ce6acb38cb5433f8cac4f718c839dfd8c120b358b90331e8b537b518b226ac38aa94f158a7a9db889af8da28998ffc988f67ce3889d2f59885f34ee8856635b8833f5518737715885c193408574e5528515b8cd8490d6448431031883bb53a483b377ea83b341868392ebcb838cae8a82b6236a8277192481a296648167be34811163688032d812803070bd7f8b9f887f7cb5047f18940b7e151cff7d908acf7d6f894a7d42df457d15cdf37cc86c177ca027e27ba061757b07922d7a5120837a2c298379f15f8f792ecc97786dfc59
  | 7, 5 => 0xb5e1844eb58df277b4c9c506b4b7c983b4265a72b4122ae2b0ec7e09affef67fafacb969af8ad50eaee5e214ae43e66cadbb0c5bacc344cbac637b96ab42051eab1cd5c8aaf860f8aab8de38aab59f25aa60e583a9d0c5fca9b25c38a79fb3c7a78974f5a7352dc1a7147ac5a682f01ea4a14780a468f3e0a4626ff5a33be304a1987d1aa16cf75ea10922f3a06bbb55a03a73ba9f9d87719efdaaf79edb5df39eb0fb5e9e99c5e79e5912e49df4f9a79dcdc3749c7f14889bdd91c59b2c44b59acff7469ab1802699fe87bf995d02aa9836ef2698127808974a5a3996fce5c6965c9589960aedb1955a7cc0948722919486a72a9466acaa9400e2b093ff3906
  | 7, 6 => 0xd5ba5b61d55324bed5220327d4f0f799d466f399d3eac63ed394c8cad3571d07d2b65212d1f4f67fd19abbccd06fa9abd008a737cfe51cc6cf73c5f6cf47fcefced1b316ce7e9b12ce317d5acd7fbe86cd3ae17acd286b2bcd197cd1cccc8a9eccbf29a0cb5012d4ca1edfc3c9f3d846c8e42245c85246a6c7f1776ac69e7be3c47ed87dc47bb400c3f04a81c35a978dc23da4f7c1a1f633c158b17ac1438dfbc10c93d2c1009540c03dbb26bf8fc338bf6dea7dbed37e49beaad687be4929dbbcf03cf9bc25d36ebbecc5edbb35131dbab5d615ba9c640eba3a7919ba1aaad3b9f6f76eb97a58bbb9244151b8bd4e66b8b4c543b88ec8b7b79c1ddcb732dc51
  | 7, 7 => 0xf573c6caf4fa1d32f4b303e2f49f418ef3dbc5eff39639ddf2d7cacef2ab5983f22bae07f21bf636f1fe0360f1e257c1f165d328f1232c5af0be3d76eff24528efc6bf6cef95be8def3a1ca1ef04ec8eee28865ded7f06eced105b43ec6a819fec28e3f4eb9e1ad9eb1d37caea4976ade9c4d5cfe7566ab9e70ceedae6aaed47e5d66b20e3ac7695e30baba0e23a18e3e16004fee0b9caaae0a57a9ee05e00c5dee4c313de9849e3de62cc22ddf7daf6dd82a33bdd29ad5edd244168dc797160dc3aed60dc054a56dbfcf2f5dbc78eb0dae88803dad4760ddaaa069cd98d4285d94f481ad83420ded80f767ed7c8ad1bd734ab98d7120befd6b7954cd6827ea1
  | 7, 8 => 0xff0d80a2fe7ddfebfe69f639fe08e291fd682a30fd676c26fd1ace05fc1f4ed7fbe92245fbc1bc8dfbafb367fb50f6a5fb208967fa33b007fa10fd1dfa0187f4f9552142f935f608f9208f7cf9008fb6f7d411bdf7c43d1bf7813a1af75b3d8ef66671a5f635a2a4f61f6178f606d993f59c783e
  | 8, 0 => 0x4d1671054a0c99e048a30f48470ecdb246cd9c504514c0b443cfd02242de074341b4675840b9cff83eca17bc3d99f5103d41059b3cc117773bcc4b8e3b6b92a33a9cdd1a386dc675380b1a5e376a4f6936fa74a834bd92e334bca48e3357dd273263f9b831c32ec3315f0dca2f1583e82ea7d59d2cf45da32c8995d128a5bcb426dddbc7259565192572009524c639ab22b3913a1d42c60e19728323179ba568172371541512820214e6fc461439cce413b478a21147c85c1106cdc7108a262d0f970d4b0e49fc2e0d4c5b2b0cd4669f0af1fed609d69a71097037230801277907793dee073b43830626d89104be9b5d01dd076b01c0cf2f00f26ece002f4827
  | 8, 1 => 0x97a2ad88979476b8967edfc895f2f0549552255f92a47a8490dec3a290761323900cc7b68faa1b9f8e3118c78d452c7b8cac4f718c0b847c8969c355895dd9a188c8f86087052ecb85db4289859d96c684fccbd183490ab0824f20f6810644fc8077f719801c3ae37c3a52057b2a9c047a98c0657a7938dc7a076bf27985c09778e4f5a2752fd48173e927a1739f2b3971e3fb2170f1504670227bd66f36b6b86ea16f056e04382c6d7b8cdc6d6ed5cb6bd02c766afb3f026ad542766874221a67360e8c67103ec56438425e608a602b5ebd6c475db7a25f5d3edab75619d07f55da718053fb90b353ebb6ee533d435d52d41b9452b23514509f8ca34e240b84
  | 8, 2 => 0xf1dccc71ef2e9b0fece046c1ec4ae460eb8687baeb7c0bb4eb406b8feace13c6ea11ced7e9877a69e892c0b4e72b167be4386609e3cc9162de2570bcd65b2656d5f72ec6d2c7c583d1c37e0ece16f6e3cb78c448cb694c08cad7f953c9d81675c66c1ee5c638f60bc3753fb4c2d474bfc2157f87c1ad5ec7c026c9e4c016ba9bbfa4fd38bf75efa6be620e8cbd4946fdbd15572db9a8c71bb9a45e1db6b375dab5c668b8b535655eb35ff266b275c1e6b141b29ab0b06ff8ae08364cadf62d26adf473f8adb8d1c0ad1f9a1cab7128a0aabb0592a9536d8da8aceb64a7de7870a77db8c7a54e664ba3ac4ce7a304b735a156df129d3b975e9bce994c9839f57d
  | 8, 3 => 0xff0a3806fdf4a2a0fd1304b1fbadfa39fb236d54fab21684f98cef47f8350b36f80adb2cf4da989f
  | 9, 0 => 0xf9554771f61649e1ee12c54deab44034c09075edbc1d1430ba47a138b749d50ab40748eeb03b1c5fa423463062a89ff75d017f513ef2c9303e51fe3b3ba45360358f846f242a74e0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ff00ee00ff00ee00cccc8888cccc8888ffffffff00003333ff00ff00ff00ff00f0f0f0f0f0f0f0f0cccc3333cccc3333aaaaaaaaaaaaaaaa
  | 0, 1 => 0xff11ff11ff11ff11cccccccccccccccc00000000ffffffff5555555555555555eeeeaaaaeeeeaaaacc88cc88cc88cc88ffffffff0000000000ff00ff00ff00ff
  | 0, 2 => 0xffffffff0000ffffee00ee00ee00ee000000ffff0000ffff00ee00ee00ee00eeaaaaeeeeaaaaeeeeeeee0000eeee00003333333333333333ffff0000ffff0000
  | 0, 3 => 0xffee0000ffee0000ffffffff11111111ffff1111ffff1111eeeeeeee000000000000333300003333ff00ff00ee00ee00cccc0000cccc0000f1f1f1f1f1f1f1f1
  | 0, 4 => 0xffff0000ffffccccffffccccffff0000cccc0000eeeeeeee0000eeeeffff3333ffff33333333000033330000ffffffaa00000000cccccc88cccccc88
  | 0, 5 => 0xffcc0000ffcc0000eeee000000000000ffffff0000000000ffff0000eeee0000ffffcccc0000000000000000ffffccccffffffff0000ffaa00000000ffffffcc
  | 0, 6 => 0xffffeeee00000000ffff0000ffff333300000000ffff33331111ffff1111ffffffffffff00005555f0f1f0f1f0f1f0f100ff00ff00ee00eeffffaaaa00000000
  | 0, 7 => 0xffffffff0000eeee0000555500005555f0f0f0f5f0f0f0f5ffffeeeeffffeeeeffffffff0011001100000000ffffaaaaffff33330000000000ff00ee00ff00ee
  | 0, 8 => 0x3333777733337777ffffffff000000ff00000000ffeeffeeffeeffee0000000000000000eeeeeeee00000000ffffeeeeccccccddccccccddffccaa88ffccaa88
  | 0, 9 => 0xffff0033ffff003300004444000044440000ffcc0000ffccffff0000ffcc0000ff00ff11ff00ff110000ffff0000ccccffff555500005555ffffffcc00000000
  | 0, 10 => 0xffffff00ffaa0000ffaa0000ffff00ff000000ff1111555511115555ffff0000ffff0033ffff0000ffff11110000cccc0000ccccffffffff0000cccc
  | 0, 11 => 0xffaaffaaffaaffaa33333322333333220000ffee0000ffeeffffcccc0000cccc0000eeee0000eeeeffffffff00000033ffff111100000000ffffffff0000ffcc
  | 0, 12 => 0xf0f0f1f1f0f0f1f1ffffffff000000550000ffff0000ffccffff111111111111ffff333300003333ffaacc88ffaacc88ffffaaaaffffaaaaffff0011ffff0011
  | 0, 13 => 0xffffffaaffffffff11115555ffffffff33333333ffffffff00001111f0f0f0f0f1f1f1f1ff00ff00ff11ff110000ffff0000eeee0000ffaa0000ffaa
  | 0, 14 => 0xffffff00ffffff00ffffffccffffffccffccffccffccffcc00550055005500550000000033333333eeeeeeeeeeeeeeeeff33ff33ff33ff33ffffbbbbffffbbbb
  | 0, 15 => 0xffffffffffccffccffffffffffeeffeeffffffffccccccccffffffffeeeeeeeeffffffffffffff00ffffffffffffccccffffffffaaaaaaaaffffffffff00ff00
  | 1, 0 => 0x33003300330033aabbaabbaabbaabb000000ff000000ffffffffffffffffaa00000000000000ffffff0055ffff0055ffffffffffff0000bbbbbbbbbbbbbbbb
  | 1, 1 => 0xff00ffccff00ffcc3333222233332222ff00ff33ff00ff33ffffffffcccc88883322332233223322ffffccccffff8888cccccc00cccccc001111111111111111
  | 1, 2 => 0x5555ffffffffcccccc000000000000330033ff330000ff33000000000000555555550000000000003333ffeeffeeffeeffeecccccccc88888888
  | 1, 3 => 0x11111111003300ff003300ff33333300333333003333333322222222ff00ff00ff33ff33ffffffaaffffffaabbbb0000bbbb00000000003300000033
  | 1, 4 => 0xaaaaaaaabbbbbbbbffaaffaacc88cc88ccccddddccccdddd00001111000011110000005500000055ffeeffaaffeeffaaffccff00ffccff00aaaaaaffaaaaaaff
  | 1, 5 => 0xffffffffffffaaaaff00ff55ff00ff55bbbbaaaabbbbaaaaffffffffffffffccffffffffcc88cc88ffffcc88ffffcc88ffffffff00550055ccddccddccddccdd
  | 1, 6 => 0xffccff88ffccff88ff33ff00ff33ff00eeeeeeaaeeeeeeaaaaaabbbbaaaabbbbffffaaaacccc8888ffffffff00330033ccccccffccccccff0000000000550055
  | 1, 7 => 0xeeeeee00eeeeee00ffffffffffffeeeeffccffccff88ff880011001100110011ffffff00cccccc00ffffffffffaaffaaffffffeeffffffee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x90302010c50703020b0a5090201000850706020500504030201005
  | 6, 0, 0 => 0x21c160e001561d03021c0e006090602120e00609030201001b60403020011156091a02120e00602001108150d60009030201005070302190c1160410020e0008609100f180e0061702160e001561007020e001460703020e130060703021200116100f020e000d6
  | 6, 0, 1 => 0x10030200112a6291003020e0061003020e002861e1003020e00610020e0c08276092602190c0861e1d03020e006091d02160e00610021c1600116092503020c1160302240e0015609230200220862110030220006091f03020011607020e05000861e0302120e006
  | 6, 0, 2 => 0x3021200110d609020e00340863310020e00086091003320e0062307020e000860910020e00316171003020c1160703020c111563010030220006100f021c0e006072f03020011617020011081560302122e001162d1003020c116092c0302001162b1003020c116
  | 6, 0, 3 => 0x7030200113e60910033d0e0063c070302050060903180e001563b1003020e00610020e00083a6090212001108639100200110861e100f020e0060910020e003861003022e0011607020b0e0008637100302001160936020e0008610020e00140d61003020e00356
  | 6, 0, 4 => 0x41003020e0c609030220001564810030200116100302001143607020e190c0860703020e00476100703180e006461003020e0c61003020e00456104403020011603020e00154361003020e004260910030241006074003020e0063f03020e001560702120e00086
  | 6, 0, 5 => 0x10020e00082a6092303020c2260902121600116100703022000609020c11081560703020e004e60703020e004d60925020e0c08610021c0e001460902160e0034603021c120011603020c11150d6094c03020011609104b020e00609030200114a6491003020e006
  | 6, 0, 6 => 0x910060200116070212160e00609101a02001162903020e001561710020e0c08607020e0c081565010020e000861e03020e00156091d03020e00602122e0e0008630100200110864f0703020e0060906020e00156092c020e00086091a020e001562b10020e0c086
  | 6, 0, 7 => 0x581003020e0060926021619006230703020e0c61003020e0c57609260602190061703020c11156090f02120e006095603022000650030200111561007020c11086551003020e0060703020e0054602120e00080d6095303020e006095203020e0060703020011516
  | 6, 0, 8 => 0x910180e00086391003020c116100302001135609100f020e00607020e00083e6041003020e0065a1003020e0061d5903020e006091d0f020e006093603020e0c6230702001108609021900081b61003180e000d603020e00153565003020e004a6461003020e006
  | 6, 0, 9 => 0x10020c11080d609100302005e610020011082760903020e005d60212160e000d65c03020e0051609030200115b6021c120e00086020e0c08150d609020e00084a602122e160e006092c02160e00610030220000d610020e0008436092c1a020e0064903020e003e6
  | 6, 0, 10 => 0x7020e00085161003020e0c2a60962030219006091018160e006614903020e006093603020e0062d1003022000609100602050060702160e190060703020e005b60902120e001461003181c0e006331003020e006096003020e006230703020e006075f03020b0e6
  | 6, 0, 11 => 0x631003020e0060903020e010061002160e00436090216001115661070302200062607030205006501003020e0c6072f03020e0c617020e0c0815650020e0008156092502160e0061e10020e000860910020e0014603021c001115609251a020e0061e1003180e006
  | 6, 0, 12 => 0x661003020e006211003020011610070216001160702190011086090f020e001560403020e001564610030200116230703020c116021c12160e006090302190c1b60903020e00656171002160e0060702160e001561d0703020e006641003020e0065803020e00156
  | 6, 0, 13 => 0x70302050011609020e00085b610070f020e006100302240e00609250200110866c1003020e0060910036b0e006042603021900609106a020e00603020e005b0d6091f03020a0060903020e006961703020e00686091003670e0060410030200116610706020e006
  | 6, 0, 14 => 0x1d03020e000d61003020011576021c0e00081566d2503020e0061703020e005b6090318120e00609260302010061003020c11276171002001108607020011081562b2303020e006094c03020e0c62b100200110863f03020e005b60903020e0c4a61e1002160e006
  | 6, 0, 15 => 0x3021c0e005b61003020e006f60703020b0011609020e0014156091d020e000860302120e0043610021600110d60703020e0c5166e1003020e00610021c0011086091d03180e00609030200113466107020011086070302190a006331003020011602160e00150d6
  | 6, 1, 0 => 0x902160e005b61003020e0043604030219001b6092503020a0063f1003020e006091002001114610030200113a6700703020e0065003020e0c156
  | 7, 0, 0 => 0x5f03020e00150d7097503020e0c1570903020e007415707030272120e00723100703020e007093603020e007372b1003020e001b7000903020e004a6091003020b001170910710302720071007710302001170903020011151b7091003020e0c517171003020e001170703020e001115709020e000815517
  | 7, 0, 1 => 0x7b091003020e0c7610703020e00117105f030200110d709260302721900700100302001127609107503020c117093c03020e001577a0910020e0008709100302001174709361003020e0070003020e0c150d60009100302200067909020e000815778097710020e0c7611007020e0008709762f03020e007
  | 7, 0, 2 => 0x1075030272000d7093c1003020011700090212160e0067d09261002000877c09101a020e007772d1003020e0c70926020e0008157091003020e130070009020e0c081560910030212001172610030200110d7001003020c110d60903020e0015737100302720e002777909100200110871003021c0e00117
  | 7, 0, 3 => 0x703020e005163c100703020e007810910020e0c0871003020e05000d709100302190c1171003020e80000d7093c260302190077f0903020e00157091f0302720e007091002160e00117092610020011087000910020c110867e091003020e0077c091002160e00710077503020e0c7100703020e00747
  | 7, 0, 4 => 0x910020e0500087262b100302001170910030200118570910020e8000087001703020e0c156261007020e00087005003020e00156001007020e0c08684091003020e007001e1003020e0067f0910030200117175f03020e00157301003020e003e7091003020e0083709821003020e0071002721c160e007
  | 7, 0, 5 => 0x30272120e000d7231003020e000d7091003180e008877d09020e00081570926100302890071071030200110d7091003020e0c22703020e0011150d7100703020e008571003020e00880d709106203020e007090302800011157030272122e0e007092c0302720e007091071020e00877091003020e86007
  | 7, 0, 6 => 0x7030219001167d091002001108709108d03020e0078c091003020e007100302722e0e00709020e00110815737100302720e0076110020e00080d7331003020e003e70910020011220870910020e0088087091003020e008b7098a1003020e0070903020e0087157097603020e0015709107103020e0c7
  | 7, 0, 7 => 0x976260302190076d0910020e00087092675030219007091003020e008e7092603020e190c710750302721c007100703028000117070302720e19007090272120e00087092310020e000870976100302001177d0925030200117091003020c1115709770302001115709102f03020011709100f03020e007
  | 7, 0, 8 => 0x92503020011609910302120e007107503020e0c0d7100703020e008770903020e9000157610703020e0500709100318720e00709771003022000776100703020e0071003020e00740d70923030200111570910020b0e00087091003020e0c1b73c371003020e007107503020e00277098f03020e00157
  | 7, 0, 9 => 0x3c1003020e000d710440302720e007091094030200117091f7503020e007093c10030205007000926021900086000903020e005b677100703020011709250302720e0070903020e00159377809030200111570903020e0c15517091003020e009271703020e00111576d09030200111571007020e0011087
  | 7, 0, 10 => 0x4261003020e007002d10030200116091002120e000872610020e00080d7100302720e0043709100302001193777610703020e0070010020e0c080d6002b100302001160903027200111570903020e89001570910030200113e796091003020e0070010020e0008276092303020e001b7091003020e00957
  | 7, 0, 11 => 0x70302720e001570910020e0008737090302120e00117100703020e003e77a091003020e0c700171003020011609109103020a0070007030200111561003021c0e008877c090302120e0072d100302720e00709104003020e007093c10020e00087231007030200117091003020e009772b100302720e007
  | 7, 0, 12 => 0x1e1003020e00887100703027200117091002160e008873c2b1003020e007100703020e8900707752f03020e0077d09261003020c70302721c120e0070910020e190c0871003020e00850d7092603020e0c15733611003020e007091003020e00987092503020e0073717100302720e0070903020e1300157
  | 7, 0, 13 => 0x9109b03020e007000902160e0015600091d03020e006611003020e003a7780910020e0085709027212160e007001003021c00116262b10020e000877909611003021170061070302001169a211003020e0077d091003020a00709261003020c1177f092503020e0070910030299001170903020e0a00157
  | 7, 0, 14 => 0x91002800011087100703020e0a007091003020e009f72d1003020e0085709100602720e007000910021600116091003020e009e7091003020e001b7091003020e009d709101a02720e0070910750302800070910030200119c7077503020e1900726100703020e0c7091003020e004d71003028000110d7
  | 7, 0, 15 => 0x7d0925020e000870910020e0c081570007020e19000867710030200110d700461003020e006094f1003020e00710020e0011080d79a301003020e0073c1003021c0e0070910a1030200117091003020ea00071e100302720e0077f094c03020e0073c610703020e0071003020e00870d7761003020e000d7
  | 7, 1, 0 => 0x7d091003020c1170975030200111570903020e0c11157091003020e00547091003020e00a37091075030200887093c1002160e0070009100f020e006091003020c1122700041003020e0060910a203020e007093c1006020e00709100212160e0071e091003020e00709257503020e0077d0903020e0c157
  | 7, 1, 1 => 0x91056030200117000925020e0008676481003020e00709750302721200709100302a50e007762b1003020e007301003020e001171003020e003e0d709231003020e0c70003020011150d60910030200118b7091003020e00a4778097710020011709107103020c1172310030200110d7041003020e001b7
  | 7, 1, 2 => 0x910a603020e0070910020e00083e7772d100302001170910030200118e71003020e89000d7000902001108156094c7503020e0070910020e9000087000703020e0500617107503020e007077503020e001577b09100302001170923100200110876d091003020e0c7762d1003020e0070302720e00150d7
  | 7, 1, 3 => 0x7020e00081566130100302001170910030272008770009260302190c6105f03020e0027710077503020011709265f03021900709100302a80e007100703020e0c1170910020e0008937091003020ea70070902720e00081570009230302002266d09100200110870926100302001171003027200110d7
  | 7, 1, 4 => 0x1007020011086091f5f03020e007090302720e005b7099a03020e00157261003020e0c0d77d093603020e007099103020e001570903020e19001b781091002001108761077503020e007091003020e0068709100272001108709aa1003020e007001003020e0c276a9091003020e007001710020e00086
  | 7, 1, 5 => 0x79096110020e087006107020e00086ab091003020e007099a10030200117092610020e0c0872d1003020e8900700331003020e006170302720e0015700230703020e006091003020e0c7370910910302001171003020e0a000d7100702720e00087001003020e00576001703020011156090302120e00887
  | 7, 1, 6 => 0x262b1003020e0c7000903021200116091003020e0c857261003020e002a7610703020e003e70039100302001169a100703020e00710079103020e0077f091003020e0c77c0903020e0015709100302ad00117000703020b0e00600093603020e006091d03020e00887097103020e00157ac091003020e007
  | 7, 1, 7 => 0x7503020e00150d77d09100302001b7100302721c0011710077103020e0070903020e00151b70910ae03020e0070903020e00154d7091002160e1900709911f03020e007091003020e005b746771003020e0077c09100302001170302721c0e0015709105f03020b0e7000910020e00146001003020e003a6
  | 7, 1, 8 => 0x1075030200110d7075f03020e190071003020e0c110d70910030200111b709100f020e008870910030200119d7099a5603020e007093c0302120e0076d1003020e007370910020e0008517301003020e050071003020e0011277af0910030200117096103020011157090272160e00157091d0302720e007
  | 7, 1, 9 => 0x91003020e00b07100703020e001b70910020e0c11087096110030220007092610030205007091003020e0c87709030200111551700020e0008150d609761003020e0c70926030219001b77d092503020e0c7097703020e0c15709102f03020e0c7000703020e190c60910027216001177d0910020e0c087
  | 7, 1, 10 => 0xb2091003020e0077c092c03020e0077a091003020011709100f02720e00709100302b10e007091002160e0015746091003020e00700092503020e0c6091d1003020e0071002720e00080d709255f03020e0077909030200111576110070302001170010020011080d610070272160e00709771003020c117
  | 7, 1, 11 => 0x2b1003020e0c6001003020e002a6109103020e000d76d091003020c11704091003020e007091003020eb4007091002190011087092603020011157000903020c1115609b31003020e007613010020e0008709231003020c117095f0302001115777100703020e0c7780903020e0c157177503020e00157
  | 7, 1, 12 => 0x171003020e0c60903020e0015687000703020e0c15600501003020e006091003020e890c709105f0302200070017020e000815617105f03020e007075f03020e0015700301003020011609611006020e007002d1003020e0c69a1003020e000d7771003020e0057709750302720015778091003020c117
  | 7, 1, 13 => 0x5003020e001551726100703020011700100703020c116107103020e000d709611003020e937461003020e0085710914403020e00710075f0302001170903020e050015781091003020c11709750302120e0070910b60302001170976100302890070903020e800015709100302b50e0076d0926100302007
  | 7, 1, 14 => 0x703020e003e609b81003020e007100703020e050077c092503020e0070903020e0088157100703020e800077c0910020e000870023070302001169a2d1003020e0070009030219001b60910b703020e00726610703020e007000902120e000863c301003020e0071007750302720070910020e0022087
  | 7, 1, 15 => 0x100272160e000d70926020e1900087b90903020e00157092303020e001570926100302007371002721c0e0008709261006020e00700091003180e006090302720e003470971030200111571003020e001b0d7099a100302200077d0903020011157092503020e0011709100200110815779091003020e3e7
  | 7, 2, 0 => 0x910a103020e0c72b1003020e001170910020e00081b7091003020e8088709108f03020e0076d0903020e00157091003020e00bb77d0903020e004a733091003020e007af0910020e000870961020e00081576110030200110d70903020e00155b709ba1003020e0077d092310030200709261002160e007
  | 7, 2, 1 => 0x1003020e00436100703020e008870961100200110879a610703020e007109103021c0e007771003020e0c0d7091002720e001472d1003020e0011709100302be0e007b90910030200117090302721200117bd091003020e0070910bc03020e007
  | 8, 0, 0 => 0x91003020e001115800001007030200116099a611003020e0088109100302720e0087909261003020e0080081091003020011709105f5603020e008000910030272001170000171003020e00600000703020e0015600091003020e890077809100302720e00800091003020e009370078091003020011700090302720e00157006d0910030200117
  | 8, 0, 1 => 0x976771003020e008af09611003020e008000910a103020e007099a105f03020e0080910915f03020e00809611003020e0011800091003020e0a0077d09611003020e008093c100302720e008007909611003020e70000610703020e0060910030272120e0080009261003020e0c70010070302720e0070926105f03020e00809771003020e00858
  | 8, 0, 2 => 0x7b091003020e0070009107503020011709261003020e0011800091003020e0c117af79091003020e008000003020e00150d609105f03020e001180078097710020e0077d09261003020e008007d091003020e0c700097503020e001577d09105f03020e00879091003020e0011800091003020e005177c79091003020e00800771003020e000d7
  | 8, 0, 3 => 0x1007020e0008609100302720e1900800810910020e000870009100302190011700091002720e000870061301003020e0070000091002001108609261003020e001b80010077503020e00709771003020e8900800100302720e000d700772d1003020e0078109107503020e008000009020e0008156000010030200110d60910750302720e008
  | 8, 0, 4 => 0x9100302720e0015800100302721c0e00700091003020011157007c091003020e0070977611003020e0080009107103020e0070000090302120e0067d091003020e001187a09261003020e0087c7d091003020e0087f09107503020e008091003020e001122809611003020e0500800099a1003020e0070009109103020e00700001703020e00156
  | 8, 0, 5 => 0x9771003020e0c77b09771003020e0087a7d091003020e008000903020e0015517000961100302001170009100272160e0077909771003020e00800107503020e000d77809611003020e00809107503020e0087800091003020e001b70976107503020e0080910752f03020e00800af091003020e00700096103020e0015700092603020e19007
  | 8, 0, 6 => 0x78091003020e0c7007d0926100302007000910020e190008700092603020e0015700000903020e0c1560079091003020011700095f03020e00157093c611003020e008007a091003020e007b909105f03020e00800790903020e001570061100703020e007000010020e00080d609107503020e19008b979091003020e0080977261003020e008
  | 8, 0, 7 => 0x9107503020e001587d09771003020e00800091003020e800070026100703020e0070000100703020e0c60010075f03020e0070081091003020e0c709105f03020e00748000910750302720070926100302720e0088109105f03020e008099a771003020e008000926100302001170000091003020c1167809261003020e0080009105f030200117
  | 8, 0, 8 => 0x9231003020e0077d09100302720e00878091003020e0011800091071030200117007d0910030200117000903020e001115700611003020e000d70009100302001122700091003020e008870961107503020e008007d0903020e00157000910020e00081570910910302720e00809771003020e00118093c261003020e00800091003020e05007
  | 8, 0, 9 => 0x1003020e002760009107503020e0c700091003020e007477d091003020e007380000092603021900600100703020e0011709611003020e003e87909107503020e00800091003020b0e00781091003020e0011809100302720e00118006d091003020e0077c09100302720e00800096110020e0008700b9091003020e0070009030272120e007
  | 8, 0, 10 => 0x91003020e00857007f091003020e0070910917503020e00800091003020e190c700092610020e0008709105f03020e1900800000910020e0c08600091003020e0073700093c1003020e0077f7d091003020e00800261003020e000d700001003020e0c0d600790910020e000870976261003020e00800105f03020e000d70926107503020e008
  | 8, 0, 11 => 0x97710030200117000910020e001108700091003020e008770009761003020e00709105f03020e0a008007d092503020e00700091003020e0c15700097703020e0015700000703020e19006007d0910020e0008709105f03020e00158001003020e00110d70009100302800011709107503020e001187d09107503020e00800262b1003020e007
  | 8, 0, 12 => 0x91003020e003e70000090302001115600091003020e90007000923100302001170077100703020e00700780903020e001570926611003020e00809100302720e008880000092503020e0060977100302720e008
  | 9, 0, 0 => 0x9107503020e00700100703020e00681091003020e00709100302720e00700091003020011678091003020e007000903020e0015609771003020e007091003020e001177d091003020e00709261003020e00700091003020e0c609105f03020e00779091003020e00709611003020e007091003020e00157
  | 9, 0, 1 => 0x91003020e19007000910020e00086001003020e000d6
  | 10, 0, 0 => 0x91003020e006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe48239c09000039e00ffc000e00c424b18de4024bffffe70243125ffc03ff000fc03e0e4f839230e4dc49718de4c49692bea52cf00b6
  | 0, 1 => 0xffc07ff003fc071cd2c63790eda0000063f6ffffd6d415ad30ff49e4afb9cffc02db1c92c62490e92fffff9c090000000ff003ffc0ff
  | 0, 2 => 0xfffff9c090ffff9e00e70000e001b7dc00000fffc00fe003ff00fea7bfa94b3c3bfb9208e73ff000038cb4e721bc4979208fffffc000
  | 0, 3 => 0xe4823ffffc0003ffffffc24f101fcc27fffffc4079efee702400001849400000c497ff00e70000e00c400318de40003e1e5f8f92f1e5
  | 0, 4 => 0x63f6f00039edafffffcedae48239cdf400039efee70240efefccb7fffffc494820839c86c000ffefb9c09000031c92c63790e92
  | 0, 5 => 0xe4803ffde400039208e70240000ffc239c09000039208e73ff0000e7b6b9c0900000000018fdbcedafffff9c090fed8000018fdbffda
  | 0, 6 => 0xe7bfb9c09000039208ffffff1250000063f6fc4946df718c00fffffffff9c090fd27e0e5f8392f0e5003fc00ffc03fb92bee70240000
  | 0, 7 => 0xfffff9c0903bf86d41000003f49f8397e0e48c3b79efefffffcefefffff9c0930004000018fdbc0b6fccb79c090000000fe003ffc0fe
  | 0, 8 => 0x3bdb4e721bfdb7ffffe702400ff0000063f6cfffbfffee702400000000000f6c3bf8000018fdbcefec734f18de43b6f9292fff790092
  | 0, 9 => 0xe48b7fffff00940c40000000e481b74800000ff6b9208fff7d0000ffc07ff000fc046df7000000edaffd279c090fd27ffdae70240000
  | 0, 10 => 0x63f6ffc039208ffecf0000e4bff9c09003fc6d4118c00ff49e4823fffff00979208ffffff10103348000003b6bffffe70240eda
  | 0, 11 => 0xffefbffb3cfed8e32c39c86f1241b7d800000fffb9edae70240eda033d8000003bfbffffe70240025fcc279c0900003ffffe70243fda
  | 0, 12 => 0xf8797e0e48c797ffffe702400491b7dc00000ff6bf309ffc24f101fccb79c090c4979e9affecf0e92e4afbfffff02db9209fffffc001
  | 0, 13 => 0x63f6ffedbffffffc24ff49fffffff29bc497ffffe70243101f8393e3e4bc797ff00ffc00ff011b7dc000003bf86db6000003fb6
  | 0, 14 => 0xffc23ffffffc03ffdafffffffdafff4bffde4ff68004100130c049000006320bc4979efee73ff0efeffcb7ff21bfc97f3bfffffff1b7
  | 0, 15 => 0xfffffffdf4ff6bfffffffff3ffefffff9cdf43b6bffffe73ff0efefffffffffffc03fffffffffcedafffff9cbbc02dbffffffc243f00
  | 1, 0 => 0xb40021b009692bfa52cfc0b7003dc0000003fffffffffffffb6000000000003ff9249fffffc049ffffffffff0002f3bfbdecff1b7
  | 1, 1 => 0xfff4bff000ff68822c39c86c024ffc97ff000fc97ffffe737d009238cb0e7218c4939edafffffc092c700318de43800610118c00f101
  | 1, 2 => 0xfd27ffffe737d0e00000000020b00979208ffc86c0000000063443fd240000000003125ffffbffffcfffb1cd2c62690092
  | 1, 3 => 0x63003c40400ff00086c0ff38c20e721bc400e32d210860024ffc03ff20bfc97ffbefffffffb6a4822f7b3f00000025000000025
  | 1, 4 => 0xa4afaf7b3fc6dfffbee724d0e92df74f18de4ff6c610100000310100104000000127ffbefffff3fb6ffc03ffde4fc0292ffa52cf00ff
  | 1, 5 => 0xffffffffff02dbff41ffc003f49a4afaf7b3f02dbfffffffffffdafffff9c9b43a4b9e9afffffce92fffff9c4d301271cd3c6379cedb
  | 1, 6 => 0xffe4bffde4fe4bff08ffc86ff00e7afb9cffc3adaf3bfa52cf31b7e4afb9cdf4024bffffe70a6c025c73df18de43bfc000000110c049
  | 1, 7 => 0x39e08e73ff0e00ffffffffff3bfbffd2ffe693f9200004000030007ff08e737d0e00fffffffbbcfedbfffeffffffffe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fff0fffc03ff0852435ade22a63ffff000001127fffc3fff00ffc3e8e0f838034e028cbf5ade264beb7bfad6c753b7
  | 0, 1 => 0xfffc3fff00ffc35cd0d6b78aed800003ffffffffd484052938ac48adefffffff6eff5cd0d6b402ed0ffffc000000000000f0003fc00f
  | 0, 2 => 0xffffc00000dfdffff0fffc03ff0ffffc00000dfdc000f0003fc00fffffeb5b1ddfdc0000fffffc80828cbca521d449c0000fffffc808
  | 0, 3 => 0x3fffff2023ffff00000000000003fffff2023ffff00000000028cbc00000449ffff0fffc03ff0000035ade22023e8e0f838034e0
  | 0, 4 => 0x3fffff20235cd0fffffeed8000035ade22023ffff0000037f728cbffffff64bc0000294874000ffffc0000000035cd0d6b78aed8
  | 0, 5 => 0x3fffe220200000000000000fffc00000000000000fffffc808d73400000000000000fffffeed8ffffc00000dfdc0000ffffffff8
  | 0, 6 => 0xffffc0000000000000fffffd92f00003fffff64bfffff0000037f7ffffc000009103e8e0f838034e00003c000ff003eb7bf000000000
  | 0, 7 => 0xffffc00000dfdd4840000002440fa383e0e00d383fffffffffffffffffc0000000000000fffffdbbf28cbc000000000000f0003fc00f
  | 0, 8 => 0x7adbca521dd59fffff00000000700003fffffffffffff00000000000003ffffffffc0000fffffffffd73435ade2bb62b7b0ffff89bb8
  | 0, 9 => 0x3ffffff203d4840000002440fffc000000dfc00000ffff88808fffc3fff00ffc3ffff0000026d052100000009103fff0000000000
  | 0, 10 => 0x3fffffffe00000fffc748000003c00000001d484000000244000003fffff203c0000fffffc808d7340000009b43ffff0000026d0
  | 0, 11 => 0xffffffff1dffdca32f294875127ffffc00000dfdf5cd00000026d0ffffc00000dfdfffff00000000700000000000003ffff0000037f0
  | 0, 12 => 0xfa383e0e00d383ffff000000000ffffc00000dfc0000000000000028cbc00000449f5cd0fffc76ed0adefffffff6efc0000fffffc808
  | 0, 13 => 0x3fffffffffffff000002440ffffca521d449fffff000000000fa383e0e00d383fff0fffc03ff0ffffc00000dfdfffff0000037f7
  | 0, 14 => 0xfffc3fffffffe3fff0ffffffff8fffc3fffe2ffe0000000038800800000a521d449ffffffffffffffffffffff1dffdeb7bffffffdbbf
  | 0, 15 => 0xffffffffe2ffe3ffffffffffffffffff5ade2bb63fffffffffffffffffffffffffe3fffffffffeed8ffffeb5b1d4edffffffffc03ff0
  | 1, 0 => 0x3c0001d001eb7bfad6c753b70003c00000001ffffffffffffff0000000000001c0000fffffc808ffffffffff2022b7bfad6c753b7
  | 1, 1 => 0xfffc3fff00ffc0a32f294875127ffffffff00ffdfffffd6b788a9828cbca521d449f5cd0fffffca98d73435ade2bb600000000000000
  | 1, 2 => 0x9103ffffd6b78aed8000000001d001c0000fffc74800000014a4e2b1200000000001127ffffffffffffff5cd0842400290
  | 1, 3 => 0xf00007400728c80a521d4480a32f294875127fffc3fff1dffdffffffffffffff00002b5b1d0000000f000000007
  | 1, 4 => 0xadefeb5b1d4edfffffd6b402ed0d73435ade2bb60000000000000000000000000003ffffffffffffffffc3fffe2ffe2b7bfad6c753b7
  | 1, 5 => 0xffffffffff6efffff0fffc03ff0adefeb5b1d4edfffffffffffff8fffff5ad00bb435cd0fffffeed8ffffc000e200235cd0d6b78aed8
  | 1, 6 => 0xfffc3fffe2ffe3fff0fffc77ff0fffffffffffffeb7bfad6c753b7adeff5ade22a63ffff000074007d737f5ade2bb7c0000000388008
  | 1, 7 => 0x3fff0ffffffff8fffffffffffffffff0fffc03ff000000000000003fff0d6b78aed8ffffffff1dffdffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 191 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 191 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 191 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 191 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 11
  | 6 => 795
  | 7 => 2336
  | 8 => 743
  | 9 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdda1e99d391786aa489981491a3b17277cb72c4729b1e8c4d0bc29434d403de1cd3bd3c105de9621039d5d1
  | 6, 0 => 0x1615b49115ec3cf415a298ce155c002a15459a9614e6fc4614d1db2a14a5e1ac147afdd214751b7314230f8814017e2d137c1ddb12dc946412a935271296c3861242351f122ca3ce11f0d17b11692337112d27f410d346490fb71aff0f4b7f560f3aec1d0efb4cb80e9fc0db0e49fc2e0e2146200d5e83790c9cfd340c2133e40c172f340be6965e0bb7f2590a6ac8e109d61b6709a7e2cd095b333409134cc808c0717608a115d80875c1c607e8a2d707d0354107793dee073b438307294c5e0722e32e06eddb580687c99b05b221d105a7dd0b057a2f1c0462e13503e97c2003b34bc003ac249f0306fda902ed76e00240226300f8abef00d8e5c500598859
  | 6, 1 => 0x293f63c52923be042916daf82905ddce29050fa028d82d222745ea52272d413d271970ac270bac9e26a660db266b0e1f25be06ea258dcb08254aa83a253be3bf24d752a12494b994244f0815243a19392431c1ad2417a42e2402d8e523e9ac8523d157e923ccb1c2234a230e22e5baf622725c462204d48e2101407620ac9402208d65242039fdd71ff2102c1fe2eba91fd528dc1f9da2b31edeee741e737ab11e6218d31e08e4c21dccc0fc1dca59811dc1a4da1db0e5091d833c081cd098531c768d721c660f9a1c6528f71c4eba051bfdf2541b30be7f1af254461a8ad68619eb4d0f195233a018e3578117e1af3c17ba9f93170db36c16597d231658ec56
  | 6, 2 => 0x3ffd5c943f72537e3f43b7913f3eacc93f25fd303e5f9c3b3dc1c26d3d8a60f73d6089e83d5352743cc117773ca9f1eb3bcc4b8e3ba67adf3b7415ff3b3d39543a39318839ec9a3e39c61e86399e07e639452d3438d422093860a14c3814eae737b26f6e379c2fd23776c274376231f937471223369bfe2c367ba84c35e3426635525527351634a534bd92e334b0a49f34702ab83458327334402fea3334713132fc7e7c3240b4ab31a957703140b33130d8ef2d30236ef02f5223272ec077e72e8f8b822e4f04652dd6ffb62d555d492d4ed0932cd2b7a12c24c1642c1735d62bedc5d12b86667e2affed782adfb6b6298b61ac298114f1297db61f2979221b
  | 6, 3 => 0x53ed5d7f53888fa9532cafce532180925302f5f3519fe40d518a1b89514f012250e4481950bd465250974e524fd3d4174f5f97b54eb232304e838fd64e3cf9254e240b844dc83d8e4db5e3764d37b91e4d1ff2134d1671054d04786a4cff4b794c9ca0254c2af8504bb9002e4b2383504afa77e049f8dcd24947355048e58c7a48213b17481b4fe547b02abb4784ba54476d8aaf46e5253646b0c40f46a72acb4671c686463edf6945543e724503f0ff44177c7843cfd02243aebfc64384c85142de58b442b5338a42ad9c65429e41fd42898511427ba6054272e4f1424b1022423784394201f9894183cd8d411e003a4064dfc44064933740410a5a4034b735
  | 6, 4 => 0x6902868068ea44c067d6f01f675992056738953966fd441266c490a266394a40661467a164f83f6464e165af64dc5874644ea833641e4d8c63a03fda6376da20635e23ba631b7cec6307a40662a0828761da81d361c4a062615ca6ac60fbb544605049c75f76091d5ecc78265ded4f685db82c555dab634b5d97b4845d3edab75cf2a95d5cb15bad5ca61be05c7350b15c6d2c3d5c6821755c173fbb5bf0e2135bad84d05b9d0d2a5b857c0d5b826ecc5a70f7425a4320f359e18601597b6a525964b8f159574b5d58b7c1e658a3698a5714b975564852af55e3f0b255a88e455594f79c5532c42f55300fef54fb75e554908678546f0da55423078c5409510f
  | 6, 5 => 0x7f472a9d7f2cd48f7e92c19b7e861b587e64e8337d275ffb7ce152ef7cc0f2277c56d5ce7c2cfebf7bf339157b449f907b3832d67ab6d2f37a98c0657a819ad97a67d77d7a2752307914f3e778d6f97c78338b1a7808bb4f77365ae1764eac46762ea6d07566191c7475778b74297a2b73bf5a6973bb59a0736aa94c7347514972e87a6872e02e05723f03db722046f471ffeee671619400710d29827020915d6f5b08846f55b3016f4a7ffe6f0d190b6f0825d76f0181f36ef44d246ee453ac6eaaf6876e4d8bd16e1e97fe6dd9e4066d47fe956c6ecb286c21d2206adbdc966a59bbdc6a18e5006a10d72669ddf4ba69c9f49669b7b87869a6912569904ec9
  | 6, 6 => 0x9255048091db2e509147ccdb9110356e90f9298090a6f87f8f81f3838f4e374e8f346e288f013e468eaa2abc8e2b0c5f8d8ff2cc8d1c941c8c82584d8c73f4aa8c6474958c31d41b8c0b847c8bd505418bd46b338b7e7e938b6914fc8b247a9d8ab65c458a7a9a9d8a18015f89f5a01189ea70d589d63a3f89cb1d1889983fd48989ed488975d81b892295e688f67ce388e557b98888c9e788775630885b1cdf88263da48825b57d878bb46f87191cef86fdb9b28682b23f8563f9fa851dd98984fccbd1844d273d83b781bb8373aa1f8355a840833bb76a83172919830677ff816a7cf381252b088085455380519ef18003b4907fbab34d7fba106a7f6d9da5
  | 6, 7 => 0xa7fca734a682f01ea666d113a65948dca64c0a92a6351466a5cd413ba4e0dc78a4d378b9a449e919a429a556a3b9a7fda387c9bca350e976a2c7c1e2a2c20d51a2758ceea24859bfa213a477a1f7c6eba1745b98a16cf75ea09b79699fd24cb89f1cbe9e9ee9d86d9ed2a53b9eb5ddb99e7f541f9e391c8d9d4743a39d4726889ce633969cdd57e49cc488919c86a0589c7f14889c7ae5fd9c23a2dc9bdd91c59b8547f69b6c2d699b45806a9a4ee3a39a1fad6d998023f69907185c98c09a86987b0f0b97e7c1fa976b518096e134299645861695854fe29577e7ad957531c8955cffc69552255f95466c8e95202a379466acaa93ff390693bb99a092d5c5e6
  | 6, 8 => 0xba8fd099ba5bfb4eba55d3adba04a7adb9e52ab5b9b0acb7b98589d5b98347cab9695cedb95c6a06b948dddcb924f23cb8f71223b8d77279b7a25afdb791675bb71a8f34b6fffff1b6d53026b65a4c58b5e1a8aeb597b4b3b560fd86b50e03cfb4ddad8db4458a1bb4351023b3f7c355b3f16d26b39d4d71b3538926b2b1c5a5b2ac7dddb295deb5b219bac1b1c8b9ceb1492875b0afe2f7b06e9943b03febd2b03ee8f2af43e0bbae9485beae6945c9ae651889ae16f4d5ae0e0b74adda46ddad776b5eacf5d050acb5a665ac77abfaac1ef04fab99d814ab573146ab42051eab2de287aaf860f8a9985b06a9714ca9a8cb6c5ca8afd1fca84dbdf3a8436620
  | 6, 9 => 0xd21c8c64d1c5a1a2d1af98b5d18f0343d125c1b8d08107d5d061f1fecfe19cc8cf736d56cf54d149ceda90b0cebcaa6dce8ce385ce1dc8c9cd4aba5dcbd0f0e2cba431a1cb6c6dffcb406981cb3e53c3cad7f953cab7d73dcaa0e00aca81f258ca46d7f1ca3dedf4c9b6a5e3c91c2e00c8a4bdc9c89d7b8fc89791efc7ef0abdc79fd77dc76d08f5c6c1cfb2c66735e2c62ccc73c5fd5e6bc4e6d6e9c4886edec2e95dc0c2d474bfc2b1b8dec2b17de5c11888b3c0920075c09075edc07f381ec075a7c9bfdcfc05bfd61e52bfbfc17dbfa4fd38bf9f019abf641216bf1e13c8be868541be2947dfbdd81e3ebd15572dbd0e86c7bb95a876bb6abbc0bafdb843
  | 6, 10 => 0xe59a4bdce5218b8fe5187f69e4c94c29e3e6d3d7e32eb809e329e21ee2d4f104e2cc52a1e272bee3e234cb9fe20c44cfe1fd7feee1989ce6e14201c5e103af6be0db269ee0aecc8edff51ae1dfd67f4fdf60b63ddf32a9a1defd2283ded30812de021b04dd825290dd8220e8dd62918ddd580b4fdd542ad8dd467f02dcab40e7dc3aed60dbc78eb0db94fc58db90fd68db117a40daaa069cda8b9c29da4dbdb1d9f9fb5ad9cfe20ad9c2dd0ad9287fbcd8ec2244d89dbbeed88a24d6d84c98cdd83bcf6bd7f56e8fd7d38d33d6381cf3d6302644d5910ca2d5909ccdd56b2780d55324bed429749dd3cf3014d3602ef7d34f909bd33582d4d2c1295fd24f222c
  | 6, 11 => 0xf79af572f790e489f6d03a18f6b58997f69881caf685e050f652a92ff5ec7cddf5b31fb8f55cc843f524d58ef50fe61ff4a737ddf3e2e418f3a0b4b9f36996e1f36073fbf2c4382cf28d05daf27504ecf25acdc1f252d97cf1ecd2b4f1750596f166de7ff1601fd8f07b9392f0508069f0083c2cefc6bf6cefb15abdef7727a5ef3b0e1aee839dc7ed44c8b2ed2150faec6a819fec273814ebed4b1aebd804d4eb9e1ad9eaeb6526ea840e19ea7c5c3fea11ced7e9c4d5cfe9adb043e941c7bee8d88633e8d72dc3e8aa3937e89d3ad3e880c481e83dc180e772a3ede75872f8e707d935e6c91c0be6c360f9e68af5d6e66f6ee8e64a994be5bd2872e5a8788d
  | 6, 12 => 0xffcc8133ff3bb44bff2ee50eff256868ff10e480fea970dcfe6b7671fdf4a2a0fd03f230fcf5bcb6fc813e75fc516273fc1e9ecafc02cecffbfc1191fba16ea4fb95b7a4fb27c9dcfb0d44f9f997214cf94acfaef8ee09e8f85db49af82b2ae2f82741a8f80adb2cf7da30ec
  | 7, 0 => 0x7ce1bcb07cb813407c8d1c207a09209078c515207793dee076d5b7e07493bb1073325e007318e470719ce820672c3e8064fcace06465de50626d8910614be9f0613f48205cf096805c6c8a205b2eac505a82a2b0573298d056af0ba0567fa51055450540544cdf605411f1e05406a460532d237050e329805085d7004fa6d9d04ddb57304c05c350499b2c1043d33b903afd081038433e40335143e0331cac602e42d5302db817802975820027b432e023de7c80229321f02213183021cc56901be086c01bb2cb601b3c5c5019c4bb3018f91e4018e690b0183aeef01766d81015f40100129179e0118105d00d64fc300bcc88900aa5719009d282a002f4827
  | 7, 1 => 0xedaafd50ed51c0e0eabbbcd0e61175a0e5684bd0e4dee2b0e41de8b0dc8e88b0db8a9780db766cd0daeef0b0dabd4840d52fdb80d4b6ee40d17b2ad0d152e4a0cc68fdc0c9328990c8c5abe0c76b2fc0c7515ce0c3025590c2ff16d0c1f09b30bd00f4f0bcb627f0bb355150bab32b00ba2b5cf0b9e8c080b87a54f0b66943c0b64c0700b2284d00b0d46330b0007e90a9cd3050a5db90d0a3643350a2d480b0a200d4a0a0778440a01adfb09f7460b09ca1cde09a12a7f098a34cd0975e90a0971ca1b09646595094b711c09309eed08be319b088b9c37087d4564086df8bb0858d43308582cce08359101081475360812e9d2080bfec608028ac807e5086e
  | 7, 2 => 0x16bdefe116a0d74d1682538b16803829167ebc1d1651ec7f163d204d161b607615e3d4b915c25ea715bd53df15b4c0a7159b56a6157fbb2e1576c63c15653d6815613a26154ef37814e6fc4614c1c47914b895aa149a4ea1142e49d61419704e14157e5113fda56313eef65413ac2e7a13ab2e5f138eec7e138bc72e1383ce791357233a134ffb8f133bd65512e4a74a12dd98a11296c3861288b0461269c4071229b7271227f09d119a205711881a5e117d4039115a8b5e11514c771149f222112ba9511100bba2106d6529104dd56b10391595101cf310100ce5bc0fcc143d0fb89c5c0f7d0cdf0f4d50c40f4449ac0f39231c0f232de10ef98ba80ef2837c
  | 7, 3 => 0x1d9ebe2f1d7550671d1ff9bc1d1a31a91d134ea11d05f3ec1cfddd5e1cca6f5c1cb356241ca711891ca1fc5c1c9f7e3f1c92c2ce1c92106b1c857ee71c54452b1c166f5f1c0377111bdc203c1bdb1f341ba9074c1b9b06e31b8f4bc21b8240731b77905d1b5aa7ce1af0de741a8dde0a1a82a1991a76b50e1a528cec1a506ed41a23412a1a0fd8341a0a201f1a0397ba19ed676819d6702619d3606619bfab7f196c97d419657ed5194a9f68191c88071915a6ab18f4e10a18b4aa2b18b26e2218a064fc189eabce185ae1601843d43e182077a417e4f71b17e0543f17bc20f0179a106d17919cb6176707ad1747ce40172babbb170095b516c7550716c4ecbb
  | 7, 4 => 0x2422aaa324111cab23efb98523e95a4623a558352399309c238685eb237b121b23227eff2308cf9f22b1a1ff22b12ef022272e9b220e8aa621da3c2021d6d258219c09a22190f9bd21701c6821677a512161cccc215c2f812156469b212bd5322125b1672118d8ca2112506520fb4f1320f1704620eba2fb20e5768320e11eae20d83d9920cb0c8a20b6d82820b14afe20ada890208e6f232070a08e202b40b22016bee31fd4e8051fd17d591fcef5c61fce16b31fa9b9161f72fc451f2f304f1f2a759c1f1b3a151ecad99b1ec8714f1eb906901ea7e76f1e9a33da1e85d81f1e82e74f1e6d8bf11e56cbc31e0c97d61e05f2111df5c4f81dc7c5df1daf8ff8
  | 7, 5 => 0x2b93415e2b75cd092b55b7142b0c54332b08aee72aff1c0f2ad101ba2aca669f2ac5b9242abf74ef2ab0e0152a7a04d92a71ab6e2a71985b2a4f350e2a20277c29ebfa5729dab51829c9cb4929c7eca729bfe79b29b7a5ed29836bb1297400f8293e105d2935e746292d555f291f14fd290c466228f2496d28d0b9a8289b7f93289b69732898a3ce287632fc2875d13228708577286f84522841347c282ec36b28117a7e27c003a927bf8f0327bc613b27b6fc0e27872db92773e48626f630db269d04852680428126144d3625c92d8825c7bf3b257d279f2572009525613c1525171e0724efa82f24cde72424a4de9024a4c63e245dbecd2452fef1242a74e0
  | 7, 6 => 0x322c2be6322004c1321767923208eaaf32030ec332008a2931ef11e031e20a5631da2d1d316e3c87315708a1311656bb3107d3ae3106a48c30fab30230ec4ec230b6d8d5308f3f3f308ead5a308b8d4b306bc8b9306461c730640fb2305329773044b9102ff00c9c2fe8cc2c2fcef3112fb4080e2fa75c792fa0d4092f9ebac62f5c13f82f52df4e2f3d7c162f27ccae2f2664432f0e601e2ee11b4d2edd7aa82e80ed852e5961532e1f778a2e11824d2dfd8d012de25a1b2db8ca292d8a2b0a2d7eac952d7454d32d365a682d0b08af2cfda1512cfd4cb22cf45da32ceb381e2cc710002cc6b4a22cbfb75d2ca651be2c7944152c60eef42be357312bb7e689
  | 7, 7 => 0x3861051338495668384577a03839e43038168c5937f723b837db4dc237a336f5378ac532376a4f693720ad3f371be02136f8386a36936f6836817d763664453f3647e8c63622fc1e35fccdd635dc57f135db239335c4726635c3171d358f846f358231293572de9c3564cd08355ab1d0354c0f9d3545db6c35017f8434ff8d1634d143a234c730bd34c3851934b3dda734b3185b348ee9a3348e20d434824e4b345e2b7a345c5533344513133434cfff340c055d33f8bf9833c0d8fd33b3dc6c33a9acd5337098c033536a973344a17a333fecef331102a833102a5c32c69f3432c2068732ac8e8132a2983a32a1551e329dd293329818b0328aacd0327c8829
  | 7, 8 => 0x3faa646c3f96f1e83f8dc3193ef2c9303ee60e733eba6e693eadf8b13e7a10813e682fc53e51fe3b3e4fe5173e2a98cc3e2548743e209aba3e1ae4f23df6acf93dccbcab3dc8296e3da22b0c3d927cff3d71fd593d6af45c3cfa499c3cb7623b3c7eb0e93c7bdb083c5fea2a3c4e2a8a3c1196d73c0d40173c0964e83be89f973bd23dc43bd1ee373ba453603b8ba3563b769f903b690fa53b5018733b22fa393b1437703ae2132b3ac456db3ab865803a9deb413a99cd023a8e31643a87e35f3a48df3c3a46f6ad3a1fbb5339f7320a39bb472c39ad638a39a6d15b397c92923977cb6c395f96ae38f0c30138edfd5c38c12eb9389e3ae4387cf53238789dc2
  | 7, 9 => 0x46f5e80846b676c446b17d4546a5aa934697f60b462101e545f3d85945df76c645c9271445bd00e645b5059c45b2ffb84591ff1b4559b20f453113c345299d9d45256a4c448b584244699b1c44637b7c4421a80f43ff470e43f41d3943a70ae543665c3643662798433fa33f432c864e43174d5442f9159c42f4046d42ed723e4281d551427c32d842708abb424092b34222f01b420c355541df900c41deef1b41ce3aea41ac622f4197cdb141953c0c41842d454183d824417ae7e74173da3e415d2d3c41588a4441556598412ac180411842af4115e7f8410c628041055e2c40eda65a40e406e840a1669c4087a18d40557fc23fd339723fc6f07c3fbcee74
  | 7, 10 => 0x4e5a8cf94e2ff7f04e2e2ce84e240b844e1a56484e10be834defa2b84de119ad4dae62e54d5415874d2946794d20604a4d1a63024d194e6b4ced57874cba213e4cb2d9fd4cacc4fc4ca0b7c64c7aae224c66272c4bfbeabe4bd65d2f4bc69db54b7b1c284b6fa6144b6990fe4b4ef6a84b4d921b4b4480574b3060ba4b2460544b167eb04ae809a44acd49174acc8af24ac781234a4cd7ba4a4cbebc4a07ce4749cc1a8349b1cb3f49a0cb71495faea7495a2b5d490b118a4909972048c91b3648c6f34248ae4b26488d519048699d50485e935b482769cb4804f0f947c65c0e47c2ddf347a37985478a6e5d4758bef7474faf68473a6d92470c4fde4702e8f4
  | 7, 11 => 0x558362095582580355784b9c557784d6553eb09b553008295529dc49550d954955055c3354bc06ad548cc5b5547db4535478803b5466d4b054617bf95456a21a54552b865431b23f542a9fec54132bd553e05ed25359b3fb533d603a53272c7c530dd69552e515da52b8d9aa52b2351452996d675271f78f525ccee8521c231652084b2c51e1ba9751d54e5151cea8ce51c24eaa5170136450fc577850fc017750f4e59f50ebe3bd50b00b3f50af841c509f8ca350816807506f73195047705c4fec4b764fc4320d4f69f5e04f47ef4c4f4280084f419c344f25ad804f23cdd54f2308104f0b02504f09552f4f03a1c94ee29ddf4ecd1a174ebdb7684e822563
  | 7, 12 => 0x5d017f515caf5a8c5c90af7e5c8704475c7c04cf5c5f8e3d5c47f1045c2bb6bd5c173fbb5bbd4f985bb7c6685b791fcb5b7034a45b6d297d5b4c7f215b212d615aef23a75accf53e5aca5d735ab8a9c85a96d7c95a757c235a4320f35a4238f35a3cffa55a24f22f5a24817b59f624ff59d8d2e559d88ff459d2e09259cb15b45943b16558fc5c9c58f9f4ac58dd2e8f58c0f65358bd7e3858a0143c589284515874c9ef582edf4d580aba2258039e4a57b0cc4c578a7e97578258d0574a3c07572f6f4b5710d06856f51c3656d3c25556cabbf0563a3637563813515626438a56125a7455fd98a955f8209255eaa36555e758a955e3586255ca84545593c9de
  | 7, 13 => 0x6366802663609ad26354dce7632a33a4631b9b4d62ce0a6862bc2e5c62b5130262a89ff7629f092a628562b1627d29de6245d47962415fa3623567bb622d0e096224af8a61d9161e61c7627361a87c9561a5907461618e6e61597ca760fd5a8260dd8b7660d6c19560cfe67b608f820d608a602b605c2bfe60548533602bde88601407686013f4555ffed7895fdec53c5fdd15045fae7b465faaa4325fa13cfc5f83829a5f6459b65f5df66b5f4dc09b5f0b51575ebaaa545e959b8c5e9230975e88f3ec5e7bfcba5e6d15f35e656a0e5e54362c5e3f5ca45e35d72c5e2b0c335e1f89135e1161035dfc82eb5de69a595db7a25f5d3edab75d0c7e285d03b9ec
  | 7, 14 => 0x69548d2468f56dca68e6746468e5b1bd68ca237d68bee2ec689eda76688509b6686021f6683ff35c67f8c41b67d6a2c867d1992867bd3c87679b211f679a9a756796709167767087676ae4a96767de4a676629f6675e66dd6756ee6f6742a7d3672c09646722c0136722ad00670425a966f41fba66c18c796678e4496673126166704cbc6658320f664bccff663e3d146603f64965ef78c165cda52a65ccde64659e4eb5658fd573657bce9e6562eed7655c4e5a654e154f65448fd76526b9a264ef0a7e64e21f4364d9641d64ce772864b7656c64b6d587649434126473bef564499c76643c9fe56438425e6435c48a63d45e7463b72ebb63a97e40639a5bfb
  | 7, 15 => 0x6ee55b736edf7c9c6ecf3bf56ec26f816e9f61156e7696f56e73d1506e6656486e27620a6e09f0ed6df1abd96dbdca856db9340f6d7ee3416d113c856d0d50876cfba4ef6cee2f236cd1684b6cb455396c936a8c6c873f416c7367036c6b07056c649cd26c24c4ee6c1cce2b6c12a9266bffeeef6beb15676be18fef6bb6c94b6bab9a0f6ba8875c6ba70ca76b9ca6a46b7f1f5b6b7a5d706b78b4ba6b73aeec6b447d356b408f3a6b3017626b1fb7016af75d956af0fd6a6ad97ffd6ad963c86accd4e26ac5e7666ac4e77d6ab0f7fc6a9e81306a80edbd6a715e8c6a38ec4f6a161b426a08220869f45ddb69cae70769b46fdc69904ec9698f8f776986998d
  | 7, 16 => 0x7669dadc766667f975ebac1f7581b5ae7579e848755f4484753c1a05753745407506c33e74e4177e74bf559d7480d247746d4f6b744c2712741f226974125043740c8849739f2b39739d6ef2737f8d32736b23c973286417731d798f731187ea72dc8f7572d87a3472d86db472c6c33e72ba3b1172ab5f4f72a64171724243a3722375c471eed26e71ebea7c71e57b5971e17d4d71d3a02871afb55271541dde7152b6dd70e8ab9670e4db9b70e3dc6970d5313b70d1106770cbec1270b1858c707653cd706fc19e70694de3704b1802701734246ffe82386fc727d96fc2e2136f9d17036f93c2616f926de26f7dd52e6f7696206f508a4a6f4eac076f2eb18f
  | 7, 17 => 0x7c1ebfe47bf200327bdb22907bb243c27bac4d1a7b8055d47b7c8fb07b62a7bf7b38ee6a7b2a9c047b2108ee7acc1eb87abd97ab7aba2e2f7aade3e47a9eb29b7a591e0f7a5716df7a4314677a3f234f7a02aabd79fc07f679ef6f1079c81d3079af51a7799ec6d3799d34767984da5779716f92796641d97956335e7933923e78f708f978f4340478ebe05e78d0df7878cad25778b94480789e7b0c789627c6789408c778734632786a66567862d689782bfc56780e15a17806e96477f91bf477bd37d877af7d4477a28502776e799377540ede77496a09773a24fb772d50a8771e382076e3013076d0c1e376b13fc476abcfae76883f0f7677772d766a83c4
  | 7, 18 => 0x84c8f40284b1beab84959beb8444c2a68428a1a9841cbaf983f6127483f484c78394a9d48369a809834f6b1f834096fd8339f19c83079e2782f8fddb82f7c97582c9e5be82b7dc98829a5eec828b485b828ac9e38236f38f8232e664821c9d5a819b4b0881957b358168cc8a8147aab08130b34b8119fa02810ac0a180b7cd11808a579e8077f7198050a21c803576818017021c7ff270917fbcb9d87fb551547f91341c7f89bf0c7f348d087f21f4997eeda02d7eed37017e9e811e7e6b005c7e62c7897e5eb0787e37c5be7e2ed4767e0700227debcb257d6e9ad67d6957417d4a419d7cf70da37c98098d7c8d51b07c85f1297c7227b97c3f68397c22252a
  | 7, 19 => 0x8c3afb688c165bc98c096b588bf16b828be58ad68bdc7e198bd6858c8bbf8e4a8bbc70aa8ba1dbf28b52631d8b34a47b8b33bd8c8a88182a8a5e23ca8a58044b8a1656d289fb74e689f3be1789c21aea89bf368e89ae061d898c341e8968b0ee8945ac3a89295ab48928487389148cd388ed27e288d6051288c3bb4f88c355e788b702eb88b6d63c888b0dc688522a648844fe928826a0348820d241881a721687f2185f87e5a18a87cfd3d487b1a13f87a9686c87a85dfc878389bf8778745f8738119c87276c6e86e6c53d865f7def864773ab864345b3861a5c81860c2be685fefde185c3ded685c3ca7585b1d8b385a6a8b685721f6a856a8c2984cdc56e
  | 7, 20 => 0x94901383947cc7b2947b455e941fa72293c41c0193a98caf93a4c4ad93593a8c9350940a934ff48a934f2dc493384e8a9323bdfe931cfb56930ba82692fb6e8992e53e3792acd3a99281b4d392646ea3925aa1b3923b94a0923924e79234e509922628d291f2313691ecb7d991b813ea91b18ab1919d043e91248d7d911fadd990f916c99091e73c908d554b901c386b8ff0a8ab8fb464b68faa2cc78f98755c8f4ddcde8f2f8aec8ed6728c8ecbd7548e97da3e8e902fad8e5c59b08e5910f58e46ca478e3d634f8e2e82d68db99b488db72a9c8d9225708d8425078d7ea7078d7aed198d4cb4338d11a7158cd297818cbb13f68cb726be8ca1c75b8c89107e
  | 7, 21 => 0x9b045d659b0132a19ae77c9a9ad9e68b9ab8455a9aa006b19a67f3379a5e5fd59a56ee569a4707359a43ff8699eaa6cd99a4bb029994f886991a12f1990e95b298f5fe4c98dbb86e98c6cc9598b9ce0b98b5e8a798a20661989b05a9989a6e7d9889b7f198762bcf9874b75a9839f57d981060a697fd6b5a97d1d21e97c94c8c979e9579977cddc1977abe1e976c8913973e36969716c0be9705120b96d8c65396d72ef996d0132196ac7d51967edfc89677bd2a96732c7b966c0182964ecda7964c72dd96305e1095f2f05495ec69ca95c7433b95c62ad9959ee858956b6c6c9556175c95522fc3954c1bfa954a07bc9540ad169507779f94e879569492ddb2
  | 7, 22 => 0xa1b60c82a18ed7a9a1745b98a15def42a13bd84ba101dc92a0e18795a0cfbfc5a0cf4f11a0a58af5a093d74aa08d8ed2a07b64eaa072054ba06a0ba9a028cb9c9fa9b2ac9fa3366c9f846c869f75beff9f6f4fdb9f67cab99f2debc79f2b9d8a9f0c24059ee5893b9ed42a8b9e98d0a69e91afe89e7b41be9e6db1d39e672afb9e4ff7719e33d4ec9e1e7e939e0ef4d69e0214fd9deb9d439de77efe9dabcbb79daa7bcd9d5eeb2d9d3f16bb9d185a189d14bd429ce83a339cd5fbe69caed7489ca6bdbc9c6d66999c6cacbb9c44bee19c18686f9c14133a9c13384c9c0945a09bea9eb89bd8f2ff9bd4a9df9bab3d6d9b89171a9b65def89b52b2589b2dce57
  | 7, 23 => 0xa76199bca73369e3a72b3a68a721479da715035ca6e8ab3aa6ae75daa685b79ea6768364a672bf8ba66aaf8fa6375980a61de4fea61c9cc9a5f87e3ba5f380a3a5f1ecc4a5ef21d7a5cc6a95a5ae4bb6a54714f0a53f8738a53cfe2da51841d6a50738fda4fda607a4bc745ba4b7b929a4abf4eea4923716a4847f16a46da3d8a4234630a41a8a26a41104aea3f6f2dea3f3bc78a3bd8ff3a3b74bbea3b71eeaa3ae941aa38da818a383bf56a317fe4ba30914bca304b735a3045da6a2f4105ba2dee76ea296fa28a28a69a4a2785d63a27497a3a26b8c33a2669696a25c45d6a25bbc2ea241a4fda21667e8a214873fa1e7ef97a1d1a3aea1c22db6a1bcf586
  | 7, 24 => 0xafbef88aafb5dacfaf7e5c2daedbeef0aeb1faadae7a07f8ae603738ae49084eadf95653adf763e5adf62d26adf473f8adda0e1badcd7a96adbb5be8ad74bff1ad444677ad1aed5fad09eef0ad0430d6acf4fbe3acb391a9ac8550d0ac6a27a0ac5e9f2eac08d977ac08012babd61055abbb3886ab7128a0ab65e7feab1e8c8bab0aa3f0aacb7f58aa820f7faa6baa8baa452991aa3ddf02aa2e3a96a9fd4a72a9f47719a9925c3da987160ea974f4a6a9744f92a9536d8da927f774a8d0e661a8cc5a0fa862bd1da852c4e8a84a90f6a8442ce6a82101fba7e3b322a7df1306a7de7870a7db6d6fa7d19474a7ca4bdba7c1e2a1a7b5d4dca778c454a76b4f4d
  | 7, 25 => 0xb63e8ff7b62da85bb5df9bc7b5ca4c10b5c668b8b5ba85f3b5af91d3b5aa49adb5902909b58d74c5b58b1f69b57ac8adb5784485b533f09fb52bb7ccb4ddd1dfb4a6978cb49463fdb47e588cb467ab42b4603763b457cd60b43f01dbb41f3c63b40748eeb403b48eb3c24a54b38cc02db36c0fb2b34d471eb34c3be7b341a868b30f35e5b2a9c6eab2a50143b2a00218b29c2d66b292ea5eb275c1e6b274a0a9b25c76edb22e5d43b2178744b20a3d73b1f7fbadb1f42d26b1b90588b1af7eb6b1a60c98b19131d9b177d426b176d427b1514e89b1418783b1251953b0c810ccb09a7092b08e7f29b08687b5b06cfd85b03b1c5fafedb434afdef203afcba01e
  | 7, 26 => 0xbcd904bbbcc92f26bc878051bc5e3305bc4e049dbc1d1430bc1697e7bbe7a43ebbe6e79bbbdea910bbd53ea7bbbb418cbbbb2494bbb4f983bbb190d4bbaadf54bba81d9ebb9554cdbb92d206bb6714abbb5f66ffbb49c479bb386982bb067030bae78f97bac6d6c8bac15411bab76194ba506113ba47a138ba3e134fba395bbeb9cec865b9a8c71bb941dd1bb93a9098b9238bb6b91f90c3b8fa157bb8db78a7b8ce435ab8b56134b8110090b80431b8b7ea4c53b7da53abb7d57de9b7c0a8dbb79ae05fb791368db78a874fb75215e4b749d50ab7401fceb73ff736b72f4b60b7141b79b6e2d1dcb6e02c80b6c4937ab6af85aab66db2f5b6547e81b645a547
  | 7, 27 => 0xc4f17c22c4e571b1c4d7be61c4bfd43cc4a909ccc4625886c45b15b3c4374b3ac40a10d2c39701f6c3827a75c35cbd48c35a0575c34759aac3101f35c2fb331dc23b429cc22b236ac2136405c1fd94bec1fb6626c1d5699ac157bd32c14fc581c1489010c127140dc124aa0ac1212994c1200313c10adb92c0e82d6ac0b58cbbc0aa5d7fc0a94172c09075edc06f00ecc05095c6c0324461c0222c96c00b345dbfa4fd38bf851e63bf74493ebf653cc4bf1f539ebef99761bee9f73abecb0aa5beb8ab0abe9f0fa5be9e61dcbe766b2cbe22d424be16890ebde508e2bdb59ca2bda123c0bd89ccf5bd5c6ceabd569d44bd4a5571bd16353ebd08eb37bd015709
  | 7, 28 => 0xcc31c6cecc2a050dcc06253ecbaa415bcb9f0c58cb914436cb82d94acb69ce5ecb50d9e6cb349801caf5ba38cae24f8acac93eebcac05273ca9f525dca2828fbca23a56aca1ff028ca06b25cca011952c9f8ee7ac9d34933c9841bf3c93615f1c92a98a1c928a34fc90b667ac8e2cba9c8c9026fc89d7b8fc8964421c88c5676c885a4f9c8833829c87c4895c8630ea2c861da35c83a8abdc8122111c7e9128dc7e4a317c7b9162ac7b58e37c722d832c722c4afc71fc81ac6ed95dec6d9a3e1c673f56fc66c1ee5c61b1e54c618b608c5f87b2fc5e58297c5d82793c576664ec5712f04c532c1fdc52e1fb3c524134fc52094e9c50d9204c50cd850c4f3c18d
  | 7, 29 => 0xd305e4a5d2fc88f4d2f50777d2d954e0d2ca2b1fd2c7c583d27cb6d4d24ac501d23889ebd1d4b423d1c7e360d1ba769bd17fd6a4d16ca0bed15fd15ad157b305d130e37ad1256833d10ff778d10eeb0ed0ffb70dd0fc2f1ad0b92cb0d07fa50ed062548ecff10b82cfba9652cf9d6ffdcf6ae6fbcf5e5c13cf2aecf3cf171212cf06334fceea398ccee27a34ce9d354ace4ad0efce3a6270cdfbffc3cde07ff1cdd100f8cdc8ba32cdc18071cdaffc61cdabf6d2cd721b3acd6d5593cd4803e3cd43454dcd359d45cd2585cccd029b64ccf7e195cce6e03eccd291c3ccd15045ccce8c07ccc52a17cc86101fcc81dcd2cc6e980bcc67d89bcc5e9a47cc32a41f
  | 7, 30 => 0xd9287fbcd9176245d8efac19d8ed43cdd8df48fdd8d69c0bd8bf10e2d8b7b395d8697810d825c4b2d80abb2ad7f0ecd4d7db0a89d7ad4458d7899138d78489b0d7781e3dd73f0427d71e836ad719f753d71460e3d6e2b88bd6d8e7e8d6d828a2d69eb6ddd69581d4d687bc3ad656c907d64732f5d640e871d62d8121d5fe0fffd5d51448d5cae496d5b41e40d5a576d8d59f3e98d57f7a4cd553e3d4d5443201d509cd6ed4f194c2d4dfb9a3d4d6ab94d44455f0d42939e3d41890d1d4138bfad40806fed3fcff7dd3f580b8d3d3e2c2d3cbe778d39eec29d39cc05ad36d52f2d36c2b26d36a3b59d35f5289d35d4250d338bdb8d32eacd9d31e59f0d30cb086
  | 7, 31 => 0xe010dfbadffb16f0dfd0a4c9dfc91f84dfb96348df9bd708df99d6a4df6ad04adf5e7ba2df476871df38302cdf138139df130c3cdecffaf8dea768b3de4dbcd2de49630fde0555efddc18e54ddafdfa1dd926bb2dd8af6d3dd580b4fdd4c907edd2587bbdd1a83a5dd193586dcdbb855dcdb69addcc2d6ebdcb3f3d5dcab9081dc9dbdeadc8e32f7dc7f5e9bdc56894adc508e93dc15be7adc0b8b92dbff3966dbebff0fdbea5838dba270bddb9b881cdb94eee6db68c271db3dab48daf13c0cdaf0b617dae3d806dab5fe11dab341a1da868036da61dd2cda50817dda4931d4d9e0ee8ed9a14ef6d984ba31d982c8fbd95b6233d95402cdd9400c93d93d87e6
  | 7, 32 => 0xe71705cde6fb00dde6ebc556e6e489dbe6d3c175e6cd35a2e645392be6341ff9e60e1965e60977cee6047c7ee5f37bbee5e84a11e5e6dcd9e5d4d3dae5a0141de59a4bdce579f3cee542f83be53126b1e50cd6afe5059c48e4db98e8e4aea01ae4966ad9e4872e6ae4386609e42f31a7e414a759e3fbbb52e38f2d78e33a18afe32a2005e3247725e3106e12e30df211e2e75c7ce2d89e1be2cfb7e9e2b50a36e2a3a791e29aa3b0e29557f5e283c095e27b5cc0e278fb6ee2785dd5e27552aee2744767e2364cfce1f74cd8e1c1fa4ce1c1513be1bd0f07e1b9431ae1989ce6e14d27b3e1410c7ae0e4ad7be0d60541e0addcd6e07f22d5e057fc0ce04ec53e
  | 7, 33 => 0xed148f40ed03d35fecf958ccecf6989eecdc5d87ecc5cb2aecc3d8bcec99ef6dec87d0bfec83f7cfec6b1808ec563e80ec5256e7ec4ae460ec20b13cebea4874ebbb66bdeba52384eb9e1840eb7c0bb4eb77f0abeb4ba032eb44c916eb406b8feb3d04aceb222eefeb0226c4eadc87a5ead47602eacca4d1eab44034eaac3b0beaa78c21ea8b3a97ea659074ea4bc40bea3d9d77e9e17778e9e08265e9c3c2e1e9a95c5be9a8abb8e9840b59e96d3b16e964c3aee94505a7e9429d5be93d90ece935373ae9060583e900042be8c7fbc5e8bab8e2e8a202a5e85efa64e7deeac6e7db55e2e7c7a543e7bd6f55e7bc1e00e78ddb80e75621b1e74a3122e72b167b
  | 7, 34 => 0xf4d2a7daf4b893baf4a423e9f488d54ef4782ca3f469dc77f4668ff9f42bd9dcf42435d0f4081177f3a8a818f3a77070f396896af3733036f37209e4f367d1f7f34e4c97f32a4c71f3031826f280ddebf261a728f24ca666f245a6a0f21939acf2002040f1e7a3bef1b6377df1af66a1f1784439f1411580f127f201f1195156f100029ef0f8695ff0d47c63f088688af0857a5ff075dfa9f07522b8f047ce9cf0465c73f015cc17efe205bfefd0dab6efa703a7ef7db586ef7ab892ef57b8faef37a9a1ef335fc1ef2e9b0feea663e9eea09446ee894606ee8127b1ee34eb2bee343295ee2ae944ee12c54dedf540fdedf34286eddbee4ded8d83bded6e8f14
  | 7, 35 => 0xfd3ce5b2fd03f230fcff4c17fcef48fbfcbd4b15fcb0afc1fc71364efc510e04fc2ce074fc0ca519fc02cecffbfcccbffbe1b6edfbbcb1d0fbadfa39fba57992fba0428cfb88fb78fb668744fb2e4632fb2abd33fb236d54fabee51cfab6ff8cfa9321d7fa37f49ffa338982fa2bdd19fa11d0d1fa04de59f9963cc4f983ac7ef964d1c6f9554771f8dbc959f8da1b87f85b0967f84d5190f821a1bdf81aa65df8037aa5f7f54a0af7a84e94f7778d82f7568747f7228f30f6f0fbb0f6b5bc52f69beb92f68f2ba7f67ab570f6782e31f656d538f642186cf61649e1f60c94a5f5ff2455f5ed84a4f5dbf51af5a8e5e4f58fe05cf586803ff5373f08f517e2e5
  | 7, 36 => 0xffff0634fffc5d35ffdc7f40ffb3f673ffabd903ff88b94fff6fc038ff640b3dff4da10aff4a5af6ff498242ff1c6af8ff123350ff0402b5fef2921bfee319e4fede9f94fea4321afe9e7f85fe82066dfe7e7e7afe24198cfdff79edfdfce37afdeaed64fdeac4ccfdd8b0defdb13b06fd90ee05fd8afa16fd6ada13fd4eb25a
  | 8, 0 => 0x12d88d1712c7ac7e12b53745128177ed126f593f126ac74e11f546a611e7b6bb11c9fc59117fcfcb116093e1111d5c611101c9f510eee49c10dfc44d10bcd6ce10af5719108a8de8106602d20f52f7e70f1c517e0ecd7e060eccb7400eb2ba8a0e62c7b30de1f81f0db6ae630db3a33c0d359d660d2e3d660cda57470cc838990b203b970b15b6280b0770120ae68dfb0a9f6c030a5133e10a4a180909efeca509c8d28f0907828d08cb2a350858d43307a389060790ca2a07852a5a075d3abb07540f0806d33f7406940e5505a02dba052b8f990499b2c10426a54103e572760306fda902f5fddb02c7e1c6020fff7e019bcd0d01737d88011dc73700f8abef
  | 8, 1 => 0x220a9a9b2205790021f40ce021da3c20219525c6212bd53220bd10b42085ba6f204508b52039fdd71fbe639e1f505e561eb180c41dbf2e791d8af6f41d3ebfa81d0c61251c7f660e1c3bd1d81c1160c61b9b06e31b3be7891ae554351a52295d1a4426601a3039c419edd2a919e4b47719b15e6819959b0d196939d2196926bf1917953718ed5c0818b98c20189246be180f157b17c2485d17c0281517a9689617948f0e178b09961742223f172899021703b38d16c885cc169f5cd9168319a4167ebc1d167506e11658ec56161ad833155b070714f312d414c25be7147be17a147387c814445611141f8fdd140ddc3213ec0a33133606d9131d3b5412fd05a5
  | 8, 2 => 0x409f8ab4408d4406400015073ff1a89f3fd89f2f3f1911403e22f7d83e0800243da3a9703da141243d9cd9ed3d88f5423d7b1e3a3ce7d84a3ca49d893c79d3023c5cd0913b8c25f93a4a87f9392a12193889bf72387f886f3860df7e37fc88ca375c328c36aa157736209e1535db2393352b3a5934d1c21a33e83ed833c0c90033ac49493354954533513a60327c9e7a3265f79930b17a1b30a9414830a6803d30797d6f3069bd2d2ff1212a2f21b87a2d7c3bfb2d6782ad2d2b64b72c9d909e2c33b3742b3aadc32aa950482a5066c529ac83962900b4f728f2496d26c74c062547379b24f1d90e24ba3ed6248349f2241a19e723fc0e4423937e852358f6eb
  | 8, 3 => 0x5400b90d53fc1e2653e9ff7853ad13b653256908526f455b52377d0751bfab7251a2f1b551529dc45123e0195111b38450c1bb7d506e3a1a5059609250556e95502df8bd4fed6a864f85907a4f4e6d214f1c75a54f01e97c4ed13bb34dcff4e94d2e4be94cfebf194cae6cf64c8d80f44c50a0f34be20cd84bba97004b550f714b0d46544a93910d4a258bc549e5240849dfd61949c137dd490e14d748be36e9482cc71147e5621747aec13b479295b94749554c46e757da46d95771458b6160455fb1d04541e848452bb7f644aae8624488eff64433319843cc419643cb072843a4cbbe42d860fb41cd32dd41a234a6417604ab414c6349412582f0411da5b7
  | 8, 4 => 0x6bf2d3266be3cd786b3d020a6a314b076a20792e6a0e5a806999900369904ec96986998d690b8184690b0d39685bd80f679e3ab86722ad006716b47367108e52664b1a33664a2e4d6608c413655e0be1655be55d64ede01564d6e24c64bb1a6863ff7f4763e033f763e020e463ce023662a89ff7621b7fc5620d6f8d619f6a4560f5b64260c081b76091d258603fd012603ddda460364b426013f4556001d5a75e4f53365e4e7aea5e471a635c5597f65bf8a09c5bcd8fcd5b8a9b545b7badac5b1760205a910ab55a24f22f59bf3e1358bcfd2358652e3d56cff38d56cdce4e56b41d97564fc878563d6c9d560409b255fdc57d555e780a5516b86d54bb1162
  | 8, 5 => 0x861b4d85861a5c8185b3ccb185a3bc0f857f37778513d73f8402ce3783b31a7d838f9fac836cb1a6836a9b7e82fc96368260f22981a2fbbd816c4ed88128f3f38124f5e780067e947fbb0c1d7f82a65d7f2d59fd7f1e4fa97ed5e67c7dd7bdf57db0481d7d57e2b57c1b05047b7c8fb07b4367897ac297f57ab727867a51c30479ff8fe979fc07f678ba6f2e779b444e773a3b4c76b73a4776abcfae7673e45e764401fc76374ac775b7bbb075a337077584e27374e1c74f73f742fa73793d2472f58c2c72970f857278be20712a2db970e422b070694de36f1f7e7a6ee55b736ea4acc46dad8e6a6d97aec66d7ee3416d16df326ce0bd3b6c96dad26bf5ec26
  | 8, 6 => 0x966e67f096608734964fc4fc960bbbd995a70165958aec45956af0e495546bd09542aab194ea215094dbd1b49492ddb29452b81d9408740b93080b4c92e1305c92bd460992a9353792953efd928a05769244de8392427637923c767591ffdd07917f8e97915051969097011990943691903af60b902d5b0c8f9730f68f95124e8f66a91b8f0950aa8f0252678ef8c9ee8ed4acb68e5c135a8dbf9f568d8425078d4f66ca8d29a2818ca877188c8fab938c5ba5cf8c27a7848b9a7c8c8b659dc48b3625d88b1d15ca8ac1d3288a7a9a9d8911bc2488f2ca4188c3fb8588a3b6dc8899f1fd881c49d687a84624877f470c8726336286bb2776868acfaf8646d6de
  | 8, 7 => 0xab8e1314ab858806ab5552aaaaea7c7eaa70fe3da99d0106a92e1f67a91c00b9a8fc3611a888922ba7d65a1ba7787976a7697e48a70cc526a6ea9da8a6bea662a64e8b36a648124ca643b4c5a61c3eeda5ef21d7a5dd0329a57263d1a558841ea4c9dd97a3bebdf8a0bdc985a08ce91fa039bc45a022680c9ee8568d9e86591b9deb9d439de491ff9ddb52d89cee05e09c6b500d9c4dfd449c26fc249c0a3ca09befd61a9bed4a379bea8a5f9bca85189b8b7f669b4c7f429b0e75849b0132a19a8d182a9a7af97c99f9d8c399d4553f999e3acc99661cd8991cda3d98e639c898c8770b98a7fe43989ed46797de4ccf9790a9e0977c745d97181da996f519d9
  | 8, 8 => 0xc613a061c5ca4838c5af49adc58557c3c5825014c5547d17c52d073fc492f2f4c3827a75c242cba7c18ac36bc169a7a0c09467eac088584ac02126d4bfd6d0e9bfa320febebd2cbbbe769f18be2c3e52bd95ab3dbd880469bd541193bcc844cbbc41653bbb553d6fbab4727aba7a062eba2b822dba11faf3b9fc0058b9c192a0b981579cb940c30cb93140c9b8b93da7b806c79fb800f691b7f96484b7acf0edb7794bf6b754ac57b750509fb6e02c80b536f93db467ab42b41a71fab401a675b3ef6d88b3c7f7b0b399a266b25ec8e9b1f1f8aeb19f34c8b158ad0fb14a7c74b0e4f944b0316723aff87daeaf8e44b8ad7136f2ad70b361acd99b96ac584a90
  | 8, 9 => 0xdae1e332dabcacbbdab6ff36da70651bda067d68da02dafada025fd3d9e2caf7d963f390d80e38fad7cf11d9d7c3a15ed7a6873cd71460e3d6a4388cd69e5019d6494dafd6363344d58f793dd4b4a79ed45050ead4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d304bc80d271ba71d23eabb7d175aa0ed118e234d111535ad0bc3a17d0ab1f49cff609b7cf7791e2cf54f589cecbf8a6ceca0d03ceb7c1d8ce904c00cdef810bcddc3d11cdc8ba32cd79adfbcd52d7cdcccd458fcb41d630ca965058ca8c625dca5896e9ca1e5d15c9ad816cc98e47ffc972257ac9123a57c90dcec6c88323f1c82a4e78c7fd48dcc7abb727c6579413c6457565
  | 8, 10 => 0xf029aa86eecba126eeb98278ee9b0dd6ee9a4055ee18b783edbd194fed6973f8ed070007ecfedf3fecc677f9ec9f0221ec663512ec01c0ebebf3dd49ebed4b1aebeba476ebe13684eb7d2b56eb6b0ca8eb5881baeb373cc0eac36ef1eaac3b0bea5d0618e9f6ba3be9e3dfc4e9b88a37e8f3ed30e78c552be76e1fb8e6f9921ae6c3db03e68b8cd2e68136c5e6527f1ce5856fa9e5685c65e5563db7e50d18f3e4ee680be45de151e3a3bb46e3412cc1e286305de27df1c3e2182b15e1f09bdde1edd638e1c02f6ee183f5d5e0b0bd65e042b81de03fa7b4dfcb65f5df0b1436deae0fc1ddf5fcc6ddb2f137dd44ebefdc06615adb7c6105db747efcdb2c04c2
  | 8, 11 => 0xfffdfc59ff89d50dff33d146ff257e59ff123350fee73185feceb7ccfd76da79fc4e4806fbcfa734fba0a51cfb3c38d9fb1f7172fabb6945f8efc2edf8ec2452f87f3071f8437cc5f80fa0d3f8037aa5f7af6be0f7a272fef770175cf6b00b97f63e7977f46969daf3caa704f3c7c4c5f36e4cfcf29bf981f28c5bebf26d989ff24622c7f2084b3af1de1c4af198da04f179c596f0715766f071128b
  | 9, 0 => 0xfe971ab2f92dd199e5f2c308d43a869fc708d5a6c68acfd0c43bc065c0a94172c02871deb158ad0fa0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec94e31041e46d9577144efaef6448b58423d084ce7196926bf1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa0192402000010101881400000a809102800004040e205000000000c20a004540a038c080086014071810019432412302000008280c40a000010c008800008a80c07181000004300620000282a620a6040043006028c08000000000002001191040a302000004081c40200460c9018c08000000c09100000004000e201002306280c60400001150388000000004091008005520002301000000000c209d931016315008006aa2a01180800000000000300218a218260145431443050080000000010820019543002301
  | 1 => 0x2018814000021860100800000080e20000000010144020065041028c08008c08203181000000080e20100328608246040036041018c080000000070820010c058c1302000006a02440200460d5018c0800001028610080000008122050021801014604005050c310c08008600407181000d905905302000004a80440200000414108140000182601008010c0180e302000000101c40a00000800388040060a18051810000035402201000000000000a0046416304c08006aa1803181000001400e205
  | 2 => 0x400430c4008c0800c422a20981000003250c201000006a0244000026041048c08000028880902800000590120500000860044020046041028c08000022a021028000014006205000004098040200460d5104c08000000c071000001a35041302000008200440a0000115018814008c8a807181000004300a201001302081c60400000020188000000014091008011835481302000000a01c402000010500881400001a8409008000020402201000000021820600000c14308000000180011008000043080201
  | 3 => 0x23064804604000000604881400209a8091810000020412201000002a80440200460c5008c0800a0a286298100194314123020018a20988604000000000001c000100c0718100000324c8201000002081c400000180e048c0800001a8209000000040002201003188280460400430d4104c08000021807100800d91040a302000008680440a00000020488000003014091810010c31006302000000000000c0052514304c080000208031028011525041302001b220824604000004104881400a2a88609810000a03812302
  | 4 => 0x2306a082604003050c018c0800c622a20981000c4058c5302001b24081c6040035514104c08006c08205181001853050c302000000a01440200000500088140000000010808009810406302002284a082604000011503880400860040318100000531012010000086188400000010c104800006c12a209810000020012201000000000c200000010002880400002020110280000434062050022a0101c60400000163008040000288609000000004806205000006010040200460c1018c080000100011008009535041302
  | 5 => 0x8a180402000080a038c08008c12a20981000020181230200000208244000063105104c080000218071000000635012302000040702460400610d5204c080000200401008010c3100a302003288281c6040000115008804008608262181001153504130200218a218260400000c5310800000010280100801941041230200000a620a4000000041018800006aa1840981000d810412302000000702440a0000050104814000020807102800d525041302001a84a0826040036481018c0800c41aa20981000003000a201
  | 6 => 0x3188280c604000010030080400a0a2864981000003050c201000008a192402000000e048800004aa18209810000005012201000008a082400000011420480400c290203181000d535041302001322081c6040036481048c080000282821028004143006302002286a0826040046416104c0800002286090080000038122010022a2081c6040043041038c08000001c031028010c1500e302000000501c4020000006038814000018009100801183244130200000a808240a00460c5104c08000100c05181000410180e302
  | 7 => 0xc0501c6040000150314814006c882071810018c4140a302001320b0826040046416314c0800000a062902801181040e302002320b1926040000081200804000020a071028009910412302001b20b0826040043041028c0800a2a2860981000005304120500082030146040061501018c08000029060900800001510120500000a4202402001040a038c08002080c09181001191040e3020031260a18604000080a048c08002081c091810000a350123020010a6a08260400314c4028c0800ca082071810000010406205
  | 8 => 0x8220a00000c1028808000020a0310100000000c1105000000020a20a0000016404808000000009080800000010910100000a218240400000003244040000000600808000000101101000000021a200000010c104808000022820901000000080e202000000a80c404000000003840400000000908280000504c42020000062a184040000115018808006aa18209810000005841202000046a024604001040a048c0800629880118100181314c43020012a8a0826040043094104c08006a9a8031810018530406302
  | 9 => 0x218202000010c310808000000c09101000003250c202000008281c40400000c1430808000012a62101000000280e202000000000420a0000081038808000000c071010000025406202000008a81c4040000000028404000012820901000000001210000000050244040000000038400000000403101000004300a202000000702440400000d41048080000000208800000053105202000000018820000001443248080000000628800000000101105000006480c40400000d51048080000000010800000000000001
  | 10 => 0xa29024040000114304800000000086080000003040e20100000000a020a0000115214808000018a031010000043081202000008600c40400000c5310808000000060880000000000610700000010244040000000038414000022a409010000035406202000000301440400000c50388080000000820828000035012202000008601c404000010541081400002020510100000204062020000060824404000010d01880800000000108380000000c1101000006a00c4040000085104808000000062882800000010d101
  | 11 => 0xb20a4040000115324808000020207100000001040e202000008610a4040000000434414000022820902800003500220100000a220240400000c5048808000010a091010000000080101000002a01c4040000041028808000010209101000003240220200000428044040000101048814000020a031000000005881202000006a80c40a00000000444140000192209010000035041205000006080440200000002044040000218011010000031412200000000020a2000000041048808000020a07100000000080a202
  | 12 => 0x6a80c400000010d00880400001aa429010000005885202000006481c404000010d028808000022864901000004040e202000006480440200000c401880000001820310000000504c9202000006481c40200000c1038800000000002082800004140a20200000a2a0240400000c401880800002286290100000058c9202000008688240400001143048080000192091010000000100101000000020220000001010188000000082031010000031002202000008a18a4000000109104808000018a051010000025441202
  | 13 => 0x8a00c40a0000000320404000020a01101000003241220100000a210240400000c1048800000018a01102800003100a202000008098240400000c500880800002826290100000104c42020000062804400000010d008800000022a209010000042406202000006080c404000014141480800002120110100000058c1202000004280c4040000109038808000018205100800003040e20200000a29824040000115018800000020201100800000000e107000004281c40400000c10488040000202071008000040406202
  | 14 => 0x6282440a0000105314808000018a03100000004340620000000848044020000115314808000018a07100000004240e201000008288240400000d4018800000002c62901000003100220000000a090a40400000540388000000292609010000031441202000006a902404000010c204804000002a0310000000054062050000082804400000000014441400000000208000000434122050000080814402000010504881400001820310280000424c9202000008a982404000010d008808000018209102800004340a201
  | 15 => 0x105102000000018220400000000284080000000860810000000012102000000021a204000000031440800000000108100000000851020000000102204000000001840800000008488100000001011020000000188204000000003840800000002088100000000c9102000002081c40a00000c5018814000000026882800003150c200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200607038180a04018080200
  | 6, 0 => 0x1281048230388842200f8783a1c0d86832180b8582a140984822010803c1c0d0602c1409
  | 6, 1 => 0x1c0dc6c35118d06601190740e31180c00811148bc0e07170b4122c158a852281381c4e26
  | 6, 2 => 0x892c943d248440e012411c8c452210c84412001002110888c7e3e1f0f478141d8e80239
  | 6, 3 => 0x9388c5c2d844b0112d164b057180843a5619954a85311948a24e2813c9c01268ac983d
  | 6, 4 => 0x361acc00335050460d349a03e5b339980e3a328f4c8363190cc461300443a5f0f010bc5d
  | 6, 5 => 0x3c1dcca3d249d89c573a9d0c07339098142438844226b369c0224e170fcde571e1b8da43
  | 6, 6 => 0x8a2912880e21d0c2d2690c345f429a508834120470072c200fe7e089f4f8583d9e82279
  | 6, 7 => 0x487894382ba5c56964a8d40e944981c92110d2492290088651e8e038d4fc4b46a308e8b
  | 6, 8 => 0x5128524163f1b4643b47a813e9e1a1b53a3d0f09c4e1110a71363f4d01c3a110ea653007
  | 6, 9 => 0x550793e83291ac52a91c08c66230b2a0b65753880525706a994a3503a91461f1e8d40299
  | 6, 10 => 0x490596a353b1d9680736880cab30e84484b23297c6a45052c532b0578795c1156ab1565f
  | 6, 11 => 0x388cd46a75f88c0e90262f97a3d5e0e0c0bb5d2ac14b921ae01e7626044ecb7491656c21
  | 6, 12 => 0x64938ca3d0e8ece2c86331c62c662909887b5bb0c3a4a6130486075625c12c0199648204
  | 6, 13 => 0xe145a20704b409c3d1da80be46439345e7e6787178ce3f1506a125fa099a6a6632c50ca
  | 6, 14 => 0x3b30cad508b50ec073b11cb0250f078ae76261ec0e865188da64e038b50a23008d5a435
  | 6, 15 => 0x38f47ada3f335b2c753360462367249ae1134318e276089306aa11a859ac7e0b97520d1
  | 6, 16 => 0x40a20944b2714dbed728b786ab61fa95108d5295d246d2b8c12c11101049e1e38375b8db
  | 6, 17 => 0x738044ce61a23972c71182cbc8357a50ec96728d5c8010b93dc67c3b388481e70ac822e0
  | 6, 18 => 0x479ec60b277925dc6d022dddaec758ec46462c854b20a720a022ea503a5d09c1197c1c0a
  | 6, 19 => 0x448f98c4b79b2c7c85790f8e239358d53c2970b454e4e7308d4e2b2a1d9e21e7804432a5
  | 6, 20 => 0x9350aa5008d4b059660f8029f0e250221c7b0a49867273d49c14088d5b0917a17060c6
  | 6, 21 => 0x22754eb903938228568b20aef96384568357a96110117c011eebd68a9c3ed145ab4281f
  | 6, 22 => 0x7e11c227221b18be14039307c595a280e24b7980506762c071f6016d0d49c581cbe95c92
  | 6, 23 => 0x5740402111e4009eb227945fe73089395e9649071fc42271302227173b40e94271b482fd
  | 6, 24 => 0x42403087dc1c34193906e0d05822a92ab92740c221181330485f5528df8d1
  | 7, 0 => 0x5746c371a8c8f6303b8bc589d158a09c0e118986c471214c2a22238843c230e86c32170a
  | 7, 1 => 0x9506c083f08844b72986845248b08ca24f2692c92292391486430e904823f1e8e86e391b
  | 7, 2 => 0x9888e601b350d65e1108846323f118acbe1b45c3c232e08844472d96492570e1e47d8e95
  | 7, 3 => 0xdcb822239d994373a904e670118fcde2a67088fc46959b4d6680403cce6524901da3719
  | 7, 4 => 0xa38468d45a204687421ac20be114801283409fc5823379c4ae7d25660fced3d2fa567811
  | 7, 5 => 0x2dd3a574d9c49299344586e7f3390046971d9bc867e019f4415d4a08cd47f493b4ca3348
  | 7, 6 => 0x8d594f10354feab54a9a4a5adaa94dc0951955421d279c02a36c72786c714f9e9d8133d
  | 7, 7 => 0x338fe1449020444758a94865d4c94ccaaf37904347e5f96d4e64079847a60ae08c38be33
  | 7, 8 => 0xd844470e36cb2180d88532bd5308cc87f4faecb0774fae56e413800c6e323f9456a5d59
  | 7, 9 => 0xb1cea6a010881023569d58a516139844092e99d36c10d6391e143f9a31a5a11a6a4a2d5f
  | 7, 10 => 0x9ad38372c1ddae330d26256ac57b50d62d0b8b5a6c168b3d1a4f6600d940f6408cd6af47
  | 7, 11 => 0x14cdcbf729dc86e318b80c2401198126996fb74211741b6c6e67528aaaac692b64824004
  | 7, 12 => 0xadc5436118ab702377234feec04a0cce2750a9cce9775ba43ae7201fd56925fa081e532e
  | 7, 13 => 0xaecce3b7bbd456f34b47cac2322874fc3d14951ae1d20ae8fc672a994826714bc5640f0d
  | 7, 14 => 0xa84c06011abc64237fbd54aae114a8444714868d42338bf0f0028b08df6f41108df2388e
  | 7, 15 => 0xb9c8009154aa2ea40ac1cb6672b0da56418208e064980978443f1ab05587f158a1f80365
  | 7, 16 => 0x1f622e21120d36753563ce8461b1fa2f0f790897c9435c322f0b3fab54aaf0bc24aa7b41
  | 7, 17 => 0xa8c3a7576a0436338b0dd4d653db34721b8ab00444715ad4b12a3511e265a07a5d74232a
  | 7, 18 => 0xadd6c46011d8462a5f088442211c749e64769fc867e8f8e5347b8d1acff195220aac2340
  | 7, 19 => 0x864a66495a90a6512a0d9461d74c917c9c1bc8c829763976410a4a0b31a338f904aebb12
  | 7, 20 => 0x47cc8ec0492012e33dca0472716c708c23228f99cb12a0ec7c2223088470f37ab5827c23
  | 7, 21 => 0xdb32521108cbe6542900466804528472c95ab4c32b7a92486f9240208c99119f9f91604
  | 7, 22 => 0xcd01e7a3f986661b0ecc0442397b301eaa119fc80230aa602aacabc4534ceb98797c7915
  | 7, 23 => 0x55813370e04cc42251944fa6a11bb06e5c1111e4245910206e42234ae155d1600d4c4756
  | 7, 24 => 0x8c08e41370d99c710d880452ba0cfe733d410dc3b3b9c9008c47280a4825f10214803649
  | 7, 25 => 0xbf90b4523c0cce4f121184649084594643199a8fef92bd0d80220411d0c225ca78128811
  | 7, 26 => 0xd2441776008cc2401b96cae49631197e480a8ca2f473f5cc34da114accf192545c54fc11
  | 7, 27 => 0xd3ca12b38955e671289ec7e5d2e184727a07496167ba6d2d7681730886c47358a4404720
  | 7, 28 => 0xbb5412b241fc92793f9fc6f5614d506cae119bd5c4766975775333cd01e6b4b03ea2dc35
  | 7, 29 => 0x1f15c7e23b2c566a11902e44651025de41254959a5b389fe36cb52025525b2dc4440233d
  | 7, 30 => 0x87512417c9d4a80e11aba5643128ac9e145f026be5c3fd72ac234fd6845174fd617e610e
  | 7, 31 => 0x45c64237bba53f0319d8d487e042dd2e843f8a8a4232008c683bb0874542324214927f21
  | 7, 32 => 0x99c92574b9d22e6f0e021aaaf90ba49b5b659858aca118cd6c38011c0127e33668442811
  | 7, 33 => 0x9916c8524a9012418708ecc2346944fa66a79d5ccbf2c1197c7b2c08cca50761fe176566
  | 7, 34 => 0x8d5c93259988e1b20a0dc964950a458be1b96046e95b974bcec5f904c823154a88c3a04
  | 7, 35 => 0x9044823b400c421c2308cfd8c11879d8082708cd5401108cba717a9f0462f520222f1b41
  | 7, 36 => 0x8c6f714d9b95f6e8f9d0fe1aa08e0d61c8b45ed87fb50888e331cb7cbe6f5b6d0452b3e
  | 7, 37 => 0x206ea41108eeea41106eeaf94a9543ab14c8c454ec38a843402769be4652111fee4a31b
  | 7, 38 => 0x8a2e48116bee21d2e8c4aab75daeca07fbc9747c47198586ec121024387f37b2ccabba4
  | 7, 39 => 0xdecdd643f92011b411840fa66959ac570b7a4ad8c08479f58a411c0d8064011c40440937
  | 7, 40 => 0x2196ad39b3044bf0f1aa54bf1b9fcb8221b45c36b6078ccd65676908465095b846e2bbe
  | 7, 41 => 0xbc97e7f4408c36253845e26331099532833506c9c233d0208e612aa911c372bb95e87ec6
  | 7, 42 => 0xb99d808c708ccc234b99527109504a4249c0a9c42360a88555161127efc373711846333d
  | 7, 43 => 0xa64aef4040d8ce9f4aa24b7843dc5493833508df27a7688d88228b924fead1514ce02243
  | 7, 44 => 0xb054eba07e254eaf20e1c365b2e8ccba5b9b906f5b775a686c09a38729c2204abdf26544
  | 7, 45 => 0x14d1c223f874bf101108dca5f740271f8dc59fd4b0011bd4acbe04a7d7664238a8eea53d
  | 7, 46 => 0xc4d48988b0dc8cfc2b9659423ab1ace0223f3b4c403c8c2e21202421844bf2d1f88e6c04
  | 7, 47 => 0x4a9ab0f19e552c23659ec829f6008d9792110dd82cc0dbf4bc153238d6cedb608846741b
  | 7, 48 => 0x9208d2b201a90a2b5708c791115b14d65d482f86e5895cc89d211603846b68b260442f38
  | 7, 49 => 0xc54e26f4045d3c6b3503d5e54048a8e0fc09a54833b3c07cbb8543bd9440e01894d22133
  | 7, 50 => 0x94c9023198df30372d08c52b12493c471d6608cfee411088fc23cb33c94221b95c846a11
  | 7, 51 => 0x38107e628a88e3f1528828096c1dcc2602308cea49331f9c42204d5111174192e68232e
  | 7, 52 => 0x90d5e1a3f9c6f52b4399c82ab138ade92b2c2fc823e929e81e1b3236c80474fdb0442337
  | 7, 53 => 0x70506fe141866a7c2b87046636587510230f08e20221e1fe000e2311f34227145d88232a
  | 7, 54 => 0x875d296920dd3ecd2c11d4c23a8bd480ed7408d9aae5f2b8465d3708cfb9e38e708ebb20
  | 7, 55 => 0xe788c493f9fdd25623add762a3e99044464294c402319920458fd093d88361b8dc822321
  | 7, 56 => 0x3a56333a9a45ea52ad8a54a31308a2e4980d7d112b0f8c8521d749f54c7e5f998447a8b
  | 7, 57 => 0x9bc38ec769901e513dab6c4221198de8235d8e576b7324af463838b96b27b3297044e384
  | 7, 58 => 0x11a2e6b6390576654ccc4ba88112bc6c232745cbaa47611a563737bd0f06b24e94c27004
  | 7, 59 => 0x486021d25ddd8cda3f90e22711111cd4094d97846a74f9fae6a43fc274e745f4aa94e315
  | 7, 60 => 0x97c921dc32fea2b6490888f414d4588ea57aa9847a84a8754cbf4f9a4a25e074acfeac76
  | 7, 61 => 0x88cc71358e53cbe3f08f5422049c01002118db307e9508c80230d8cd6c52111ad6e7fd5
  | 7, 62 => 0x8ebe7f1f8a8f2c1aa93c82c13188044fd33a1044474bc4cdc221bbacaaa5321f4d69762
  | 7, 63 => 0x1f97cbf379acaae295eb812ab19eb5342209b9c6e66118ad7517149485a5c111aa565890
  | 7, 64 => 0x2192aadb0d8cceb7aa96d2c70a78c482423c491b6215708967b011e7dca3f4d08c380957
  | 7, 65 => 0x994fe7598d8f65eb2ea64fd5604bd576754c0888e5f7c8fe14468b664fa1f4418472e152
  | 7, 66 => 0xdcc24d4c45e141bb0abcfc95110215eaf5300cb697db03c8275373b04681564af6a373d
  | 7, 67 => 0x2fc566c11950d658c753dbc2d370dc967b6508827b9289e554031008f6846011a9f2eb27
  | 7, 68 => 0x3382a7e1bdc4cc374e9d0927f3f884933211e4e8e9f2d9001e1a04ba516575dd07765f5d
  | 7, 69 => 0x3386c0f419a88e9529a7d2076ae636b61c0d9881fbe0184596541186deae7de4ad803730
  | 7, 70 => 0xf0ee2432ae7cf822019c4b8224eacf807f2d00a2c08230b6ae5e351f92acd280dc492a3f
  | 7, 71 => 0xa386c224c9961c22119247d2a111fcc009e30df08220903d767f420d8443966f10d44722
  | 7, 72 => 0x665942223925ee692e1f9d9a329a7a2c461103e6eaf196d4ee1a9203c3409bb8f9f80958
  | 8, 0 => 0x1fd8c470ef4c83d011907a2415d9079e3314977984623f286ecd1311c8023291fc93c823
  | 8, 1 => 0x11c57de950dfb92a23f68fe53ecf4fa3ca8bf64824023f5f92411845fa87f2ef30462823
  | 8, 2 => 0xf7c73e120f797e535d11cffcbf1f5d024011f30444611f648117f008fabcbf09044c47ea
  | 8, 3 => 0x4ad07d411ae8ffe5e4900ffcfe7f4847e276f9fca37f29bcffcdee45c82885ff6c4ceded
  | 8, 4 => 0xf57cc7e3ff98fc7f4dfa7a61d1ba0d4bd7e694fc641eff608e41ef1ff97cd1c1ff9e8811
  | 8, 5 => 0x118fc221bf3480edea4afaa41169079bcbe69008c47e411fbfe91408f97d5301fc8023e4
  | 8, 6 => 0xf87cfe7e5f5847d3191f8ffd8234afabe011b379a61f0f508c23e8f4d347f14907b3cd27
  | 8, 7 => 0x8ac5af5e6f408c7e1108fcbde119949e9a11f8f9fdbe5f6c83e70df708fe5edf5047dfe6
  | 8, 8 => 0x8fc82211f8fa21d0d970465d40f408fd124f5c802223f8510092711f9c7e5f86fb2405f
  | 8, 9 => 0xaa88fe9139047fdc5f08847e529f5257d81bf5c807e8bf77bbcbedf39da3023f50ffd7eb
  | 8, 10 => 0x904b8bfe41f8452b148d8ffcf3792c825de68e08fe50ef54fc468baec925c11f308c7f40
  | 8, 11 => 0x1fc87e411901d823e6f38ffe9f48ad56f5e6f988fd9e49045a4011f861d2b0eaafcc23ec
  | 8, 12 => 0xf4c823127f9f9fcb0df50470e23907a3cde7877cbd423f579e2dea3b08fe9e92fc947f20
  | 8, 13 => 0x1fdea4125f2fba43e9907b61c1b11fc70fe61ffabe3e84afabd7e60888fc9199008c09ef
  | 8, 14 => 0x8c8fe482392846605ff8fb92b219ffb64011b35043720a208c7fec1fc63d7eb8ffbe803f
  | 8, 15 => 0x279847f445fba2b4df6fb0462393810225ff584423e69954bcbeeb1c8281f3f40fe41e5
  | 8, 16 => 0xaafabe63ff5e1fc914fa08fdc2308846c62308fcfe9e4f4013e43ff8844362308d104623
  | 8, 17 => 0xf617ecdeaf7847d12e08fa7e1201188d171ff5483cdec8b0452a3f86fbbdb639008fe88b
  | 8, 18 => 0x99257d7eeb1d9be3e408fbbda6708c63d5e7f5fa3c9eff243be5f033c67ca3fa0fd21d0d
  | 8, 19 => 0xf308e65e9904ffd211fa483e85ff9847cd4df479a81e78ac83dd249054bda1198557e411
  | 8, 20 => 0xf7fc7d3208c480463ff297f0e23f7847dfea2fc3847e5f2cbbd3eaf4c57d5ea1f8fef43f
  | 8, 21 => 0x90512361b1fcde2be69288c23f4908fc7e5f1f846411c11fc7e0119079a403f11c36cdf1
  | 8, 22 => 0x1ffc07e5f1fc3bc9ec901dbcc23977abe62308c8265e78688e41e4027abe9e68fc3a27f0
  | 8, 23 => 0x47e63f9022c7f16
  | 9, 0 => 0x5f2f97cbe3f2fc807e5f1f88cbe5f2fc80be5f9008cbf202fc80463f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 5 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 6 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 7 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_256 : ∀ i, 256 ≤ i → i < 265 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 265 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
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
private theorem z7_528 : ∀ i, 528 ≤ i → i < 541 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 541 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))))))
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
private theorem z8_192 : ∀ i, 192 ≤ i → i < 202 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 202 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192))))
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

def target (x : Fin 6 → Bool) : Bool := (257298304264706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 1]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [14, 12]⟩, ⟨.and, [15, 10]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128922__k11_aux

theorem PEqualNP.Outside.V_meta_128922__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (257298304264706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (257298304264706 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128922__k11_aux.upper, PEqualNP.Outside.V_meta_128922__k11_aux.lower⟩
