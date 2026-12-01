import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95853__k11_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x1537153715371537153715371537153715371537153715371537153715371537
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x1155557711555577115555771155557711555577115555771155557711555577
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x1515373715153737151537371515373715153737151537371515373715153737
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1115153711151537111515371115153711151537111515371115153711151537
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x537053715371537153715371537153705370537153715371537153715371537
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x30f0f3f333f3f3f333f3f3f333f3f3f030f0f3f333f3f3f333f3f3f333f3f3f
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x505373715153737151537371515373705053737151537371515373715153737
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x105053711151537111515371115153701050537111515371115153711151537
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(3, 1), (9, 1), (3, 2), (6, 2), (6, 4), (7, 5), (13, 5), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12)]
def r1sG : List Nat := [3, 9, 3, 6, 6, 7, 13, 9, 11, 14, 13, 14]
def r2sG : List Nat := [1, 1, 2, 2, 4, 5, 5, 8, 10, 10, 12, 12]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f0f0ccccaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc2e78b3d5e7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7030c063
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(3, 1), (9, 1), (17, 1), (3, 2), (9, 8), (11, 10), (26, 10), (17, 16), (19, 18), (26, 18), (25, 24), (26, 24)]
def r1sG : List Nat := [3, 9, 17, 3, 9, 11, 26, 17, 19, 26, 25, 26]
def r2sG : List Nat := [1, 1, 1, 2, 8, 10, 10, 16, 18, 18, 24, 24]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db139a061352543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000f0ff0f0000f000f00c0c0c0c5050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x68d446c46884
  | 5, 0, 0 => 0x68d4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5bf03bfc4e72b69a40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x707ff80c70368ff8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

def isoMv_23 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_iso isoMv_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 1), (9, 1), (17, 1), (3, 2), (6, 2), (6, 4), (7, 5), (13, 5), (21, 5), (9, 8), (11, 10), (14, 10), (26, 10), (13, 12), (14, 12), (17, 16), (19, 18), (22, 18), (26, 18), (21, 20), (22, 20), (25, 24), (26, 24), (29, 28), (30, 28)]
def r1sG : List Nat := [3, 9, 17, 3, 6, 6, 7, 13, 21, 9, 11, 14, 26, 13, 14, 17, 19, 22, 26, 21, 22, 25, 26, 29, 30]
def r2sG : List Nat := [1, 1, 1, 2, 2, 4, 5, 5, 5, 8, 10, 10, 10, 12, 12, 16, 18, 18, 18, 20, 20, 24, 24, 28, 28]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [32010877862145]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 15
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ad0c72
  | 5, 0 => 0xef9e4e50c48a5f83a9e72701a494a127a322982b9036e5af887f5fa97f95d5887f482aa17b470aa63759a6f027b9bfe1254fff4b1c99057110de97a0
  | 6, 0 => 0xb762f0afb41bdfa3aacb8ff092b4184b7f5dffb92f84b7ed258c480e202fbf5614e17f6b0d59fc0a09e2bbbd
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff88ff88f0f0f0f0ccccccccaaaaaaaaffff0000ff00ff00eeeeeeeec8c8c8c8
  | 0, 1 => 0xff00ff88888888f8f8f8f8333333330000fffffafafafa55555555f3f3f3f3
  | 0, 2 => 0xffffff00ffccffccffaaffaa05050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0xc4524144a2916a23152b5188a0228c4a2314624118a31192c53148f5a8c460b9462504aa3134a451188c5a8c4a2a54624148a3398a45
  | 6, 0, 0 => 0x62314896008c522d663118a4600c462314623148c600c4a291472118a46188c5239803118a95188c1291871118a46
  | 7, 0, 0 => 0x3118a45
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf2bf65e69a7c2aeb8f2a9a7cfffc882791fa0bffffff134c79
  | 0, 1 => 0xdc0be804112736dbf2a8a38600377deefbffeacb061baebf6
  | 0, 2 => 0xffffc37ddfbefdbff9e441000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03f0066187800e38300001c7ffc000781f8000e3bbe000000
  | 0, 1 => 0xfc0ff800000330c3c1f8e3e7003fffe61879ffffc71f8e3e7
  | 0, 2 => 0xffff0079df863c0ff8e679e18
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 4 => 1
  | 5 => 16
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x724db4b3
  | 5, 0 => 0xce52c4facd39c9f0bcfbe880a4249164989ce8d75c3648b84f673110472e25f7466d415d3f47ba243ace81602515df9723aea36820f514d61f16380d1979eac6
  | 6, 0 => 0xd5d7a2cec730a122c3e14ac6974979bd62f72036599be9b2569c8b90564c935634b0cb8f2c35619121a8620b1f16380d1e29e5df090d6eb4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x16100210000000001e10021000002000000026100a1000000000100002100
  | 6, 0 => 0x10000000000000002000000000000000100000000000000020000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 16 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000ffff00000000, 76, 108), (0xffff0000ffff0000000000000000, 44, 108)] (by decide +kernel) (by decide +kernel) low_15

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 2), (6, 4), (14, 10), (26, 10), (14, 12), (22, 18), (26, 18), (22, 20), (26, 24), (30, 28), (38, 34), (38, 36), (46, 42), (58, 42), (46, 44), (108, 44), (54, 50), (58, 50), (54, 52), (116, 52), (58, 56), (62, 60), (124, 60), (70, 66), (70, 68), (78, 74), (90, 74), (78, 76), (108, 76), (86, 82), (90, 82), (86, 84), (116, 84), (90, 88), (94, 92), (124, 92), (102, 98), (102, 100), (108, 100), (116, 100), (108, 104), (110, 106), (122, 106), (116, 112), (118, 114), (122, 114), (122, 120), (124, 120)]
def r1sG : List Nat := [6, 6, 14, 26, 14, 22, 26, 22, 26, 30, 38, 38, 46, 58, 46, 108, 54, 58, 54, 116, 58, 62, 124, 70, 70, 78, 90, 78, 108, 86, 90, 86, 116, 90, 94, 124, 102, 102, 108, 116, 108, 110, 122, 116, 118, 122, 122, 124]
def r2sG : List Nat := [2, 4, 10, 10, 12, 18, 18, 20, 24, 28, 34, 36, 42, 42, 44, 44, 50, 50, 52, 52, 56, 60, 60, 66, 68, 74, 74, 76, 76, 82, 82, 84, 84, 88, 92, 92, 98, 100, 100, 100, 104, 106, 106, 112, 114, 114, 120, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [68437049213442]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x71319767
  | 5, 0 => 0xe509d6b7e1119c40bb4ebe90b619c60eadf5ddc19fa5c6e5960defed38e715661d542383
  | 6, 0 => 0xef1d8f74e1119c40d37497c9c9dcc0d152a4e9d74900c2cb33f7b7e914e06d2401da9001
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a080808080a0a0a0a08080808155555555555555540000000000000002828282828282828282828282828282855555555000000004444444400000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402222222222222222222222222222222250505050404040404040404040404040
  | 0, 1 => 0xa0a0a0a0a0a0a0a00000000000000000000000015555555555555555555555540002aaa80002aaa80002aaa80002aaad5555555444444444444444444444444a0a0a0a0000000000000000000000000444444444444444444444444444444442828282828282828282828282828282d5555555000000000000000000000000
  | 0, 2 => 0x1555555555555555511111111111111100000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0xe188a15188a14288a16a14622b02a31142b5188aa428c414a1462384ca3114245
  | 6, 0, 0 => 0x202285a6600c450a160311546680c41499a031164168c062285a0311428680c45099a031142f6
  | 7, 0, 0 => 0x203114266
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9bfdbbeddeb7ffffffc880009bfdbbeddeb7fff9107ffc00fc8fe47f23e8e74e5e72f35c7636efb77fff9bfdbbeddeb7
  | 0, 1 => 0x9bfdbbc880000006efb77fff03701b80dc17ffffffffffff9bf91048800089c910488000640244122148fff910488000
  | 0, 2 => 0xffffffffffff000000377ffffff9107ffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0006cc800ffffff80000000ed996cca92fff000033400f80fe07f03e0c70e1e70f31c36106683346d00e000000000
  | 0, 1 => 0xed99000000000fffffffff07f01f80fc1ffff06683346d00e000000000c9ef997ccb92ff126693356dfff000000000
  | 0, 2 => 0xffffff83346d0000007ffffffff0007ffc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

def isoMv_119 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_iso isoMv_119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (9, 1), (17, 1), (3, 2), (6, 2), (6, 4), (7, 5), (13, 5), (21, 5), (9, 8), (11, 10), (14, 10), (26, 10), (13, 12), (14, 12), (17, 16), (19, 18), (22, 18), (26, 18), (21, 20), (22, 20), (25, 24), (26, 24), (29, 28), (30, 28), (35, 33), (41, 33), (49, 33), (35, 34), (38, 34), (38, 36), (39, 37), (45, 37), (53, 37), (41, 40), (43, 42), (46, 42), (58, 42), (45, 44), (46, 44), (108, 44), (49, 48), (51, 50), (54, 50), (58, 50), (53, 52), (54, 52), (116, 52), (57, 56), (58, 56), (61, 60), (62, 60), (124, 60), (67, 65), (73, 65), (81, 65), (67, 66), (70, 66), (70, 68), (71, 69), (77, 69), (85, 69), (73, 72), (75, 74), (78, 74), (90, 74), (77, 76), (78, 76), (108, 76), (81, 80), (83, 82), (86, 82), (90, 82), (85, 84), (86, 84), (116, 84), (89, 88), (90, 88), (93, 92), (94, 92), (124, 92), (99, 97), (105, 97), (113, 97), (99, 98), (102, 98), (102, 100), (108, 100), (116, 100), (103, 101), (109, 101), (117, 101), (105, 104), (108, 104), (107, 106), (110, 106), (122, 106), (113, 112), (116, 112), (115, 114), (118, 114), (122, 114), (121, 120), (122, 120), (124, 120)]
def r1sG : List Nat := [3, 9, 17, 3, 6, 6, 7, 13, 21, 9, 11, 14, 26, 13, 14, 17, 19, 22, 26, 21, 22, 25, 26, 29, 30, 35, 41, 49, 35, 38, 38, 39, 45, 53, 41, 43, 46, 58, 45, 46, 108, 49, 51, 54, 58, 53, 54, 116, 57, 58, 61, 62, 124, 67, 73, 81, 67, 70, 70, 71, 77, 85, 73, 75, 78, 90, 77, 78, 108, 81, 83, 86, 90, 85, 86, 116, 89, 90, 93, 94, 124, 99, 105, 113, 99, 102, 102, 108, 116, 103, 109, 117, 105, 108, 107, 110, 122, 113, 116, 115, 118, 122, 121, 122, 124]
def r2sG : List Nat := [1, 1, 1, 2, 2, 4, 5, 5, 5, 8, 10, 10, 10, 12, 12, 16, 18, 18, 18, 20, 20, 24, 24, 28, 28, 33, 33, 33, 34, 34, 36, 37, 37, 37, 40, 42, 42, 42, 44, 44, 44, 48, 50, 50, 50, 52, 52, 52, 56, 56, 60, 60, 60, 65, 65, 65, 66, 66, 68, 69, 69, 69, 72, 74, 74, 74, 76, 76, 76, 80, 82, 82, 82, 84, 84, 84, 88, 88, 92, 92, 92, 97, 97, 97, 98, 98, 100, 100, 100, 101, 101, 101, 104, 104, 106, 106, 106, 112, 112, 114, 114, 114, 120, 120, 120]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 20
  | 5 => 88
  | 6 => 223
  | 7 => 327
  | 8 => 173
  | 9 => 19
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff40f8d0dd22c21fc062695aac8836df8693a24f81f390677ca59c9578246446697fa9245e939adb5dd163384391be8123557be120a6bee51f764c80145df94f125ff2f310636a950afcb0af001f210b
  | 5, 0 => 0x8c5192be8719dc1e84ffa1ec7be5f38373b26a9b7241e07d70f72cdf6f8eabdf6cff16056cfa67496ce4d47d691b37e86905a51c67c2b0a963e3814863b767816395b6d25fd838205cb775825c71aacb5a5e0e8a5683e1d45519cca54fb43add4f03868849457dfd4542ea3b3f4a5b133cfeb7053c4e03693c188c723b77c50f37bc9cfc36e45fbb3631bfb53493960833062fb52fb3c6fb2d837f082d2d022b2cd08eb3298fd44128f15f52279d77ab253b469e23be484a23826d55230b2c9b2221a4201f6ddab91f2bfd3a1be2d9cc166a5bd815034c6612cd811f0f18c5970bda9d4c0ba37adb0b7540610b1da1910afcb0af08feffd0073e723001861d76
  | 5, 1 => 0xfa3903e6f3c8bdafee602a05e3741bbcdf4253f2dae478b5d74fa590d47a75a9cfbe91b5cfb61feec6b8ff8ac5f81ebcc1c9d2f9b89d1a68b7f5e208b7031da2b1bedbbdac8836dfaa779d6ea6cb3e3ca5873fc6a2134907972586508e9f5d32
  | 6, 0 => 0x326c610631d2aaaa317663053168b7c03050b953301b9adc301478f92ee161382dc604c72db9bb202b63d3ba29e6d56629a6e3fd27e7b9cb27439ea7270bc69626a5603625e440d42545e07d253b5ccc24d1284623778324232c973520ea41e11f8ac2281dff4a101d5dec341b2bd9821b1d315b1a489dfb19637d1d194dea511647aff6142bc67d11aef60a106c3ae31000da190f8812d40f7434730f65f3390d93f60f0d77a40c0cffbab70ba8e3730b86c3d80a55804a0927a94608393af407aeaa9206edadc506de543e066bde6b05f67f8605258ced04b2811004a30f1a047c65d1046eb38d043cc6ae0404869403eb20ac03b9dd0002d089e001465d8c
  | 6, 1 => 0x734d3a7a72ba609971442cc2706551ce7028dd3a6fb2abbb6b05de966a531ee3683e273d659b8dcb650edcfe619b9d8d60af4b535e22d7c35d3ca5b55cd07c145cac6ef05b9d99d65a1a67ea57e21b5357c520b1570b6854552c13a4508909b7501d4d344e400ab04e1d79ed4d8b6b4f4c35f2934bf3b9114aeabe8a4ad89f9d48c553634884ec5b46793a2e44c9c448448464da43274421429f5d06424c46b14242f075420b186441afd20e40f3d9c940a535793ec02da53e6d953c3e2be9033ce43eb13b375b2139ddb5ff39caa221399bff973992ca1039050f5038dd15d1383e9cf237582bc0369f5c9e363ad9f835fe869e3547e72133ac0c2433628099
  | 6, 2 => 0xc875f7bec830e666c5e1e90bc5030954c27a3c0bc071c1d6c06bf06dbc69efedb98c539db97eecebb786b765b7184ae0b57fe224b52831abb44a6333b00931d5aff529d0aedf7c27aeadb00eac7ea0b3abafcce2a8c33cada870bf47a862ee36a46e2b85a2f35229a08e797f9f558eed9bc576e1983f1bf1980743e094351294924c258b923170ff914b855d90b07b149055c1428fc31ef68efc516f8e6cf62a8cdeae408c0743788b282f0888bb158b867257e88540117a83c92e12832f6fac82366de5807904807ffbcf957ea45a187e991c037e573e847d0671c07c9afdaa7c4e31da7be5f2b07ac52ab778a93e9078786a7a7793062e7444f6cb7419b86e
  | 6, 3 => 0xf950c237f74ccd3df650c79af488b721f265a1edf1bf612decdf3bf4ec1068cde99ca8d8e704dad0e1245a84e0c9bec2db1134cdda689c01d9b23439d9896553d865f1cdd72e4790d71099ffd4068d7fd2f5a621d1a7210cd0bec786d00145b3cffe2b64cf74426fcf49b501ce9d570acc74ffeacc2a574fc9e99f35
  | 7, 0 => 0x175516641736f92e1704d4ab156896c1151e4960145372f5144899be13dae43d134dafd91310f5191223746111cce6a2117bdad9114ef7811138c45610c5f7821063a0031030c1fa0fad786c0fa23ddd0f41c54a0eb046160e36b61f0e323ba40e150fb00def64eb0da76be70d6fc8200d2a5b4b0d163ae10d146f820c68560c0c4ce6190b93d92c0af51e030a35e04f09e26a1c08c8577008771d4f085313bf08196bd607e365d507b4a9cb07a04024078e2f800753ad890707595d06eb8bf205adbcb605494b2904a22ead0487a6ce0422772c039cc00703804ce303747e2802754faf0249834b0203f04501fd5e7801a17876016a1bc800b196ef00090fba
  | 7, 1 => 0x3b70743d3993dd4b3825b034379144dc364e2cd8364427f83601daeb35d2f73e3457204d33fc96d033acaceb331807bc32f825e93256bd9c30e3c8a130a1cc872ee22eff2ed4457d2e9f83b92e8ec48a2e1046e72da9603e2cebb74d2c7b711a2c1975042bac924d2b0d6fec2aef4a822aa348932a86ef7829636d55292e1881278066c6274d88bd273098f826a1c28d2597f89324c063682427d72c238972e32277646120e6676820c8f8f22071226f20244e9d1ff62ddd1fc12f9d1f10b8581dc269901d7ed3b71d5cb41c1d4e9f431d1dc5eb1ce466051cbc460c1c91f30e1c3b05ca1bf9c2941b9e8c5b1a3d81e019011df9189dd8f11762a796175e9dd2
  | 7, 2 => 0x61c626f2619f2901611607f15fb373345f67c1745f5f88b95e883fc25e2b480b5e20b17e5de39be75dddc5d55d71aed25d28f4635cf6165a5b954d255aa9b1995a97a80459ef20cf594dd89e589860b0585a78fd58145f97580087c357d06a2457500c3f573eac6456109213560ff16e54e33bd4537fc3c3527b25bd5194edea5190e337513dcb7151012cb950858b8b505d7e8c4e7f047e4cde54774cbe08404cafc42b4c680dc64c0a7d3e4a58d78448f275d848cb8a9c474304bb4701e43946c6d52444e8e96644c62701449af04b447059b4446036eb4456471a4402d75543b655ff4388edf4426d7d5941fde52d3edfd1f63eb53b5f3dcbf2433d730cac
  | 7, 3 => 0x95ebac1295ca9de89568c7389473286b940d49c5938c29849268b5fe924d38c6916c9fb99093f90a8eb297848e9ab7c88e06000a8d735dbe8bb181648b2e630f8ab0e13689bbbab388d2254787d2520387a362b3867edc2c84408b8682cfc28781ef664180b5fa647fe726937ed1cbac7e738c597db32fd87cfa965e7ca80a457b7efc907afbbd3f7aec5a447a6eb49e7a6d83e77959983a78e5d34c78e2edb578792b9b77e223327719abe2754b4e897239b36f71f6dcf0717cf8bd706a9f616e073f0d6cefaba06cb93ace6c9cdd4e694e0eda66fa809766a0ab30668ae6a36502293764e7d4c564e1c1c7641bf16463d279b56333ab2062e51e4a626187aa
  | 7, 4 => 0xee742e38eb3284c2e94d5485e7a070f5e6bf5b85e5fbdfe4e444dc05e1b0fcf5dfa445cadc7094a5db797324da2f1a9bd7cfae28d756537cd374dc6ad29d8d06d0122c51cf58fd8dcea4fd8dce773d7dcceb1c57cc969844c8c010d2c5e0a152c047c27ebdd40289bc2748e5b84d0524b7c2526eb79e3d22b55bb435b4fdac50b354a1c6b1e1068faf488e7eaec94ce9ae9ff5b2ae8b7b52adc0bf04ac9d4b7eaa03e0e7a7a9132fa6132cfea5b77e8ba506fc81a4389f64a2d4b0bba279a844a25ae027a14239e0a127f717a0ed9ed5a06a4b909d1992669d095fd79cbca1149c58ae029b8fdc839a2dee4c993a63059866b08697cbfc289769de3c967e4e5e
  | 7, 5 => 0xff6bc7c1fecc8879fe1e2f17f923a70bf076c6a7ef81028ceee3184e
  | 8, 0 => 0x3dd5b58d3dbba2f33d5f2e433c4fa66a3b76a8443ac24054381a973835fd80a335d682b23415ef4932a511943255c9aa321af59831a908833194b8c5316461b031604e142d85324f2c7a59722c07c3d52b76061527b71d742552014f2538866a24d9719d24bf5f0322a3ecd9214e365b20b2e496209f6777204ed0fe1f1e53481e9031351d29cf891b7a5e6c1afe2ed51a97e4a01a1f54ee1a05425418d249fc154a6e6c1464369913e77ce413172ba7128e6dbe12034bf411aa665d0fa7cdee0dcb36fc0c5d09e50bc89e8d0a7b81a90a39349c09961dd30833f08107b6a0a6074f616d072f7f9a065836a3050b2bb104d92638030b9f2e02c61e3b0247a098
  | 8, 1 => 0x7be06ce07a4a86af79eed83c78b37b6277a3a0f8769239d8757993917524f88671a9fb34716e180b709007b36c0355d96b70b38d6ab5a80f6a2305c369a020e967c38335676d939b66a00faf6684927765a3f96a6589e6d0650b7181646192be63f73fc662d21179623d59bb61aab76f60f9e009600607095fe8db155f4393855ee83ae75df314645c09abb45878928157071c385675fa12565b723355f54d605309255d5288adbf50b290c54fb656414f3dc68f4f23b3f54ea4dd984dfdabbe4d1a47664c197ce34b3b30b14982a83a48aef5bb488128734709c31946710d20462e36a1455463f444a1f9124185ac304127055140dc3e3f404bf1993e4e453f
  | 8, 2 => 0xff26a433fad91c3ef8d1239af3481209f0c94cbfe9dc2280e7d98a11e2699555df613bbdde19c3cdd5a17579d3d15a34d303e22accda3843c31a71ffbaf6b536b87c35b6b3bcc35db1b260fdafb0ccd5ae66744cac0707d9ab8dad2da6d4e6b7a4498602a390573ea2e19749a2dc573ea1227608a0cdf1f59d5b548d966ebbb0964425198eab66738bf9ac1f89cff6a7891d8b738817f35d878bfb77863e8dca83f51b8582c2d50380f867437ebf82b27e29b610
  | 9, 0 => 0xcd087d4bbe137c31bc10e3c2b398956ea11191f48fa980f285e9baae6bf320536aa615615c4f4d0e4328eb013d421e44343d60ba2a92cbe412859ef0120d0f3e11f2fca40f8bd8ba0c51f0e9
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00aa00aa00aa00aa00aa00aa00ff00ff00ff00ff00ff00ff00ff00ff00cccccccccccccccccccccccccccccccc0000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff0000ffff0000fafafafaeaeaeaeaeaeaeaeaeaeaeaea3333333333333333333333333333333300ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 1 => 0xffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc000005050505151515151515151515151515fffafffaffeaffeaffeaffeaffeaffeafa00fa00ea00ea00ea00ea00ea00ea00fffaff00ffeaff00ffeaff00ffeaff00ffff0000ffaa0000ffaa0000ffaa0000fafafafafafafafafafafafafafafafa
  | 0, 2 => 0xfe00fe00ee00ee00ee00ee00ee00ee00ccccc8c8ccccc8c8ccccc8c8ccccc8c8ffff0000eeee0000eeee0000eeee0000ff00ff00ee00ee00ee00ee00ee00ee00ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc8feccfecceecceecceecceecceecceecc
  | 0, 3 => 0xfffffafaffffeaeaffffeaeaffffeaeafafafafac8c8c8c8c8c8c8c8c8c8c8c8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaafefefefeeeeeeeeeeeeeeeeeeeeeeeeec8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffff00aaaaaa00aaaaaa00aaaaaa00ff00fa00ff00ea00ff00ea00ff00ea00
  | 0, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff000000000000000000000000fafafafaeaeaeaeafafafafaeaeaeaeaffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa00000000000055555555555555555555555505050505050505050505050505050505
  | 0, 5 => 0x33333333222222222222222222222222ffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffffaaaaaaaa05050505050505051515151515151515f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c055555555555555555555555555555555fffa0000fffa0000fffa0000fffa0000ff0000ffff0000ffff0000ffff0000ff
  | 0, 6 => 0xffffffffffccffccffccffccffccffcccc33cc33cc33cc33cc33cc33cc33cc33fffffa00fffffa00fffffa00fffffa00cc00cc00cc00cc00cc00cc00cc00cc00fcfcfcfca8a8a8a8a8a8a8a8a8a8a8a8fffafffafffafffafffafffafffafffafa00fa00fa00fa00fa00fa00fa00fa00ffff0000cccc0000cccc0000cccc0000
  | 0, 7 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffc8c8ffffc8c8ffffc8c8ffffc8c8ccccccccddddddddddddddddddddddddfefefefefefefefefefefefefefefefeffffffffeeeeaaaaeeeeaaaaeeeeaaaa05050505373737373737373737373737fefe0000fefe0000fefe0000fefe0000ffccffccffccffccffccffccffccffcc
  | 0, 8 => 0x5555555555555555eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaafafafafaeaeaeaeac8c8c8c8c8c8c8c800000000111111111111111111111111ffffffffccccccccccccccccccccccccffaaffaaffaaffaaffaaffaaffaaffaaf0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0fafafafafafafafaeaeaeaeaeaeaeaea
  | 0, 9 => 0xffffffffffffffff0000000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffff00000000ffffffff0000000000000000333333333333333333333333fffff0f0aaaaa0a0aaaaa0a0aaaaa0a0ffffffffccccccccaaaaaaaa88888888cccccccc888888888888888888888888ffffffffffffffffeeeeeeeeeeeeeeee
  | 0, 10 => 0xfffffafafffffafafffffafafffffafaffff00ccffff00ccffff00ccffff00ccffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffff0000ffaa0000ffff0000ffaa0000ff00ff00aa00aa00ff00ff00aa00aa00fafafafac8c8c8c8fafafafac8c8c8c8ffffffff050505050505050505050505
  | 0, 11 => 0xffffffffcccc8888cccc8888cccc8888ffffffffcccccc00cccccc00cccccc00f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffff00cc00cc00cc00cc00cc00cc05050505373737370505050537373737f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffffffffccccccccccccccccffffff00ffffff00aaaaaa00aaaaaa00
  | 0, 12 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffffcccc0000cccc0000cccc0000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ffffffffcc00cc00cc00cc00cc00cc00ff003300ff003300ff003300ff0033000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccc8888cccc8888cccc8888cccc8888ffffffffc8c8c8c8c8c8c8c8c8c8c8c8
  | 0, 13 => 0xffffffffccccccccffffffffccccccccffffffffaaaaaaaacccccccc8888888800000000555555553333333377777777ff00ff00cc00cc00cc00cc00cc00cc00aaaaaaaabbbbbbbbbbbbbbbbbbbbbbbbfffff0f0ccccc0c0ccccc0c0ccccc0c0ffffffff000f000f000f000f000f000fffffffffffffffffcc00cc00cc00cc00
  | 0, 14 => 0x1111111111111111111111111111111100003333000033330000333300003333aaaaaa88aaaaaa88aaaaaa88aaaaaa88ff33ff00ff33ff00ff33ff00ff33ff00ffffffff00000000ffffffff33333333ffffff00cccccc00cccccc00cccccc00eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafafafafafafafafac8c8c8c8c8c8c8c8
  | 0, 15 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fff0fff0fff0fff0fff0fff0fff0fff0ffaaaaaaffaaaaaaffaaaaaaffaaaaaaff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ffffffccffffffccffffffccffffffccffffffffccc0ccc0ccc0ccc0ccc0ccc0f0f0f0f0f3f3f3f3f3f3f3f3f3f3f3f3
  | 1, 0 => 0xffffffffeeeeeeeeffffffffeeeeeeee000000ff000000ff000000ff000000ff00000000333333330000000033333333fff0f0f0fff0f0f0fff0f0f0fff0f0f00f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0cffff0000eeee0000ffff0000eeee0000ff00ff00ee00ee00ff00ff00ee00ee00ff00ffccff00ffccff00ffccff00ffcc
  | 1, 1 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffffffffffffffcccc0000cccc0000ffffffffffffffffffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa00ffffff00cccccc00ffffff00cccccc0000000000555555550000000055555555ffffffff000000ff000000ff000000ffffffffff030303030303030303030303
  | 1, 2 => 0xffffffffffffffffffccffccffccffccffffffff0000ccccffffffff0000ccccccccccccccccccccddddddddddddddddff00ff00ff00ff00ee00ee00ee00ee00fff0fff0fff0fff0aaa0aaa0aaa0aaa0ffffffff00000000ffffffff5555555500cc00cc00cc00cc00cc00cc00cc00ccffffffff05050505ffffffff05050505
  | 1, 3 => 0xffffaaaaffffaaaaffffaaaaffffaaaaff00ff00ff00ff00ff00aa00ff00aa00fffffffffcfcfcfcfcfcfcfcfcfcfcfcffffffffeeaaeeaaffffffffeeaaeeaaffffffffcccc8888ffffffffcccc8888ffffffffcc00cc00ffffffffcc00cc00fffff0f0fffff0f0fffff0f0fffff0f0fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8
  | 1, 4 => 0xffffffffffccffccffffffffffccffccff00ff00cc00cc00ff00ff00cc00cc0033333333222222223333333322222222000000000000000033333333333333330f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fafa0000fafa0000fafa0000fafa0000ffffffffcccc0000ffffffffcccc0000
  | 1, 5 => 0x111111110000000011111111ffffffffffffffffc8c8c8c8c8c8c8c8fffcfffcfffcfffcfffcfffcfffcfffcffffffffffffffffccccc0c0ccccc0c0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffffffffccccccccffffffff88888888ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffffffffff0000000033333333
  | 1, 6 => 0xffffffffffffffffcccccc00cccccc00fffff0f0ccccc0c0fffff0f0ccccc0c0ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffff000f000f000f000f000f000f000f000f000f000f000f000faaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffffff00aaaaaa00ffffff00aaaaaa00
  | 1, 7 => 0x3030303030303030303030303030303ffffffff000000ffffffffff000000ffffff0000ffff0000cccc0000cccc0000ffffffffffffffff0505050505050505cc88cc88cc88cc88cc88cc88cc88cc88ffeeffeeffeeffeeffeeffeeffeeffeeffffffff03030303ffffffff03030303fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 1, 8 => 0xffccff00ffccff00ffccff00ffccff00cccccccc88888888cccccccc8888888800550055005500550055005500550055ff330000ff330000ff330000ff330000cccccc00cccccc00cccccc00cccccc00fffffffffafafafafafafafafafafafa0000ff000000ff000000ff000000ff00ff00fa00ff00fa00ff00fa00ff00fa00
  | 1, 9 => 0xffffffffffffffffffffccccffffccccfffffffffafafafafffffffffafafafa0000cccc0000cccc0000cccc0000cccccccccccccccccccc8888888888888888fffffffffcfcfcfcfffffffffcfcfcfcffff0000ffff0000aaaa0000aaaa000033330000333300003333000033330000fffffff0fffffff0fffffff0fffffff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3180205403170205403060216408151405413120205402050004403110205403061002403050d0040f06020e40306010d4030c0b054030a02054090805074060205044030201004
  | 4, 0, 1 => 0x3061b1a4120805194031402054030602014
  | 5, 0, 0 => 0x3060205305030608012f50306082e0152d0306052c506052b2a045290608051c52827051d2650625052404523060805225030605212050306120205503051e1d005000602050441f03060205503061e1d015030608161c5
  | 5, 0, 1 => 0x1312052b1d50306020b055030602050050337060205503082e140550327361d265350608051c503060205345052b1d0004503060805335062b1d0104503051c20005033231051c503061c012051303060205503082e05005
  | 5, 0, 2 => 0x34206020550306411d0152d03064001503061b0205503063f051e53e0608051c503062e051e50306083d05503063c1a1c50306083b055030814051c50306051d3a5063908051c51227051d195033806020550338342b1d5
  | 5, 0, 3 => 0x30643050d50306051d0d503081c010050f060846265031441051d50311083f265030605451d50927051d07503060805445030243050050308052100503060243015030608210150302051d0050306021d0150341051d005
  | 5, 0, 4 => 0x306050d4030608052f50306082e4950306020501503062e052050306254805503062b2a01503063f0205503062e0205500030602014030602050d5090608051c50f06080e1c503062505475030608051950314052b1d5
  | 5, 0, 5 => 0x30602054c5030602051a5131208051c508051c00045030608054b5030602051e5271514051d5030625054a5
  | 6, 0, 0 => 0x30608161d26657030608051c65627051d002664d065505541d6090627051c1d64d0340051d0060f06270e1c1d6535227051d4f63e0627051d2660306052b1d0060651051d044f60306051d502064d0327361d4f603064e08051c6033706052b1d64d0306401d016
  | 6, 0, 1 => 0x30627055e1d600030602051d5030608051d506065d051d044f60327051d005c60327051d4a0060306253f054f6035a59051d006065a05241d0460306051d5b4f6002d0306400550306271d4a01603065a591d016033806052b1d64d1227051d5860306083f1a266
  | 6, 0, 2 => 0x627051d210460306272e1d4960627051d4c0460363271d01266030643052b2a606052a6204266030627432a0160306051d216260306051d4c62603060831051c60f0627611d266290608051d26603062705601d6030627055f1d600030602430550003060805215
  | 6, 0, 3 => 0x3065a05681d6034206052b1d6030627671d266000306081c01506271543051d6060827051c046030605661d626030627051d2f603051d20002664d065565051d6033231051d26603061d01202660306082e3f056030608050e1c603062705642a6032743052a006
  | 6, 0, 4 => 0x3051c1d620060343052b1d006051d620004266030627641d0162d0306541d0160327431d0100603061c1d0162606083f0504266030608051c0760306432b1d0160306082e051c6030627056a1d6061d016204266000308051c005350608051d266030627051d696
  | 6, 0, 5 => 0x30627051d6d60338341d622664d0311083f4f61312051d62266035a052a004f6063908051d26627051c1d00046033727056c1d603060805641d6030843051d0060306056c2b1d6030627056b1d603065a2a014f606271c1d01046030627051d4b6030608431d016
  | 6, 0, 6 => 0x3e0608051d2660f030608051c60f0627430e1d60306087105266030627051e1d6035a1d01004f603063c1a1d266033806083f2664d0f0608464f63827341d042664d0306651d016131227051c1d64d0306701d0166f030640051d60306056e1d626030608051c016
  | 6, 0, 7 => 0x3060805601d6030608051c0460306050e2b1d6030627057526603272a0100266030608272e056230627051d22603063f41051d6000306052b2a503065d48051d603062e41051d60374271d0126673030605541d603065159051d603062705721d60000030602054
  | 6, 0, 8 => 0x3272e051d006030608051c21603062e052b1d60003052b1d0050306271d012f60306272e1d01603063f0520266030678051d4c60306080577266030643052a6260003062b1d015030608051a1c606270e1d762660f065a0e1d4f6030627051c206030643051e1d6
  | 6, 0, 9 => 0x343051d6200603272e14051d60306083f430560f06270e2a26603061208051c6037e0608051c603064e1a1d2660306431d01626137d27051d2660306082e4305603081d0100266030627051d336037c271d7b26603063f052b1d67a1227051d26603062705791d6
  | 6, 0, 10 => 0x30608051e1d60306273d051d66f030605542a6038027051d2660f06080e1d2660338277f1d2660306273b051d613030608051c6032714051c1d613122743051d603065a051d4764d03063f0570603067843051d6062705641d0462743051d000460306052b1d016
  | 6, 0, 11 => 0x306052b1d4c60306271d21016828127051d4f603062a01622666f030625052464d0306051d2c613125a051d4f6030627051d5c60306082705216030627051d506000306051e1d503065a48051d65a051d00044f623030608051c6030627052a4c60306273f1a266
  | 6, 0, 12 => 0x131227052a2661227051d86266030605541d85603062e051d626000306051c20503065a051d4a6030608271c01603060243051d6138427051d266030643051d836000306082e055030608051d4c627052a0004266030608051c206030627051d44603063c08051c6
  | 6, 0, 13 => 0x30627051d896030627051d886030627051d196131208051d266030608051c496130306052b1d687030608480561312271d0126608051d00042664d2827051d4f6271d010004266030643051d2060f0627461d2660306083f01266030612052b1d6
  | 7, 0, 0 => 0x4d030627671d4f7034e27051d002676f0608051d044f7130627051d04267900306051d204f76f03068f051d4f74d0327058e1d0070003065a1d014f66f820627051d4f74d038d27051d8c78b030627051d4f74d03051d20004f76f03062748051d703064e271d012670627051d048a4f76f27051d00044f7
  | 7, 0, 1 => 0x960627051d044f74d0305241d620076f131227051d4f74d061d0162044f703064e08051d2674d03062795051d7030605341d622674d03279405241d74d030608058e1d74d350608051d4f74d0306241d016274d030627051d93713030627051c1d700035a051d004f692030627051d4770327051d0091267
  | 7, 0, 2 => 0x990f0627051d2670f03062743051d74d030648051d62703062705241d8574d0327591d010076f033827341d4f78703065d051d4f7062705341d042674d051d6200044f703065a3f051d4f703069827051d4f74d0627241d010474d03970605541d757030608051d2674d06083f05044f70306051d62854f7
  | 7, 0, 3 => 0x3069d2743051d70627051d00042679c030627051d4f74d062748051d04703320627051d26723030627051c1d7004d030605542a64d030608591d0179b030627051d4f7030627050e2a2670627051d04854f790030608051d4f70306051d62002674d2705241d0004703062705341c1d79a0306271d014f7
  | 7, 0, 4 => 0x4d5706a1051d4f76f030627051d4a76f03065a59051d74d0306050e541d7380627051d0426703065a051d014f74d0338341d624f7000306272a012664d13122705241d7a003062759051d79f03065a051d4f7030627051c1d0074d1312051d624f74d039e2705241d7033806051d622674d063908051d4f7
  | 7, 0, 5 => 0x990627051d0426703062743051d0472d030659051d627030627051a1d2670306270e1d012674d033806083f4f703060831051d26773030627051da474d3827341d044f76f0306051da34f70306271d017b267000327052a0026603380627051c1d74d03382734241d74d03062705682a70306a2271d01267
  | 7, 0, 6 => 0x4d8027051d044f7037d0627051d267000306272e051d6030627051d76267030608050e1d2670f03065a051d4f72d062759051d0476f030627051da874d03060871054f7a703a627051d4f700000306052b1d5030608273f0526703062705241d4a799030627051c1d74d03063c1a1d4f7030627051da54f7
  | 7, 0, 7 => 0x308051d002660306273f1d0126703ad0627051d267000306081d012664d03062705ac1d7060827051d04267030627052a012674d0374271d014f76f030627051da47037c06271d0126703062743051d4c703062705ab1d2670003271d0100266aa03062705241d74d3e0608051d4f703062705a91d267
  | 7, 0, 8 => 0xf030627052a2670306122743051d703065a051d044f7420627051d0426700062743051d0464d03272a01004f7037e062743051d7b0030627051d4f7870306083f054f76f03062759052a7030627051daf4f74d03062705ae1d7034206051d6226700030643051d6267a030627051d26703273f051d00267
  | 7, 0, 9 => 0x30627051c1d4974d03063f05204f7030608051d012674d03060805774f74d065905541d04703060851051d4f787820627051d4f74d030627051db374d06270e1d764f70327051d01002678703062748051d70f0306273f1d267030627051db22676f0306051d204f79f0306271d0126703062705b11d4f7
  | 7, 0, 10 => 0x3062759051d8a76f032759051d0070f0306271d012674d03063f65051d74d0306058e1d627b6030627051d4f74d7a1227051d4f703b50627051d2674d062759052a047b4030627051d26700030651051d4f66f030627591d0176f06051d62044f7000f06270e1d2666f03065a052a4f74d030659052a627
  | 7, 0, 11 => 0xf030608051d2670306b827051d2674d137d27051d4f78703065a051d4f70003065a05241d64d03081d01004f76f03060859051d74d03062705b71d796030627051d4f7030627052a042674d030608671d4f703062746051d26713990627051d2671303062743051d70306274305301d74d037c271d7b4f7
  | 7, 0, 12 => 0x337062743051d70f0627050e1d2679a03062705241d700030625051d4f603068f051d854f74d0306083f590570306274305341d703ba0627051d2676f03065a1d014f74d0f06270e2a4f74d031127051d4f74d0306591d01627b9030627051d4f74d03064e1a1d4f703064e27051c1d70306125a051d4f7
  | 7, 0, 13 => 0x3061227052a26703065a051d854f7037e0627052a2671303065a051d4f7030627051d202674d030627051dbc70306271d01a54f7030608051d0426700030627051d21603063c27051d26700030627051d4c6000306052a6226603062705bb1d26703840627051d267006f030605541d60306271d0104267
  | 7, 0, 14 => 0x306083f05266030627051dbf2670306272e3f051d70003061d01622660003062705661d64d033827bb1d4f74d0306273f1a4f7030627ab1d012670003060827051c64d038027051d4f74d0f06080e1d4f7030608051a1d267be030627051d4f74d030605bd541d74d0338277f1d4f74d03064059051d7
  | 7, 0, 15 => 0x37e0608051d2670306272e051c1d70627051d04c1267000327051c1d0064d03c008051d4f713030627052a267030627051d8626703063f051d622670027051d0004266000306271c1d0160306082743051d70f9f0627051d267030612271d01267037e06271d012670003051d62002666f0306272a014f7
  | 7, 1, 0 => 0x3062705c31d2670306051d0162267030627052a854f713032705341d2674d0306271d470174d03052a62004f70342062743051d74d03062705701d700131227051d2660306c227051c1d74d03060805ae1d74d03062a01624f7870306271d014f703381227051d267030627051c1d07703061208051d267
  | 7, 1, 1 => 0x30627051d9126787030627c61d4f74d0f0627461d4f76f030659051d6274d0306083f014f713030608051d2674d131227052a4f74d1227051d864f7030627051c1d017030627051dc5267130306271d012679f0627051d042674dc406271d014f74d138427051d4f74d27052a00044f700030627056e1d6
  | 7, 1, 2 => 0x3063c08051d2670306a227051d267c8030627051d2672d030627591d017990327051d0026703c70627051d2674d131208051d4f79203062705241d74d1312271d014f74d08051d00044f7030608051d854f703064e2743051d70f0627051d042676f030651051d4f74d271d0100044f72d03065905541d7
  | 7, 1, 3 => 0x3060843051d60306272e43051d7000306051c1d62600030643052b1d6030612051d6226700030627431d016037c0627051d2670000030608051c5030627051c1d2174d0306083f1a4f7030627051d77267000306051d20266030608271d0126713034227051d2670003062743052a6030608051d20267
  | 7, 1, 4 => 0x3062743051d017130306051d622674d03061d01204f74d0306051d476270306273f43051d703061227051c1d703064e27052a267
  | 8, 0, 0 => 0x4d0306273f1d014f84d03ad0627051d4f8004d0306081d014f74d060827051d044f84d030627052a014f8000f030627051d2674d037c06271d014f82d030627051d044f84d03062705ab1d4f8004d03271d01004f7006f03062759051d76f03420627051d4f84d03062705a91d4f84d037d0627051d4f84d030627051d764f84d030608050e1d4f8
  | 8, 0, 1 => 0x4d0f0306273f1d4f84d030627051db24f84d9f0306271d014f84d0f030627052a4f84d0306122759051d8004d062759051d0474d037e062759051d84d420627051d044f8006f03065a051d4f7004d030659051d62700a0030627051d4f74d034206051d624f84d0306275905bd1d84d7a030627051d4f84d03273f051d004f8004d0308051d004f7
  | 8, 0, 2 => 0x4d13990627051d4f84d0f0306271d014f82d030627051d8a4f84d03b50627051d4f84db4030627051d4f8004d0f06270e1d4f72d03061227051d4f84d030608051d014f8002d0627051d044f72d037e0627051d4f8872d030627051d4f84d038d062705241d800030627051d042674d0327051d01004f86f03064e27051d4f8002d0306051d624f7
  | 8, 0, 3 => 0x627051d0426600037e0627051d2672d13030627051d4f84d0306275905341d8006f030627052a4f74d03ba0627051d4f800000306051d622664d0f030608051d4f84d0306b827051d4f84d064e27051d044f84d1303062759051d84d0306274859051d84d030627052a044f84d03062746051d4f84d03064e2705241d84d0f0327051d004f8
  | 8, 0, 4 => 0x4d030608051d044f84d03063c27051d4f84d0338062759051d8004d0306052a624f70087030627051d4f74d0327051d00044f82d03062705341d4f84d03062705bb1d4f84d03840627051d4f84d03062759051d0084d0306271d01044f84d03320608051d4f84d0f0627050e1d4f80000030627051c1d64d0306271d01c94f80003061227051d267
  | 8, 0, 5 => 0x4d0306083f054f74d030627051dbf4f8004d03061d01624f76f0306273f051d4f84d030627ab1d014f8006f030608051d4f70013030627051d2672d03380627051d4f84d030608051a1d4f84d0306050e1d624f8004d030627051d4774d03061227052a4f8004d0627052a044f74d037e0627052a4f84d030627051d204f8006f0306271d014f7
  | 8, 0, 6 => 0x4d13030627052a4f86f030627051d014f84d030627051d864f84d03063f051d624f8004d27051d00044f74d037e27051d004f84d03062759051da484d0306082759051d800030627051d854f74d0f9f0627051d4f84d030612271d014f84d037e06271d014f84d03062705241dca80003062705341d267004d03051d62004f7004d030627241d017
  | 8, 0, 7 => 0x4d030627051dc54f84d130306271d014f84d9f0627051d044f84d03062705241d0184d03062705241dcc84d03062705c31d4f84d0306051d01624f84d13032705341d4f8cb6f030627051d4f84d03062705342a4f8004d131227051d4f74d03381227051d4f84d037e3827051d4f84d03061208051d4f84d037e0608051d4f84d0627051d04c14f8
  | 8, 0, 8 => 0x4d03c70627051d4f84d0306051d62044f80003420627051d267000003062743051d64dcf03062759051d84d0f0627051d044f8ce2d030627051d4f84d57030627051d4f80003060827051d2674d030627051d914f84d0f0306051d624f84d030627341d014f84d13030608051d4f84d0627051d04cd4f8002d03062759051d74d130327051d004f8
  | 8, 0, 9 => 0x30627052a2664d03064e27052a4f84d030612051d624f84d037c0627051d4f8000003065a051d4f60003064e27051d2674d030627051d774f8004d0306051d204f74d030608271d014f84d13034227051d4f84d030608051d204f84d03063c08051d4f84d0306a227051d4f8870306273f051d4f84dc8030627051d4f84d990327051d004f8
  | 8, 0, 10 => 0x4d030608273f054f84d030627051a1d4f800030627051d012674d0306a2271d014f8004d0306272a014f7000306273f051d2670000030608051d2664d062705341d044f800000306271d012664d03064e08051d4f84d03064e271d014f84d030608a1051d4f84d130306051d624f8
  | 9, 0, 0 => 0x4d0306271d014f7004d030627052a4f70000030627051d2664d03064e27051d4f8004d03062759051d74d03420627051d4f84d03060827051d4f84d03380627051d4f84d030627051d004f84d03062705341d4f84d13030627051d4f84d03061227051d4f8004d0627051d044f74d037e0627051d4f8004d03062705241d7004d0306051d624f7
  | 9, 0, 1 => 0x4d030627051d014f84d0306273f051d4f8004d030608051d4f7
  | 10, 0, 0 => 0x4d030627051d4f7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0fa42a80a682a80a682501341787d217c47f417c47f41791fa097384e54b971e54b971e6aeb8f200f6f6001ddf6001ddf6006efbff8484fff1104fff1104ffc88257bffff7bf7fff7bf7ffeefbffe8c7b1ab468e1ab468e1951470c1e0b7a0ee02fa0ee02fa1b817d
  | 0, 1 => 0xffe5bdfff5d7dfff5d7dffeebeae40002970800297080055c400142000042040004204000882001ffffffffffffffffffffffffffa07a42e80ee82e80ee82d037417fff637ffffc37ffffc37fffe1bfe1213f6c4413f6c4413db22095effffdefdfffdefdfffbbefff
  | 0, 2 => 0xf0fa42f88fe82f88fe82f23f412e709ca972e3ca972e3cd5d71e7fe1213ffc4413ffc4413ff2209e1f485f11fd05f11fd05e47e82fffec6fffff86fffff86ffffc37840007c408007c408007904003f3edefebbfbefebbfbefeefdf7f9f6f7f5dfdf7f5dfdf7f77efb
  | 0, 3 => 0xffffffffffffffffffffffffffd7bfffe33663ce33663cc4d31e494bc3ca4c9f3ca4c9f3d534f9fffffff5a74f9f5a74f9ea9a7cfffffffffffffffffffffffffff86309ca13263ca13263cc4d31e7fffb1ab4e9e1ab4e9e19534f0de1f485f11fd05f11fd05e47e82
  | 0, 4 => 0x8a57f0e74e9f0e74e9f0cd34f87fffffc20400042040000000002bdffffbdfbfffbdfbfff77dffffffffffffffff5a74f9ea9a7cffffffffffb7cffffb7cfffdbe7ffc242569808256980822a604100000014b160c14b160c2acb060a1000021020002102000441000
  | 0, 5 => 0xa31ec6ad1a386ad1a3865451c37fffffffffffffffffffffffffffffffeb4e9f3fffffffd534f9ea10000210200021020004410008a57f0c64c870c64c8708924386d68786b66c186b66c1855960c3fe1213ffc4413ffc4413ff2209e10273f1020f3f1020f3e41079
  | 0, 6 => 0xfffffffeefefbfeefefbfbbf7da9f2422acae822acae825337413fffb1bffffe1bffffe1bffff0ca1c000a10b800a10b801445c00def7f9a52a5c9a52a5c94492e4ffffffffffffffffffffffffffe81e90ba03ba0ba03ba0b40dd05ff0909adc2001adc2001571000
  | 0, 7 => 0x7def3f7bf7fff7bf7ffffffffffff2defffaebefffaebefff75f57384e54b971e54b971e6aeb8f3fffffffffffffffffffffffffffffffffffb7cffffb7cfffdbe7a840001cc99c31cc99c33b2ce1bfe1213ffc4413ffc4413ff2209f9f6f7f5dfdf7f5dfdf7f77efb
  | 0, 8 => 0x52c5830ab2c183ed787bdf9be7bdf9be7ffedf3ebdffffbdfbfff19b31e62698f200000000000000000000000000ffffffd6edc79d6edc79abae3cfaffa7fcdffe7fcdffe7fb7ff3e295fc39d3a7c39d3a7c334d3e15effffdefdfffdefdfffbbefff
  | 0, 9 => 0xfffffffffffff84080000000006f7bfcfbf7efcfbf7efcf7df7e7fffffe1020003ffffffc000000000000522470c522470ca8a386ffd7f4ad3a1c4ad3a1c454d0e27fffffeb76e3cd69d3e780411257384e400811240081124020893ffffffffffffffffffffffffff
  | 0, 10 => 0xffffffffffffffffffffffffffffc2defff88befff88beffe45f7fe1213ffc4413ffc4413ff220914afe1ce9d3e18c990e1124870ff8484fdb1104fff1104f6c882787d2154053417c47f412809a0abdffff19b31e7bdfbffe2698f3ffffff29120012912000441000
  | 0, 11 => 0xffffffd6e9449d6e9449ab8a24ffffffeb76e006b76e0055d7002295fc39d3a7c39d3a7c334d3e1ffffff0cd00f30cd00f2130079508000399338610810007659c3452bf8632643873a74f844921c3fffffffffffff5bb71e6aeb8f3fffd8dfffff0d5a74f0ca9a786
  | 0, 12 => 0x5ce13952e5c7952e5c79abae3cffffffeb748006b7480055c4002295fc39d3a7c39d3a7c334d3e1ffffffa91b801a91b801445c00f09a42f88b282f88b282f219413ad4078c58b078c58b07996583d7284254b851254b85126ae2893ffffff8cd98f38cd98f3134c79
  | 0, 13 => 0xffffffd6edc79fffffffabae3cffffffd69d3e7eb76e3c80411240000014b160c0a448e1bfdf76de1f485a11b801a11b801445c00252f0f29327cf29327cf54d3e7ffebfa6b76c386b76c3855d61c3fffffe10e003610e003403001bfffffffffffffa91b801445c00
  | 0, 14 => 0x8210c084080008408000000000000d21000514100051410008a0894bc3ca4c9f3ca4c9f3d534f9fe7fd8dfb3ff0dfb3ff0decff86ffffff8408000fffffff5451c37fff636b76e006b76e0055d7001d7bc3de6dff3de6dff3fdbff9f5effffdefdfff8cd98f3134c79
  | 0, 15 => 0x58e13052c5c7052c5c70ab2e387d7ff97fe7ff97fe7ff97f9ffcbd6bc3fe6cdf3fe6cdf3fdb6f9fe7fd8dfb3ff0dfb3ff0decff86a01a42a80a282a80a2825011417ffffffffffffffffffffffffffffffff5b371c35b371c2acb8e114afe1debd7eddebd7edbaebf6
  | 1, 0 => 0xffffffffffffffffffffffffff80009c800003c800003c80001e4000000a448e18000000151470df5afe1ff9f3e1ff9f3e1fe79f075a80f10a140910a1409228a04ffc2427ff88827ff88827fe4413c3e90be23fa0be23fa0bc8fd05e1f6f7f11fdf7f11fdf7e47efb
  | 1, 1 => 0x8a57f0ef5ebf6e74e9f0dd75fb7ffffffffffffeb7480055c4003ffffffffffffff6fff3fdbff9fe1f485f11fd055014d04a02682fffec6d6edc00fffff86abae000000002962c18000000055960c3fffffe10201e610201e40000f3ffffff183040d183040c208206
  | 1, 2 => 0xffffffffffffffeefefbfbbf7dffffffc20663cfffffff80131e57384e54b971e54b971e6aeb8f3e1f485f11fd05f11fd05e47e82fafff2ffcfff2ad0a7c25413e17fffffc2040007ffffffd5960c03004e409801e409801e42600f3ffffff2912001ffffffe441000
  | 1, 3 => 0xffaf8ffff37cffff37cfffdbe7f87d217c47f417c45b41790da0bffffffdfbf7e7dfbf7e7befbf3fffffffb7ff9ffffffffedffcfffffffd6e9449fffffffab8a24ffffffea46e007ffffffd117003ff5fd3fffe7d3fffe7d3fff3e9bdeff34a54b93efdfbf28925c9
  | 1, 4 => 0xfffffffeefefbffffffffbbf7df87d216846e007c47f4151170028c7b1ab468e1ab468e1951470c0000000000000522470ca8a38675a80f10a140918b160f228a04d5affb77af5fb77af5fb6ebafdabc1213bdc0413bdc0413770209ffffffadd2001fffffff571000
  | 1, 5 => 0x7ffffffffffffe33663cc4d31e7fbffefffbffefffbffeffefff7fffffffffffffaddb0e1575870a73fcfad3a7cfad3a7cf54d3e7ffffffeb76e3cfffffff80411257304c14b961c14b961c2aeb0e1fffffffffffff0810000a8a386
  | 1, 6 => 0xfffffffffffffd6edc00abae007febfa6b76c387fffcfa55d61c3f384e7eb971e7eb971e7eeb8f3ffff9ffffff9ffffff9fffffcffffffffffffff843800d00c00682800680180068018006806003494bc3ca4c9f3ca4c9f3d534f9ffffd8d5a74f0dfffff0ca9a786
  | 1, 7 => 0x210806081020608102061041037fffffc20403cfffffff80001e7fe1213ffc44135b84002ae2001fffffffffffff291200044100054e10950a5c4950a5c49a2ae24feffbffdffffffdfffffffffffffffffe306081bffffffc41040dbdafe1efdf3e1efdf3e1df79f0
  | 1, 8 => 0xfcfa42faefe82faefe82fbbf412e709c8010224a972e3c80411242802c019000c019000c0240061e70909fb22209fb22209ec91045ce00052e5c0052e5c00abae007ffffff7bf7fff7bf7ffeefbffc01e908003ba08003ba0800dd05e1f485f11fd05f11fd05e47e82
  | 1, 9 => 0xffffffffffffffffdd7dffeebefffffff7bf7fffffffffeefbffc0184e400131e400131e40098f2b9c272a5cb8f20040892010449fffffff7efdf9fffffffefbefcffc2427ff888256980822a604128c1212b440412b440411510209ffffedfffffedfffffedfffff6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0f80000000000000000000000707c007c07f007c07f00781f800738060038706003870600e383001fffe001fffe001fffe007fffff0000fff0000fff0000ffc0000003f380000e380000e3800071f8c7f9ffc78f9ffc78f9ff1c7ce3e0ffe0fe03fe0fe03fe1f81ff
  | 0, 1 => 0xffe018fff1c18fff1c18ffce0c0e00000070000007000001c0003ffe063ffff8e3ffff8e3fffc71c1ffcff01ff8ff01ff8fe07fc700000000000000000000000000707c007c07f007c07f00781f803fc0003e000003e000003c00000000fcfce1c3cfce1c3cf9861e7
  | 0, 2 => 0xe0000001c000001c00000e000e00000070000007000001c0003fc0000038000003800000e0001c1f00000038000003800001c00fff800ffffe00ffffe00ffff007000007c000007c00000780000383e003e03f803e03f803c0fc0039c03001c383001c3830071c18
  | 0, 3 => 0xff07e7fff01c7fff01c7ffc0e38003f3800000000000000000000001c1c000071c000071c00038ffffffe000038e000038e0001c71ce7ff00e1ddf00e1ddf038eef800000000000000000000000003ffe00000000000000000000001c00001f000001f000001e00000
  | 0, 4 => 0x7e0e70e1e0e70e1e0cc30f07fffff800000000000000000000001f9c000071f9c3879c00038fffffffffffffe000038e0001c7fffffffff01c7fff01c7ffc0e3ff8000000000000000000000000000003ffff8e3ffff8e3fffc71fff03031e3c3031e3c30679e18
  | 0, 5 => 0xe31fe700001c700001c70000e3ffffff8070eef8070eef81c777ffffffc000071fffffffc00038ffff03031e3c31ffffc71fffe380007e0000000000000000000007ffc7c7ffff1c7ffff1c7fff8e3800003fc00003fc00003f00001c00ffff0003fff0003ffe001ff
  | 0, 6 => 0xfffffff8efe18f8efe18f3bf0c01f3f38388ef38388ef3862779ffc0003fff8003fff8003ffc00001c00000038000003800001c001ce7f800001c000001c00000e0707ff3ff87ff3ff87ff3fe1ff9c0000038038003803800300c001fe000001c000001c0000070000
  | 0, 7 => 0x1ce71f00e1ddf00e1ddf038eefff80007ff80007ff80007fe0000738063ffff8e3ffff8e3fffc7039cfffcfdfbffcfdfbff9f7dffffffff00e01c700e01c70380e3fffc0c7fffffffffffffffffffc7000039f800039f800033e0001f9f031f1dfc31f1dfc31e77e18
  | 0, 8 => 0xffffe38ffff1c0e038380700e380700e381c071c001f9c000071c0000000000000000001fe3c441fe3c441f8e220ffffff00e1c1800e1c18038e0c707f83fc07fe3fc07fe3f81ff1c001f8000007000000700000380000fcfce1c3ce000038e0001c7
  | 0, 9 => 0xfffffffffffff00000000000000e73fc73f7efc73f7efc67df7e3fffffc0000003ffffffc000000000001fe3c7cffe3c7cff8e3e7ff07e000001c000001c00000e07fffff8070e0c00000e3800000073806000000000000000000001ffffffffffffe01c3bbe071ddf
  | 0, 10 => 0xff07e7fffe1e7fffe1e7fff0f3ff800c7ff800c7ff800c7fe0063fc0003ffc000003800000e0000000fc1ce1c3c00000000000000ff0000f800000fff0000f00000707c0000000007c07f000000000001f9c00000039c3879c000001fffffe31e3c3031e3c30679e18
  | 0, 11 => 0xffffff00e000000e00000380007fffff8070e000070e0001c7000001f8000007039c38780000381fffffe01c003001c0030070018fff818fffffff18f1e18ffffff8003f0000000073870f00000003ffffffffffffc03870600e3831fff001ffffc000000000000000
  | 0, 12 => 0xe0000001c000001c00000e007fffff8070000007000001c0000001f839c387800000700000381fffffe00038000003800001c00e01800f80e200f80e200f031007ffc0f8c78f0f8c78f0f99e787c700000038000003800000e0001fffffe00000000000000000000
  | 0, 13 => 0xffffff00e1c18fffffff038e0c7fffff80000e38070e0c0000000000003ffff8e3fc78f9fffffffc1f00000038000003800001c00000707ff1e3e7ff1e3e7fc71f3ff83f00070000007000001c0003fffffc03c007c03c007c0f003fffffffffffffe0003800001c00
  | 0, 14 => 0xe318e0ff1e220ff1e220fc7110000ff380071f380071f38018f9c00000000000000000000000001c7f001fe3fc01fe3fc01f8fe00ffffff0000000ffffffffc71f3fffc000070e000070e0001c7000039c1c000771c000771c003b8e000fcfce1c3ce0000000000000
  | 0, 15 => 0xe0000001c000001c00000e00707ff07f87ff07f87ff07e1ff83801c1fe00071fe00071fc0038fc7ffcffe3ffcffe3ffcff8ffe7e01800f80e200f80e200f031007ffc0c7ffff0c7ffff0c7fff863fffffc00070000007000003800000fc1fe3c7cffe3c7cff8e3e7
  | 1, 0 => 0xffffff00e1ddffffffff038eef8003ff80000ff80000ff80007fc000003fc78f9c0000003f1c7cfc00fc1fe1c3c1fe1c3c1f861e0fff81f00e1c1800e1c18038e0c7f800000700007ff800001c000383e0000007003e03f800003801c1f031f01fc31f01fc31e07e18
  | 1, 1 => 0x7e0ff1e3e7e70e1e0fc71f3fffffffffffff807000001c0003fffffffffffffe03ff1fc0ff8fc1f001f01fc000000000000000fff80000e1c00ffffe00038e000000007ffff1c00000007fff8e3fffffc00007fc00007fc0003fffffffe302040e302040e608207
  | 1, 2 => 0xffffffffffffff8efe18f3bf0c7fffff8000e0c7ffffff80070607380600387063ffff8e3fffc71c1f001f01fc000003800001c00e0ffe0ff0ffe000001c00000e07fffff80000007ffffffffff8e0700060038006003800600e0031fffffe31e3c31ffffffe679e18
  | 1, 3 => 0xff0707fff01c7fff01c7ffc0e3f07c007c07f007c000007800003ffffff9fbf7e39fbf7e33efbf1fffffe0003b8fffffffe001dc7ffffff00e0000fffffff0380007fffff8000e007ffffff8007003fc1f83fff8783fff8783ffc3c039cff00000381cfdfbf00001c0
  | 1, 4 => 0xfffffff8efe18ffffffff3bf0c707c000000e007c07f0000070038c7f9c000071ffc78f9c00038e0000000000001fe3c7cff8e3e7fff81f00e1c1818f1e1f038e0c718ff3ff8f1f3ff8f1f3fe38f9c0000039c000039c00003300001fffffe01c0001ffffffe070000
  | 1, 5 => 0xff1e2200000000fc71107ffffffffffff80000000000003f3ffe3ffbffe3ffbffe3fefff1ffffffffffffe01c0000070000e31fe7ff1e3e7ff1e3e7fc71f3ffffff8070e0c7ffffff8000000700000038000003800000e0001ffffffffffffe0000001f8e3e7
  | 1, 6 => 0xfffffffffffff00e1c00038e007f83f000700007fff0f001c0003f38063e387063e387063ce3831fffe0ffffff8ffffff8fffffc7fffffffffffff00f001f03c00f8f800f807800f807800f81e007c001c1ffc78f9c000071ff1c7cffff0000000001ffffc00000000
  | 1, 7 => 0xe3180718102071810207304103ffffff80000fffffffff80007fffc0003ffc000003800000e0001ffffffffffffe31e3c30679e1800e0000001c000001c00000e007e7f8ffc77feffc77feff9dff7ffffffc604081fffffffcc1040e380fc1cfdc3c1cfdc3c19f61e0
  | 1, 8 => 0xfcf800f8efe00f8efe00f3bf000e700c00000000070e0c00000007c03e01fc00e01fc00e03f0071c60001fe20001fe20001f880001ce00000e1c0000e1c00038e007ffffff3870f3f3870f3e61879c03e000003f800003f80000fc01c00001f01c001f01c001e06000
  | 1, 9 => 0xffffffffffffffff1c18ffce0c7ffffff3870f3fffffffe61879c0380600007060000706000383039c03001c38300000000000000ffffffe7efdf8fffffffcfbefc7f80007ff8000000000000000038c0003fc40003fc40003f10001ffffc1fffffc1fffffc1ffffe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 208 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 208 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 208 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 208 then wireAt i else 0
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
  | 4 => 1
  | 5 => 51
  | 6 => 366
  | 7 => 631
  | 8 => 335
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5cd07c14
  | 5, 0 => 0xfd0ee560f4b76eb6edcabdb8e89a29f4e1b0fcf5d75ae998d232db33cf74426fc3fb9643bf9d82e4ba6b61c2b786b765b51a3e13b23ac755abe2b96ba76fce9da5a0bf63a2021b689e22ec0793323ba79163bafe8f530c46881877cb8439486a7ea45a187b6f13997ac52ab771b244f070d42908683e273d669fa06862722a875cd07c14553eee7f515c7dce5133a5574bc69d3b37f09f1534818d9f31f0e2052b0d6fec1e11fcb41c8ebd191bacbb641b67d00c19637d1d17cd8c03142bc67d10207d550ec5349203871c8b
  | 6, 0 => 0x1c7827cf1c54d0811c39501b1baa7ee41b03940319e4e17418d2844e1847db65182f77c117c98e0b175fd1ec165222ac164f622c163b688714b8212514ab13b914538571142131c713fcd81b137a723a131080c511d87477109443d7108fb2da10207d55100d7b310fb450a70f58fb9e0f30e7fd0e3a47ae0df910480dbc56ac0da3a18c0cec81100b8bb5a30b854a770b7c7a5c0afe324509ec174509643a9b0936e13108a200d3087c908908680156083e7af40719305805c67ba5057f27e1054892a10488d1f5048323e203c1f8970360a11a032b812102a0c4f0025e0af2021bb0600212f13f01d83df001bb902a019ff880018a02d60169634000566ec0
  | 6, 1 => 0x36a3605435cf995e35cf974e355585b234818d9f33dc9e85325b23842ffd6f242faaf9202f5112bb2f40eb672ef81d002e9f83b92d8949362d20e0022cc90cf62c7ff4fb2c6c52122c392a2b2bdbb5862ba4e5892b1146942b0d6fec2addc9692a607c872a4787b02a3039cb299ccc0029426e6f28d3580d2842c61b27c499e3273217332714fc1d270deea126849c45267e0bd6261c42c725ac566125971ad8240419bb23f3b2d0237be25721eb7d5221bff18721b7eb7721424dd82086d8102054a0da204e829e204255881fb1cf201f9971a61ee8e6aa1ee2c3641ec228c11e0081cd1de0374a1dd257e91d8e77671d766baa1d6453871d23f5a61cad9ceb
  | 6, 2 => 0x55b66a015595499d54bf94da53f34b3a5390d15452219f9a51e105a75115dcff50d205214ffb4bac4f9e194f4e9eec3b4e6b313c4d164ff74cfa33164cf2c7604cbf15d34cba863f4c1c1c4b4b79a5844a3fb73449bb2aa1481df65c478bd39f47392e8247387bf9460f745645d58e7245bf3ed74529862d4515208244fdc66144d621074478714c447059b4430516ef4283d4e142237d1b417e2bcc415eaa4b41066ebd40dc3e3f4040af713fe5c7823f9b517b3f72375a3f5a022d3f57b8f83f25e78e3ec8acce3eb53b5f3dffe60b3dd5b58d3c649b393afd8e763ab9b2e739aeef1939ad7a8c398d502f3911d4f53875bd7838234774381a973836f75e0b
  | 6, 3 => 0x7bb9fe637b74ad687a7146f27a1fad4379e5a22479809e91791dac28791661f878a12b8e774b978476d3090f76c5a96c764c7444754b73ea7537329774c1fc2d74821fb574287270721620ed70ed509170542faa700511756fe5c8196f27913a6ebdd1b86df03c036cd1036e6c9cdd4e6bf3b4876bd03b0a6a524bf86a474f896a1bd8e9692351a668fe226668543a8467dd0b2667a5e6f56696a8ae666761a6660a7c5b6603d477655af09c6352322062b7794d61fb1c3b60a2784a5fddc8275ed8e6ce5e77d5795d5b5c575d351a295b7b535d5af58b1b5a49fff45a22bebb59c07e3559b83496593bc7bd582783c1579c23fc5769f4ae56e49ed756109213
  | 6, 4 => 0xc24be208c1615541c00bea75bf6d1759bf01f1dabcb695a3bc07b190bbcd8facbb70d4c8bb6bbb51b9b3c0fab96a04ebb95cd022b5a9e2ecb4fffa01b4a17292b3bcc35db21b390ab0e481ceb05ee6a1ae780740ad48a292ac1e6137abd4a9b5ab91ef78a9cd949fa7ccd73ea6c66baaa279a844a0497a49a00620a89feb02a09fa79e0e9ee1599f9e5d7e549e2a93c89d062a269b51e3ad99a54a02990cf9e79772b44c97438e6a966e55979644251993f4f4498c9b1afb8c366ffc8b61d7e88b4800f28b1e2dbe89feea618864549b86cf8cd886b9d243856c9f5184ebb0d284bc8af08374540b8195fa7c8117e8057e9cd85b7e6c2b537db6cb1b7c9f1967
  | 6, 5 => 0xffde5c3bfd42a05ff65a9ce7f1148ea8ef9ffe2dee7e4d90ee742e38ec7c5ef2e8c4b4b2e8c40229e7fb1492e7d98a11e76114a2e5fbdfe4e27e3441dfd9bac7dfaa5f95df613bbddec754ecdeaf5dbcdd442646dce83e46db4abf10da2021e9da0143a8d7a945eed79225f8d710e248d6cce17ad673f1d4d374dc6ad18a930dd0d66775d0a934bace549326cdf7d842cdc4b05bcd673bb6cd3640cccd0468c1ccda3843ccb37e5ecc75b273c815d138c6d166adc2dd1188
  | 7, 0 => 0xb29201c0a6fd0c50a0f8f2e095d5d9b094bba37090fb24d08eefd8908a3ed2a085cf8e308397a7d07ef270a07e5a11b07e4693107ca569707a969e807a686a90774de7f0754c31706e68293069a088d06702c4b0606e95705f1acf405d6b1d205aee46d0587632c056c8ad60569d86d056760f304f14f0b046a1f110468fef00449352803cc233003b8f7370395af1e037872b2031edbc60307533202cf00b402bad92c02a8b17402a1e78b029908fc02980f87027e6f94027605d502701887023408b5022ff09c02294adc022761440220f829021f7fd502056d3b01fd467d01f7827101c0a2e701a69e400153e0c3012757430102bc36002984f200241436
  | 7, 1 => 0x19f6988819dea58d19a5939819352012190ee44f18ef51af17e67a6017d3959d17c2f992175c25a2172523e51720c0661686e597166030cc165ad6cc1651c20a161b96de15ff901315ff762c15e8167415ceaad41589b7d515798c01152fb4ee14d507d914c3e4d014a526e313a9910b1388bc5a12ffbe8212e518e1125d25f012373fbc120d0f3e11d5abef11bb6209118277eb1161901c1144816c111347f110fcc8a610ba723d109785d310951b571053cb4610138c7f0fb609380f8bd8ba0f64ec490f3ee9040de4d92a0de4d43d0da3488a0d4d1a9e0d3c8cfc0d1d99450ceee1ae0cd661dd0c51f0e90baa75dc0b7fa1860b7ac35f0b3dd0500b332780
  | 7, 2 => 0x296b118a2965f15d28e73446283886fe281ceb132810bb4f273e66bd2720cd9e271369ae270cd9d126f25c77260fbfd425de2f8a2586c1fc257f77cc254d36b0254293f1252939ac250a416224ca64ea245a4ce7244fd15123dfc41323daaaca2383cc20236d872b22b6e41b227a4abb226ee3482223077721c5487121b0ac88217741d0217056cb21615dea2128a25a20f72e7820b2e4962093dea7206a25d71fadc5b81fa63a781f7e77fa1f470b361f1124051ed7b4ba1e9b1b5a1e9500ec1e77c4801e3ac1071df284521dedea371d9019571d1948a31c5cdd1d1c58bbe01c1b4f211c05c4071bc430f71b7088331b2430691aed73a61aa53c7b1a55f491
  | 7, 3 => 0x371aa0ef36ebc7683673a1743621e3be359f331e35683ff9350dda193503d8b634e15e8e34bc014134b36ef23495353d347febe234387a593437b0023419eab8341521d833c3d3e333bc994033ae306633a7ddcd333b5b983319783732e18da0328181fc3261b7473252a875322d21fd3192b608318de7f7308c6c30308909a3301fda2b30121abc3001a8bf30004b782f2ce4cc2f0fa6db2ea58f702ea2529b2e880e282e7379142e13c6b52dff10502df7d7e62dd621082db79fec2cd382312cabf4402ca698f22c5edd722c211c172bfc1a742befeab02bc5c3792bbcf29d2ba14e5f2b0b97d62ac2dbb12a87f2292a6ac1fd2a14baad29eeef3529945780
  | 7, 4 => 0x4db8030a4cd95d814cd8853f4ca4ddf64ca20d554c30b8a94b8c64f94ad973d74a6b854d49a0ce514926c53148f955de48bedcda48aef5bb4838dd9747baf98147a178fd478bd39f46bc446b468c55ec4647bf79459768704513974944e443dc449cab7f446cccf2440b69fa435eeaeb4329f26e428d28554270bfd5420c2b9f4128b8584041e5bf3f2839c23ef6a9d93ead1da03ea76fab3e43f6173e0d8eb23e02b9c43db0d02f3dab0aa53d9bbf953d6d90453d57ec1e3cb5a1803c34fd663c1464d73bdd40a63ba8c6cc3b09ebd63adea3863ad75e5c3a6d5d793a2dbecb39f398ae394ab0aa390044f438deba7c38a58d7c3852705d37e7c32337c9976b
  | 7, 5 => 0x644e1d5863e9474d63e0daa3637ef3246356ec7e635126876320b5a862637e3f624006486216b91661cee55e615d8c9d61471147613e3289612cc70361037f3a5f7f5aa35f5fcfd65f3bf76f5f1afd275ed760205ec04c755e25e6515e204cae5dad683d5cadf2545c4f0a995bf4b5d95bc0aead5b7434a75a25d2055a2377435a15ffd05a11726359f00dbb59beda56598518ea58cec2f357b3ddf4566e044a558e6c9d5566bf4a55530b18554f41b6550f807654dca26d549402fa5473c18d54225fc953e7fa84536a45975226a70151e7ab675138b716512e1e7d5094922c5093f1a64fbba4124fbb530f4f8b16364f04a4404eb8a3384e70e11d4e1cfbd5
  | 7, 6 => 0x7e9cd85b7e401d777e2162c47e0cf5907db170977daf80eb7d4766787d0f952a7cc12ea97c86d3a97c0430ef7b3c876d7b100cba7add5adb7a36a7df7a08c485791b54cc776116a0775476d57730dd5976eeff787601603675fc2b4575ef254575ddd2ff752523d374c7a4bc73bfa5887318b35072e1c68c7261ed797210fc98720ff5e4711a2d0a70e136966f5df5436f50c9856f4a370f6f1e4b0c6f0ed2836eb2ca256e3588916d4453986d06dd4b6ccee2d66cc450a06cbf2aa86c1d50d16bf320536b952bdd6b1dffbe6b16816b6ad39ac469c3d98c6985103f684b714468232d9167ed811d67aa0557676c9ae666d86ad566cf928f64e4a61b64a9d9df
  | 7, 7 => 0x981a61ab97a959d796ef91a7964425199598aef294936fa69434200c93c63ddc91e52f6b9146e300912be3fa9100b20490a8663e8ff1716e8fef2ab18fee7b968fd3b1708fa980f28deb1aab8de348168da15e9c8d8a34fc8d72b94a8d310adc8ce454398c4c214c8c46dc5f8b72b5978af816178ad026d38a4988dd8a31c21c8a22ae1889c5d390898bbdd1896d394c893753b288d84041888863b087f88d8e87deda41872cd48f868e9052867a1a8b865292bb85dfad0c85b069ea84da77928473cb7e844cf008843582ac840c726383e129328390aeac82fc66b882af60f181f845f081d13a898193156e80161ddc7fa92bad7f7840bc7f69df247ec91b4f
  | 7, 8 => 0xc24419dbc09caa35bd1aede2bcfc0e63bc869da1bc10e3c2bc0b1378bbf03a03ba879447ba6f6d6db8bbdcffb4d1172ab3aefa91b398956eb2933298b1b1a875b1881e6eb0d214c4b0460b44af8218c1af7371edae577b9aae15a6bbae0ea2bbac2b35c8abf300d8abe09f9fabd232e4aaab4b85a943994da8e299e4a848c517a769f764a6a1fa46a6720765a63c8314a46c8b1aa3b2e774a3ab0605a2aab290a16d9a7da13bc272a11191f4a0defedaa0ad0c249fd36c279f45b1679f2bd3a79ec692c59e5d2a9b9df9b9119d363c6f9c80f8729c5c98c19bf43cc69b4122669b3da9c39b0edfcd9a114da09920b492990cf9e7990c475e98ed940598b221ed
  | 7, 9 => 0xfefeb5c1fdb35663fa9866b0f8d1239af8cb70fff7d7e73cf6d65a21f4ad9841ee1c3b25ec749459eb972b9dea5d1f36e7c47b03e7b4d614e5566270e4cb9d88e4a20d95e497e09be3fc4605e3f76d32e1dafb3de1bc7979e0be440bdf9914e2def3a4abdc658bcbdb7f1ededb77d4aed9dc9cb5d8f42eced8abdfdbd8590084d81d304dd77a5c68d64a4af0d60f97a1d5c5a368d3ed3d77d24a5d1ed20030acce549326ce3d799ccb4bd938cac9515fcabac0d2ca91f698c9ee62aac926dd4dc914f889c8f81b64c639282cc548aaaec48631e6c3cdb157c38cf63f
  | 8, 0 => 0x19629407194af0fa191da05119056fde17beeb92168f19c1168418b216511378164385501602447c15c9f8f41526407d12afea60127e084311f56dd8118dea88113e8acd100673930fd78a7a0fb337cb0f0eb80d0ebc67fb0e7cde9e0e6d5e210d552f9b0d4abfac0bec28f30ba50d430b2321190b0609310a944c7d0a6e173a0a1fa6d609d68ccf09b19a3509362f250917082808f35af207fa4b25069910f8068a0226050fba7704c063540449746d0417da7403f7cd4703c2c1ef02b3c11902aad2c5029f3d0302364b0c01f7827101dbcf08019a688e01556713011ae94c00e34df100ddf2a300dcd76100c2c4c700be36b10028e6e600274461002734cd
  | 8, 1 => 0x333a7a1732f7a62632197fbe31f8b32431e4c1ee2ee480802ed9eb762e615bc42e5ad0f42e4d59812e47492a2dbc729b2d7d5a112ccf18de2c87fdc02c11e6672be025402b6edaf12adb030f2ac303ad2aa9980d2a8b9da729c14690299e18fb298a64c92946da27292cd5a028e43b1e28c93b4a28a1f580281f54352779228e277001772750030e2641a02c2629e4ba256d690825050bbd24582c842406283b23f2acc0230d28dd22a83ace22583b19224ab559224177ba218b9ba1211ed87820e76f1520d44a15207832041dedaf2f1de7d8d11d9e8ed11d46315e1cf51ab41cca14431cbf566a1b676a4e1b2838b41b1bdff91a8a871e1a69146e19cec221
  | 8, 2 => 0x53a138d5536d36bc52fb22a852f4ce4052c7434051ece45051e8ca4851b82bfd5146eedb5091ad40501701134f47666b4e41fe464d582e4a4d1f0d0a4cbc900b4c976bcf4c3c81fb4b8bd0864b68370a4b1f153149e3d24e493fdda9479eb2bf4719203d46f5708546e7186a460f732745e81771455186bb454ab35b45189047449706aa426fb33d426ce2424210a9cf41c6a486419e3970416b83fa41063c8740fbaa5140f0ab7340bb7374404f1c0b3ed463d33e70b6583dcde5873d421e443c8f21943c82caf53c5a874238e1339038d0a8e538b59803378e462f36b8da2f369ad7f03665029135758c3a3545ba56353ad8eb351f28e73517af453396ca93
  | 8, 3 => 0x7d7af2fe7c5f19567be224367ba151157b0410d47aa961167a73dcc57a0189a878a39994775fe21d7656ba3b7610422375ae762f74b982d173c806ee72f0848b723112c2720940a470e4ef6a70c409cc709f29e06ffb47d66ecbe70b6e059c406ddf9bf86d7021b16d4453986ba546ec6b6945db69be7a486990f250698745fb68cac957686b79bd67fd978d67bbe1d9661c891c658d4dec657e3cb1640b0b2163e0daa3632cf898607f220d5faa0f485e9e16115e10b92b5b642e405ab1743c5a1e39ba59beda5659b834965975dd8458d9d41758afec95586cdc5d5843cc14583b584c5709eed656c51a7055ca6f1f53fb2ca953f34b3a53e0855e53af9a6d
  | 8, 4 => 0xdebbbe49dc69614cda3e4308d8a178c2d8653048d8590084d6d9413cd5cf0731d3360f72d2ef6187cfece1f4cd087d4bc95f5877c6fbf02ac401c7bcc24a4dcbbdeb8dbfbd65de7abbec2fc5bbd8456eba6412eab9a5a2d0b8d96746b5f3d32ab3031e61b09ce57cae13f666ad2b887face34454ac905a35aae0abe5a9244f92a8249728a7a3524ca54897d8a3bc95ada310e41ca2685d91a23e0734a1f93924a011c4b79f8dc5079e3f7c469d88b8ae9980045f971b78fa971576b394448b3a93ef512a90bdf7528fe15a178d7050208bc76413890870db86ca8c4985096e75848e7339847d64f5843582ac83a757a58245fc6c7e4d01797e439ce07df89e58
  | 8, 5 => 0xfdcbb131fc481500fb443382fb21b90cfa3b72c5f9419b13f6d49b21f3b5d1abea52f08fe9c11186e9b0e5b2e811dca0e7b46f4be55f5cede1daa23b
  | 9, 0 => 0xfbb07c3fb2f317faac905a35aa83b7fa9222e770904481bd8035272963e0daa3586cdc5d52b0a2c6475dbbe83f2081f13dd5d1c130be63352efa4227227957f719d9378515d5932113753dcd0ebf39420a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x14104884300
  | 5, 0 => 0x508117019450c04000000c204000000a10200000030810000e21080000a290240000210062000000001081000000000080001108400005108120000282421000000000000800000000045c06514301000000000100048104800b80ca286020000000002000000108100000000008000910240000000000020010207100000d5204800000000000400204062002e0328a18080148104800b80ca286025c06514301
  | 5, 1 => 0x8b80ca286025c065143012e0328a1808001a450804b80ca28603894310d300000328a100800000000080003102400000588120000288409000000000000a88209026005c06514301000000108110544204c0000000142040000006102
  | 6, 0 => 0x228011008000e45080400000000040000806200000000000180000000008008a10240200000000020000000000000000000000000004204000000a102000328a100800194508040000000004002040e200002280510080000018408000001c204005108120000000000000010d210800000710840000000000050000c42100001143248040020a284020061011201001020310000000210400008a0044024151081300
  | 6, 1 => 0x228051008000e01880000a2102400000000000000000030810008145080400a21024000016011201000000000100104414800008a00c40200000000000001c8a1008000000000000000000040000002102000000000280158044804004a80c4000000000000000a84090000019450804008a00c402004500e2010000000001000c545080400000000000032412200000048690000000000008000000000a0000000002
  | 6, 2 => 0x308100058054804000301440000204062000000c8a100800000000080042082400003440e2000000000000001412108000000000004000180e20000000000000010d018800004a80c40000204412000002c409006250c434c00002a02440000000021022e0328a18080084048800000001420400540412000000000000001141048000000000000004110520000004091000008431480000620044000012006200
  | 6, 3 => 0x2120910000054204800000022820c000000000300000000010000e048800002a10240000018122000000c62100000580448040000102200000000000000000208800000045041000209024000004806200000a8051000000a04880000072284020020412200000328a10080000028408000010820000450c92010000000001000000000000040a1a400005048420000000000000014420480000000000014410481300
  | 6, 4 => 0x8000002420000038412000018862900000004504180007208400001040a200000000000100006450804002a10240000000000000000000001001140088040001014400002540620000082031000010c4348000000014200000000e1020000c091000000020440000000042000061011201003080a90080081450804008a80c4000005881200000244090000081310800000501c4000051481200
  | 6, 5 => 0x1c091000011430480000209024000000000000000348a10080012210800000500c400000191420100282421000000a0388000000000004000008410000000000010000000000800a4082400000000e10200000000000014c104800000500c40000001141060000c8a1008011423480400000000040000000002000000708100114038804000a00c4000020412200000008a0820001202880000090044000045006201
  | 6, 6 => 0x8000ca28402000008110000000030810000000000c000101c400004310d200000000000000000000008000ca284020056011201000040310000048008800008621a4000000006102000000000100000000000008a00440200000000000001c091000011400880400240044000045006201000048a100800000000000000000004000000000300024031000000045041000000000000051081200
  | 6, 7 => 0x10000201880000868144005c06514301002284090080000000008000301c40000038812000022805100800000000080000000000000180a200000b00890080000000000000310240000450022010009003100001494308000000000000001200220000000000000001620480000000000000000000002000328a10080000310400002400c400006101120100000030800001945080400000000045c06514301
  | 6, 8 => 0x100000038408000119240000000000020022a4090000085038800008220a40000450062010000c429000000001840800000000040006514201001022090000000210400002c02240200450062010018a8a10080000000000000b10240000028c4200000328a1008001945080400408824000000885200000000108100048018800004081c4000000000005000000000000141210800004080c4000005881200
  | 6, 9 => 0x2c4090000000450410000a80c4000015081200000040310000000000008b80ca2860200008062000000405100000000000080000000004004500e20100192409000001a45080400000000040005881200000000000100114008804006480c4000000000002000048a10080000210400000000000400610152010000000000000580448040020a28402000000000200000200800000000000800c202a4020021481200
  | 6, 10 => 0x2188690000000000008008c02a402000180e20000000000000010c43480000000000000000000002000000000100000000008000310240000000000020001c0910000000000000004080c40000000000020000001080000950188000040882400000691420100000030800000602880000012284020020406200000000000180000008408008a00c4020000000002000000108100000204400000000c2000000084100
  | 6, 11 => 0x3228402000000000000000000010000000000800000000000000006102000004088017019450c04000000c2040045002201000000000000114028804004080c4000000006100
  | 7, 0 => 0x6208000000008400000018820000000021010010a0110000000000004008680c40000160112010000003080000024248000000228202002040e2000000086080000000000080000188200000000000200000030808000a0188000000014200000000e10200000088808000004840000001922000000000000000000308000000000010004080c400000001510100000090800008132480000000222020000002100
  | 7, 1 => 0x88808008101880000000242000000006100000000708000000018400000010a200000000e102000008608000000000000000001c202000008110000000090800000032440000000000040000016101000000508080000000000000721a400000000e10000000030810011401880400000000040003806200000002088000000000000000000c20000000000000000000000000000384080064228402000000a102
  | 7, 2 => 0x70810001203880000001022000000000002002280510080000314400000020a2000000084100000040710000000214400000010820000000851000000000001000000284000000000004000000000100000000018000032440000001022000000000001002280110080000000008000001c200000080620000000070800010c434800000501c400000000000200102869000000003840000002282020000081100
  | 7, 3 => 0x200085038800000b10240000000061010001c8490000000018404000000000000054062000002c40900000004504100000000000000000000000208829000000a008800000000000c0016015201000008a080800d5018800004280c400000000e101000000908000000008408000000000a0042406200000008a082000000184000000000008000000210100000010800000000840000000000040000006100
  | 7, 4 => 0x508000000000008000000000000000111010000003080000000484000000000000000010d1000012a031000009501880000002282020000012100000000908000081018800008a00440200000021010010a409000000045040400000000020000081100000000108000000210400000000000a00000000020000409100000004104000000212200000000e102000000000280000404400000021a2000000041100
  | 7, 5 => 0x6008000000038400000500c4000000000004001020310000000018408000ca284020000000002000008a0808000045040400000000000000006100000008a082000000184000000000000000000610100000010800000021040000002282020000084100000000000000000310400000000000400028122000001c0310000000000008004081c400004500a20100000420800000045041000000000040000002102
  | 7, 6 => 0x7081000000000080000082200000000e10000000010808000e324800000010820000048062000000040880001140088040000000004000008110000000010808000001840000002182000000000002002280510080114018804000000000800000061000010207100000000284080020902400000000210000000000020000045041000000000000000081100000006208000000310400000001c2000000006102
  | 7, 7 => 0x10209100000004504040000024200000008110000000000010000045040400000000000045481200000000a8808000045040400000000040000000000000000708080000028400000000c204000004110000000030810000021040000001082000000000000000004088000000314400000001c20000000000020001c0910000114038804008a014402000000e10000000010808000000000800000000020000000002
  | 7, 8 => 0x1886290000000204400000100c4000000006100000000a88080000000000000000c200000081220000000000000000040440000000000000000104100002188690000002434800008a00c4020000000002000000308100000000010000001c200000001510100000000000011403880400000000000000002100000000908000000450404000018a20000000c110000000420800000a00880000001022000000006100
  | 7, 9 => 0x824090000000210400000001420200000000000000082080000000000000000108200000280620000000070800000010440000000000000000002101000002088000000044404000ca284020000000000000008a080800000000080000102200000000610000000010800000045041800002282080000041100000000000080000054404008220a4000000000004000000000000000204400008a01c4020000114101
  | 7, 10 => 0x8a0808000001840400000042000000000000000008a08080000018400000000c20000001011000001c0310000000450418008a10a402000000000600000000010000000000800000142000003812200000004288000000450404004081c40000000811000001403100000000544040000000004000480620000000070800000041440000002282020020406200000008a0808000a03880000000000040000000001
  | 7, 11 => 0x20000016101000008a0820005804480400002022000000114101000000000100000028400000000000400000000000000040880001143248040000000000001051420100000000008010c434800000001c200000000000000000000010000045040400000142000000000000000000000280000038400000000c2020000000000000148690000000028400000100c4000000000002
  | 7, 12 => 0x108080000000008008a18040200254062000028a409000000000840000002282020000084100000000708000000000014000000c2020000002100002280110080000000008000010820000000000020000000000000000000000000108200000000a10000000030800000021440000000000000000114104000008a08080000000000000022820200000c5100000000908000000018400000001c2040000002102
  | 7, 13 => 0x2840000000042000000114101000008a083000002044000000000004004500e20100000000000000000840400000000020010481200000000508100000000000000000c2000000015101000008688000000210400008a00c4020000006102002884090000000008400000010a200000000a101000000000000081018800002c022402000000000600000070810000000000800000000040000084100
  | 7, 14 => 0x10000000000000000000040000002100000000000100000000000000000c200000000000000000000010011401880400000142020000000003000000108080000044404000001c200000000a10000000860800000001840000002282020000114106000006488000000104400000000000000000021010001c0910000000018400000022820200001141010000000001000004504180000228202000000a100
  | 7, 15 => 0x204400000100c400000000000000000000020000000001400000000040000000002000008a0820000045041000000042040000081100000000308000000028404000000000c00001141010000000001000000000000000000004000001610100000070808000000000800000142000000000000002188690000000104400000000c20400000021020000007080000194508040000102200000000a101
  | 7, 16 => 0x28000001840000000000040000114104000004088000000018408000000c20000104812000000000002000000084080000000002000001110100000010810000003840000000142000000114101000000000100144204800000000c2040005881200000008688000000018400000000c2000000006100000b00890080000450404000000000400000811000000000001000004504040000000000000010d100
  | 7, 17 => 0x2928610000000018400000000c2000000006102002280110080000000004000008020000000151010000000000000004504100000000008000000000200000030800000000840400002282020000114101000000508000000000008008a10240200000000020000000001000000000080000004200000011410400000000010000000000000000000040000000000000000000100000000008000002c2020016011201
  | 7, 18 => 0x40310000000000008000022820200000061000000000000000000000080000228202000000000200000050800000032440000000000040000000001000000000080000000008008a0044020000084100000000000000000018400000010220000000000020000003080800162048000000000004000000610000000000008000020440000000042000000002102000008a080800194508040000000004000000a100
  | 7, 19 => 0x45040400000000000020406200000000308000000434400000010a20000000021000000005080000000000040000228202000000610100000408800000001840000002282080006514201000000308080000450410000008220000450022010000040880000000000040000000004000010c100
  | 8, 0 => 0x708000000000008000000000000000000000000000000000000000040000000002000000e101000000508080000000000000000000400000000020000000000800000000000000000004000008110000000010808000000840000000000000000006100000000000300000000000000021820000000c4100000000000080000018404000002420000000c910000000208800000000840000000142040000000000
  | 8, 1 => 0x86880000000000100000024200000000e1000000009080000000384000000000004000000000100000000008000000000000000000000000006100000000308000000008400000000c2000000000000000000908000000314400000008220000000061000000007080800000000180000000004000010110000000000000000005440400002122000000000000000000000080000048400000000000c0000002100
  | 8, 2 => 0x20880000002044000000000002000000e10000000408800000001840000000142000000006101000000000080000310400000000000400000000010000003080000000000000000000000000010c100000000000000000038400000020a200000000a100000000a8808000020440000000000000000006100000000000080000000000000000c200000008110000000000000000000000000002122000000000006
  | 8, 3 => 0x4000000000000000c510000000000030000000840000002182000000012100000000000100000000004000019220000000000010000040880000000000040000022202000000e10000000000000000000000000002022000000000001000000000000000000008000001c20200000000060000000000800000000080000102200000000e10000000000030000000000400000000020000000002
  | 8, 4 => 0x8000000000c00000c5100000000000000000450404000000c20000000000010000000001000000000000000192200000000e1010000000000000000484000000000002000000e10000000000010000000001000000000020000002102000000000000000028400000000000800000021000000000000800000184000000000002000000000200000000008000040440000000042000000085100
  | 8, 5 => 0x800000000180000000000000000a100000004288000000000000000000000c00000811000000007080800003104000000102200000000a102000000000100000044404000001c2000000000001000000708100000000000000000c2020000006102000004088000000204400000000c2000000006100000000000100000000008000021a2000000081100000000000000000000008000001c2000000000001
  | 8, 6 => 0x3000000000080000000004000000000100000000020000000840400000000080000000002000000000080000008404000002a2020000002102000000000080000038400000000c2020000000004000000000300000000000000000000000000c1100000000708000000048400000000000200000000060000000001000000084000000000004000000000100000000010000000000000000000040000000006
  | 8, 7 => 0x100000000000000021820000000000060000005080000000000080000000008000010d1000000040880000000384000000000000000000a10200000050800000021440000000000040000104100000000308100000204400000000000000000000010000003080000000000000000000000000000000100000050800000003840000000000040000000001000000508000000000004000000c200000000a100
  | 8, 8 => 0x10808000000000000000000080000000006000000000000000018400000010a200000000a10000000408800000020440000001022000000006100000000000080000434400000000c2000000114101000008688000000008404000000420000000000000000000000000000000080000000002000000000200000010800000000000400002282020000015101000000000200000000000000010a2000000000001
  | 8, 9 => 0x8a08080000000000000000c202000000000100000408800000000000800000000020000000000000000000080000000004000000c2000000006100000000000000000204400000001c202000000a100000008a0808000000840000000000080000006100000000000100000000000000000000800000000020000000000000000000040000000004000000000100000208800000002840000001022000000000000
  | 8, 10 => 0x18408000000c2040000000001000000508000000018400000000000200000000000000000000800000000040000004204000000000600000000000000000840000000000020000002101
  | 9, 0 => 0x400000000010000000001000000000000000000002000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000100000000008000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 6 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 88 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 88 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 223 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 223 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 327 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 327 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 173 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 173 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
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

def target (x : Fin 7 → Bool) : Bool := (1355295254961279348609898020074755383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [8, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95853__k11_aux

theorem PEqualNP.Outside.V_meta_95853__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355295254961279348609898020074755383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355295254961279348609898020074755383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95853__k11_aux.upper, PEqualNP.Outside.V_meta_95853__k11_aux.lower⟩
