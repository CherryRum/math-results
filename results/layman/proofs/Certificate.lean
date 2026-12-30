import Sieve
namespace Layman
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000
theorem cert : (primes 6042).length = 514 ∧ verify 73 (digits 6042) := by decide +kernel
#print axioms cert
end Layman
